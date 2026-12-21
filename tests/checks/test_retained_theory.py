"""Retained theories in a run (#235): `--theory main` keeps a separation that `module` rejects.

The minimal Lake fixture (tests/fixtures/lake/minimal) gets one more theorem in its solution module,
`Minimal.one_admissible : Admissible 1`, which nothing else uses. The recipe's guarded edit `Admissible 1 = False`
breaks its proof and leaves the published proof of `Minimal.main` intact. Under `module` every theorem of the
recompiled solution module must still compile, so the edit does not survive. Under `main` and `interface` the
solution is built with Retain.lean, the failed proof is an original theorem outside the selection, and Γ is
`Minimal.main` alone: the edit survives and separates the readings that admit the index 1, and replay rebuilds the
same selection.

Two more copies of the fixture carry the remaining cases (#275): one whose recipe brings a disallowed axiom
into the retained member, gives the driver too little time and stops it with a missing import; and one whose
`interface` spans both modules, reached through a private theorem of the same name in each, replayed locally
and offline."""
from __future__ import annotations

import contextlib
import io
import shutil
from collections.abc import Collection, Iterator, Sequence
from dataclasses import dataclass, replace
from pathlib import Path

import pytest

from conftest import MINIMAL, STAGE0_ELAN, lake_build
from refuto import api, cli
from refuto.audit import export
from refuto.audit import replay as audit_replay
from refuto.checks import gamma, statement_separate
from refuto.kernel import retain
from refuto.kernel.lean import Lean
from refuto.kernel.retain import Theory

EDIT: str = "admissible-reject-1"
UNRELATED: str = ("\n/-- Unrelated to `main`: that `1` is admissible, which the guarded edit takes back. -/\n"
                  "theorem Minimal.one_admissible : Minimal.Admissible 1 := by decide\n")
SEPARATED: set[str] = {"Reference/main_contract", "Reference/main_one_admissible"}


def _built_copy(factory: pytest.TempPathFactory, name: str, sources: dict[str, str],
                recipe: str | None = None) -> Iterator[Path]:
    """A built copy of the minimal fixture with `sources` (relative to its package) written over its own, and
    `recipe` as its edit recipe."""
    with pytest.MonkeyPatch.context() as patch:
        patch.setenv("ELAN_HOME", str(STAGE0_ELAN))
        root = factory.mktemp(name) / "minimal-fixture"
        shutil.copytree(MINIMAL, root)
        for rel, text in sources.items():
            (root / "minimal" / rel).write_text(text)
        if recipe is not None:
            (root / "edits" / "minimal.toml").write_text(recipe)
        lake_build(root / "minimal", base=())
        yield root


@pytest.fixture(scope="module")
def fixture_dir(tmp_path_factory: pytest.TempPathFactory) -> Iterator[Path]:
    """A built copy of the minimal fixture whose solution module has the unrelated theorem."""
    solution = (MINIMAL / "minimal" / "Minimal" / "Solution.lean").read_text()
    yield from _built_copy(tmp_path_factory, "retained", {"Minimal/Solution.lean": solution + UNRELATED})


def _test(fixture_dir: Path, theory: Theory, name: str | None = None) -> tuple[int, api.TestSummary, Path]:
    """`refuto test` of `Minimal.main`'s statement step with the recipe, under `theory`."""
    out = fixture_dir.parent / f"run-{name or theory}"
    printed, err = io.StringIO(), io.StringIO()
    argv = ["test", "minimal", "--target", "Minimal.main", "--reference", "references.json", "--edits",
            "edits/minimal.toml", "--steps", "statement", "--theory", theory, "-t", "60s", "--jobs", "4",
            "--run-dir", str(out), "--json"]
    with contextlib.chdir(fixture_dir), contextlib.redirect_stdout(printed), contextlib.redirect_stderr(err):
        try:
            code: int = cli.main(argv) or 0
        except SystemExit as stop:
            code = stop.code if isinstance(stop.code, int) else 1
    assert code in (0, 1, 3), printed.getvalue() + err.getvalue()
    return code, api.TestSummary.model_validate_json(printed.getvalue()), out


def _separation(out: Path) -> tuple[statement_separate.SeparationReport, Path]:
    [path] = (out / "subjects").glob("*/statement/separate/*/separation.json")
    return statement_separate.SeparationReport.model_validate_json(path.read_bytes()), path.parent


@pytest.mark.lean
def test_module_rejects_the_edit_because_an_unrelated_proof_fails(fixture_dir: Path) -> None:
    code, summary, out = _test(fixture_dir, "module")
    assert code == summary.exit_code == 3  # the separation direction got no verdict
    assert api.result(out).summary == summary
    report, _ = _separation(out)
    assert report.theory == "module" and report.members is None
    edit = next(r for r in report.records if r.id == EDIT)
    assert edit.status == "not-surviving" and edit.detail == "Minimal/Solution.lean" and edit.builds is None
    assert not [r for r in summary.rows if r.direction == "separate" and r.kind == "finding"]


@pytest.mark.lean
@pytest.mark.parametrize("theory", ["main", "interface"])
def test_a_narrower_theory_keeps_the_separation_and_replays_it(fixture_dir: Path, theory: Theory) -> None:
    code, summary, out = _test(fixture_dir, theory)
    assert code == summary.exit_code == 1
    report, run_dir = _separation(out)
    # The selection is read once from the original build: `main`'s proof reaches no other theorem of the release.
    assert (report.theory, report.members, report.identity_clean) == (theory, ["Minimal.main"], True)
    if theory == "interface":
        assert (run_dir / statement_separate.INTERFACE_FILE).is_file()
    identity, edit = report.records
    assert [(b.file, b.status) for b in identity.builds or ()] == [("Minimal/Defs.lean", "compiled"),
                                                                    ("Minimal/Solution.lean", "compiled")]
    assert edit.id == EDIT and edit.status == "survivor"
    # Retain.lean kept the solution: its one error is the unrelated theorem's proof.
    defs, build = edit.builds or []
    assert (defs.status, build.file, build.status) == ("compiled", "Minimal/Solution.lean", "recovered")
    assert {name for error in build.errors for name in error.declarations} == {"Minimal.one_admissible"}
    # Γ is the selected member alone, unchanged, with the standard axioms; the unrelated failure is not in it.
    assert edit.gamma is not None and edit.gamma.strict is True
    exact = gamma.load(run_dir, edit.gamma)
    assert exact is not None and [(r.name, r.status) for r in exact.rows] == [("Minimal.main", "unchanged")]
    assert "sorryAx" not in edit.gamma.axioms
    found = {r.subject for r in summary.rows if r.direction == "separate" and r.kind == "finding" and r.blocking}
    assert found == SEPARATED

    # Replay selects the members again from the original proof, rebuilds the edit with Retain.lean and checks
    # every witness against it.
    outcome = audit_replay.replay(out, jobs=1)
    witnesses = [row for row in outcome.claims or () if row.claim.kind == "separation"]
    assert outcome.status == 0 and witnesses and {row.status for row in witnesses} == {"checked"}

    # An export of the run does the same without the run or the project: the members are selected
    # again and the edit rebuilt with Retain.lean in the exported build.
    dest = fixture_dir.parent / f"export-{theory}"
    export.export(out, dest, announce=False)
    hidden = [(path, path.with_name(f".hidden-{path.name}")) for path in (out, fixture_dir / "minimal")]
    for path, aside in hidden:
        path.rename(aside)
    try:
        offline = export.replay_export(dest, jobs=1)
    finally:
        for path, aside in hidden:
            aside.rename(path)
    assert offline.status == 0 and audit_replay.counts(offline.claims or ()) == audit_replay.counts(outcome.claims or ())
    assert sorted((row.claim.model_dump_json(), row.status) for row in offline.claims or ()) == sorted(
        (row.claim.model_dump_json(), row.status) for row in outcome.claims or ())

    # A record whose selection differs from the original proof's fails its witnesses.
    record = run_dir / "separation.json"
    record.write_text(report.model_copy(update={"members": ["Minimal.main", "Minimal.bounded"]})
                      .model_dump_json(indent=2) + "\n")
    tampered = audit_replay.replay(out, jobs=1)
    failed = [row for row in tampered.claims or () if row.claim.kind == "separation"]
    assert failed and {row.status for row in failed} == {"failed"}
    assert all("selected again" in (row.reason or "") for row in failed)


# Inside a run: an edit that brings a disallowed axiom into the retained member, a driver that
# runs out of time on a real build, and an edited module that is unavailable because its build stopped. None of them
# reaches the search, and none is built against an original `.olean` in place of the edited one.
AXIOM: str = "admissible-trusts-the-compiler"
STALLED: str = "admissible-up-to-11"
STOPPED: str = "defs-import-a-missing-module"
STALL_BUDGET: int = 1  # seconds: less than Retain.lean needs to elaborate itself
CASES: str = f"""# Retained-theory failure cases on the minimal fixture (tests/checks/test_retained_theory.py).
upstream = "minimal"

[solution]
module = "Minimal.Solution"
declaration = "Minimal.main"

[mutation]
chain = ["Minimal/Defs.lean"]

# `decide` still proves `Admissible 0`, whose definition now uses the axiom `Lean.trustCompiler`.
[[mutation.edit]]
id = "{AXIOM}"
sed = "s/(n : Nat) : Prop := n ≤ 10/(n : Nat) : Prop := n ≤ 10 ∧ (fun _ : True => ()) Lean.trustCompiler = ()/"
instance_false = false

# An edit that builds; the test gives its driver too little time.
[[mutation.edit]]
id = "{STALLED}"
sed = "s/(n : Nat) : Prop := n ≤ 10/(n : Nat) : Prop := n ≤ 11/"
instance_false = false

# The first line becomes an import of a module that does not exist: the driver stops before any declaration.
[[mutation.edit]]
id = "{STOPPED}"
sed = "1c import Minimal.Missing"
instance_false = false
"""


@dataclass
class _Stalls(retain.RetainCompiler):
    """Gives each file of the edit STALLED a budget too small for Retain.lean to finish it."""

    def __call__(self, src: Path, rel: str, overlay: Path, log_dir: Path, options: Sequence[str] = ()) -> bool:
        budget = STALL_BUDGET if log_dir.name == STALLED else self.timeout
        return retain.RetainCompiler.__call__(replace(self, timeout=budget), src, rel, overlay, log_dir, options)


@pytest.fixture(scope="module")
def cases_dir(tmp_path_factory: pytest.TempPathFactory) -> Iterator[Path]:
    yield from _built_copy(tmp_path_factory, "retained-cases", {}, CASES)


@pytest.mark.lean
@pytest.mark.parametrize("theory", ["main", "interface"])
def test_an_axiom_a_timeout_and_a_stopped_module_never_reach_the_search(cases_dir: Path, theory: Theory,
                                                                         monkeypatch: pytest.MonkeyPatch) -> None:
    chosen = statement_separate.retain_compiler

    def stalling(lean: Lean, baseline: gamma.Snapshot, modules: Collection[str]) -> retain.RetainCompiler:
        made = chosen(lean, baseline, modules)
        return _Stalls(made.lean, made.theorems)

    monkeypatch.setattr(statement_separate, "retain_compiler", stalling)
    _, summary, out = _test(cases_dir, theory)
    report, run_dir = _separation(out)
    assert (report.theory, report.members, report.identity_clean) == (theory, ["Minimal.main"], True)
    by_id = {record.id: record for record in report.records}
    assert set(by_id) == {"identity", AXIOM, STALLED, STOPPED}
    assert report.counts.survivors == 0
    assert not [r for r in summary.rows if r.direction == "separate" and r.kind == "finding"]

    # The edited definition uses a new axiom, so the retained member does: the axiom policy rejects the edit, with
    # the member present and its statement unchanged.
    axiom = by_id[AXIOM]
    assert (axiom.status, axiom.detail) == ("non-standard-axioms", "Lean.trustCompiler")
    assert [(b.file, b.status) for b in axiom.builds or ()] == [("Minimal/Defs.lean", "compiled"),
                                                                 ("Minimal/Solution.lean", "compiled")]
    assert axiom.gamma is not None and axiom.gamma.strict is False and "Lean.trustCompiler" in axiom.gamma.axioms
    exact = gamma.load(run_dir, axiom.gamma)
    assert exact is not None and [(r.name, r.status) for r in exact.rows] == [("Minimal.main", "unchanged")]
    assert not axiom.searched and not axiom.separations

    # Each of the other two edits ends at its first file and leaves no `.olean` there: the build is incomplete, not
    # rejected, the solution is never built against the original `Minimal.Defs`, and nothing is compared or searched.
    for edit, status in ((STALLED, "timeout"), (STOPPED, "stopped")):
        record = by_id[edit]
        assert (record.status, record.detail) == ("build-incomplete", f"Minimal/Defs.lean: {status}")
        assert [(b.file, b.status) for b in record.builds or ()] == [("Minimal/Defs.lean", status)]
        overlay = run_dir / "edits" / edit / "overlay" / "Minimal"
        assert not (overlay / "Defs.olean").exists() and not (overlay / "Solution.olean").exists()
        assert record.gamma is None and not record.searched and not record.separations


# An `interface` run whose members span two modules and are reached only through two private
# theorems of the same name, one in each module. A private theorem is internal: the walk goes through it but does not
# list it. Every build that reaches Γ has a row and an outcome for every member, and replay, local and offline,
# rebuilds and checks the same selection.
INTERFACE_DEFS: str = (MINIMAL / "minimal" / "Minimal" / "Defs.lean").read_text() + """
namespace Minimal

theorem zero_admissible : Admissible 0 := by decide

private theorem helper : Admissible 0 := zero_admissible

/-- Reaches `zero_admissible` only through the private `helper` of this module. -/
theorem admissible_zero : Admissible 0 := helper

end Minimal
"""
INTERFACE_SOLUTION: str = """import Minimal.Defs

namespace Minimal

/-- Private to the solution, with the name of the private theorem of `Minimal.Defs`. -/
private theorem helper : (∀ n : Nat, IsEven (n * (n + 1))) ∧ Admissible 0 :=
  ⟨fun n => Nat.le_of_lt_succ (Nat.mod_lt _ (by decide)), admissible_zero⟩

theorem main : (∀ n : Nat, IsEven (n * (n + 1))) ∧ Admissible 0 := helper

theorem bounded (n : Nat) (h₁ : n < 2) (h₂ : 5 < n) : IsEven n := by omega

end Minimal
"""
INTERFACE_MEMBERS: dict[str, str] = {
    "Minimal.main": "Minimal.Solution",
    "Minimal.admissible_zero": "Minimal.Defs",
    "Minimal.zero_admissible": "Minimal.Defs",
}


@pytest.fixture(scope="module")
def interface_dir(tmp_path_factory: pytest.TempPathFactory) -> Iterator[Path]:
    yield from _built_copy(tmp_path_factory, "retained-interface",
                           {"Minimal/Defs.lean": INTERFACE_DEFS, "Minimal/Solution.lean": INTERFACE_SOLUTION})


@pytest.mark.lean
def test_interface_members_across_modules_and_behind_private_names_replay(interface_dir: Path) -> None:
    code, summary, out = _test(interface_dir, "interface")
    assert code == summary.exit_code == 1
    report, run_dir = _separation(out)
    walk = retain.InterfaceReport.model_validate_json((run_dir / statement_separate.INTERFACE_FILE).read_bytes())
    assert {member.name: member.module for member in walk.members} == INTERFACE_MEMBERS
    assert report.theory == "interface" and set(report.members or ()) == set(INTERFACE_MEMBERS)
    assert report.identity_clean
    identity, edit = report.records
    assert edit.id == EDIT and edit.status == "survivor"
    # A row and an outcome for every member, in every build that reached Γ.
    for record in (identity, edit):
        assert record.gamma is not None and record.gamma.strict is True
        exact = gamma.load(run_dir, record.gamma)
        assert exact is not None
        assert sorted((r.name, r.module, r.status) for r in exact.rows) == sorted(
            (name, module, "unchanged") for name, module in INTERFACE_MEMBERS.items())
        # Only the guarded definition changes value: a verified one-symbol model (#293), the reference's claims
        # checked in their own query (#331).
        assert exact.model is not None and not exact.model.drift and exact.reference is not None
        assert exact.reference.verified and exact.single_symbol and record.gamma.model is True
    found = {r.subject for r in summary.rows if r.direction == "separate" and r.kind == "finding" and r.blocking}
    assert found == SEPARATED

    outcome = audit_replay.replay(out, jobs=1)
    witnesses = [row for row in outcome.claims or () if row.claim.kind == "separation"]
    assert outcome.status == 0 and witnesses and {row.status for row in witnesses} == {"checked"}
    dest = interface_dir.parent / "export-interface"
    export.export(out, dest, announce=False)
    hidden = [(path, path.with_name(f".hidden-{path.name}")) for path in (out, interface_dir / "minimal")]
    for path, aside in hidden:
        path.rename(aside)
    try:
        offline = export.replay_export(dest, jobs=1)
    finally:
        for path, aside in hidden:
            aside.rename(path)
    assert offline.status == 0 and audit_replay.counts(offline.claims or ()) == audit_replay.counts(outcome.claims or ())

    # Replay recomputes the model check and requires the recorded one (#293).
    assert edit.gamma is not None and edit.gamma.exact is not None
    saved_gamma = run_dir / edit.gamma.exact
    kept = saved_gamma.read_text()
    exact = gamma.load(run_dir, edit.gamma)
    assert exact is not None and exact.model is not None
    saved_gamma.write_text(exact.model_copy(update={"model": exact.model.model_copy(
        update={"symbol": "Minimal.elsewhere"})}).model_dump_json(indent=2) + "\n")
    try:
        moved = audit_replay.replay(out, jobs=1)
    finally:
        saved_gamma.write_text(kept)
    failed = [row for row in moved.claims or () if row.claim.kind == "separation"]
    assert failed and {row.status for row in failed} == {"failed"}
    assert all("not the recorded comparison" in (row.reason or "") for row in failed)
    # And the reference's check, which replay runs again (#331).
    assert exact.reference is not None
    saved_gamma.write_text(exact.model_copy(update={"reference": exact.reference.model_copy(update={
        "model": exact.reference.model.model_copy(update={"symbol": "Minimal.elsewhere"})})}).model_dump_json(
        indent=2) + "\n")
    try:
        moved = audit_replay.replay(out, jobs=1)
    finally:
        saved_gamma.write_text(kept)
    failed = [row for row in moved.claims or () if row.claim.kind == "separation"]
    assert failed and all("not the recorded comparison" in (row.reason or "") for row in failed)

    # A recorded selection without the member behind both private theorems fails the witnesses: replay walks through
    # them again and finds it.
    saved = run_dir / "separation.json"
    saved.write_text(report.model_copy(update={"members": [m for m in report.members or ()
                                                           if m != "Minimal.zero_admissible"]})
                     .model_dump_json(indent=2) + "\n")
    tampered = audit_replay.replay(out, jobs=1)
    failed = [row for row in tampered.claims or () if row.claim.kind == "separation"]
    assert failed and {row.status for row in failed} == {"failed"}
    assert all("selected again" in (row.reason or "") for row in failed)


# #315: the unrelated theorem the guarded edit breaks is private. A private theorem is internal but still an original
# theorem: its failed proof leaves the edit under `main` and `interface`, as a public one does.
PRIVATE: str = UNRELATED.replace("theorem Minimal.one_admissible", "private theorem Minimal.one_admissible")
PRIVATE_NAME: str = "_private.Minimal.Solution.0.Minimal.one_admissible"


@pytest.fixture(scope="module")
def private_dir(tmp_path_factory: pytest.TempPathFactory) -> Iterator[Path]:
    solution = (MINIMAL / "minimal" / "Minimal" / "Solution.lean").read_text()
    yield from _built_copy(tmp_path_factory, "retained-private", {"Minimal/Solution.lean": solution + PRIVATE})


@pytest.mark.lean
@pytest.mark.parametrize("theory", ["main", "interface"])
def test_a_failed_private_theorem_does_not_reject_the_edit(private_dir: Path, theory: Theory) -> None:
    code, summary, out = _test(private_dir, theory)
    assert code == summary.exit_code == 1
    report, run_dir = _separation(out)
    assert (report.theory, report.members, report.identity_clean) == (theory, ["Minimal.main"], True)
    # The snapshot records the private theorem, which Γ does not compare.
    baseline = gamma.Snapshot.model_validate_json((run_dir / gamma.BASELINE).read_bytes())
    assert [(p.module, p.name) for p in baseline.private] == [("Minimal.Solution", PRIVATE_NAME)]
    assert PRIVATE_NAME not in {o.name for o in baseline.theorems}
    _, edit = report.records
    assert edit.id == EDIT and edit.status == "survivor"
    _, build = edit.builds or []
    assert (build.file, build.status) == ("Minimal/Solution.lean", "recovered")
    assert {name for error in build.errors for name in error.declarations} == {PRIVATE_NAME}
    assert edit.gamma is not None and edit.gamma.strict is True and "sorryAx" not in edit.gamma.axioms
    found = {r.subject for r in summary.rows if r.direction == "separate" and r.kind == "finding" and r.blocking}
    assert found == SEPARATED
    outcome = audit_replay.replay(out, jobs=1)
    witnesses = [row for row in outcome.claims or () if row.claim.kind == "separation"]
    assert outcome.status == 0 and witnesses and {row.status for row in witnesses} == {"checked"}
