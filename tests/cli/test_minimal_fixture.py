"""`refuto test` and `refuto.api` on the minimal Lake fixture, in Lean.

`src/refuto/examples/minimal/` is a Lake project on Lean core only, `minimal/`, with its reference, binding
manifest and edit recipe beside it. One test of it finds something in each step:

  step 1   `Minimal.bounded` has contradictory hypotheses (`vacuous`)
  step 2   `IsEven`, the definition bug, holds at 3, which the reference says it does not (`three_not_even`)
  step 3   the published proof proves both readings of `Minimal.main`, and the guarded edit `Admissible 1 = False`
           of the recipe survives and separates `main_contract` from the statement

A second reference, `Limits.lean` with `limits.json`, binds two claims to `Minimal.bounded` for runs that stop
short: a step 2 search that only its budget ends, and a reading whose guard values are all impossible.

The runs here take the mechanical path, except one agent-mode run whose arm is scripted (tests/scripted_agent.py):
no model is called. The installed wheel runs the same fixture in tests/install/.
"""
from __future__ import annotations

import contextlib
import io
import json
import shutil
from collections.abc import Iterator
from dataclasses import dataclass
from pathlib import Path

import pytest

import scripted_agent
from conftest import MINIMAL, STAGE0_ELAN, built_minimal, lake_build
from refuto import api, cli
from refuto.audit import claims, export, project
from refuto.audit import replay as audit_replay
from refuto.checks import published_guards, statement_separate, subjects
from refuto.kernel.lean import Lean
from refuto.kernel.project import open_project
from refuto.release import edits
from refuto.search import loop

EDIT: str = "admissible-reject-1"
MAIN: str = "Minimal.Solution:Minimal.main"
BOUNDED: str = "Minimal.Solution:Minimal.bounded"
# Short budgets: every search of the fixture is a single check or ends well within them.
FULL: tuple[str, ...] = ("--reference", "references.json", "--edits", "edits/minimal.toml", "-t", "60s",
                         "--jobs", "4")


@dataclass(frozen=True)
class Invoked:
    code: int
    out: str
    err: str


def _main(argv: list[str], cwd: Path) -> Invoked:
    """`refuto ARGV...` in `cwd`, as the console script runs it: its exit status and what it printed."""
    out, err = io.StringIO(), io.StringIO()
    with contextlib.chdir(cwd), contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
        try:
            # Some commands return None; the console script exits 0 for them.
            code: int = cli.main(argv) or 0
        except SystemExit as stop:
            code = stop.code if isinstance(stop.code, int) else 1
    return Invoked(code, out.getvalue(), err.getvalue())


@pytest.fixture(scope="module")
def fixture_dir(tmp_path_factory: pytest.TempPathFactory) -> Iterator[Path]:
    """A built copy of the fixture outside the checkout, with Lean's elan home set for the module."""
    with pytest.MonkeyPatch.context() as patch:
        patch.setenv("ELAN_HOME", str(STAGE0_ELAN))
        yield built_minimal(tmp_path_factory.mktemp("minimal"))


@pytest.fixture(scope="module")
def full(fixture_dir: Path) -> tuple[Invoked, api.TestSummary, Path]:
    """`refuto test` of both targets with the reference and the edit recipe, in all three steps."""
    out = fixture_dir.parent / "full"
    got = _main(["test", "minimal", *FULL, "--run-dir", str(out), "--json"], fixture_dir)
    return got, api.TestSummary.model_validate_json(got.out), out


def _rows(summary: api.TestSummary) -> set[tuple[str, str | None, str | None, str, str | None, bool]]:
    return {(r.target, r.step, r.direction, r.kind, r.subject, r.blocking) for r in summary.rows}


# --- one test, real results in each step ---------------------------------------------------------


@pytest.mark.lean
def test_a_test_of_the_fixture_finds_something_in_every_step(full: tuple[Invoked, api.TestSummary, Path]) -> None:
    got, summary, out = full
    assert got.code == summary.exit_code == 1, got.err
    assert got.err.splitlines()[0] == f"run: {out.resolve()}"
    rows = _rows(summary)
    assert {
        (BOUNDED, "hypotheses", "obligations", "finding", "Minimal.bounded", True),
        (BOUNDED, "definitions", "refute", "finding", "Reference/three_not_even", True),
        (MAIN, "statement", "prove", "proved", "Reference/main_contract", False),
        (MAIN, "statement", "prove", "proved", "Reference/main_one_admissible", False),
        (MAIN, "statement", "prove", "proved", "Reference/main_weak", False),
    } <= rows
    separations = [r for r in summary.rows if r.direction == "separate" and r.kind == "finding"]
    assert separations and all(r.target == MAIN and r.blocking and r.edit == EDIT for r in separations)
    assert all(r.edit is None for r in summary.rows if r.direction != "separate")
    # Progress: one line as each target starts and ends, and as each of its steps or directions starts.
    numbered = [line.partition("] ") for line in got.err.splitlines() if line.startswith("[")]
    assert {head for head, _, _ in numbered} == {"[1/2", "[2/2"}
    progress = {line for _, _, line in numbered}
    # The reference binds no definition claim to main, so its step 2 never starts.
    assert {f"{MAIN}: {step}" for step in ("started", "hypotheses", "statement/refute", "statement/prove",
                                           "statement/separate", "done")} <= progress
    assert f"{MAIN}: definitions" not in progress
    assert {f"{BOUNDED}: {step}" for step in ("started", "hypotheses", "definitions", "done")} <= progress
    assert {r.subject for r in separations} == {"Reference/main_contract", "Reference/main_one_admissible"}
    # The identity control and the edit both survive: the published proof compiles under the edit.
    assert {(e.edit, tuple(e.separations)) for e in summary.edits} == {("identity", ("survivor",)),
                                                                      (EDIT, ("survivor",))}
    # Step 1 also reads the bug: `IsEven` holds of every number.
    assert (MAIN, "hypotheses", "obligations", "finding", "Minimal.IsEven", True) in rows
    # A test run is an audit run, planned from flags.
    assert (out / project.REQUEST_FILE).is_file() and not (out / project.CONFIG_FILE).exists()
    record = project.ProjectAuditRecord.model_validate_json((out / project.PROJECT_FILE).read_bytes())
    assert record.config is None and {s.theorem for s in record.subjects} == {"Minimal.main", "Minimal.bounded"}


@pytest.mark.lean
def test_result_report_and_replay_read_the_test_run(full: tuple[Invoked, api.TestSummary, Path],
                                                    tmp_path: Path) -> None:
    _, summary, out = full
    result = _main(["result", str(out), "--json"], tmp_path)
    assert result.code == 1 and api.TestSummary.model_validate_json(result.out) == summary
    assert api.result(out).summary == summary

    derived = tmp_path / "report.json"
    reported = _main(["report", str(out / project.REFERENCES_FILE), "--shapes", str(out / project.SHAPES_FILE),
                      "--audit", str(out / "subjects" / "0002"), "--out", str(derived)], tmp_path)
    assert reported.code == 0, reported.err
    assert derived.is_file()

    replayed = _main(["replay", str(out)], tmp_path)
    assert replayed.code == 0, replayed.err
    outcome = audit_replay.replay(out, jobs=1)
    assert outcome.status == 0 and outcome.claims is not None
    by_direction = audit_replay.counts(outcome.claims)
    assert {d: (c.checked, c.failed, c.unsupported) for d, c in by_direction.items() if c.expected} == {
        d: (c.expected, 0, 0) for d, c in by_direction.items() if c.expected}
    assert {"obligations", "refute", "prove", "separate"} <= {d for d, c in by_direction.items() if c.checked}


@pytest.fixture(scope="module")
def guarded(fixture_dir: Path) -> tuple[api.TestSummary, Path]:
    """`refuto test` of the statement of `Minimal.main` with guarded edits and no recipe."""
    out = fixture_dir.parent / "guarded"
    got = _main(["test", "minimal", "--target", "Minimal.main", "--reference", "references.json", "--steps",
                 "statement", "--guarded-edits", "-t", "60s", "--jobs", "4", "--run-dir", str(out), "--json"],
                fixture_dir)
    return api.TestSummary.model_validate_json(got.out), out


@pytest.mark.lean
def test_guard_screening_steps_past_the_doc_comments_of_the_predicates(
        guarded: tuple[api.TestSummary, Path]) -> None:
    """Both predicates of Minimal/Defs.lean carry a `/-- … -/` doc comment, where Lean's declaration range
    starts: `IsEven`'s on the line above (#264), `Admissible`'s on the line of its `abbrev` (#278). `IsEven`'s
    header leaves out `: Prop`, which a `Nat` guard does not need. Lean reports where each body starts, and
    screening guards there."""
    summary, out = guarded
    [path] = out.rglob(published_guards.SCREENING_FILE)
    screening = published_guards.Screening.model_validate_json(path.read_bytes())
    assert screening.status == "eligible", screening.detail
    sites = {s.declaration: s for s in screening.sites}
    assert set(sites) == {"Minimal.IsEven", "Minimal.Admissible"}
    lines = (out.parent / "minimal-fixture" / "minimal" / "Minimal" / "Defs.lean").read_text().split("\n")
    bodies: dict[str, published_guards.BodySpan] = {}
    for name, site in sites.items():
        assert site.span is not None and isinstance(site.body, published_guards.BodySpan)
        assert lines[site.body.start.line - 1][site.body.start.column:].startswith("n ")
        bodies[name] = site.body
        same_line = name == "Minimal.Admissible"
        assert (site.span.start.line == site.body.start.line) == same_line
    # `Admissible` is applied to the literals 0 and 1; `IsEven` only to `n * (n + 1)`, which no guard value reaches.
    assert {(a.guard.declaration, a.guard.value, a.line) for a in screening.attempts} == {
        ("Minimal.Admissible", v, bodies["Minimal.Admissible"].start.line) for v in (0, 1)}
    assert len(screening.attempts) == 4  # accept and reject at each value
    # Every screened edit reaches the summary as a guarded edit.
    assert {a.id for a in screening.attempts} == {e.edit for e in summary.edits if e.source == "guarded"}


@pytest.mark.lean
def test_a_definition_mismatch_and_a_separation_show_in_one_binding(fixture_dir: Path, tmp_path: Path) -> None:
    """#265: `three_not_even`, which step 2 refutes at the release's own definitions, bound with the readings of
    `Minimal.main`. The separation run's identity row refutes it too; it is left out of the edit's goals, and the
    edit still separates the readings."""
    together = fixture_dir / "together.json"
    [main, bounded] = json.loads((fixture_dir / "references.json").read_text())["references"]
    together.write_text(json.dumps({"references": [{**main, "claims": [*bounded["claims"], *main["claims"]]}]}))
    out = fixture_dir.parent / "together"
    got = _main(["test", "minimal", "--target", "Minimal.main", "--reference", together.name, "--edits",
                 "edits/minimal.toml", "--steps", "definitions,statement", "-t", "60s", "--jobs", "4",
                 "--run-dir", str(out), "--json"], fixture_dir)
    summary = api.TestSummary.model_validate_json(got.out)
    assert got.code == summary.exit_code == 1, got.err
    assert (MAIN, "definitions", "refute", "finding", "Reference/three_not_even", True) in _rows(summary)
    separations = {r.subject for r in summary.rows if r.direction == "separate" and r.kind == "finding"
                   and r.blocking}
    assert separations == {"Reference/main_contract", "Reference/main_one_admissible"}
    [path] = out.rglob("separation.json")
    report = statement_separate.SeparationReport.model_validate_json(path.read_bytes())
    identity, edit = report.records
    assert report.control_gate == "target" and report.controls is not None
    assert report.controls["Reference/three_not_even"] == "refuted"
    assert statement_separate.gated_out(report) == {"Reference/three_not_even"}
    assert edit.id == EDIT and edit.status == "survivor"
    assert edit.search_targets is not None and "Reference/three_not_even" not in edit.search_targets
    assert report.counts.with_separation == 1
    replayed = _main(["replay", str(out)], tmp_path)
    assert replayed.code == 0, replayed.err


# --- runs that stop short: no reachable guard, and a search cut off at its budget ----------------


def _limits(fixture_dir: Path, steps: str, out: Path, *flags: str) -> tuple[Invoked, api.TestSummary]:
    """`refuto test` of `Minimal.bounded` against the second reference, limits.json, in `steps`."""
    got = _main(["test", "minimal", "--target", "Minimal.bounded", "--reference", "limits.json", "--steps", steps,
                 *flags, "-t", "20s", "--jobs", "4", "--run-dir", str(out), "--json"], fixture_dir)
    return got, api.TestSummary.model_validate_json(got.out)


@pytest.mark.lean
def test_guarded_edits_with_no_reachable_guard_leave_separation_without_a_verdict(fixture_dir: Path) -> None:
    """`bounded_reading` applies `IsEven` to `n` only under `n < 2` and `5 < n`: screening finds the guard site,
    proves every guard value impossible, and proposes no edit."""
    out = fixture_dir.parent / "unreachable"
    got, summary = _limits(fixture_dir, "statement", out, "--guarded-edits")
    assert got.code == summary.exit_code == 3, got.err
    [screened] = out.rglob(published_guards.SCREENING_FILE)
    screening = published_guards.Screening.model_validate_json(screened.read_bytes())
    assert screening.status == "no-reachable-guard", screening.detail
    assert {s.declaration for s in screening.sites} == {"Minimal.IsEven"} and screening.attempts == []
    assert not (screened.parent / "edits").exists()
    [row] = [r for r in summary.rows if r.direction == "separate"]
    assert (row.target, row.kind, row.subject, row.reason, row.blocking) == (
        BOUNDED, "unchecked", "Limits/bounded_reading", "no-reachable-guard", False)
    assert summary.edits == []
    # The published proof still proves the reading; there is no edit to separate it with.
    assert (BOUNDED, "statement", "prove", "proved", "Limits/bounded_reading", False) in _rows(summary)


@pytest.mark.lean
def test_a_search_cut_off_at_its_budget_is_a_bound_not_a_failure(fixture_dir: Path, tmp_path: Path) -> None:
    """`even_unfolds` restates the release's `IsEven`: no number refutes it, so step 2 searches until `-t` ends."""
    out = fixture_dir.parent / "cut-off"
    got, summary = _limits(fixture_dir, "definitions", out)
    assert got.code == summary.exit_code == 0, got.err
    assert summary.reasons == []
    [row] = [r for r in summary.rows if r.step == "definitions"]
    assert (row.target, row.direction, row.state, row.kind, row.subject, row.reason, row.blocking) == (
        BOUNDED, "refute", "incomplete", "bounded", "Limits/even_unfolds", "cut-off", False)
    [target] = summary.targets
    assert [(s.step, s.state) for s in target.steps] == [
        ("hypotheses", "not-run"), ("definitions", "incomplete"), ("statement", "not-run")]
    assert api.result(out).exit_code == 0
    # A cut-off search claims no proof.
    replayed = _main(["replay", str(out)], tmp_path)
    assert replayed.code == 0, replayed.err
    assert replayed.err.splitlines()[0] == "Claimed proofs: 0 expected, 0 checked, 0 failed, 0 unsupported."


# --- CLI and API, plans and exit codes --------------------------------------------------------------


def _audit_toml(fixture_dir: Path) -> Path:
    """The audit config equivalent to FULL, written by hand."""
    config = fixture_dir / "audit.toml"
    config.write_text('[subjects]\nreferences = "references.json"\n'
                      '[[edits]]\nsample = "edits/minimal.toml"\n')
    return config


@pytest.mark.lean
def test_test_and_an_equivalent_audit_plan_the_same_work(fixture_dir: Path, tmp_path: Path) -> None:
    tested = _main(["test", "minimal", *FULL, "--dry-run", "--json"], fixture_dir)
    audited = _main(["audit", "minimal", "--config", str(_audit_toml(fixture_dir)), "--run-dir",
                     str(tmp_path / "unused"), "--dry-run"], fixture_dir)
    assert tested.code == 0 and audited.code == 0, (tested.err, audited.err)
    test_plan, audit_plan = json.loads(tested.out), json.loads(audited.out)
    for key in ("build", "tier", "steps", "search", "agents", "guarded_edits", "edits", "targets", "theory"):
        assert test_plan[key] == audit_plan[key], key
    assert not (tmp_path / "unused").exists()

    # An explicit target leaves the other comparator entry out; without edits, separation is left out.
    one = api.TestPlan.model_validate_json(_main(
        ["test", "minimal", "--target", "Minimal.main", "--reference", "references.json", "--dry-run", "--json"],
        fixture_dir).out)
    [target] = one.targets
    assert target.target == MAIN and target.steps == ["hypotheses", "definitions", "statement"]
    assert [(e.step, e.direction, e.reason) for e in target.excluded] == [("statement", "separate", "no-edits")]


@pytest.mark.lean
def test_the_api_gives_the_result_of_the_command(fixture_dir: Path) -> None:
    flags = ["--target", "Minimal.bounded", "--reference", "references.json", "--steps", "hypotheses,definitions"]
    by_cli = _main(["test", "minimal", *flags, "-t", "60s", "--run-dir", str(fixture_dir.parent / "cli"),
                    "--json"], fixture_dir)
    request = api.TestRequest(path=fixture_dir / "minimal", targets=("Minimal.bounded",),
                              reference=fixture_dir / "references.json", steps=("hypotheses", "definitions"),
                              max_total_time=60, run_dir=fixture_dir.parent / "api")
    assert api.plan(request) == api.TestPlan.model_validate_json(
        _main(["test", "minimal", *flags, "-t", "60s", "--dry-run", "--json"], fixture_dir).out)
    by_api = api.run(request)
    from_cli = api.TestSummary.model_validate_json(by_cli.out)
    assert by_cli.code == by_api.exit_code == 1, by_cli.err
    assert [(r.target, r.step, r.direction, r.kind, r.subject, r.verdict, r.blocking) for r in from_cli.rows] == [
        (r.target, r.step, r.direction, r.kind, r.subject, r.verdict, r.blocking) for r in by_api.summary.rows]
    assert [t.target for t in from_cli.targets] == [BOUNDED]


@pytest.mark.lean
@pytest.mark.parametrize(("flags", "code"), [
    # The statement step of main, with its reference, in the fast tier: the readings are proved, the claim is
    # checked once and not refuted, and separation is left out by the tier.
    (["--target", "Minimal.main", "--reference", "references.json", "--steps", "statement", "--tier", "fast"], 0),
    # A planned step that no target can run: without a reference, main has no statement work.
    (["--target", "Minimal.main", "--steps", "statement"], 3),
    # An unknown target is invalid input, refused before anything is created.
    (["--target", "Minimal.missing"], 2),
])
def test_each_exit_code_of_a_test(fixture_dir: Path, flags: list[str], code: int) -> None:
    out = fixture_dir.parent / f"exit-{code}"
    got = _main(["test", "minimal", *flags, "-t", "60s", "--run-dir", str(out), "--json"], fixture_dir)
    assert got.code == code, got.out + got.err
    if code == 2:
        assert json.loads(got.out)["error"]["kind"] == "invalid-project" and not out.exists()
        return
    summary = api.TestSummary.model_validate_json(got.out)
    assert summary.exit_code == code and [t.target for t in summary.targets] == [MAIN]
    assert api.result(out).exit_code == code
    if code == 0:
        assert {r.kind for r in summary.rows if r.step == "statement" and r.direction == "prove"} == {"proved"}
        assert not any(r.blocking for r in summary.rows)


@pytest.fixture(scope="module")
def quoted_dir(tmp_path_factory: pytest.TempPathFactory) -> Iterator[Path]:
    """A built copy of the fixture with a theorem whose quoted name holds a colon, `Minimal.«a:b»`, in its
    comparator file."""
    root = tmp_path_factory.mktemp("quoted") / "minimal-fixture"
    shutil.copytree(MINIMAL, root)
    project = root / "minimal"
    for name, proof in (("Challenge", "sorry"), ("Solution", "Nat.le_refl 1")):
        source = project / "Minimal" / f"{name}.lean"
        source.write_text(source.read_text().replace(
            "end Minimal", f"theorem «a:b» : 1 ≤ 1 := {proof}\n\nend Minimal"))
    comparator = json.loads((project / "comparator.json").read_text())
    comparator["theorem_names"].append("Minimal.«a:b»")
    (project / "comparator.json").write_text(json.dumps(comparator))
    with pytest.MonkeyPatch.context() as patch:
        patch.setenv("ELAN_HOME", str(STAGE0_ELAN))
        lake_build(project, base=())
        yield root


@pytest.mark.lean
@pytest.mark.parametrize(("targets", "selected"), [
    (["Minimal.«a:b»"], ["Minimal.Solution:Minimal.«a:b»"]),
    (["Minimal.Solution:Minimal.«a:b»", "«Minimal».Challenge:Minimal.«a:b»"], ["Minimal.Solution:Minimal.«a:b»"]),
    (["Minimal.«main»", "Minimal.Solution:Minimal.main"], [MAIN]),
])
def test_quoted_targets_are_lean_names(quoted_dir: Path, targets: list[str], selected: list[str]) -> None:
    flags = [word for target in targets for word in ("--target", target)]
    got = _main(["test", "minimal", *flags, "--dry-run", "--json"], quoted_dir)
    assert got.code == 0, got.out + got.err
    assert [t.target for t in api.TestPlan.model_validate_json(got.out).targets] == selected


@pytest.mark.lean
@pytest.mark.parametrize("flags", [["--target", "Minimal.Solution:nosuch"], ["--target", "Minimal.Solution:main"],
                                   ["--module", "Minimal.Solution", "--target", "main"]])
def test_a_qualified_target_naming_no_declaration_says_so(fixture_dir: Path, flags: list[str]) -> None:
    got = _main(["test", "minimal", *flags, "--dry-run", "--json"], fixture_dir)
    error = json.loads(got.out)["error"]
    theorem = flags[-1].rpartition(":")[2]
    assert got.code == 2 and error == {
        "kind": "invalid-project", "message": f"no declaration {theorem} in module Minimal.Solution",
        "hint": subjects.FULL_NAME_HINT}


@pytest.mark.lean
@pytest.mark.parametrize(("flags", "hint"), [
    (["--target", "Minimal.missing"], "give it as Module:Theorem"),
    (["--reference", "Reference.lean"], "select one target with --target"),
])
def test_an_input_error_hint_names_the_fix(fixture_dir: Path, flags: list[str], hint: str) -> None:
    got = _main(["test", "minimal", *flags, "--dry-run", "--json"], fixture_dir)
    assert got.code == 2 and hint in json.loads(got.out)["error"]["hint"], got.out


@pytest.mark.lean
def test_a_dry_run_refuses_the_run_directory_the_run_would_refuse(fixture_dir: Path) -> None:
    for out in (fixture_dir / "minimal" / "out", fixture_dir):
        got = _main(["test", "minimal", "--target", "Minimal.bounded", "--run-dir", str(out), "--dry-run", "--json"],
                    fixture_dir)
        assert got.code == 2 and json.loads(got.out)["error"]["kind"] == "invalid-request", got.out
    assert not (fixture_dir / "minimal" / "out").exists()


# --- the separation witness checker, end to end ---------------------------------------------------


def _copy(run: Path, tmp_path: Path) -> Path:
    """A copy of the run in `run` that a test may change; replay reads the original project."""
    out = tmp_path / "run"
    shutil.copytree(run, out, symlinks=True)
    return out


def _copy_run(full: tuple[Invoked, api.TestSummary, Path], tmp_path: Path) -> Path:
    """A copy of the full run that a test may change."""
    return _copy(full[2], tmp_path)


def _separations(outcome: audit_replay.ReplayOutcome) -> list[audit_replay.ClaimCheck]:
    assert outcome.claims is not None
    return [row for row in outcome.claims if row.claim.kind == "separation"]


@pytest.mark.lean
def test_witnesses_of_one_edit_rebuild_it_once(full: tuple[Invoked, api.TestSummary, Path],
                                               monkeypatch: pytest.MonkeyPatch) -> None:
    applied: list[tuple[str, Path]] = []
    original = edits.sed

    def sed(prog: str, path: Path) -> None:
        applied.append((prog, path))
        original(prog, path)
    monkeypatch.setattr(edits, "sed", sed)
    outcome = audit_replay.replay(full[2], jobs=1)
    witnesses = _separations(outcome)
    assert len(witnesses) >= 2 and {row.claim.edit for row in witnesses} == {EDIT}
    assert {row.status for row in witnesses} == {"checked"} and outcome.status == 0
    # The edit is applied to a fresh copy of its chain once, and both witnesses are checked against that rebuild.
    assert len(applied) == 1


@pytest.mark.lean
def test_a_broken_edit_fails_its_witnesses(full: tuple[Invoked, api.TestSummary, Path], tmp_path: Path) -> None:
    out = _copy_run(full, tmp_path)
    [recipe] = (out / "recipes").glob("*/minimal.toml")
    recipe.write_text(recipe.read_text().replace("else n ≤ 10/", "else n ≤ (10/"))
    outcome = audit_replay.replay(out, jobs=1)
    witnesses = _separations(outcome)
    assert witnesses and {row.status for row in witnesses} == {"failed"}
    assert all(f"no longer compiles under edit {EDIT}" in (row.reason or "") for row in witnesses)
    assert outcome.status == 1
    assert {row.status for row in outcome.claims or () if row.claim.kind != "separation"} == {"checked"}


@pytest.mark.lean
def test_a_witness_with_an_extra_axiom_fails_and_names_it(full: tuple[Invoked, api.TestSummary, Path],
                                                          tmp_path: Path) -> None:
    out = _copy_run(full, tmp_path)
    [witness, *_] = _separations(audit_replay.replay(out, jobs=1))
    certificate = out / witness.claim.subject / witness.claim.certificate
    certificate.write_text(_with_axiom(certificate.read_text()))
    outcome = audit_replay.replay(out, jobs=1)
    [again] = [row for row in _separations(outcome) if row.claim == witness.claim]
    assert again.status == "failed" and again.extra_axioms == ["refuto_fixture_cheat"]
    assert outcome.status == 1
    lines = audit_replay.claim_lines(outcome.claims or ())
    assert any(line.startswith("Extra axioms:") and "refuto_fixture_cheat" in line for line in lines)


def _with_axiom(text: str) -> str:
    """The certificate with its candidate proved from a new axiom; the rest of the file stays as it was."""
    head, option, candidate = text.rpartition("\nset_option maxHeartbeats")
    signature, by, proof = candidate.partition(" := by\n")
    _, report, tail = proof.partition("\n\n#print axioms")
    assert option and by and report, text
    return (f"{head}\naxiom refuto_fixture_cheat : False\n{option}{signature} := refuto_fixture_cheat.elim"
            f"{report}{tail}")


def _with_trivial_statement(text: str) -> str:
    """Keep the exact frame (imports, reference block, `#print axioms`, kernel query) and replace only the
    candidate theorem's statement and proof with `True := trivial`."""
    head, marker, rest = text.rpartition("\nset_option maxHeartbeats")
    decl_line, _, after_decl = rest.partition("\n")
    assert marker and decl_line, text
    thm_line, _, after_thm = after_decl.partition("\n")
    thm_head, colon, _ = thm_line.partition(" : ")
    assert colon and thm_head.startswith("theorem "), text
    _, report, tail = after_thm.partition("\n\n#print axioms")
    assert report, text
    return f"{head}{marker}{decl_line}\n{thm_head} : True := trivial{report}{tail}"


def _with_spoofed_exit(text: str) -> str:
    """Keep the exact frame, but replace the candidate by code that prints a passing report and ends Lean with
    status 0. Lean keeps what `IO.println` prints until the command ends, so a child process writes the report."""
    head, marker, rest = text.rpartition("\nset_option maxHeartbeats")
    _, _, after_decl = rest.partition("\n")
    thm_line, _, after_thm = after_decl.partition("\n")
    thm_head, colon, _ = thm_line.partition(" : ")
    assert marker and colon and thm_head.startswith("theorem "), text
    name = thm_head.removeprefix("theorem ").strip()
    _, report, tail = after_thm.partition("\n\n#print axioms")
    assert report, text
    forged = json.dumps(f"'{name}' does not depend on any axioms\nrefuto.kernel\t{name}\ttrue\n")
    spoof = (
        "open Lean Elab Command in\n"
        "run_cmd do\n"
        f'  let child ← IO.Process.spawn {{ cmd := "printf", args := #["%s", {forged}] }}\n'
        "  let _ ← child.wait\n"
        "  (IO.Process.exit 0 : IO Unit)"
    )
    return f"{head}\n{spoof}{report}{tail}"


@pytest.mark.lean
@pytest.mark.parametrize(("kind", "tamper"), [
    ("refutation", "trivial-statement"),
    ("refutation", "modified-reference"),
    ("refutation", "spoofed-exit"),
    ("separation", "trivial-statement"),
    ("separation", "spoofed-exit"),
])
def test_replay_rejects_a_certificate_whose_statement_or_frame_was_tampered(
        full: tuple[Invoked, api.TestSummary, Path], fixture_dir: Path, tmp_path: Path, kind: str,
        tamper: str) -> None:
    """Replay checks every mechanical-search certificate's frame and verifies its proof term in a clean Lean
    kernel against the independently rebuilt claim, rejecting statement swaps, edited reference blocks, and
    spoofed-output commands."""
    out = _copy_run(full, tmp_path)
    [target_claim, *_] = [c for c in claims.claims(out) if c.kind == kind and c.prover == "search"]
    certificate = out / target_claim.subject / target_claim.certificate
    original = certificate.read_text()
    if tamper == "trivial-statement":
        certificate.write_text(_with_trivial_statement(original))
    elif tamper == "modified-reference":
        updated = original.replace("theorem three_not_even : ¬ Minimal.IsEven 3 := sorry",
                                   "theorem three_not_even : False := sorry")
        assert updated != original
        certificate.write_text(updated)
    else:
        spoofed = _with_spoofed_exit(original)
        certificate.write_text(spoofed)
        # Lean run on the certificate itself reports a proof: only a check in another process can tell.
        lean = Lean(open_project(fixture_dir / "minimal", elan=STAGE0_ELAN), tmp_path / "cache")
        assert loop._replay(tmp_path, lean, None, certificate.stem, spoofed) == ("refuted", "none")
    outcome = audit_replay.replay(out, jobs=4)
    assert outcome.status == 1
    assert outcome.claims is not None
    [checked] = [row for row in outcome.claims if row.claim == target_claim]
    assert checked.status == "failed"


@pytest.mark.lean
def test_replay_rejects_a_frozen_separation_certificate_with_a_swapped_statement(
        guarded: tuple[api.TestSummary, Path], tmp_path: Path) -> None:
    """Even with the exact frozen-reading frame preserved, replacing a separation certificate's theorem statement
    with `True := trivial` fails kernel verification against the frozen reading."""
    out = _copy(guarded[1], tmp_path)
    [witness, *_] = [c for c in claims.claims(out) if c.kind == "separation" and c.prover == "search"]
    certificate = out / witness.subject / witness.certificate
    certificate.write_text(_with_trivial_statement(certificate.read_text()))
    outcome = audit_replay.replay(out, jobs=4)
    assert outcome.status == 1
    [checked] = [row for row in _separations(outcome) if row.claim == witness]
    assert checked.status == "failed"


# A reference for the definitions step, which reads the edited module itself.
_DEFINITIONS: str = """-- fuzz-upstream: minimal
import Minimal.Defs
namespace Refuto.Fuzz.Oracle.Definitions
theorem one_admissible : Minimal.Admissible 1 := sorry
end Refuto.Fuzz.Oracle.Definitions
"""


@pytest.mark.lean
@pytest.mark.parametrize("step", ["definitions", "statement"])
def test_planted_replay_compiles_the_edits_again(fixture_dir: Path, tmp_path: Path, step: str) -> None:
    """Planted-audit replay reads each edit from the saved recipe, never from the build output the run left, and
    rejects a certificate whose theorem statement no longer matches the target claim."""
    config = tmp_path / "planted.toml"
    config.write_text(
        f'[audit]\nsteps = ["{step}"]\ntier = "full"\n\n'
        '[planted]\nsample = "edits/minimal.toml"\nreference = "Reference.lean"\nselection = "hand"\n'
    )
    shutil.copytree(fixture_dir / "edits", tmp_path / "edits")
    if step == "definitions":
        (tmp_path / "Reference.lean").write_text(_DEFINITIONS)
    else:
        shutil.copyfile(fixture_dir / "Reference.lean", tmp_path / "Reference.lean")
    out = tmp_path / "planted-out"
    _main(["audit", str(fixture_dir / "minimal"), "--config", str(config), "--run-dir", str(out),
           "-t", "30s", "--jobs", "2"], tmp_path)
    edit_dir = out / {"definitions": "definitions", "statement": "statement/separate"}[step] / "minimal/edits" / EDIT
    # What is left under `overlay/` is as anyone could have changed it: Lean reads none of it.
    oleans = sorted((edit_dir / "overlay").rglob("*.olean"))
    assert oleans
    for path in oleans:
        path.write_bytes(b"not what the edit compiles to")
    replayed = _main(["replay", str(out), "--jobs", "2"], tmp_path)
    assert replayed.code == 0, replayed.out + replayed.err
    [cert, *_] = sorted((edit_dir / "fuzz/findings").glob("*.lean"))
    original = cert.read_text()
    cert.write_text(_with_trivial_statement(original))
    replayed = _main(["replay", str(out), "--jobs", "2"], tmp_path)
    assert replayed.code == 1 and cert.stem in replayed.err
    cert.write_text(original)
    [recipe] = (out / "recipe").glob("*.toml")
    recipe.write_text(recipe.read_text().replace("if n = 1 then", "if n = 2 then"))
    replayed = _main(["replay", str(out), "--jobs", "2"], tmp_path)
    assert replayed.code == 1 and "the saved recipe does not give the planned edits" in replayed.err


@pytest.mark.lean
def test_a_changed_build_refuses_the_replay(full: tuple[Invoked, api.TestSummary, Path], tmp_path: Path) -> None:
    """A rebuilt project whose solution changed voids every witness: replay exits 2 and checks none."""
    out = _copy_run(full, tmp_path)
    record = project.ProjectAuditRecord.model_validate_json((out / project.PROJECT_FILE).read_bytes())
    moved = tmp_path / "minimal"
    shutil.copytree(record.project.path, moved, symlinks=True)
    (out / project.PROJECT_FILE).write_text(record.model_copy(update={"project": record.project.model_copy(
        update={"path": str(moved)})}).model_dump_json(indent=2) + "\n")
    assert audit_replay.replay(out, jobs=1).status == 0  # the same build, elsewhere

    solution = moved / "Minimal" / "Solution.lean"
    solution.write_text(solution.read_text() + "\ntheorem Minimal.extra : True := trivial\n")
    lake_build(moved, base=())
    outcome = audit_replay.replay(out, jobs=1)
    assert outcome.changed and outcome.status == 2 and outcome.claims is None
    assert _main(["replay", str(out)], tmp_path).code == 2


@pytest.mark.lean
def test_a_run_without_goal_records_replays_the_claims_its_step_records_give(
        full: tuple[Invoked, api.TestSummary, Path], tmp_path: Path) -> None:
    """The legacy scope: a run written before goals.jsonl and attempts.jsonl. Replay reads the same claims off
    the step records, checks them all, and says how many it read that way."""
    recorded = claims.claims(full[2])
    out = _copy_run(full, tmp_path)
    removed = [*out.rglob(claims.GOALS), *out.rglob(claims.ATTEMPTS)]
    assert removed
    for path in removed:
        path.unlink()
    outcome = audit_replay.replay(out, jobs=1)
    assert outcome.status == 0 and outcome.claims is not None
    assert sorted(row.claim.model_dump_json() for row in outcome.claims) == sorted(
        claim.model_copy(update={"source": "reconstructed"}).model_dump_json() for claim in recorded)
    assert {row.status for row in outcome.claims} == {"checked"}
    assert (f"{len(recorded)} claims were read from records written before goals.jsonl and attempts.jsonl."
            in audit_replay.claim_lines(outcome.claims))


@pytest.mark.lean
def test_published_guarded_witnesses_are_checked_against_the_frozen_readings(
        guarded: tuple[api.TestSummary, Path], tmp_path: Path) -> None:
    """A published-guarded run's edits come from its screening, not a recipe: replay freezes the readings again and
    requires the recorded snapshot, applies each screened edit with the sources and Lean options of layout.json,
    and checks each witness, a candidate of the frozen reading, at the rebuilt edit (#283)."""
    _, out = guarded
    outcome = audit_replay.replay(out, jobs=1)
    witnesses = _separations(outcome)
    assert witnesses and all(Path(row.claim.step).name == "published-guarded" for row in witnesses)
    assert {(row.status, row.checker) for row in witnesses} == {("checked", "kernel")}
    assert {row.claim.target for row in witnesses} == {"Reference/main_contract.reading",
                                                         "Reference/main_one_admissible.reading"}
    assert {row.status for row in outcome.claims or ()} == {"checked"} and outcome.status == 0
    counted = audit_replay.counts(outcome.claims or ())["separate"]
    assert (counted.expected, counted.checked, counted.failed, counted.unsupported) == (
        len(witnesses), len(witnesses), 0, 0)
    replayed = _main(["replay", str(out)], tmp_path)
    assert replayed.code == 0, replayed.err
    assert not any(line.startswith("Unsupported: ") for line in replayed.err.splitlines())


@pytest.mark.lean
def test_a_published_guarded_witness_fails_when_its_frozen_readings_differ(
        guarded: tuple[api.TestSummary, Path], tmp_path: Path) -> None:
    """A recorded snapshot that is not what the build freezes now is not the goal the run searched: every witness of
    the run fails, and the readings' proofs, which do not read it, still check."""
    out = _copy(guarded[1], tmp_path)
    [snapshot] = out.rglob("published-guarded/frozen/readings.json")
    frozen = json.loads(snapshot.read_text())
    contract, *_, weak = frozen["readings"]
    contract["expr"] = weak["expr"]
    snapshot.write_text(json.dumps(frozen))
    outcome = audit_replay.replay(out, jobs=1)
    witnesses = _separations(outcome)
    assert witnesses and {row.status for row in witnesses} == {"failed"}
    assert all("the frozen readings do not replay" in (row.reason or "") for row in witnesses)
    assert {row.status for row in outcome.claims or () if row.claim.kind != "separation"} == {"checked"}
    assert outcome.status == 1


# --- the export, replayed without the project or the run -----------------------------------------


@contextlib.contextmanager
def _hidden(*paths: Path) -> Iterator[None]:
    """Each path moved aside while the block runs, as if this machine did not have it."""
    moved = [(path, path.with_name(f".hidden-{path.name}")) for path in paths]
    for path, aside in moved:
        path.rename(aside)
    try:
        yield
    finally:
        for path, aside in moved:
            aside.rename(path)


def _without_the_run(out: Path, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
                     ) -> contextlib.AbstractContextManager[None]:
    """The run and its project hidden, and an empty work directory, so that no cache of either is read."""
    record = project.ProjectAuditRecord.model_validate_json((out / project.PROJECT_FILE).read_bytes())
    monkeypatch.setenv("REFUTO_STAGE0_WORK", str(tmp_path / "empty-work"))
    return _hidden(out, Path(record.project.path))


def _by_claim(outcome: audit_replay.ReplayOutcome) -> list[tuple[str, str]]:
    assert outcome.claims is not None
    return sorted((row.claim.model_dump_json(), row.status) for row in outcome.claims)


@pytest.mark.lean
def test_an_export_replays_offline_with_the_outcomes_of_the_run(full: tuple[Invoked, api.TestSummary, Path],
                                                               tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    out = full[2]
    local = audit_replay.replay(out, jobs=1)
    assert local.status == 0 and local.claims
    dest = tmp_path / "export"
    got = _main(["replay", str(out), "--export", str(dest)], tmp_path)
    assert got.code == 0, got.err
    # The size and the prerequisites are shown before anything is copied.
    assert got.err.startswith("Export: ") and "Lean toolchain" in got.err and got.out.strip() == str(dest.resolve())
    manifest = export.read_manifest(dest)
    assert manifest.claims == {d: c.expected for d, c in audit_replay.counts(local.claims).items()}
    # The edit's chain is carried as source, to be applied and compiled again.
    assert "Minimal/Defs.lean" in manifest.sources and (dest / export.BUILD_DIR / "Minimal" / "Defs.lean").is_file()
    # A log that no check reads changes nothing: Lake's answers when the steps checked their imports were built.
    logs = sorted((dest / export.RUN_DIR / "subjects").glob("*/**/builds/lake-no-build.*.log"))
    assert logs
    for log in logs:
        log.unlink()

    with _without_the_run(out, tmp_path, monkeypatch):
        replayed = _main(["replay", str(dest)], tmp_path)
        offline = export.replay_export(dest, jobs=1)
    assert replayed.code == 0, replayed.err
    assert offline.status == 0, offline.failures
    assert audit_replay.counts(offline.claims or ()) == audit_replay.counts(local.claims)
    assert _by_claim(offline) == _by_claim(local)
    assert replayed.err.splitlines()[0] == audit_replay.claim_lines(local.claims)[0]


@pytest.mark.lean
def test_a_tampered_export_fails_offline(full: tuple[Invoked, api.TestSummary, Path], tmp_path: Path,
                                         monkeypatch: pytest.MonkeyPatch) -> None:
    out = full[2]
    dest = tmp_path / "export"
    export.export(out, dest, announce=False)
    [witness, *_] = [claim for claim in claims.claims(dest / export.RUN_DIR) if claim.kind == "separation"]
    certificate = dest / export.RUN_DIR / witness.subject / witness.certificate
    certificate.write_text(_with_axiom(certificate.read_text()))
    with _without_the_run(out, tmp_path, monkeypatch):
        tampered = export.replay_export(dest, jobs=1)
        assert _main(["replay", str(dest)], tmp_path).code == 1
        # A compiled import that is not the audited one voids the export, as a changed build voids a replay.
        olean = dest / export.BUILD_DIR / ".lake" / "build" / "lib" / "lean" / "Minimal" / "Defs.olean"
        olean.write_bytes(olean.read_bytes() + b"\0")
        changed = export.replay_export(dest, jobs=1)
        assert _main(["replay", str(dest)], tmp_path).code == 2
    [again] = [row for row in tampered.claims or () if row.claim == witness]
    assert again.status == "failed" and again.extra_axioms == ["refuto_fixture_cheat"]
    assert tampered.status == 1
    assert {row.status for row in tampered.claims or () if row.claim.kind != "separation"} == {"checked"}
    assert changed.changed and changed.status == 2 and changed.claims is None


@pytest.mark.lean
def test_a_published_guarded_export_replays_offline(guarded: tuple[api.TestSummary, Path], tmp_path: Path,
                                                    monkeypatch: pytest.MonkeyPatch) -> None:
    """The export carries the screened module's source, so the witnesses are checked offline as they are here."""
    out = guarded[1]
    local = audit_replay.replay(out, jobs=1)
    assert local.status == 0 and _separations(local)
    dest = tmp_path / "export"
    manifest = export.export(out, dest, announce=False)
    assert "Minimal/Defs.lean" in manifest.sources and (dest / export.BUILD_DIR / "Minimal" / "Defs.lean").is_file()
    with _without_the_run(out, tmp_path, monkeypatch):
        offline = export.replay_export(dest, jobs=1)
    assert offline.status == 0, offline.failures
    assert _by_claim(offline) == _by_claim(local)
    assert {row.status for row in _separations(offline)} == {"checked"}


# --- an agent-mode run, its arms scripted -----------------------------------------------------------

# What every scripted session submits, in order (tests/scripted_agent.py). At the edit `Admissible 1` is False, so
# the first script refutes both readings that admit the index 1; at the original definitions it refutes nothing.
SCRIPT: tuple[str, ...] = ("simp_all [Minimal.Admissible, Minimal.IsEven]", "omega")
AGENT_CONFIG: str = ('[audit]\nsearch = "agent"\n[[agents]]\nname = "scripted"\nadapter = "codex"\n'
                     f"max_checks_per_target = {len(SCRIPT) + 1}\n")


@pytest.fixture(scope="module")
def agent(fixture_dir: Path) -> tuple[Invoked, api.TestSummary, Path]:
    """An agent-mode `refuto test` of the statement of `Minimal.main` with the edit recipe, one arm scripted."""
    out = fixture_dir.parent / "agent"
    config = fixture_dir.parent / "agent.toml"
    config.write_text(AGENT_CONFIG)
    with pytest.MonkeyPatch.context() as patch:
        scripted_agent.install(patch, SCRIPT)
        got = _main(["test", "minimal", "--target", "Minimal.main", "--reference", "references.json", "--edits",
                     "edits/minimal.toml", "--steps", "statement", "--config", str(config), "--run-dir", str(out),
                     "--json"], fixture_dir)
    return got, api.TestSummary.model_validate_json(got.out), out


def _agent_witnesses(outcome: audit_replay.ReplayOutcome) -> list[audit_replay.ClaimCheck]:
    return [row for row in _separations(outcome) if row.claim.prover == "agent"]


@pytest.mark.lean
def test_agent_arm_witnesses_are_checked_at_the_rebuilt_edit(agent: tuple[Invoked, api.TestSummary, Path],
                                                            tmp_path: Path) -> None:
    """The arm's certificates at the surviving edit are checked against the goals rebuilt at the edit compiled
    again, not at the overlay the run left (#283)."""
    got, summary, out = agent
    assert got.code == summary.exit_code == 1, got.err
    assert {(e.edit, tuple(e.separations)) for e in summary.edits} == {("identity", ("survivor",)),
                                                                      (EDIT, ("survivor",))}
    outcome = audit_replay.replay(out, jobs=1)
    witnesses = _agent_witnesses(outcome)
    assert {(row.claim.target, row.claim.edit, row.claim.arm) for row in witnesses} == {
        ("Reference/main_contract.reading", EDIT, "scripted"),
        ("Reference/main_one_admissible.reading", EDIT, "scripted")}
    assert {(row.status, row.checker) for row in witnesses} == {("checked", "kernel")}
    assert outcome.status == 0 and {row.status for row in outcome.claims or ()} == {"checked"}
    replayed = _main(["replay", str(out)], tmp_path)
    assert replayed.code == 0, replayed.err
    assert not any(line.startswith("Unsupported: ") for line in replayed.err.splitlines())


@pytest.mark.lean
def test_an_agent_arm_witness_fails_at_another_edit(agent: tuple[Invoked, api.TestSummary, Path],
                                                   tmp_path: Path) -> None:
    """An edit that compiles, keeps the proof and Γ, but leaves `Admissible 1` true: the arm's certificate is
    replayed against its goal at the edit compiled again, where it no longer refutes the reading. The overlay the run
    left is not read."""
    out = _copy(agent[2], tmp_path)
    [recipe] = (out / "recipes").glob("*/minimal.toml")
    recipe.write_text(recipe.read_text().replace("if n = 1 then False", "if n = 2 then False"))
    outcome = audit_replay.replay(out, jobs=1)
    witnesses = _agent_witnesses(outcome)
    assert witnesses and {row.status for row in witnesses} == {"failed"}
    assert all("the certificate replayed as" in (row.reason or "") for row in witnesses), witnesses
    assert outcome.status == 1


@pytest.mark.lean
def test_an_agent_mode_export_replays_offline(agent: tuple[Invoked, api.TestSummary, Path], tmp_path: Path,
                                              monkeypatch: pytest.MonkeyPatch) -> None:
    """An agent-mode audit exports like a mechanical one (#272): its arms name the audited project's path, which
    replay compares with project.json's, and their certificates replay in proof views that read the recorded
    search path instead of asking Lake. The arms' proof-view snapshots are not exported."""
    out = agent[2]
    local = audit_replay.replay(out, jobs=1)
    assert local.status == 0 and _agent_witnesses(local)
    dest = tmp_path / "export"
    got = _main(["replay", str(out), "--export", str(dest)], tmp_path)
    assert got.code == 0, got.err
    assert list(out.rglob(export.VIEWS)) and not list((dest / export.RUN_DIR).rglob(export.VIEWS))
    assert "Minimal/Defs.lean" in export.read_manifest(dest).sources
    with _without_the_run(out, tmp_path, monkeypatch):
        replayed = _main(["replay", str(dest)], tmp_path)
        offline = export.replay_export(dest, jobs=1)
    assert replayed.code == 0, replayed.err
    assert offline.status == 0, offline.failures
    assert _by_claim(offline) == _by_claim(local)
    assert {row.status for row in _agent_witnesses(offline)} == {"checked"}


@pytest.mark.lean
def test_a_vendor_at_capacity_leaves_its_goals_unchecked_and_the_audit_goes_on(fixture_dir: Path,
                                                                               tmp_path: Path) -> None:
    """#384: every session of the step 2 refute arm meets Codex's capacity error. Each is tried three times, then
    recorded as `infra-error`; the audit finishes the other subject, reports the claim unchecked with the reason,
    never as a search that found nothing, and `refuto replay` reads the run."""
    from refuto.search.agent import session, stage as agent_stage

    config = tmp_path / "agent.toml"
    config.write_text(AGENT_CONFIG)
    out = tmp_path / "run"
    with pytest.MonkeyPatch.context() as patch:
        scripted_agent.install(patch, SCRIPT, at_capacity=lambda target: "three_not_even" in target)
        got = _main(["test", "minimal", "--target", "Minimal.bounded", "--target", "Minimal.main", "--reference",
                     "references.json", "--steps", "hypotheses", "--steps", "definitions", "--config", str(config),
                     "-t", "60s", "--run-dir", str(out), "--json"], fixture_dir)
    summary = api.TestSummary.model_validate_json(got.out)
    record = project.ProjectAuditRecord.model_validate_json((out / project.PROJECT_FILE).read_bytes())
    assert [entry.status for entry in record.subjects] == ["audited", "audited"], got.err
    [arm] = [path.parent for path in out.rglob(f"definitions/agent-scripted/{agent_stage.SUMMARY}")]
    stage_summary = agent_stage.StageSummary.model_validate_json((arm / agent_stage.SUMMARY).read_bytes())
    assert [(s.outcome, s.reason) for s in stage_summary.sessions] == [
        ("infra-error", f"codex: {scripted_agent.AT_CAPACITY}")]
    assert stage_summary.infra_errors == ("Reference/three_not_even",)
    assert sorted(path.name for path in arm.glob("*-0001*")) == [
        "infra-error-0001-1", "infra-error-0001-2", "session-0001"]
    assert all(session.SessionRecord.model_validate_json((arm / name / "session.json").read_bytes()).outcome
               == "infra-error" for name in ("infra-error-0001-1", "infra-error-0001-2", "session-0001"))
    rows = [(r.step, r.kind, r.reason) for r in summary.rows if r.target == BOUNDED and r.step == "definitions"]
    assert ("definitions", "unchecked", "infra-error") in rows and not any(
        reason == "no-finding" for _, _, reason in rows), rows
    replayed = _main(["replay", str(out)], tmp_path)
    assert replayed.code == 0, replayed.err
