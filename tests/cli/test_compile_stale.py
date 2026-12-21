"""`refuto test --compile-stale` on the minimal Lake fixture with a stale dependency, in Lean.

`Minimal.Defs` is the dependency both targets' modules share: `Minimal.Challenge` and `Minimal.Solution` import it,
and the `Mathlib` and `Aesop` stand-ins are current siblings that import neither. Removing its Lake trace leaves its
`.olean` in place, but Lake no longer finds it, or the two modules above it, current. The default refuses the build
and names the opt-in. With `--compile-stale` the three modules are compiled once, the siblings are not, and a second
run finds all three in the store. `Minimal.Defs` is also the chain of the fixture's edit recipe and the module its
guarded edits screen, so the separation edits, an agent arm (scripted, tests/scripted_agent.py) and the offline
export run on the mixed build too. Each test has its own store, under its temporary directory.
"""
from __future__ import annotations

import contextlib
import io
import json
from collections.abc import Iterator
from dataclasses import dataclass
from pathlib import Path

import pytest

import scripted_agent
from conftest import STAGE0_ELAN, built_minimal
from refuto import api, cli
from refuto.audit import export, project
from refuto.audit import replay as audit_replay
from refuto.checks import statement_protect
from refuto.kernel import supplemental_build
from refuto.kernel.supplement import CompiledModule, LakeModule, artifact_digests
from refuto.search.agent import stage as agent_stage

MAIN: str = "Minimal.Solution:Minimal.main"
BOUNDED: str = "Minimal.Solution:Minimal.bounded"
STALE: list[str] = ["Minimal.Defs", "Minimal.Challenge", "Minimal.Solution"]  # in compile order
# Steps 1 and 2 and the statement's prove and refute directions.
FLAGS: tuple[str, ...] = ("--reference", "references.json", "-t", "60s", "--jobs", "4")
EDIT: str = "admissible-reject-1"
# What the scripted arm submits (as in tests/cli/test_minimal_fixture.py): at the edit it refutes the readings that
# admit the index 1.
SCRIPT: tuple[str, ...] = ("simp_all [Minimal.Admissible, Minimal.IsEven]", "omega")
AGENT_CONFIG: str = ('[audit]\nsearch = "agent"\n[[agents]]\nname = "scripted"\nadapter = "codex"\n'
                     f"max_checks_per_target = {len(SCRIPT) + 1}\n")


@dataclass(frozen=True)
class Invoked:
    code: int
    out: str
    err: str


def _main(argv: list[str], cwd: Path) -> Invoked:
    out, err = io.StringIO(), io.StringIO()
    with contextlib.chdir(cwd), contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
        try:
            code: int = cli.main(argv) or 0
        except SystemExit as stop:
            code = stop.code if isinstance(stop.code, int) else 1
    return Invoked(code, out.getvalue(), err.getvalue())


def _lake_build(root: Path) -> dict[Path, tuple[int, int]]:
    """Every file of the project's Lake build, with its size and modification time."""
    lake = root / "minimal" / ".lake"
    return {path.relative_to(lake): (path.stat().st_size, path.stat().st_mtime_ns)
            for path in lake.rglob("*") if path.is_file()}


def _compiled(out: Path) -> dict[str, CompiledModule]:
    record = project.ProjectAuditRecord.model_validate_json((out / project.PROJECT_FILE).read_bytes())
    assert record.project.supplement is not None
    assert record.project.supplement.dir == out / project.SUPPLEMENT_DIR
    return record.project.supplement.compiled()


def _rows(summary: api.TestSummary) -> set[tuple[str, str | None, str | None, str, str | None]]:
    return {(r.target, r.step, r.direction, r.kind, r.subject) for r in summary.rows}


@pytest.fixture
def store(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> Path:
    root = tmp_path / "store"
    monkeypatch.setattr(supplemental_build, "store_root", lambda: root)
    return root


@pytest.fixture
def stale(tmp_path: Path, monkeypatch: pytest.MonkeyPatch, store: Path) -> Iterator[Path]:
    """A built copy of the fixture whose `Minimal.Defs` has no Lake trace."""
    monkeypatch.setenv("ELAN_HOME", str(STAGE0_ELAN))
    root = built_minimal(tmp_path, with_tactic_modules=True)
    (root / "minimal" / ".lake" / "build" / "lib" / "lean" / "Minimal" / "Defs.trace").unlink()
    yield root


@pytest.mark.lean
def test_a_stale_dependency_is_refused_by_default_and_compiled_once_with_the_opt_in(stale: Path, store: Path) -> None:
    before = _lake_build(stale)

    # The default refuses the build, starts no compile, and names the opt-in.
    refused = _main(["test", "minimal", *FLAGS, "--dry-run", "--json"], stale)
    error = json.loads(refused.out)["error"]
    assert refused.code == 2 and error["kind"] == "invalid-project", refused
    assert "Minimal.Solution" in error["message"] and "--compile-stale" in error["hint"]
    assert error["message"].startswith("build the project first: lake build ") and "DIR" not in error["message"]
    assert not store.exists()

    # A dry run lists the work and compiles nothing: the targets wait for the modules they import.
    planned = _main(["test", "minimal", *FLAGS, "--compile-stale", "--dry-run", "--json"], stale)
    assert planned.code == 0, planned.err
    plan = api.TestPlan.model_validate_json(planned.out)
    assert plan.build is not None and plan.build.compiled is not None and not plan.targets
    assert [(c.module, c.store) for c in plan.build.compiled] == [(m, "pending") for m in STALE]
    assert plan.build.store_bytes == 0  # the store is empty yet
    assert not [path for path in store.rglob("*") if path.is_file()]

    # The run compiles the three stale modules once, and not the current Mathlib and Aesop stand-ins.
    first = stale.parent / "first"
    got = _main(["test", "minimal", *FLAGS, "--compile-stale", "--workers", "2", "--run-dir", str(first), "--json"],
                stale)
    summary = api.TestSummary.model_validate_json(got.out)
    assert got.code == summary.exit_code == 1, got.err
    assert {(BOUNDED, "hypotheses", "obligations", "finding", "Minimal.bounded"),
            (BOUNDED, "definitions", "refute", "finding", "Reference/three_not_even"),
            (MAIN, "statement", "prove", "proved", "Reference/main_contract"),
            (MAIN, "statement", "prove", "proved", "Reference/main_weak")} <= _rows(summary)
    compiled = _compiled(first)
    assert list(compiled) == STALE and {entry.store for entry in compiled.values()} == {"miss"}
    record = project.ProjectAuditRecord.model_validate_json((first / project.PROJECT_FILE).read_bytes())
    assert record.project.supplement is not None
    assert not any(isinstance(entry, LakeModule) for entry in record.project.supplement.modules.values())
    assert {entry.key for entry in compiled.values()} <= {path.name for path in store.iterdir()}
    # Refuto never writes into the project: Lake's build is as it was, still without the trace.
    assert _lake_build(stale) == before

    # The run is an audit run: its local replay checks every proof in the same mixed build.
    outcome = audit_replay.replay(first, jobs=2)
    assert outcome.status == 0 and outcome.claims is not None
    assert all(c.failed == 0 and c.checked == c.expected for c in audit_replay.counts(outcome.claims).values())

    # A second run finds every module in the store and compiles nothing.
    entries = sorted(path.name for path in store.iterdir())
    second = stale.parent / "second"
    again = _main(["test", "minimal", *FLAGS, "--compile-stale", "--run-dir", str(second), "--json"], stale)
    assert again.code == 1, again.err
    hits = _compiled(second)
    assert {name: (entry.key, entry.store, entry.seconds) for name, entry in hits.items()} == {
        name: (entry.key, "hit", 0.0) for name, entry in compiled.items()}
    assert sorted(path.name for path in store.iterdir()) == entries
    assert _rows(api.TestSummary.model_validate_json(again.out)) == _rows(summary)

    # An edit of the dependency's source moves the build: the earlier run no longer replays.
    defs = stale / "minimal" / "Minimal" / "Defs.lean"
    defs.write_text(defs.read_text() + "\n-- edited\n")
    assert audit_replay.replay(first, jobs=1).changed


@pytest.mark.lean
def test_a_missing_artifact_is_compiled_under_the_same_key(stale: Path, store: Path) -> None:
    """Without its `.olean` the dependency compiles from source alone, and its key, from its inputs, is the one the
    store files it under when the artifact is present."""
    lib = stale / "minimal" / ".lake" / "build" / "lib" / "lean" / "Minimal"
    for path in lib.glob("Defs.*"):
        path.unlink()
    out = stale.parent / "out"
    got = _main(["test", "minimal", "--target", "Minimal.bounded", "--steps", "hypotheses", "-t", "60s",
                 "--compile-stale", "--run-dir", str(out), "--json"], stale)
    assert got.code == 1, got.err
    compiled = _compiled(out)
    assert list(compiled) == STALE and {entry.store for entry in compiled.values()} == {"miss"}
    # The same inputs, from another copy whose `.olean` is present: the store holds it already.
    other = built_minimal(stale.parent / "other")
    (other / "minimal" / ".lake" / "build" / "lib" / "lean" / "Minimal" / "Defs.trace").unlink()
    planned = _main(["test", "minimal", "--target", "Minimal.bounded", "--steps", "hypotheses", "--compile-stale",
                     "--dry-run", "--json"], other)
    plan = api.TestPlan.model_validate_json(planned.out)
    assert plan.build is not None and plan.build.compiled is not None, planned.err
    assert {(c.module, c.store) for c in plan.build.compiled} == {(m, "hit") for m in STALE}


@pytest.mark.lean
def test_views_share_their_copies_of_current_lake_modules(tmp_path: Path, store: Path,
                                                          monkeypatch: pytest.MonkeyPatch) -> None:
    """With only the solution stale, the current `Minimal.Defs` of its package is copied beside it. Two views (the
    challenge current, then stale too) hard-link the store's one copy of each Lake file, never Lake's own file."""
    monkeypatch.setenv("ELAN_HOME", str(STAGE0_ELAN))
    root = built_minimal(tmp_path)
    lib = root / "minimal" / ".lake" / "build" / "lib" / "lean" / "Minimal"
    for stale_module in ("Solution", "Challenge"):
        (lib / f"{stale_module}.trace").unlink()
        out = tmp_path / f"out-{stale_module}"
        got = _main(["test", "minimal", "--target", "Minimal.bounded", "--steps", "hypotheses", "-t", "60s",
                     "--compile-stale", "--run-dir", str(out), "--json"], root)
        assert got.code == 1, got.err
        record = project.ProjectAuditRecord.model_validate_json((out / project.PROJECT_FILE).read_bytes())
        supplement = record.project.supplement
        assert supplement is not None and isinstance(supplement.modules["Minimal.Defs"], LakeModule)
    views = [path for path in (store / supplemental_build.VIEWS).iterdir() if not path.name.startswith(".")]
    assert len(views) == 2
    digest = artifact_digests(lib / "Defs.olean")[".olean"]
    copy = store / supplemental_build.LAKE_COPIES / digest
    inodes = {(view / "Minimal" / "Defs.olean").stat().st_ino for view in views}
    assert inodes == {copy.stat().st_ino} and copy.stat().st_ino != (lib / "Defs.olean").stat().st_ino


@pytest.mark.lean
def test_the_mixed_build_answers_from_the_current_source(stale: Path, store: Path) -> None:
    """Lake's stale `.olean` and the current source disagree: with `Admissible` narrowed to 0 in the source, the
    reading that admits index 1 is refuted where the stale build would prove it. Classification, the proof check and
    the replay all read the compiled module."""
    defs = stale / "minimal" / "Minimal" / "Defs.lean"
    defs.write_text(defs.read_text().replace("Prop := n ≤ 10", "Prop := n = 0"))
    out = stale.parent / "out"
    got = _main(["test", "minimal", *FLAGS, "--target", "Minimal.main", "--steps", "statement", "--compile-stale",
                 "--run-dir", str(out), "--json"], stale)
    summary = api.TestSummary.model_validate_json(got.out)
    assert got.code == 1, got.err
    rows = _rows(summary)
    assert (MAIN, "statement", "refute", "finding", "Reference/main_contract") in rows
    assert (MAIN, "statement", "prove", "proved", "Reference/main_weak") in rows
    assert (MAIN, "statement", "prove", "proved", "Reference/main_contract") not in rows
    assert audit_replay.replay(out, jobs=2).status == 0


# --- separation edits, an agent arm and the offline export on the mixed build ------------------------------


def _separations(summary: api.TestSummary) -> set[tuple[str, str | None]]:
    return {(r.target, r.subject) for r in summary.rows if r.direction == "separate" and r.kind == "finding"}


def _same_supplement(out: Path) -> None:
    """The run's supplemental build holds what it records: each edit compiled its mutant on its own overlay, never
    into the supplemental build."""
    record = project.ProjectAuditRecord.model_validate_json((out / project.PROJECT_FILE).read_bytes())
    supplement = record.project.supplement
    assert supplement is not None
    for name, entry in supplement.modules.items():
        assert artifact_digests(supplement.dir / (name.replace(".", "/") + ".olean")) == entry.artifacts


def _claim_rows(outcome: audit_replay.ReplayOutcome) -> list[tuple[str, str]]:
    return sorted((row.claim.model_dump_json(), row.status) for row in outcome.claims or ())


def _replays_offline(out: Path, tmp_path: Path, monkeypatch: pytest.MonkeyPatch, *,
                     edited: bool = True) -> audit_replay.ReplayOutcome:
    """Export the run, then replay the export with the run, the project and the work directory out of reach. An
    export carries the sources an edit rebuilds (`edited`), and no others."""
    local = audit_replay.replay(out, jobs=2)
    assert local.status == 0, local.failures
    dest = tmp_path / "export"
    manifest = export.export(out, dest, announce=False)
    # The compiled modules travel in the run's own supplement/, not as build files of the project.
    assert (dest / export.RUN_DIR / project.SUPPLEMENT_DIR / "Minimal" / "Defs.olean").is_file()
    assert ("Minimal/Defs.lean" in manifest.sources) == edited
    record = project.ProjectAuditRecord.model_validate_json((out / project.PROJECT_FILE).read_bytes())
    monkeypatch.setenv("REFUTO_STAGE0_WORK", str(tmp_path / "empty-work"))
    hidden = [out, Path(record.project.path)]
    for path in hidden:
        path.rename(path.with_name(f".hidden-{path.name}"))
    try:
        offline = export.replay_export(dest, jobs=1)
    finally:
        for path in hidden:
            path.with_name(f".hidden-{path.name}").rename(path)
    assert offline.status == 0, offline.failures
    assert _claim_rows(offline) == _claim_rows(local)
    return offline


@pytest.mark.lean
def test_separation_edits_run_on_the_mixed_build_and_export(stale: Path, store: Path, tmp_path: Path,
                                                             monkeypatch: pytest.MonkeyPatch) -> None:
    """The recipe's edit of the stale `Minimal.Defs` is applied to its current source and the proof recompiled on an
    overlay above the supplemental build; the witnesses replay here and from the export."""
    out = stale.parent / "edits"
    got = _main(["test", "minimal", "--target", "Minimal.main", "--steps", "statement", *FLAGS, "--edits",
                 "edits/minimal.toml", "--compile-stale", "--run-dir", str(out), "--json"], stale)
    summary = api.TestSummary.model_validate_json(got.out)
    assert got.code == summary.exit_code == 1, got.err
    assert {(e.edit, tuple(e.separations)) for e in summary.edits} == {("identity", ("survivor",)),
                                                                      (EDIT, ("survivor",))}
    assert _separations(summary) == {(MAIN, "Reference/main_contract"), (MAIN, "Reference/main_one_admissible")}
    assert list(_compiled(out)) == STALE
    _same_supplement(out)
    offline = _replays_offline(out, tmp_path, monkeypatch)
    assert {row.status for row in offline.claims or () if row.claim.kind == "separation"} == {"checked"}


@pytest.mark.lean
def test_guarded_edits_screen_the_compiled_module(stale: Path, store: Path) -> None:
    """Published-guarded screening reads the solution's import graph through the supplemental build, where the
    compiled `Minimal.Defs` is, and its witnesses replay."""
    out = stale.parent / "guarded"
    got = _main(["test", "minimal", "--target", "Minimal.main", "--steps", "statement", *FLAGS, "--guarded-edits",
                 "--compile-stale", "--run-dir", str(out), "--json"], stale)
    summary = api.TestSummary.model_validate_json(got.out)
    assert got.code == summary.exit_code == 1, got.err
    assert any(e.source == "guarded" for e in summary.edits)
    assert _separations(summary)
    _same_supplement(out)
    outcome = audit_replay.replay(out, jobs=2)
    assert outcome.status == 0, outcome.failures
    assert {row.status for row in outcome.claims or () if row.claim.kind == "separation"} == {"checked"}


@pytest.mark.lean
def test_an_agent_arm_checks_proofs_in_the_mixed_build(stale: Path, store: Path, tmp_path: Path,
                                                        monkeypatch: pytest.MonkeyPatch) -> None:
    """A session reopens the project with the run's supplemental build (`ProjectRef`), so its proof service reads
    the compiled modules; the arm's certificates replay here and from the export."""
    out = stale.parent / "agent"
    config = stale.parent / "agent.toml"
    config.write_text(AGENT_CONFIG)
    with pytest.MonkeyPatch.context() as patch:
        scripted_agent.install(patch, SCRIPT)
        got = _main(["test", "minimal", "--target", "Minimal.main", "--reference", "references.json", "--edits",
                     "edits/minimal.toml", "--steps", "statement", "--config", str(config), "--compile-stale",
                     "--run-dir", str(out), "--json"], stale)
    summary = api.TestSummary.model_validate_json(got.out)
    assert got.code == summary.exit_code == 1, got.err
    runs = [agent_stage.AgentRun.model_validate_json(path.read_bytes())
            for path in out.rglob(agent_stage.AGENT_RUN)]
    assert runs and all(run.project is not None and run.project.supplement is not None
                        and run.project.supplement.dir == out / project.SUPPLEMENT_DIR for run in runs)
    offline = _replays_offline(out, tmp_path, monkeypatch)
    agent = [row for row in offline.claims or () if row.claim.kind == "separation" and row.claim.prover == "agent"]
    assert agent and {row.status for row in agent} == {"checked"}


@pytest.mark.lean
def test_a_protection_spec_compiles_its_interface_against_the_mixed_build(stale: Path, store: Path, tmp_path: Path,
                                                                          monkeypatch: pytest.MonkeyPatch) -> None:
    """The fixture's protection spec imports the stale `Minimal.Solution`: its interface and supplied proofs compile
    above the supplemental build, the judgment is decided, and the run replays here and from the export."""
    out = stale.parent / "protection"
    (stale / "protection.toml").write_text('[[protection]]\nspec = "protection/protection.toml"\n')
    got = _main(["test", "minimal", "--target", "Minimal.main", "--steps", "statement", *FLAGS, "--config",
                 "protection.toml", "--compile-stale", "--run-dir", str(out), "--json"], stale)
    summary = api.TestSummary.model_validate_json(got.out)
    assert got.code == summary.exit_code, got.err
    [path] = out.rglob(statement_protect.RECORD)
    assert path.parent.name == "1-protection"
    record = statement_protect.ProtectionRecord.model_validate_json(path.read_bytes())
    assert record.commit == "" and record.replay == "ok"
    assert {(j.scope, j.query): j.verdict for j in record.judgments} == {("challenge", "two"): "protected"}
    assert {r.obligation.id: r.status for r in record.obligations}["original/challenge"] == "accepted"
    assert list(_compiled(out)) == STALE
    _same_supplement(out)
    _replays_offline(out, tmp_path, monkeypatch, edited=False)
