"""Supervisor, isolated worker handoff, and project certificate replay."""
import hashlib
import json
from collections.abc import Callable
from pathlib import Path
from typing import Any, TextIO

import pytest

from conftest import MINIMAL, STAGE0_ELAN, built_fixture, built_minimal
from refuto import api, cli
from refuto.audit import campaign, project, report, subject
from refuto.audit import plan as audit_plan
from refuto.audit import replay as audit_replay
from refuto.audit.config import AuditConfig, ConfigError, EditsTable
from refuto.checks import dispatch
from refuto.checks.reference import Release
from refuto.checks.subjects import Subject, SubjectError
from refuto.kernel import project as kernel_project
from refuto.kernel import runinfo, targets
from refuto.kernel.lean import Lean, LeanResult
from refuto.kernel.project import Project, ProjectError, ProjectRecord
from refuto.kernel.proof_view import BuildUnavailable
from refuto.kernel.proof import ProofArtifact, ProofExpression, ProofPatch, ProofWork, RefuteRequest, ReplayResult
from refuto.kernel.targets import Signature
from refuto.release.published import Declaration
from refuto.search import loop
from refuto.search.agent import session
from refuto.search.agent import stage as agent_stage
from refuto.search.agent.adapters import AgentConfig
from refuto.search.agent.session import AgentTarget, SessionRecord, SessionState
from refuto.search.seen import CompletedProofRecord, ProofLedger

CONTROLS = subject.Controls(seconds=60, jobs=1, seed=0, proof_jobs=1, iterations=None)
CONFIG = b'[subjects]\ncomparator = []\ndeclarations = ["Fixture:A", "Fixture:B", "Fixture:C"]\n[audit]\nsteps = []\n'


def _info() -> runinfo.RunInfo:
    return runinfo.RunInfo(argv=["audit"], parameters={}, config="c", refuto_commit="0" * 40,
                           dirty=False, started="t")


def _planned(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> tuple[Path, Path, dict[str, str]]:
    directory = tmp_path / "project"
    directory.mkdir()
    cfg = tmp_path / "audit.toml"
    cfg.write_bytes(CONFIG)
    package = Project(directory, "project", "test", tmp_path / "toolchain")
    closures = {"Fixture": "initial"}
    monkeypatch.setattr(project, "open_project", lambda *_: package)
    monkeypatch.setattr(audit_plan, "open_project", lambda *_: package)
    monkeypatch.setattr(audit_plan, "Lean", lambda *_: object())
    monkeypatch.setattr(audit_replay, "Lean", lambda *_: object())
    monkeypatch.setattr(audit_plan, "require_built", lambda *_: None)
    monkeypatch.setattr(audit_plan, "classify", lambda lean, job, rows: [
        Subject(declaration=row, kind="proved", axioms=()) for row in rows])

    def record(*_: object, **__: object) -> ProjectRecord:
        return ProjectRecord(path=str(directory), git_commit=None, git_dirty=None, toolchain="test",
                             manifest_sha256="manifest", closures=closures.copy())

    monkeypatch.setattr(project, "record", record)
    monkeypatch.setattr(audit_plan, "record", record)
    return directory, cfg, closures


@pytest.mark.parametrize("selection", ["all", "generated", "folded"])
def test_explicit_generated_edits_require_the_catalog(tmp_path: Path, selection: str) -> None:
    from refuto.audit.config import load

    recipe = MINIMAL / "edits/minimal.toml"
    cfg = load(tmp_path / "audit.toml", source=f'[[edits]]\nsample="{recipe}"\nselection="{selection}"'.encode())
    with pytest.raises(ConfigError) as failure:
        audit_plan._recipes(cfg, Lean.__new__(Lean), tmp_path)
    assert "generated/minimal.toml" in str(failure.value)


@pytest.mark.parametrize("catalog", [False, True])
def test_implicit_recipe_selection_is_resolved_before_workers(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, catalog: bool,
) -> None:
    recipe = tmp_path / "minimal.toml"
    recipe.write_bytes((MINIMAL / "edits/minimal.toml").read_bytes())
    if catalog:
        (tmp_path / "generated").mkdir()
        (tmp_path / "generated/minimal.toml").write_text(
            'sample="minimal"\nfile="Minimal/Defs.lean"\ndefinitions_sha256="none"\ndeclarations=[]\n')
    cfg = AuditConfig(edits=(EditsTable(sample=recipe),))
    lean = Lean.__new__(Lean)
    lean.up = Project(MINIMAL / "minimal", "minimal", "test", tmp_path / "toolchain")
    monkeypatch.setattr(lean, "source_roots", lambda _: [lean.up.host_dir])
    resolved, files, _ = audit_plan._recipes(cfg, lean, tmp_path / "snapshot")
    assert resolved.edits[0].selection == ("all" if catalog else "hand")
    assert (Path("recipes/0001/generated/minimal.toml") in files) == catalog


@pytest.mark.parametrize(("failure", "expected"), [(None, 3), (RuntimeError, 2), (KeyboardInterrupt, 3)])
def test_audit_command_returns_the_saved_verdict(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, failure: type[BaseException] | None, expected: int,
) -> None:
    from refuto.audit import preflight

    directory, cfg, _ = _planned(tmp_path, monkeypatch)
    monkeypatch.setattr(preflight, "preflight", lambda *args, **kwargs: None)
    if failure:
        def fail(*args: object) -> None:
            raise failure()

        monkeypatch.setattr(project, "_execute", fail)
    out = tmp_path / "out"
    code = cli.main(["audit", str(directory), "--config", str(cfg), "--run-dir", str(out)])
    assert code == api.result(out).exit_code == expected


def test_symlinked_out_inside_the_project_is_refused_before_writing(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    directory, cfg, _ = _planned(tmp_path, monkeypatch)
    alias = tmp_path / "alias"
    alias.symlink_to(directory, target_is_directory=True)
    with pytest.raises(ProjectError, match="inside"):
        project.run(directory, cfg, alias / "out", CONTROLS, workers=1, info=_info())
    assert not (directory / "out").exists()


def test_unknown_reference_even_when_unselected_is_refused_before_writing(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    directory, cfg, _ = _planned(tmp_path, monkeypatch)
    cfg.write_bytes(CONFIG.replace(b"[audit]", b'only = ["A"]\nreferences = "refs.json"\n[audit]'))
    (tmp_path / "refs.json").write_text('''{"references":[{"upstream":"project","solution_module":"Fixture",
        "theorem":"Unknown","oracle":"Ref.lean"}]}''')
    out = tmp_path / "out"
    with pytest.raises(SubjectError, match="Unknown"):
        project.run(directory, cfg, out, CONTROLS, workers=1, info=_info())
    assert not out.exists()


def test_only_does_not_remove_shared_oracle_ownership(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    directory, cfg, _ = _planned(tmp_path, monkeypatch)
    cfg.write_bytes(CONFIG.replace(b"[audit]", b'only = ["A"]\nreferences = "refs.json"\n[audit]'))
    (tmp_path / "refs.json").write_text(
        '{"references":[{"upstream":"project","solution_module":"Fixture","theorem":"A","oracle":"Ref.lean"},'
        '{"upstream":"project","solution_module":"Fixture","theorem":"B","oracle":"alias.lean"}]}')
    oracle = tmp_path / "Ref.lean"
    oracle.write_text("import Fixture\nnamespace Ref\ntheorem a : True := sorry\nend Ref\n")
    (tmp_path / "alias.lean").symlink_to(oracle)
    out = tmp_path / "out"
    with pytest.raises(SubjectError, match="needs claims and a manuscript locator"):
        project.run(directory, cfg, out, CONTROLS, workers=1, info=_info())
    assert not out.exists()


def test_worker_proof_inventory_survives_subject_filter(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    directory, cfg, _ = _planned(tmp_path, monkeypatch)
    cfg.write_bytes(CONFIG.replace(b"[audit]", b'only = ["A"]\n[audit]'))
    out = tmp_path / "out"
    assert project.run(directory, cfg, out, CONTROLS, workers=1, info=_info()) == 0
    persisted = project._WorkerPlan.model_validate_json((out / "plan.json").read_bytes())
    assert [selected.declaration.theorem for selected in persisted.subjects] == ["A"]
    assert [declaration.theorem for declaration in persisted.declarations] == ["A", "B", "C"]


def test_a_build_change_is_sticky_even_after_the_build_is_restored(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    directory, cfg, closures = _planned(tmp_path, monkeypatch)
    out = tmp_path / "out"
    proved = subject.run_proved

    def change(*args, **kwargs):  # type: ignore[no-untyped-def]
        closures["Fixture"] = "rebuilt"
        return proved(*args, **kwargs)

    monkeypatch.setattr(subject, "run_proved", change)
    assert project.run(directory, cfg, out, CONTROLS, workers=1, info=_info()) == 2
    saved = project.ProjectAuditRecord.model_validate_json((out / "project.json").read_text())
    assert saved.project.closures == {"Fixture": "initial"}
    assert saved.changed == ["Fixture"]
    closures["Fixture"] = "initial"
    assert audit_replay.replay(out, jobs=1).status == 2


def test_a_build_changed_after_audit_refuses_replay(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    directory, cfg, closures = _planned(tmp_path, monkeypatch)
    out = tmp_path / "out"
    assert project.run(directory, cfg, out, CONTROLS, workers=1, info=_info()) == 0
    closures.clear()
    outcome = audit_replay.replay(out, jobs=1)
    assert outcome.status == 2
    assert outcome.build == "the compiled import closure differs from the recorded one: Fixture"


def _recorded(directory: Path, closures: dict[str, str]) -> ProjectRecord:
    manifest = directory / kernel_project.MANIFEST
    manifest.write_text("{}")
    return ProjectRecord(path=str(directory), git_commit=None, git_dirty=None, toolchain="test",
                         manifest_sha256=hashlib.sha256(manifest.read_bytes()).hexdigest(), closures=closures)


def test_a_build_check_does_not_measure_the_git_state_again(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """#385: concurrent audits of one checkout contend for its `.git`; only the plan measures the Git provenance,
    which no build check compares."""
    package = Project(tmp_path, "project", "test", tmp_path / "toolchain")
    monkeypatch.setattr(project, "open_project", lambda *_: package)
    measured: list[Path] = []

    def git(root: Path) -> tuple[str | None, bool | None]:
        measured.append(root)
        return "abc", True

    monkeypatch.setattr(kernel_project, "_git_provenance", git)
    monkeypatch.setattr(kernel_project.ProofView, "measure_project", lambda *_: {"A": "a"})
    recorded = _recorded(tmp_path, {"A": "a"})
    planned = kernel_project.record(package, ["A"], tmp_path / "plan")
    assert (planned.git_commit, planned.git_dirty, measured) == ("abc", True, [tmp_path])
    before = recorded.model_copy(update={"git_commit": "abc", "git_dirty": True})
    checked = project.build_changes(before, "project", tmp_path / "check")
    assert (checked.changed, checked.reason) == ([], "") and measured == [tmp_path]


def test_a_build_on_another_toolchain_is_refused_before_any_closure_is_measured(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    package = Project(tmp_path, "project", "other", tmp_path / "toolchain")
    monkeypatch.setattr(project, "open_project", lambda *_: package)

    def measured(*_: object, **__: object) -> ProjectRecord:
        raise AssertionError("measured a build whose toolchain is not the recorded one")

    monkeypatch.setattr(project, "record", measured)
    checked = project.build_changes(_recorded(tmp_path, {"A": "a", "B": "b"}), "project", tmp_path / "cache")
    assert checked.changed == ["A", "B"]
    assert checked.reason == f"the build is other at {tmp_path}, not the recorded test at {tmp_path}"


@pytest.mark.parametrize(("unreadable", "identities", "changed", "reason"), [
    # One closure lost an input: it alone is named, with the input, after one more measurement of the project.
    ({"B": "cannot read /p/B.ilean: No such file"}, {"A": "a", "C": "c"}, ["B"],
     "cannot read the closure: cannot read /p/B.ilean: No such file: B"),
    ({}, {"A": "a", "B": "moved", "C": "c"}, ["B"], "the compiled import closure differs from the recorded one: B"),
    # The first failure was transient: the second measurement reads every closure as recorded.
    ({}, {"A": "a", "B": "b", "C": "c"}, [], ""),
    ({}, {"A": "a", "B": "b", "C": "c"}, ["A", "B", "C"], "lake-manifest.json is not the recorded one"),
])
def test_a_closure_that_cannot_be_measured_is_named_with_its_input(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, unreadable: dict[str, str], identities: dict[str, str],
    changed: list[str], reason: str,
) -> None:
    package = Project(tmp_path, "project", "test", tmp_path / "toolchain")
    monkeypatch.setattr(project, "open_project", lambda *_: package)
    calls: list[list[str]] = []

    def measure_together(_: Project, modules: list[str], __: Path, *, git: bool) -> ProjectRecord:
        assert not git
        raise BuildUnavailable("compiled Lean input changed while measuring: /p/B.ilean")

    def measure_each(_: Project, __: Path, modules: list[str]) -> tuple[dict[str, str], dict[str, str]]:
        calls.append(modules)
        return identities, unreadable

    monkeypatch.setattr(project, "record", measure_together)
    monkeypatch.setattr(project.ProofView, "measure_each", measure_each)
    before = _recorded(tmp_path, {"A": "a", "B": "b", "C": "c"})
    if "manifest" in reason:
        (tmp_path / kernel_project.MANIFEST).write_text('{"packages": []}')
    checked = project.build_changes(before, "project", tmp_path / "c")
    assert calls == [["A", "B", "C"]] and checked.changed == changed
    if "manifest" in reason:
        assert checked.reason == f"{tmp_path / kernel_project.MANIFEST} is not the recorded one"
    elif reason:
        assert checked.reason == (f"{reason} (measuring every closure together first failed: "
                                  f"compiled Lean input changed while measuring: /p/B.ilean)")
    else:
        assert checked.reason == ""


def test_a_build_whose_import_graph_cannot_be_read_names_the_error(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    package = Project(tmp_path, "project", "test", tmp_path / "toolchain")
    monkeypatch.setattr(project, "open_project", lambda *_: package)

    def stale(*_: object, **__: object) -> object:
        raise BuildUnavailable("pinned release build artifacts are not current: Building Minimal.Solution")

    monkeypatch.setattr(project, "record", stale)
    monkeypatch.setattr(project.ProofView, "measure_each", stale)
    checked = project.build_changes(_recorded(tmp_path, {"A": "a"}), "project", tmp_path / "c")
    assert checked.changed == ["A"]
    assert checked.message() == ("the project build changed: the build cannot be measured: pinned release build "
                                 "artifacts are not current: Building Minimal.Solution")


@pytest.mark.lean
def test_a_copied_minimal_build_is_unchanged_and_a_lost_module_is_named(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("ELAN_HOME", str(STAGE0_ELAN))
    root = built_minimal(tmp_path, with_tactic_modules=True) / "minimal"
    modules = ["Aesop", "Mathlib.Tactic.Tauto", "Minimal.Challenge", "Minimal.Solution"]
    before = kernel_project.record(kernel_project.open_project(root, "minimal"), modules, tmp_path / "views")
    checked = project.build_changes(before, "minimal", tmp_path / "check")
    assert (checked.changed, checked.reason) == ([], "")
    (root / ".lake/build/lib/lean/Aesop.olean").unlink()
    checked = project.build_changes(before, "minimal", tmp_path / "check")
    assert checked.changed == modules
    assert checked.reason.startswith("the build cannot be measured: cannot resolve pinned imports for minimal: "
                                     "uncaught exception: unknown module prefix 'Aesop'")


@pytest.mark.parametrize("failure", ["build", "claim", "duplicate"])
def test_dispatch_refuses_before_output(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, failure: str,
) -> None:
    directory, cfg, closures = _planned(tmp_path, monkeypatch)
    cfg.write_bytes(CONFIG.replace(b"[audit]", b'only = ["A"]\nreferences = "refs.json"\n[audit]'))
    (tmp_path / "refs.json").write_text('{"references":[{"upstream":"project","solution_module":"Fixture",'
                                       '"theorem":"A","oracle":"Ref.lean"},{"upstream":"project",'
                                       '"solution_module":"Fixture","theorem":"B","oracle":"missing.lean"}]}')
    oracle = b"-- fuzz-upstream: another-label\nimport Fixture\nnamespace Ref\ntheorem r : True := sorry\n"
    if failure == "duplicate":
        oracle += b"theorem r : True := sorry\n"
    oracle += b"end Ref\n"
    (tmp_path / "Ref.lean").write_bytes(oracle)
    out = tmp_path / "out"

    def dispatch_changed(ts: targets.TargetSet, release: Release, job: Path,
                         names: list[str], name: str) -> dispatch.OracleRecord:
        assert closures == {"Fixture": "initial"}
        assert ts.upstream == "project" and names == ["A"]
        assert (job.parents[1] / name).read_bytes() == oracle
        if failure == "claim":
            raise dispatch.ReferenceContentError("unresolved identifier")
        closures.clear()
        return dispatch.OracleRecord(oracle=name, upstream=ts.upstream, declarations=names, unknown=[], claims=[])

    monkeypatch.setattr(audit_plan, "require_imports_built", lambda *_: None)
    monkeypatch.setattr(project.reference, "prepare_project", lambda *_: object())
    monkeypatch.setattr(dispatch, "oracle_record", dispatch_changed)
    expected = ProjectError if failure == "build" else SubjectError
    with pytest.raises(expected, match="changed|unresolved identifier|duplicate"):
        project.run(directory, cfg, out, CONTROLS, workers=1, info=_info())
    assert not out.exists()


def test_classification_cannot_publish_a_different_build(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    directory, cfg, closures = _planned(tmp_path, monkeypatch)
    classify = audit_plan.classify

    def changed(lean, job, rows):  # type: ignore[no-untyped-def]
        closures["Fixture"] = "rebuilt"
        return classify(lean, job, rows)

    monkeypatch.setattr(audit_plan, "classify", changed)
    out = tmp_path / "out"
    with pytest.raises(ProjectError, match="changed"):
        project.run(directory, cfg, out, CONTROLS, workers=1, info=_info())
    assert not out.exists()


@pytest.mark.parametrize("fail_worker", [False, True])
def test_parallel_console_command_runs_workers_from_the_resolved_plan(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, fail_worker: bool,
) -> None:
    directory, cfg, _ = _planned(tmp_path, monkeypatch)
    out = tmp_path / "out"
    argv_seen: list[tuple[str, ...]] = []

    class Worker:
        def __init__(self, argv: tuple[str, ...]) -> None:
            self.argv = argv

        async def wait(self) -> int:
            # A real worker doesn't rediscover or reread the source config.
            before = (out / "project.json").read_bytes()
            if fail_worker and self.argv[-1] == "2":
                return 3
            code = project.run_subject(Path(self.argv[-2]), int(self.argv[-1]))
            assert (out / "project.json").read_bytes() == before
            return code

    async def spawn(*argv: str, stdout: TextIO, **kwargs: object) -> Worker:
        argv_seen.append(argv)
        cfg.write_text("invalid after preflight")
        return Worker(argv)

    monkeypatch.setattr(campaign.asyncio, "create_subprocess_exec", spawn)
    monkeypatch.setattr(campaign, "refuto_script", lambda: Path("/env/bin/refuto"))
    monkeypatch.setattr(campaign, "_cpus", lambda workers, reserve: [2, 4] if (workers, reserve) == (2, 0) else [])
    assert project.run(directory, cfg, out, CONTROLS, workers=2, info=_info()) == int(fail_worker)
    assert sorted(a[-1] for a in argv_seen) == ["1", "2", "3"]
    assert all(a[:2] == ("taskset", "--cpu-list") and a[3:-1] == (
        "/env/bin/refuto", "audit-subject", str(out)) for a in argv_seen)
    assert (out / "config.toml").read_bytes() == CONFIG
    saved = project.ProjectAuditRecord.model_validate_json((out / "project.json").read_text())
    assert [s.run for s in saved.subjects] == ["subjects/0001", "subjects/0002", "subjects/0003"]
    assert [s.status for s in saved.subjects] == ["audited", "error" if fail_worker else "audited", "audited"]
    result = report.Report.model_validate_json((out / "report.json").read_text())
    assert [binding.theorem for binding in result.bindings] == (["A", "C"] if fail_worker else ["A", "B", "C"])


def test_an_interrupted_audit_records_its_unfinished_subjects_as_cancelled(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    from refuto import api

    directory, cfg, _ = _planned(tmp_path, monkeypatch)
    execute = project._execute

    def interrupted(package: Project, out: Path, entry: project.SubjectEntry, *args: Any) -> None:
        if entry.number == 2:
            raise KeyboardInterrupt
        execute(package, out, entry, *args)

    monkeypatch.setattr(project, "_execute", interrupted)
    out = tmp_path / "out"
    with pytest.raises(KeyboardInterrupt):
        project.run(directory, cfg, out, CONTROLS, workers=1, info=_info())
    saved = project.ProjectAuditRecord.model_validate_json((out / "project.json").read_text())
    assert [entry.status for entry in saved.subjects] == ["audited", "cancelled", "cancelled"]
    assert not (out / "report.json").exists()
    result = api.result(out)
    assert result.exit_code == 3
    assert [(t.target, t.status) for t in result.summary.targets] == [
        ("Fixture:A", "audited"), ("Fixture:B", "cancelled"), ("Fixture:C", "cancelled")]


def test_interrupted_checkpoint_retains_partial_report_and_other_subjects_finish(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    directory, cfg, _ = _planned(tmp_path, monkeypatch)
    write_text = Path.write_text
    out = tmp_path / "out"
    checkpoint = out / "subjects/0002/audit.json"

    def write(path: Path, text: str) -> int:
        if path in (checkpoint, checkpoint.with_suffix(".tmp")) and checkpoint.exists():
            write_text(path, "{")
            raise RuntimeError("interrupted checkpoint publication")
        return write_text(path, text)

    monkeypatch.setattr(Path, "write_text", write)
    assert project.run(directory, cfg, out, CONTROLS, workers=1, info=_info()) == 1
    saved = project.ProjectAuditRecord.model_validate_json((out / "project.json").read_text())
    assert [entry.status for entry in saved.subjects] == ["audited", "error", "audited"]
    assert "interrupted checkpoint publication" in (out / "subjects/0002.log").read_text()
    retained = report.AuditRecord.model_validate_json(checkpoint.read_bytes())
    assert retained.binding.theorem == "B" and not retained.not_run
    result = report.Report.model_validate_json((out / "report.json").read_text())
    assert [binding.theorem for binding in result.bindings] == ["A", "B", "C"]
    outcome = audit_replay.replay(out, jobs=1)
    assert outcome.status == 1
    assert outcome.failures == (audit_replay.ReplayFailure(
        subject="subjects/0002", step=None, reason="B was not audited; its status is error"),)


@pytest.mark.parametrize("damage", ["mode", "certificate", "assignment", "rejected", "outcome", "failed-open", None])
def test_replay_uses_the_recorded_open_variant_mode_and_spelling(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, damage: str | None,
) -> None:
    directory, cfg, _ = _planned(tmp_path, monkeypatch)
    cfg.write_text('[subjects]\ncomparator = []\ndeclarations = ["Fixture:A"]\n[audit]\nsteps = ["statement"]\n')
    monkeypatch.setattr(audit_plan, "classify", lambda lean, job, rows: [
        Subject(declaration=row, kind="open", axioms=("sorryAx",), constant="ℕ",
                challenge_module="Fixture", spelling="«ℕ»") for row in rows])
    monkeypatch.setattr(subject, "open_uses_mathlib", lambda *_: False)

    def run_open(package: Project, selected: Subject, config: AuditConfig, run: Path, controls: subject.Controls,
                 info: runinfo.RunInfo, *, mathlib: bool, progress: subject.Progress) -> report.OpenStatementReport:
        assert not mathlib
        path = run / "statement/refute/search"
        path.mkdir(parents=True)
        found = damage in ("certificate", "assignment", "rejected", "outcome")
        from refuto.search.seen import candidate_key

        canonical = selected.declaration.model_copy(update={"theorem": "ℕ"})
        ts = make_targets(package.label, canonical, mathlib=False, spelling="«ℕ»")
        search = config.search
        identity = loop.search_config(ts, search.heartbeats, search.random_arm, search.strong_steps)
        key = candidate_key(identity, "ℕ", [])
        bound = loop.TargetBound(target="project/ℕ", ended="found" if found else "exhausted", candidates=1,
                                 checked_through=None, complete=not found, decided=None)
        (path / loop.BOUNDS).write_text(loop.Bounds(targets=[bound]).model_dump_json())
        (path / "findings.tsv").write_text(f"project/ℕ\t{key}\t0\t1\tfirst\t[]\n" if found else "")
        (path / "findings").mkdir()
        if found:
            (path / "findings" / f"{key}.lean").touch()
        (path / "summary.json").write_text(loop.Summary(target_set="project", iterations=1, checked=1, rounds=1,
            errors=0, unfinished=0, seconds=0, targets=1, with_signature=1, found=int(found), stalled=0).model_dump_json())
        runinfo.write(path, info.model_copy(update={"config": identity}))
        if damage == "failed-open":
            raise RuntimeError("failed after completing search")
        return report.OpenStatementReport(
            subject="A", challenge_modules=["Fixture"], hypotheses=None, refute="refuted" if found else "nothing-found",
            certificate=report.FileRef(input="open-0001", path=f"statement/refute/search/findings/{key}.lean") if found else None,
            search=report.ClaimSearch(input="open-0001", target=bound.target, ended=bound.ended,
                                      candidates=1, checked_through=None, complete=not found, decided=None),
            constant="ℕ", mathlib=False, spelling="«ℕ»")

    rechecked: list[Path] = []

    def recheck(path: Path, *_: object, **kwargs: object) -> None:
        rechecked.append(path)
        status = "rejected\ttype mismatch" if damage == "rejected" else "refuted\tnone"
        (path / "recheck.tsv").write_text("".join(
            f"{cert.stem}\t{status}\n" for cert in (path / "findings").glob("*.lean")))

    make_targets = project.statement_refute.open_target_set

    def target_set(label: str, declaration: Declaration, *, mathlib: bool, spelling: str | None,
                   toolchain: str) -> targets.TargetSet:
        assert label == "project"
        assert declaration.theorem == "ℕ" and declaration.challenge_modules == ("Fixture",)
        assert mathlib is False and spelling == "«ℕ»"
        return make_targets(label, declaration, mathlib=mathlib, spelling=spelling)

    monkeypatch.setattr(subject, "run_open", run_open)
    monkeypatch.setattr(loop, "recheck", recheck)
    monkeypatch.setattr(project.statement_refute, "open_target_set", target_set)
    out = tmp_path / "out"
    assert project.run(directory, cfg, out, CONTROLS, workers=1, info=_info()) == int(damage == "failed-open")
    result = report.Report.model_validate_json((out / "report.json").read_text())
    assert not result.bindings and len(result.open_statements) == int(damage != "failed-open")
    run = out / "subjects/0001"
    if damage == "mode":
        changed = result.open_statements[0].model_copy(update={"mathlib": True})
        (run / "open.json").write_text(changed.model_dump_json())
    if damage == "certificate":
        next((run / "statement/refute/search/findings").glob("*.lean")).unlink()
        (run / "statement/refute/search/findings.tsv").write_text("")
    if damage == "assignment":
        ledger = run / "statement/refute/search/findings.tsv"
        ledger.write_text(ledger.read_text().replace("[]", '[["n","1:ℕ"]]'))
    if damage == "outcome":
        changed = result.open_statements[0].model_copy(update={"refute": "nothing-found"})
        (run / "open.json").write_text(changed.model_dump_json())
    outcome = audit_replay.replay(out, jobs=1)
    assert outcome.status == int(damage is not None)
    assert len(rechecked) == int(damage not in ("mode", "outcome"))
    [key] = [cert.stem for cert in (run / "statement/refute/search/findings").glob("*.lean")] or [None]
    reasons: dict[str | None, tuple[str | None, str]] = {
        None: (None, ""),
        "mode": (None, "open.json records a subject, constant, spelling, challenge module or Mathlib mode other "
                       "than the planned subject A"),
        "certificate": ("statement/refute", "summary.json records 1 refuted targets, but the certificates refute 0"),
        "assignment": ("statement/refute", f"certificate {key} does not match its recorded candidate"),
        "rejected": ("statement/refute", f"certificate {key} replayed as rejected: type mismatch"),
        "outcome": ("statement/refute", "the recorded refute outcome nothing-found carries a certificate"),
        "failed-open": (None, "A was not audited; its status is error"),
    }
    if damage is None:
        assert not outcome.failures
    else:
        [failure] = outcome.failures
        step, reason = reasons[damage]
        assert (failure.subject, failure.step) == ("subjects/0001", step) and failure.reason.startswith(reason)


@pytest.mark.lean
def test_core_only_project_produces_a_certificate_and_replays(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("ELAN_HOME", str(STAGE0_ELAN))
    directory = built_fixture(tmp_path)
    cfg = tmp_path / "audit.toml"
    cfg.write_text('[subjects]\ncomparator = ["comparator.json"]\n[audit]\ntier = "fast"\n')
    out = tmp_path / "out"
    assert project.run(directory, cfg, out, CONTROLS, workers=1, info=_info()) == 0
    result = report.Report.model_validate_json((out / "report.json").read_text())
    [opened] = result.open_statements
    assert opened.subject == "Fixture.false_claim" and opened.refute == "refuted" and not opened.mathlib
    assert opened.certificate is not None
    source = next(i for i in result.header.inputs if i.id == opened.certificate.input)
    assert (Path(source.path) / opened.certificate.path).is_file()
    [proved] = result.bindings
    assert proved.theorem == "Fixture.add_zero'"
    first, second, third = proved.steps
    assert first.state != "not-run"
    assert [(step.state, [note.reason for note in step.undetermined]) for step in (second, third)] == [
        ("not-run", ["no-reference"]), ("not-run", ["no-reference"])]
    claimed = audit_replay.replay(out, jobs=1)
    assert claimed.status == 0 and claimed.claims
    # Under unchanged rules a mechanical rederivation rewrites step 1 as it was, from the recorded checks.
    rows = audit_replay.rederive(out, jobs=1)
    assert len(rows) == 2 and {row.outcome for row in rows} == {"rederived"}
    assert (out / audit_replay.REPORT_BEFORE_REDERIVE).is_file()
    again = audit_replay.replay(out, jobs=1)
    assert again.status == 0 and again.claims is not None
    assert [row.claim for row in again.claims] == [row.claim for row in claimed.claims]
    (directory / ".lake/build/lib/lean/Fixture/Challenge.olean").unlink()
    assert audit_replay.replay(out, jobs=1).status == 2


@pytest.mark.lean
def test_replay_checks_a_proved_reading_keeps_the_run_incomplete_and_fails_without_the_certificate(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    """A run whose one claim is a fixed-chain proof of a reading, with the refute search cut
    off by its budget."""
    monkeypatch.setenv("ELAN_HOME", str(STAGE0_ELAN))
    directory = built_fixture(tmp_path)
    oracle = tmp_path / "AddRef.lean"
    oracle.write_text("import Fixture.Solution\nnamespace Refuto.Fuzz.Oracle.AddRef\n"
                      "theorem add_zero_contract : (type_of% @Fixture.add_zero') ↔ (∀ n : Nat, n + 0 = n) := sorry\n"
                      "end Refuto.Fuzz.Oracle.AddRef\n")
    refs = tmp_path / "references.json"
    refs.write_text(json.dumps({"references": [
        {"upstream": "fixture", "solution_module": "Fixture.Solution", "theorem": "Fixture.add_zero'",
         "oracle": oracle.name, "manuscript_locator": "Lemma 1", "claims": ["add_zero_contract"]}]}))
    cfg = tmp_path / "audit.toml"
    cfg.write_text('[project]\nname = "fixture"\n[subjects]\ncomparator = []\n'
                   'declarations = ["Fixture.Solution:Fixture.add_zero\'"]\n'
                   f'references = "{refs.name}"\n[audit]\ntier = "fast"\nsteps = ["statement"]\n')
    out = tmp_path / "out"
    controls = subject.Controls(seconds=60, jobs=1, seed=0, proof_jobs=1, iterations=4)
    assert project.run(directory, cfg, out, controls, workers=1, info=_info()) == 0
    written = (out / "report.json").read_bytes()
    [binding] = report.Report.model_validate_json(written).bindings
    statement = binding.steps[2]
    assert [p.claim for p in statement.proved] == ["AddRef/add_zero_contract"]
    assert statement.state == "incomplete"

    outcome = audit_replay.replay(out, jobs=1)
    assert outcome.status == 0 and outcome.claims is not None
    [row] = outcome.claims
    assert (row.status, row.checker, row.claim.kind, row.claim.prover, row.claim.source) == (
        "checked", "kernel", "proof", "fixed-chain", "records")
    assert audit_replay.counts(outcome.claims)["prove"].checked == 1
    assert (out / "report.json").read_bytes() == written  # replay leaves the run as incomplete as it was

    certificate = f"{row.claim.subject}/{row.claim.certificate}"
    (out / certificate).unlink()
    failed = audit_replay.replay(out, jobs=1)
    assert failed.status == 1
    assert any(certificate in failure.reason and "AddRef/add_zero_contract" in failure.reason
               for failure in failed.failures)


# --- agent arms -------------------------------------------------------------------------------

_ARM_CONFIG: str = ('[subjects]\ncomparator = []\ndeclarations = ["Fixture:A"]\n[audit]\nsteps = ["statement"]\n'
                    'search = "agent"\n[[agents]]\nname = "codex"\nadapter = "codex"\n')
_ARM: str = "subjects/0001/statement/refute/agent-codex"


def _arm_audit(tmp_path: Path, monkeypatch: pytest.MonkeyPatch, replayed: list[str], *,
               agents: bool = True) -> Path:
    """An agent-mode audit of an open subject, whose one arm certifies it; without `agents`, a mechanical audit
    whose search runs out of budget.

    The stage and its replay are real; Lean, the sessions and the trusted checker are stubs. Each fresh
    replay appends its status, taken from `replayed[0]`, to `replayed`."""
    directory, cfg, _ = _planned(tmp_path, monkeypatch)
    cfg.write_text(_ARM_CONFIG if agents else _ARM_CONFIG.split("search")[0])
    package = Project(directory, "project", "test", tmp_path / "toolchain")
    monkeypatch.setenv("ELAN_HOME", str(tmp_path / "elan"))
    monkeypatch.setattr(kernel_project, "open_project", lambda *_, **__: package)
    monkeypatch.setattr(audit_plan, "classify", lambda lean, job, rows: [
        Subject(declaration=row, kind="open", axioms=("sorryAx",), constant="A", challenge_module="Fixture")
        for row in rows])
    monkeypatch.setattr(subject, "open_uses_mathlib", lambda *_: False)
    monkeypatch.setattr(Lean, "_timed", lambda *a, **kw: LeanResult("/work/project/lib", 0, 0))
    monkeypatch.setattr(agent_stage, "Lean", lambda *_: object())
    monkeypatch.setattr(agent_stage, "definitions", lambda view, *_: {t.const: () for t in view.targets})
    monkeypatch.setattr(agent_stage.loop, "signatures",
                        lambda view, *_: {t.const: Signature(universes=0, binders=()) for t in view.targets})
    monkeypatch.setattr(agent_stage, "statements", lambda view, *_: {t.const: "False" for t in view.targets})

    class Checker:
        def __init__(self, *_: object, **__: object) -> None:
            pass

        def replay(self, artifact: ProofArtifact, work: Path) -> ReplayResult:
            replayed.append(replayed[0])
            return ReplayResult(status=replayed[0])  # type: ignore[arg-type]

    def certify(job: AgentTarget, config: AgentConfig, output: Path) -> SessionRecord:
        target, = job.targets.targets
        output.mkdir()
        (output / "input.json").write_text(session._Job(target=job, config=config, deadline=0).model_dump_json())
        (output / "accepted" / "certificates").mkdir(parents=True)
        artifact = ProofArtifact(job_key="job", proof=ProofExpression(nodes=(("proof",),)))
        (output / "accepted" / "certificates" / "a.json").write_text(artifact.model_dump_json())
        (output / "accepted" / "seen.jsonl").write_text(CompletedProofRecord(
            kind="refute", target=target.id, attempt_key="a", status="refuted", detail="",
            certificate="certificates/a.json", axioms=(), work=ProofWork()).model_dump_json() + "\n")
        return SessionRecord(target=target.id, state=SessionState(certified=True), outcome="certified", seconds=0)

    monkeypatch.setattr(agent_stage, "ProofChecker", Checker)
    monkeypatch.setattr(agent_stage, "run_session", certify)

    def search(ts: targets.TargetSet, run: Path, budget: loop.Budget, *, info: runinfo.RunInfo,
               **_: object) -> loop.Summary:
        """A mechanical search that runs out of budget."""
        [target] = ts.targets
        run.mkdir(parents=True)
        runinfo.write(run, info)
        bound = loop.TargetBound(target=target.id, ended="budget", candidates=1, checked_through=None,
                                 complete=False, decided=None)
        (run / loop.BOUNDS).write_text(loop.Bounds(targets=[bound]).model_dump_json())
        (run / "findings.tsv").write_text("")
        (run / "findings").mkdir()
        summary = loop.Summary(target_set=ts.name, iterations=1, checked=1, rounds=1, errors=0, unfinished=0,
                               seconds=0, targets=1, with_signature=1, found=0, stalled=0)
        (run / "summary.json").write_text(summary.model_dump_json())
        return summary

    def recheck(path: Path, *_: object, **__: object) -> None:
        (path / "recheck.tsv").write_text("")

    monkeypatch.setattr(loop, "run", search)
    monkeypatch.setattr(loop, "recheck", recheck)
    out = tmp_path / "out"
    assert project.run(directory, cfg, out, CONTROLS, workers=1, info=_info()) == 0
    return out


def test_replay_replays_each_agent_certificate_against_the_rebuilt_target(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    replayed = ["refuted"]
    out = _arm_audit(tmp_path, monkeypatch, replayed)
    [opened] = report.Report.model_validate_json((out / "report.json").read_text()).open_statements
    [arm] = opened.agents
    assert (arm.targets, arm.certified) == (["project/A"], ["project/A"])
    assert (opened.refute, opened.search) == ("refuted", None)
    assert opened.certificate is not None and opened.certificate.path == arm.certificates[0]
    assert not (out / "subjects/0001" / subject.OPEN_SEARCH).exists()
    assert replayed == ["refuted", "refuted"]  # the stage's own replay
    assert audit_replay.replay(out, jobs=1).status == 0
    assert replayed == ["refuted"] * 3


def test_replay_without_arms_does_not_look_for_them(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    out = _arm_audit(tmp_path, monkeypatch, ["refuted"], agents=False)

    def unexpected(*_: object, **__: object) -> None:
        raise AssertionError("no arm is configured")

    monkeypatch.setattr(agent_stage, "replay_arm", unexpected)
    assert not (out / _ARM).exists()
    outcome = audit_replay.replay(out, jobs=1)
    assert outcome.status == 0 and outcome.claims == ()  # the search ran out of budget: no proof is claimed
    assert audit_replay.claim_lines(outcome.claims)[0] == (
        "Claimed proofs: 0 expected, 0 checked, 0 failed, 0 unsupported.")


def _edit_json(path: Path, edit: Callable[[dict[str, Any]], None]) -> None:
    data = json.loads(path.read_text())
    edit(data)
    path.write_text(json.dumps(data))


_ESCAPE: str = "session-0001/accepted/../../agent.json"


@pytest.mark.parametrize(("damage", "reason"), [
    ("targets", "recorded targets [], but the subject gives ['project/A']"),
    ("rejected", "project/A replayed as rejected"),
    ("signature", "the session's target differs from the rebuilt one"),
    ("view", "the session's target differs from the rebuilt one"),
    ("certificate", "the recorded certificates differ from the arm's summary and replay"),
    ("outcome", "the recorded refute outcome no-finding does not follow from the arms' certificates"),
    ("config", "the recorded run does not match this audit's arm and project"),
    ("unrecorded", "the statement agent arms [] are not the configured ['codex']"),
    ("not-accepted", "not the certificate the session accepted"),
    ("escape", f"{_ESCAPE}: not an accepted certificate of a session of the arm"),
    ("malformed", "replay.tsv has a malformed row"),
    ("axioms", "project/A replayed with axioms [], but replay.tsv records ['propext']"),
    ("step", "an open subject's agent arms work only its statement goal"),
])
def test_a_changed_agent_arm_fails_the_replay(tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
                                               damage: str, reason: str) -> None:
    replayed = ["refuted"]
    out = _arm_audit(tmp_path, monkeypatch, replayed)
    arm = out / _ARM
    opened = out / "subjects/0001/open.json"
    session_input = arm / "session-0001/input.json"
    match damage:
        case "targets":
            _edit_json(opened, lambda d: d["agents"][0].update(targets=[], certified=[], certificates=[]))
            _edit_json(opened, lambda d: d.update(refute="no-finding", certificate=None))
        case "rejected":
            replayed[0] = "rejected"
        case "signature":
            _edit_json(session_input, lambda d: d["target"]["signature"].update(universes=1))
        case "view":
            _edit_json(session_input, lambda d: d["target"]["targets"]["blocks"].update(open="theorem x : True"))
        case "certificate":
            _edit_json(opened, lambda d: d["agents"][0].update(certificates=["elsewhere.json"]))
            _edit_json(opened, lambda d: d["certificate"].update(path="elsewhere.json"))
        case "outcome":
            _edit_json(opened, lambda d: d.update(refute="no-finding"))
        case "config":
            _edit_json(arm / "agent.json", lambda d: d["config"].update(adapter="claude-code"))
        case "unrecorded":
            _edit_json(opened, lambda d: d.update(agents=[]))
        case "not-accepted":
            (arm / "session-0001/accepted/seen.jsonl").write_text("")
        case "escape":
            # Consistent records whose certificate leaves the session's accepted directory.
            _edit_json(arm / "summary.json", lambda d: d.update(certificates=[_ESCAPE]))
            _edit_json(opened, lambda d: d["agents"][0].update(
                certificates=[f"statement/refute/agent-codex/{_ESCAPE}"]))
            _edit_json(opened, lambda d: d["certificate"].update(path=f"statement/refute/agent-codex/{_ESCAPE}"))
            (arm / "replay.tsv").write_text(f"project/A\trefuted\t{_ESCAPE}\n")
        case "malformed":
            (arm / "replay.tsv").write_text((arm / "replay.tsv").read_text() + "project/A\trefuted\n")
        case "axioms":
            assert (arm / "replay.tsv").read_text().endswith("\tnone\n")
            (arm / "replay.tsv").write_text((arm / "replay.tsv").read_text().replace("\tnone\n", "\tpropext\n"))
        case "step":
            _edit_json(opened, lambda d: d["agents"][0].update(step="definitions"))
    outcome = audit_replay.replay(out, jobs=1)
    assert outcome.status == 1
    [failure] = outcome.failures
    step = {"unrecorded": "statement/refute", "step": "statement/refute",
            "outcome": "statement/refute"}.get(damage, "statement/refute/agent-codex")
    assert (failure.subject, failure.step) == ("subjects/0001", step) and reason in failure.reason
    # Only a certificate whose session and target still match reaches a fresh checker.
    assert len(replayed) == 2 + (damage in ("rejected", "axioms"))


def test_replay_accepts_an_archived_arm_that_records_no_axioms(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    out = _arm_audit(tmp_path, monkeypatch, ["refuted"])
    ledger = out / _ARM / "replay.tsv"
    ledger.write_text(ledger.read_text().replace("\tnone\n", "\n"))
    assert audit_replay.replay(out, jobs=1).status == 0


@pytest.mark.lean
def test_core_only_project_replays_an_agent_refutation(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setenv("ELAN_HOME", str(STAGE0_ELAN))
    directory = built_fixture(tmp_path)
    cfg = tmp_path / "audit.toml"
    cfg.write_text('[subjects]\ncomparator = ["comparator.json"]\nonly = ["Fixture.false_claim"]\n'
                   '[audit]\nsteps = ["statement"]\nsearch = "agent"\n[[agents]]\nname = "codex"\nadapter = "codex"\n')
    submitted: list[str] = []

    def submit(job: AgentTarget, config: AgentConfig, output: Path) -> SessionRecord:
        """A session whose agent submits one real refutation through the session's own checker."""
        target, = job.targets.targets
        output.mkdir()
        (output / "input.json").write_text(session._Job(target=job, config=config, deadline=0).model_dump_json())
        checker = session._checker(job, session._package(job), output.parent / "views", config, None)
        with ProofLedger(output / "proofs") as ledger:
            result = ledger.check(checker, RefuteRequest(target=target.id, patch=ProofPatch(
                tactics="exact absurd (h 1) (by decide)")), source="test", work=output / "work")
        submitted.append(result.status)
        (output / "proofs").rename(output / "accepted")
        return SessionRecord(target=target.id, state=SessionState(certified=True), outcome="certified", seconds=0)

    monkeypatch.setattr(agent_stage, "run_session", submit)
    out = tmp_path / "out"
    controls = subject.Controls(seconds=60, jobs=1, seed=0, proof_jobs=1, iterations=1)
    assert project.run(directory, cfg, out, controls, workers=1, info=_info()) == 0
    [opened] = report.Report.model_validate_json((out / "report.json").read_text()).open_statements
    assert opened.refute == "refuted" and opened.search is None and submitted == ["refuted"]
    [arm] = opened.agents
    assert (arm.targets, arm.certified) == (["project/Fixture.false_claim"], ["project/Fixture.false_claim"])
    assert audit_replay.replay(out, jobs=1).status == 0
    [certificate] = arm.certificates
    path = out / "subjects/0001" / certificate
    artifact = ProofArtifact.model_validate_json(path.read_text())
    # The proof without its last node: well-formed data, no longer a proof of the pinned goal.
    truncated = ProofExpression(nodes=artifact.proof.nodes[:-1] or artifact.proof.nodes * 2)
    path.write_text(artifact.model_copy(update={"proof": truncated}).model_dump_json())
    assert audit_replay.replay(out, jobs=1).status == 1


@pytest.mark.lean
def test_referenced_foreign_axioms_single_module_subject_runs_steps_and_replays(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    from conftest import FIXTURES, lake_build
    from refuto.kernel.proof import ProveRequest
    from refuto.search.agent.session import GoalTarget
    import shutil

    monkeypatch.setenv("ELAN_HOME", str(STAGE0_ELAN))
    directory = tmp_path / "project"
    shutil.copytree(FIXTURES / "project", directory)
    (directory / "Fixture" / "Foreign.lean").write_text(
        "namespace Fixture.Foreign\n"
        "universe u\n"
        "axiom external_tower : (∀ (α : Type u) (x : α), x = x) ∧ (2 = 2)\n"
        "opaque GoalProp : Prop\n"
        "axiom external_cond : (∀ n : Nat, n = 0) → GoalProp\n"
        "def brokenCount (_ : Nat) : Nat := 0\n"
        "theorem main_thm : (∀ (α : Type u) (x : α), x = x) ∧ (2 = 2) := external_tower\n"
        "def Hyp_Unproved : Prop := ∀ n : Nat, n = 0\n"
        "theorem conditional_thm : Hyp_Unproved → GoalProp := external_cond\n"
        "theorem unreferenced_ax : 1 = 1 := (external_tower.{0}).1 Nat 1\n"
        "end Fixture.Foreign\n")
    lake_build(directory, "Fixture.Foreign")

    oracle = tmp_path / "ForeignRef.lean"
    oracle.write_text(
        "import Fixture.Foreign\n"
        "namespace Refuto.Fuzz.Oracle.ForeignRef\n"
        "universe u\n"
        "theorem count_one : Fixture.Foreign.brokenCount 1 = 1 := sorry\n"
        "theorem count_zero : Fixture.Foreign.brokenCount 0 = 0 := sorry\n"
        "theorem main_contract : (type_of% (@Fixture.Foreign.main_thm.{u})) ↔ "
        "((∀ (α : Type u) (x : α), x = x) ∧ (2 = 2)) := sorry\n"
        "theorem main_first_conjunct : (∀ (α : Type u) (x : α), x = x) ↔ "
        "(∀ (α : Type u) (x : α), x = x) := sorry\n"
        "theorem conditional_contract : (type_of% (@Fixture.Foreign.conditional_thm)) ↔ "
        "Fixture.Foreign.GoalProp := sorry\n"
        "end Refuto.Fuzz.Oracle.ForeignRef\n")
    refs = tmp_path / "references.json"
    refs.write_text(json.dumps({"references": [
        {"upstream": "fixture", "solution_module": "Fixture.Foreign", "theorem": "Fixture.Foreign.main_thm",
         "oracle": oracle.name, "manuscript_locator": "Thm 1.1",
         "claims": ["count_one", "count_zero", "main_contract", "main_first_conjunct"]},
        {"upstream": "fixture", "solution_module": "Fixture.Foreign", "theorem": "Fixture.Foreign.conditional_thm",
         "oracle": oracle.name, "manuscript_locator": "Thm 1.2",
         "claims": ["conditional_contract"]},
    ]}))

    # 1. Mechanical audit: proves `main_thm` entailment under 3 axioms without `external_tower`,
    # leaves `conditional_thm` (`Hyp_Unproved`) not-proved, and keeps `unreferenced_ax` in `open_statements`.
    mech_cfg = tmp_path / "mech.toml"
    mech_cfg.write_text(
        '[project]\nname = "fixture"\n'
        '[subjects]\ncomparator = []\n'
        'declarations = ["Fixture.Foreign:Fixture.Foreign.main_thm", '
        '"Fixture.Foreign:Fixture.Foreign.conditional_thm", '
        '"Fixture.Foreign:Fixture.Foreign.unreferenced_ax"]\n'
        f'references = "{refs.name}"\n'
        '[audit]\ntier = "fast"\nsteps = ["statement"]\n')
    mech_out = tmp_path / "mech-out"
    controls = subject.Controls(seconds=60, jobs=1, seed=0, proof_jobs=1, iterations=4)
    assert project.run(directory, mech_cfg, mech_out, controls, workers=1, info=_info()) == 0
    mech_report = report.Report.model_validate_json((mech_out / "report.json").read_text())
    assert [o.subject for o in mech_report.open_statements] == ["Fixture.Foreign.unreferenced_ax"]
    by_thm = {b.theorem: b for b in mech_report.bindings}
    assert set(by_thm) == {"Fixture.Foreign.main_thm", "Fixture.Foreign.conditional_thm"}
    main_binding = by_thm["Fixture.Foreign.main_thm"]
    assert main_binding.foreign_axioms == ("Fixture.Foreign.external_tower",)
    assert [p.claim for p in main_binding.steps[2].proved] == [
        "ForeignRef/main_contract", "ForeignRef/main_first_conjunct"]
    assert all("Fixture.Foreign.external_tower" not in (p.axioms or []) for p in main_binding.steps[2].proved)
    cond_binding = by_thm["Fixture.Foreign.conditional_thm"]
    assert cond_binding.foreign_axioms == ("Fixture.Foreign.external_cond",)
    assert cond_binding.steps[2].proved == []
    assert audit_replay.replay(mech_out, jobs=1).status == 0

    # 2. Agent-mode audit on the same single-module declaration: verifies no self-forbidden module error,
    # 3-axiom Step 2 refutation + agreement proof, 3-axiom Step 3 entailment proof, and replay validation.
    agent_cfg = tmp_path / "agent.toml"
    agent_cfg.write_text(
        '[project]\nname = "fixture"\n'
        '[subjects]\ncomparator = []\n'
        'declarations = ["Fixture.Foreign:Fixture.Foreign.main_thm", '
        '"Fixture.Foreign:Fixture.Foreign.conditional_thm"]\n'
        'only = ["Fixture.Foreign.main_thm"]\n'
        f'references = "{refs.name}"\n'
        '[audit]\ntier = "fast"\nsteps = ["definitions", "statement"]\nsearch = "agent"\n'
        '[[agents]]\nname = "codex"\nadapter = "codex"\n')

    def submit_session(job: AgentTarget | GoalTarget, config: AgentConfig, output: Path) -> SessionRecord:
        output.mkdir()
        if isinstance(job, AgentTarget):
            target, = job.targets.targets
            (output / "input.json").write_text(session._Job(target=job, config=config, deadline=0).model_dump_json())
            if target.id == "ForeignRef/count_one":
                checker = session._checker(job, session._package(job), output.parent / "views", config, None)
                with ProofLedger(output / "proofs") as ledger:
                    res = ledger.check(checker, RefuteRequest(target=target.id, patch=ProofPatch(
                        tactics="exact absurd h (by decide)")), source="test", work=output / "work")
                assert res.status == "refuted"
                (output / "proofs").rename(output / "accepted")
                return SessionRecord(target=target.id, state=SessionState(certified=True),
                                     outcome="certified", seconds=0)
            return SessionRecord(target=target.id, state=SessionState(certified=False),
                                 outcome="no-finding", seconds=0)
        (output / "input.json").write_text(session._Job(target=job, config=config, deadline=0).model_dump_json())
        goal = job.goal
        assert job.project is not None
        checker = agent_stage.goal_checker(goal, config, job.project.open(), output.parent / "views",
                                           job.overlay)
        tactics = "rfl" if goal.target == "ForeignRef/count_zero" else "intro h; exact h"
        with ProofLedger(output / "proofs") as ledger:
            res = ledger.check(checker, ProveRequest(target=goal.target, patch=ProofPatch(tactics=tactics)),
                               source="test", work=output / "work")
        assert res.status == "proved" and "Fixture.Foreign.external_tower" not in res.axioms
        (output / "proofs").rename(output / "accepted")
        return SessionRecord(target=goal.id, state=SessionState(certified=True), outcome="certified", seconds=0)

    monkeypatch.setattr(agent_stage, "run_session", submit_session)
    agent_out = tmp_path / "agent-out"
    assert project.run(directory, agent_cfg, agent_out, controls, workers=1, info=_info()) == 0
    agent_report = report.Report.model_validate_json((agent_out / "report.json").read_text())
    [audited_main] = agent_report.bindings
    assert audited_main.foreign_axioms == ("Fixture.Foreign.external_tower",)
    assert [f.claim for f in audited_main.steps[1].findings] == ["ForeignRef/count_one"]
    assert [p.claim for p in audited_main.steps[1].proved_claims] == ["ForeignRef/count_zero"]
    assert [p.claim for p in audited_main.steps[2].proved] == [
        "ForeignRef/main_contract", "ForeignRef/main_first_conjunct"]
    assert audit_replay.replay(agent_out, jobs=1).status == 0

    # Tampering with recorded foreign_axioms is rejected on replay.
    audit_path = agent_out / "subjects/0001/audit.json"
    tampered = report.AuditRecord.model_validate_json(audit_path.read_text()).model_copy(update={"foreign_axioms": ()})
    audit_path.write_text(tampered.model_dump_json())
    failed = audit_replay.replay(agent_out, jobs=1)
    assert failed.status == 1 and "records foreign axioms" in failed.failures[0].reason
