"""Project subject orchestration."""
import json
from collections.abc import Mapping
from os import stat_result
from pathlib import Path
from typing import Literal

import pytest

from conftest import STAGE0_ELAN, built_fixture
from refuto.audit import replay as audit_replay
from refuto.audit import claims as audit_claims, report, subject
from refuto.audit.config import AgentEntry, AuditConfig, AuditTable, EditsTable, SearchTable, Tier
from refuto.audit.subject import OPEN_SEARCH
from refuto.checks import definitions, dispatch, guard_plan, hypotheses, published_guards, reference, statement_prove, statement_refute, statement_separate
from refuto.checks.subjects import DeclarationReport, Subject, classify
from refuto.kernel import runinfo, targets
from refuto.kernel.lean import Lean, LeanResult, Package
from refuto.kernel.project import Project, ProjectRef, open_project
from refuto.kernel.proof import GoalAgents, HostGoal, ReplayResult
from refuto.release import bindings, published
from refuto.release.edits import Recipe
from refuto.search import loop, refute
from refuto.search.agent import stage as agent_stage
from refuto.search.agent.adapters import AgentConfig

ORACLE = """import C
namespace R
theorem fixed : True ↔ True := sorry
theorem sampled : ∀ n : Nat, n = n ↔ n = n := sorry
theorem whole : True ↔ True := sorry
theorem other : True ↔ True := sorry
end R
"""


def _claims() -> list[dispatch.ClaimRecord]:
    none = dispatch.Binders(binders=[], instantiable=False)
    some = dispatch.Binders(binders=["n : ℕ"], instantiable=True)
    return [
        dispatch.ClaimRecord(claim="fixed", shape="closed", statement_of=None, signature=none, reading=None),
        dispatch.ClaimRecord(claim="sampled", shape="instantiable", statement_of=None, signature=some, reading=None),
        dispatch.ClaimRecord(claim="whole", shape="whole-statement", statement_of="T", signature=none, reading=some),
        dispatch.ClaimRecord(claim="other", shape="whole-statement", statement_of="U", signature=none, reading=none),
    ]


def _binding(tmp_path: Path) -> tuple[Project, Subject, bindings.Reference, subject.ProofInputs]:
    project = Project(tmp_path / "project", "local", "test", tmp_path / "toolchain")
    declaration = published.Declaration(upstream=project.label, solution_module="S", theorem="T",
                                        challenge_modules=("C",), comparator_configs=("C.json",))
    oracle = tmp_path / "R.lean"
    oracle.write_text(ORACLE)
    ref = bindings.Reference(upstream=project.label, solution_module="S", theorem="T", oracle=oracle,
                             manuscript_locator="p. 1", claims=("fixed", "sampled", "whole", "other"))
    snapshot = tmp_path / "snapshot"
    snapshot.mkdir()
    manifest, shapes = snapshot / "references.json", snapshot / "shapes.json"
    manifest.write_text(bindings.References(references=[ref]).model_dump_json())
    shapes.write_text(json.dumps([dispatch.OracleRecord(oracle=str(oracle), upstream=project.label,
                                                       declarations=["T"], unknown=[], claims=_claims()).model_dump(mode="json")]))
    other = declaration.model_copy(update={"theorem": "Other"})
    return project, Subject(declaration=declaration, kind="proved", axioms=()), ref, subject.ProofInputs(
        manifest, shapes, (declaration, other))


def _recipe(tmp_path: Path, theorem: str, selection: Literal["all", "guarded", "hand"] = "all", *,
            solution: str = "S") -> EditsTable:
    sample = tmp_path / f"{theorem}.toml"
    sample.write_text(f'upstream = "registry"\n[mutation]\nchain = ["C.lean"]\n'
                      f'[solution]\nmodule = "{solution}"\ndeclaration = "{theorem}"\n')
    return EditsTable(sample=sample, selection=selection, lean_options=("-DmaxRecDepth=1000",))


class _Fake:
    def __init__(self, monkeypatch: pytest.MonkeyPatch, contradiction: bool = False) -> None:
        self.calls: list[tuple[str, object]] = []
        self.contradiction = contradiction
        monkeypatch.setattr(hypotheses, "run", self.hypotheses)
        monkeypatch.setattr(reference, "prepare_project", self.prepare)
        monkeypatch.setattr(definitions, "run", self.step("definitions"))
        monkeypatch.setattr(statement_refute, "run", self.step("refute"))
        monkeypatch.setattr(statement_prove, "run_project", self.prove)
        monkeypatch.setattr(statement_separate, "run", self.separate)
        monkeypatch.setattr(subject, "Lean", self.lean)

    def lean(self, project: Project, cache: Path) -> Lean:
        assert cache.parent.name == "hypotheses" and cache.name == "cache"
        lean = Lean.__new__(Lean)
        lean.up = project
        return lean

    def hypotheses(self, lean: Lean, run_dir: Path, imports: list[str], body: str, theorems: list[str], *,
                   spellings: dict[str, str] | None = None, agents: GoalAgents | None = None,
                   upstream: str | None = None, seconds: float | None = None, jobs: int = 1) -> None:
        assert (lean.up.name, imports, body, theorems) == ("local", ["S"], "\n", ["T"])
        self.hypotheses_limits = (seconds, jobs)
        self.hypotheses_agents = agents
        self.calls.append(("hypotheses", theorems[0]))
        finding = hypotheses.Finding(
            theorem="T", kind="vacuous", subject="T", bearing="hacking", statement="False")
        (run_dir / "findings.jsonl").write_text(finding.model_dump_json() + "\n" if self.contradiction else "")

    def prepare(self, ts: targets.TargetSet, project: Project, declaration: published.Declaration,
                out: Path) -> reference.Release:
        expected = ["R/fixed", "R/sampled"] if out.name == "definitions" else ["R/whole"]
        assert ts.upstream == project.label and [t.id for t in ts.targets] == expected
        out.mkdir(parents=True)
        return reference.Release(Lean.__new__(Lean), None, declaration)

    def step(self, name: str) -> object:
        def run(ts: targets.TargetSet, release: reference.Release, out: Path, budget: loop.Budget, *,
                batch_size: int, seed: int, info: runinfo.RunInfo, sampled: bool,
                heartbeats: int, random_arm: bool, strong_steps: bool, planner: bool = False,
                supplied: object = ()) -> loop.Summary:
            assert not planner and not supplied
            self.calls.append((name, (sampled, budget.seconds, seed)))
            assert out.is_dir() and release.declaration.theorem == "T"
            assert (budget.iterations, budget.stall_after, batch_size) == (17, 4, 2)
            assert (heartbeats, random_arm, strong_steps) == (1000, False, True)
            if name == "definitions":
                assert info.config == loop.search_config(ts, 1000, False, True)
            return loop.Summary(target_set=ts.name, iterations=0, checked=0, rounds=0, errors=0, unfinished=0,
                                seconds=0, targets=0, with_signature=0, found=0, stalled=0)
        return run

    def prove(self, manifest: Path, shapes: Path, out: Path, jobs: int, *, project: Project,
              declarations: tuple[published.Declaration, ...], only: tuple[tuple[str, str, str], ...],
              tactic_imports: tuple[str, ...],
              agents: GoalAgents | None = None,
              foreign_axioms: dict[tuple[str, str, str], tuple[str, ...]] | None = None) -> None:
        self.prove_agents = agents
        self.prove_foreign_axioms = foreign_axioms
        assert (manifest.parent.name, manifest.name, shapes.name) == ("snapshot", "references.json", "shapes.json")
        assert shapes.parent == manifest.parent
        assert project.label == "local" and [d.theorem for d in declarations] == ["T", "Other"]
        self.calls.append(("prove", (only, jobs)))
        out.mkdir(parents=True)

    def separate(self, recipe: Recipe, project: Project, oracle: Path, run_dir: Path, budget: loop.Budget, *,
                 which: str, jobs: int, seed: int, info: runinfo.RunInfo, proof_jobs: int, batch_size: int,
                 declaration: published.Declaration, claims: tuple[str, ...], lean_options: tuple[str, ...],
                 heartbeats: int, random_arm: bool, strong_steps: bool,
                 agents: statement_separate.SurvivorAgents | None,
                 permitted_axioms: object = None, theory: str = "module") -> tuple[None, int]:
        self.separate_permitted_axioms = permitted_axioms
        self.separate_theory = theory
        assert (project.label, declaration.theorem, claims) == ("local", "T", ("fixed", "sampled", "whole", "other"))
        self.survivor_agents = agents
        assert recipe.solution_module == declaration.solution_module
        assert (jobs, seed, proof_jobs, batch_size, lean_options) == (3, 5, 2, 2, ("-DmaxRecDepth=1000",))
        assert (budget.iterations, budget.stall_after) == (17, 4)
        ts = targets.oracle(oracle, upstream="local")
        bindings.select_claims(ts, claims)
        assert (heartbeats, random_arm, strong_steps) == (1000, False, True)
        assert info.config == loop.search_config(ts, 1000, False, True)
        self.calls.append(("separate", (recipe.name, which, budget.seconds)))
        run_dir.mkdir(parents=True)
        return None, 2


def _info() -> runinfo.RunInfo:
    return runinfo.RunInfo(argv=["audit"], parameters={}, config="c", refuto_commit="0" * 40, dirty=False, started="t")


def _subject(tmp_path: Path, monkeypatch: pytest.MonkeyPatch, tier: Tier = "full", *,
             contradiction: bool = False, steps: tuple[dispatch.Step, ...] = report.STEPS,
             edits: tuple[EditsTable, ...] = (), with_reference: bool = True, guarded: bool = False,
             ) -> tuple[list[tuple[str, object]], report.AuditRecord]:
    project, proved, ref, proof_inputs = _binding(tmp_path)
    fake = _Fake(monkeypatch, contradiction)
    out = tmp_path / "runs" / "T"
    cfg = AuditConfig(audit=AuditTable(tier=tier, steps=steps, guarded_edits=guarded), edits=edits,
                      search=SearchTable(heartbeats=1000, random_arm=False, strong_steps=True, batch=2, stall_after=4))
    result = subject.run_proved(project, proved, ref if with_reference else None, _claims() if with_reference else None,
                                cfg, out, subject.Controls(60, 3, 5, 2, 17), _info(),
                                proof_inputs=proof_inputs if with_reference else None)
    assert runinfo.load(out) == _info()
    assert result == report.AuditRecord.model_validate_json((out / "audit.json").read_text())
    if "hypotheses" in steps:
        assert report.AuditBinding.model_validate_json((out / "hypotheses" / "binding.json").read_text()).key() == (
            "local", "S", "T")
    return fake.calls, result


def _not_run(record: report.AuditRecord) -> list[tuple[str, str | None, str | None, str]]:
    return [(n.step, n.direction, n.subject, n.reason) for n in record.not_run]


def test_the_dispatch_comes_from_in_audit_shapes(tmp_path: Path) -> None:
    _, _, ref, _ = _binding(tmp_path)
    plan = subject.plan(ref.model_copy(update={"claims": None}), _claims())
    assert (plan.definitions, plan.sampled, plan.statement, plan.sampled_readings) == (
        ["fixed", "sampled"], ["sampled"], ["whole"], ["whole"])


def test_the_fast_tier_checks_what_is_fixed_and_proves(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    calls, record = _subject(tmp_path, monkeypatch, "fast")
    key = ("local", "S", "T")
    assert calls == [("hypotheses", "T"), ("definitions", (False, 60, 5)), ("refute", (False, 60, 5)),
                     ("prove", ((key,), 3))]
    assert _not_run(record) == [("definitions", "refute", "R/sampled", "fast-tier"),
                                ("statement", "refute", "R/whole.reading", "fast-tier"),
                                ("statement", "separate", None, "fast-tier")]
    assert [(i.kind, i.path) for i in record.inputs] == [
        ("hypotheses", "hypotheses"), ("research", "definitions"), ("research", "statement/refute"),
        ("proved", "statement/prove/proved.json")]
    assert (record.tier, record.steps, record.binding.key()) == ("fast", list(report.STEPS), key)


def test_the_fast_tier_stops_after_a_contradiction(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    calls, record = _subject(tmp_path, monkeypatch, "fast", contradiction=True)
    assert calls == [("hypotheses", "T")]
    assert _not_run(record) == [("definitions", None, None, "gated"), ("statement", None, None, "gated")]


def test_the_full_tier_runs_everything_after_a_contradiction(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    calls, record = _subject(tmp_path, monkeypatch, contradiction=True, edits=(_recipe(tmp_path, "T"),))
    assert calls == [("hypotheses", "T"), ("definitions", (True, 60, 5)), ("refute", (True, 60, 5)),
                     ("prove", ((("local", "S", "T"),), 3)), ("separate", ("T", "all", 900))]
    assert _not_run(record) == []
    assert record.inputs[-1] == report.AuditInput(kind="separation", path="statement/separate/1-T/separation.json")


def test_the_full_tier_says_when_there_are_no_edits(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    calls, record = _subject(tmp_path, monkeypatch)
    assert "separate" not in [name for name, _ in calls]
    assert _not_run(record) == [("statement", "separate", None, "no-edits")]


@pytest.mark.parametrize("status", ["eligible", "no-current-build"])
def test_full_guarded_audit_records_unsampled_attempt_or_skip(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, status: Literal["eligible", "no-current-build"],
) -> None:
    def separate(ref: bindings.Reference, project: Project, run_dir: Path, budget: loop.Budget, *,
                 statement_claims: list[str], declaration: published.Declaration, batch_size: int, jobs: int,
                 seed: int, info: runinfo.RunInfo, proof_jobs: int,
                 heartbeats: int, random_arm: bool, strong_steps: bool,
                 agents: statement_separate.SurvivorAgents | None,
                 permitted_axioms: object = None, theory: str = "module",
                 planner: bool = False, supplied: object = ()) -> published_guards.Screening:
        assert ref.key() == (project.label, "S", declaration.theorem) and statement_claims == ["whole"]
        assert theory == "module"
        assert agents is None
        assert (budget.seconds, budget.iterations, budget.stall_after) == (900, 17, 4)
        assert (batch_size, jobs, seed, proof_jobs) == (2, 3, 5, 2)
        assert (heartbeats, random_arm, strong_steps) == (1000, False, True)
        ts = targets.oracle(ref.oracle, upstream=project.label)
        bindings.select_claims(ts, ref.claims)
        assert info.config == loop.search_config(ts, 1000, False, True)
        assert run_dir.name == "published-guarded"
        run_dir.mkdir(parents=True)
        return published_guards.Screening(status=status, detail="")

    monkeypatch.setattr(statement_separate, "run_published", separate)
    calls, record = _subject(tmp_path, monkeypatch, steps=("statement",), guarded=True)
    assert [name for name, _ in calls] == ["refute", "prove"]
    assert [n.reason for n in record.not_run if n.direction == "separate"] == (
        [] if status == "eligible" else ["no-current-build"])
    assert [i.path for i in record.inputs if i.kind == "separation"] == (
        ["statement/separate/published-guarded/separation.json"] if status == "eligible" else [])


def test_the_steps_are_a_filter(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    calls, record = _subject(tmp_path, monkeypatch, "fast", contradiction=True, steps=("definitions",))
    assert [name for name, _ in calls] == ["definitions"]
    assert _not_run(record) == [("hypotheses", None, None, "not-requested"), ("statement", None, None, "not-requested"),
                                ("definitions", "refute", "R/sampled", "fast-tier")]


@pytest.mark.parametrize("missing", [None, []])
def test_missing_shape_records_stop_before_the_run_directory(tmp_path: Path, missing: list[dispatch.ClaimRecord] | None) -> None:
    project, proved, ref, proof_inputs = _binding(tmp_path)
    out = tmp_path / "run"
    with pytest.raises(ValueError, match="no shape record"):
        subject.run_proved(project, proved, ref, missing, AuditConfig(), out, subject.Controls(1, 1, 0, 1, None),
                           _info(), proof_inputs=proof_inputs)
    assert not out.exists()


def test_the_fast_tier_skips_a_step_that_has_only_searches(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    project, proved, ref, _ = _binding(tmp_path)
    fake = _Fake(monkeypatch)
    cfg = AuditConfig(audit=AuditTable(tier="fast", steps=("definitions",)))
    record = subject.run_proved(project, proved, ref.model_copy(update={"claims": ("sampled",)}), _claims(), cfg,
                                tmp_path / "run", subject.Controls(1, 1, 0, 1, None), _info())
    assert fake.calls == []
    assert record.not_run[-1].reason == "fast-tier"


def test_the_sampled_flag_of_the_steps_leaves_out_only_searches() -> None:
    ts = targets.oracle(Path("R.lean"), text=ORACLE, upstream="local")
    fast = targets.oracle(Path("R.lean"), text=ORACLE, upstream="local")
    definitions.select(ts, _claims())
    definitions.select(fast, _claims(), sampled=False)
    assert [t.id for t in ts.targets] == ["R/fixed", "R/sampled"] and [t.id for t in fast.targets] == ["R/fixed"]
    ts = targets.oracle(Path("R.lean"), text=ORACLE, upstream="local")
    statement_refute.select(ts, _claims(), "T")
    assert statement_refute.sampled_readings(ts, _claims()) == {"R/whole.reading"}


def test_a_proved_subject_without_a_reference_runs_step_one_only(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    calls, record = _subject(tmp_path, monkeypatch, with_reference=False, edits=(_recipe(tmp_path, "T"),), guarded=True)
    assert calls == [("hypotheses", "T")]
    assert _not_run(record) == [("definitions", None, None, "no-reference"),
                                ("statement", None, None, "no-reference")]


@pytest.mark.parametrize(("selection", "expected"), [("hand", ["hand", "guarded"]), ("guarded", ["guarded"])])
def test_only_edits_of_this_subject_reach_separation(tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
                                                     selection: Literal["hand", "guarded"], expected: list[str]) -> None:
    other_module = tmp_path / "other-module"
    other_module.mkdir()
    calls, _ = _subject(tmp_path, monkeypatch, guarded=True, edits=(
        _recipe(tmp_path, "T", selection), _recipe(tmp_path, "Other"), _recipe(other_module, "T", solution="Else")))
    assert [payload for name, payload in calls if name == "separate"] == [("T", which, 900) for which in expected]


def test_edit_directories_distinguish_same_stem_and_guarded_suffix(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    other = tmp_path / "other"
    other.mkdir()
    first = _recipe(tmp_path, "T")
    second = _recipe(other, "T")
    suffixed = other / "T-guarded.toml"
    suffixed.write_bytes(second.sample.read_bytes())
    third = second.model_copy(update={"sample": suffixed})
    calls, record = _subject(tmp_path, monkeypatch, edits=(first, second, third), guarded=True)
    assert [payload for name, payload in calls if name == "separate"] == [
        ("T", "all", 900), ("T", "guarded", 900), ("T", "all", 900), ("T", "guarded", 900),
        ("T-guarded", "all", 900), ("T-guarded", "guarded", 900)]
    assert [item.path for item in record.inputs if item.kind == "separation"] == [
        f"statement/separate/{directory}/separation.json" for directory in
        ("1-T", "1-T-guarded", "2-T", "2-T-guarded", "3-T-guarded", "3-T-guarded-guarded")]


@pytest.mark.parametrize(("available", "planned_mathlib", "uses_mathlib"), [
    (False, None, False), (True, None, True), (True, False, False),
])
@pytest.mark.parametrize(("replayed", "complete", "expected"), [
    ("refuted", False, "refuted"), ("error", True, None),
    (None, True, "nothing-found"), (None, False, "incomplete"),
])
def test_open_search_reports_only_replayed_certificates_or_complete_negative_results(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, replayed: str | None, complete: bool, expected: str | None,
    available: bool, planned_mathlib: bool | None, uses_mathlib: bool,
) -> None:
    found = replayed is not None
    project = Project(tmp_path / "project", "proj", "test", tmp_path / "toolchain")
    project.root.mkdir()
    (project.root / "lake-manifest.json").write_text('{"packages":[{"type":"git","name":"mathlib"}]}')
    (project.root / "unused-parent").mkdir()
    # A cache elsewhere in the checkout does not put the umbrella on LEAN_PATH.
    artifact_dir = project.root / ("lib" if available else "unused")
    artifact_dir.mkdir()
    (artifact_dir / "Mathlib.olean").touch()
    theorem = "Fixture.false_claim"
    target = f"proj/{theorem}"
    d = published.Declaration(upstream="proj", solution_module="Fixture.Solution", theorem=theorem,
                              challenge_modules=("Fixture.Challenge",), comparator_configs=())
    opened = Subject(declaration=d, kind="open", axioms=("sorryAx",), constant=theorem)
    out = tmp_path / "0001"

    def search(ts: targets.TargetSet, run: Path, budget: loop.Budget, *, lean: Lean,
               jobs: int, batch_size: int, seed: int, heartbeats: int, random_arm: bool, strong_steps: bool,
               stop_at_first: bool, info: runinfo.RunInfo) -> loop.Summary:
        assert run == out / "statement/refute/search" and lean.up is project
        assert (jobs, batch_size, seed, stop_at_first) == (3, 2, 5, True)
        assert (budget.seconds, budget.iterations, budget.stall_after) == (60, 17, 4)
        assert (heartbeats, random_arm, strong_steps) == (1000, False, True)
        assert info.config == loop.search_config(ts, 1000, False, True)
        assert ts.imports == (["Mathlib", "Fixture.Challenge"] if uses_mathlib else ["Fixture.Challenge"])
        assert [t.id for t in ts.targets] == [target]
        run.mkdir(parents=True)
        bounds = loop.Bounds(targets=[loop.TargetBound(
            target=target, ended="found" if found else "exhausted" if complete else "budget",
            candidates=1, checked_through=0 if complete else None, complete=complete, decided=None)])
        (run / loop.BOUNDS).write_text(bounds.model_dump_json())
        (run / "findings.tsv").write_text(f"{target}\tk\t0\t1\tfirst\t[]\n" if found else "")
        if found:
            (run / "findings").mkdir()
            (run / "findings/k.lean").write_text("import Fixture.Challenge\n")
        return loop.Summary(target_set=ts.name, iterations=1, checked=1, rounds=1, errors=0, unfinished=0,
                            seconds=0, targets=1, with_signature=1, found=int(found), stalled=0)

    def replay(run: Path, lean: Lean, *, jobs: int, target_set: targets.TargetSet) -> list[tuple[str, str, str]]:
        assert run == out / "statement/refute/search" and lean.up is project and jobs == 3
        assert len(target_set.targets) == 1
        (run / "recheck.tsv").write_text(f"k\t{replayed}\tnone\n" if replayed is not None else "")
        return [("k", replayed, "none")] if replayed is not None else []

    monkeypatch.setattr(Lean, "_timed", lambda *a, **kw: LeanResult("unused-parent/../lib", 0, 0))
    monkeypatch.setattr(loop, "run", search)
    monkeypatch.setattr(loop, "recheck", replay)
    cfg = AuditConfig(audit=AuditTable(steps=("statement",)),
                      search=SearchTable(heartbeats=1000, random_arm=False, strong_steps=True, batch=2, stall_after=4))
    controls = subject.Controls(60, 3, 5, 2, 17)
    if replayed == "error":
        with pytest.raises(ValueError, match="certificate replay failed"):
            subject.run_open(project, opened, cfg, out, controls, _info(), mathlib=planned_mathlib)
        return
    result = subject.run_open(project, opened, cfg, out, controls, _info(), mathlib=planned_mathlib)
    saved = report.OpenStatementReport.model_validate_json(result.model_dump_json())
    assert saved.mathlib == uses_mathlib
    assert result.refute == expected and result.hypotheses is None
    assert result.search is not None and result.search.target == target and result.search.complete == complete
    if found:
        assert result.certificate == report.FileRef(input="open-0001", path="statement/refute/search/findings/k.lean")
        item = report.open_input(out)
        assert item.id == result.certificate.input == result.search.input
        assert (Path(item.path) / result.certificate.path).is_file()
    else:
        assert result.certificate is None


def test_open_subject_records_only_the_sorry_bearing_challenge_variant(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    project = Project(tmp_path / "project", "proj", "test", tmp_path / "toolchain")
    theorem = "Fixture.false_claim"
    d = published.Declaration(upstream="proj", solution_module="Fixture.Solution", theorem=theorem,
                              challenge_modules=("Fixture.Other", "Fixture.Challenge"), comparator_configs=())
    opened = Subject(declaration=d, kind="open", axioms=("sorryAx",))

    def probe(lean: Lean, job: Path, module: str, theorems: list[str]) -> dict[str, DeclarationReport | None]:
        assert lean.up is project and theorems == [theorem]
        row = DeclarationReport(constant=theorem, axioms=("sorryAx",)) if module == "Fixture.Challenge" else None
        return {theorem: row}

    monkeypatch.setattr(Lean, "_timed", lambda *a, **kw: LeanResult("/work/project/lib", 0, 0))
    monkeypatch.setattr(subject, "query_declarations", probe)
    cfg = AuditConfig(audit=AuditTable(steps=("definitions",)))
    result = subject.run_open(project, opened, cfg, tmp_path / "0002", subject.Controls(1, 1, 0, 1, None), _info())
    assert result.challenge_modules == ["Fixture.Challenge"]
    assert result.constant == theorem
    assert (result.hypotheses, result.refute, result.search, result.certificate) == (None, None, None, None)


@pytest.mark.lean
def test_open_core_challenge_reports_hypotheses_and_a_replayed_refutation(tmp_path: Path) -> None:
    project = open_project(built_fixture(tmp_path), "proj", elan=STAGE0_ELAN)
    theorem, requested = "ℕ", "«ℕ»"
    declaration = published.Declaration(upstream="proj", solution_module="Fixture.Challenge", theorem=requested,
                                        challenge_modules=("Fixture.«Challenge»",), comparator_configs=())
    [opened] = classify(Lean(project, tmp_path / "cache"), tmp_path / "classify", [declaration])
    out = tmp_path / "0001"
    cfg = AuditConfig(audit=AuditTable(steps=("hypotheses", "statement")))
    result = subject.run_open(project, opened, cfg, out, subject.Controls(10, 1, 0, 1, 8), _info())
    assert result.challenge_modules == ["Fixture.«Challenge»"]
    assert (result.subject, result.constant) == (requested, theorem)
    assert result.spelling == requested
    assert result.search is not None and result.search.target == "proj/ℕ"
    assert result.hypotheses is not None
    assert result.hypotheses.state == "nothing-found"
    assert "axioms" in result.hypotheses.ran
    assert [o.verdict for o in result.hypotheses.observations] == ["sorry", "redundant"]
    assert result.refute == "refuted" and result.certificate is not None
    item = report.open_input(out)
    assert result.certificate.input == item.id
    assert (Path(item.path) / result.certificate.path).is_file()
    binding = report.AuditBinding.model_validate_json((out / "hypotheses" / report.BINDING_FILE).read_text())
    assert binding.key() == ("proj", "Fixture.«Challenge»", requested)
    assert binding.constant == theorem

    alias = declaration.model_copy(update={"theorem": "false_claim"})
    direct = Subject(declaration=alias, kind="open", axioms=("sorryAx",))
    statement_only = subject.run_open(project, direct, AuditConfig(audit=AuditTable(steps=("statement",))),
                                      tmp_path / "0002", subject.Controls(10, 1, 0, 1, 8), _info())
    assert statement_only.hypotheses is None
    assert (statement_only.refute, statement_only.constant, statement_only.spelling) == (
        "refuted", "Fixture.false_claim", "«Fixture».«false_claim»")


def test_no_step_runs_on_a_statement_that_contains_sorry(tmp_path: Path) -> None:
    declaration = published.Declaration(upstream="proj", solution_module="M", theorem="value", challenge_modules=("M",),
                                        comparator_configs=())
    opened = Subject(declaration=declaration, kind="open", axioms=("sorryAx",), challenge_module="M", unfinished=True)
    project = Project(tmp_path / "root", "proj", "v", tmp_path / "toolchain")  # no Lean: nothing may run
    for search in ("mechanical", "agent"):
        cfg = _agent_cfg() if search == "agent" else AuditConfig()
        result = subject.run_open(project, opened, cfg, tmp_path / search, subject.Controls(1, 1, 0, 1, None), _info())
        assert result == subject.unfinished_report(opened) and result.not_run == "unfinished-statement"
        assert (result.hypotheses, result.refute, result.agents) == (None, None, [])


def test_mathlib_availability_does_not_hide_stat_errors(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    project = Project(tmp_path / "project", "proj", "test", tmp_path / "toolchain")
    lean = Lean.__new__(Lean)
    lean.base = "/work/project/lib"
    real_stat = Path.stat

    def denied(path: Path, *, follow_symlinks: bool = True) -> stat_result:
        if path == project.root / "lib" / "Mathlib.olean":
            raise PermissionError("cannot stat umbrella")
        return real_stat(path, follow_symlinks=follow_symlinks)

    monkeypatch.setattr(subject, "has_package", lambda project, name: True)
    monkeypatch.setattr(Path, "stat", denied)
    with pytest.raises(PermissionError, match="cannot stat umbrella"):
        subject.open_uses_mathlib(project, lean)


def test_proved_hypotheses_use_canonical_name_without_changing_binding_key(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    project, proved, _, snapshot = _binding(tmp_path)
    requested, constant = "«T»", "T"
    declaration = proved.declaration.model_copy(update={"theorem": requested})
    proved = Subject(declaration=declaration, kind="proved", axioms=(), constant=constant)

    def run(lean: Lean, out: Path, imports: list[str], body: str, theorems: list[str], **_: object) -> None:
        assert theorems == [constant]
        (out / "plan").mkdir()
        (out / "plan/Batch.lean").write_text("import S\n")
        row = hypotheses.PlanTheorem(const=constant, universes=0, unfold_head=0, binders=(), conclusion_is_prop=True,
                                     axioms=(), unfold=(), tauto=False, norm_num=False, library_head="")
        (out / "plan.jsonl").write_text(row.model_dump_json() + "\n")
        (out / "obligations.jsonl").touch()
        (out / "findings.jsonl").touch()

    monkeypatch.setattr(Lean, "_timed", lambda *a, **kw: LeanResult("/work/project/lib", 0, 0))
    monkeypatch.setattr(hypotheses, "run", run)
    out = tmp_path / "0001"
    cfg = AuditConfig(audit=AuditTable(steps=("hypotheses",)))
    subject.run_proved(project, proved, None, None, cfg, out, subject.Controls(1, 1, 0, 1, None), _info())
    snapshot.references.write_text('{"references": []}')
    result = report.build(snapshot.references, snapshot.shapes, audits=[out])
    [binding] = result.bindings
    assert binding.theorem == requested
    assert binding.hypotheses_runs[0].complete


def test_the_time_limit_and_jobs_of_a_test_reach_step_1(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setenv("ELAN_HOME", str(tmp_path / "elan"))
    project, proved, _, _ = _binding(tmp_path)
    fake = _Fake(monkeypatch)
    controls = subject.Controls(45, 3, 5, 2, 17)
    subject.run_proved(project, proved, None, None, AuditConfig(audit=AuditTable(steps=("hypotheses",))),
                       tmp_path / "mechanical", controls, _info())
    assert fake.hypotheses_limits == (45, 3)
    # Agent arms have limits of their own ([[agents]]), and a replay repeats their fixed-chain checks exactly.
    subject.run_proved(project, proved, None, None, _agent_cfg(steps=("hypotheses",)), tmp_path / "agent", controls,
                       _info())
    assert fake.hypotheses_agents is not None and fake.hypotheses_limits == (None, 1)


@pytest.mark.parametrize("kind", ["proved", "open"])
def test_a_step_1_plan_cut_off_by_the_budget_reads_as_incomplete(
        tmp_path: Path, monkeypatch: pytest.MonkeyPatch, kind: str) -> None:
    project, proved, _, snapshot = _binding(tmp_path)
    monkeypatch.setattr(Lean, "_timed", lambda *a, **kw: LeanResult("/work/project/lib", 0, 0))
    monkeypatch.setattr(Lean, "run", lambda self, job, text, overlay=None, timeout=900: (
        job.mkdir(parents=True), (job / "Batch.lean").write_text(text), LeanResult("", 124, timeout))[-1])
    cfg = AuditConfig(audit=AuditTable(steps=("hypotheses",)))
    controls = subject.Controls(1, 1, 0, 1, None)
    out = tmp_path / "0001"
    if kind == "proved":
        audit = subject.run_proved(project, proved, None, None, cfg, out, controls, _info())
        snapshot.references.write_text('{"references": []}')
        result = report.build(snapshot.references, snapshot.shapes, audits=[out])
        assert result.unreadable == [] and result.unmatched == []
        [binding] = result.bindings
        step = next(s for s in binding.steps if s.step == "hypotheses")
        claims, unread = audit_claims.subject_claims(out, "0001", audit)
        assert (claims, unread) == ([], [])
    else:
        opened = Subject(declaration=proved.declaration, kind="open", axioms=("sorryAx",), challenge_module="C",
                         constant="T")
        result_open = subject.run_open(project, opened, cfg, out, controls, _info())
        assert result_open.hypotheses is not None
        step = result_open.hypotheses
    assert (step.state, step.ran, step.findings) == ("incomplete", [], [])
    assert [(u.subject, u.direction, u.reason) for u in step.undetermined] == [("T", "obligations", "incomplete-run")]


# --- agent mode -------------------------------------------------------------------------------

_ARMS: tuple[AgentEntry, ...] = (AgentEntry(name="codex", adapter="codex"),
                                 AgentEntry(name="claude", adapter="claude-code", max_checks_per_target=5))


class _Stage:
    """Stands in for agent_stage.run_stage: certifies the first target when `certify`, and leaves the arm's
    record, summary and replay.tsv as the real stage does."""

    def __init__(self, monkeypatch: pytest.MonkeyPatch, certify: bool = True) -> None:
        self.calls: list[dict[str, object]] = []
        self.certify = certify
        monkeypatch.setattr(agent_stage, "run_stage", self)

    def __call__(self, ts: targets.TargetSet, config: AgentConfig, out: Path, *, package: Package,
                 project: ProjectRef | None, overlay: Path | None, forbidden_modules: tuple[str, ...],
                 shared_blocks: bool, jobs: int, reuse: agent_stage.EarlierRun | None = None,
                 points: Mapping[str, tuple[str, ...]] | None = None) -> agent_stage.StageSummary:
        self.calls.append({"targets": [t.id for t in ts.targets], "config": config, "out": out, "package": package,
                           "project": project, "overlay": overlay, "forbidden_modules": forbidden_modules,
                           "shared_blocks": shared_blocks, "jobs": jobs, "points": points})
        out.mkdir(parents=True)
        ids = tuple(t.id for t in ts.targets)
        certified = ids[:1] if self.certify else ()
        certificates = tuple(f"session-{n:04d}/accepted/certificate.json" for n, _ in enumerate(certified, 1))
        (out / agent_stage.REPLAY).write_text("".join(f"{t}\trefuted\t{c}\tnone\n"
                                                      for t, c in zip(certified, certificates, strict=True)))
        (out / agent_stage.AGENT_RUN).write_text(agent_stage.AgentRun(
            config=config, target_set=ts.name, targets=ids, directory=out.resolve(), overlay=overlay,
            forbidden_modules=forbidden_modules, jobs=jobs, project=project).model_dump_json())
        summary = agent_stage.StageSummary(
            sessions=(), certified=certified, certificates=certificates, invalid_sessions=(), not_attempted=(),
            usage=agent_stage.UsageTotals(sessions_reporting=0, input_tokens=0, cached_input_tokens=0,
                                          output_tokens=0, cost_usd=None))
        (out / agent_stage.SUMMARY).write_text(summary.model_dump_json())
        return summary


class _GoalFake(_Fake):
    """The steps select their goals as definitions.goals and statement_refute.goals do, and search nothing."""

    def __init__(self, monkeypatch: pytest.MonkeyPatch) -> None:
        super().__init__(monkeypatch)

        def definition_goals(ts: targets.TargetSet, release: reference.Release, out: Path, *,
                             sampled: bool) -> bool:
            definitions.select(ts, _claims(), sampled)
            self.calls.append(("definitions-goals", sampled))
            return bool(ts.targets)

        def statement_goals(ts: targets.TargetSet, release: reference.Release, out: Path, *,
                            sampled: bool) -> bool:
            statement_refute.select(ts, _claims(), "T")
            if not sampled:
                ts.targets = [t for t in ts.targets if t.id not in statement_refute.sampled_readings(ts, _claims())]
            self.calls.append(("refute-goals", sampled))
            return bool(ts.targets)

        monkeypatch.setattr(definitions, "goals", definition_goals)
        monkeypatch.setattr(loop, "signatures", lambda ts, *_: {
            t.const: targets.Signature(universes=0, binders=()) for t in ts.targets})
        monkeypatch.setattr(statement_refute, "goals", statement_goals)


def _agent_cfg(tier: Tier = "full", steps: tuple[dispatch.Step, ...] = ("definitions", "statement")) -> AuditConfig:
    return AuditConfig(audit=AuditTable(tier=tier, steps=steps, search="agent"), agents=_ARMS,
                       search=SearchTable(heartbeats=1000, random_arm=False, strong_steps=True, batch=2, stall_after=4))


@pytest.mark.parametrize(("tier", "goals"), [
    ("full", (["R/fixed", "R/sampled"], ["R/whole", "R/whole.reading"])),
    ("fast", (["R/fixed"], ["R/whole"])),
])
def test_agent_mode_runs_each_arm_on_each_steps_goals_in_place_of_the_search(
        tmp_path: Path, monkeypatch: pytest.MonkeyPatch, tier: Tier, goals: tuple[list[str], list[str]]) -> None:
    monkeypatch.setenv("ELAN_HOME", str(tmp_path / "elan"))
    project, proved, ref, proof_inputs = _binding(tmp_path)
    fake = _GoalFake(monkeypatch)
    stage = _Stage(monkeypatch)
    proving = _GoalStage(monkeypatch)
    out = tmp_path / "runs" / "T"
    result = subject.run_proved(project, proved, ref, _claims(), _agent_cfg(tier), out,
                                subject.Controls(60, 3, 5, 2, 17, agent_jobs=4), _info(), proof_inputs=proof_inputs)
    assert result == report.AuditRecord.model_validate_json((out / "audit.json").read_text())
    assert json.loads((out / "audit.json").read_text())["search"] == "agent"
    # No step searched: the arms worked the goals, and the prove direction ran as before.
    assert [name for name, _ in fake.calls] == ["definitions-goals", "refute-goals", "prove"]
    assert [(i.kind, i.path) for i in result.inputs] == [("proved", "statement/prove/proved.json")]
    definition_goals, statement_goals = goals
    expected = [(name, step, path, step_goals) for step, path, step_goals in (
        ("definitions", "definitions", definition_goals), ("statement", "statement/refute", statement_goals))
        for name in ("codex", "claude")]
    assert [(arm.name, arm.step, arm.path.removesuffix(f"/agent-{arm.name}"), arm.targets)
            for arm in result.agents if arm.direction == "refute"] == expected
    # The claim no arm refuted is handed out again, to prove; the fast tier's only claim was refuted.
    rest = [(name, "definitions", f"definitions/prove/agent-{name}", ["R/sampled"]) for name in ("codex", "claude")]
    assert [(arm.name, arm.step, arm.path, arm.targets) for arm in result.agents if arm.direction == "prove"] == (
        rest if tier == "full" else [])
    if tier == "full":
        [goal] = proving.goals
        assert (goal.kind, goal.forbidden_modules, goal.designated_evidence) == ("prove", ("S",), None)
        assert goal.expected == "type_of% @R.sampled" and "C" in goal.imports
    for arm in result.agents:
        if arm.direction != "refute":
            continue
        assert arm.certified == arm.targets[:1]
        assert arm.certificates == [f"{arm.path}/session-0001/accepted/certificate.json"]
    assert [call["targets"] for call in stage.calls] == [goal for *_, goal in expected]
    first = stage.calls[0]
    assert first["config"] == AgentConfig(adapter="codex") and first["out"] == out / "definitions" / "agent-codex"
    assert first["package"] is project and first["overlay"] is None
    assert first["project"] == ProjectRef(root=project.root, label="local", elan=tmp_path / "elan")
    assert (first["forbidden_modules"], first["shared_blocks"], first["jobs"]) == (("S",), True, 4)
    assert stage.calls[1]["config"] == AgentConfig(adapter="claude-code", max_checks_per_target=5)
    reason = "fast-tier" if tier == "fast" else "no-edits"
    assert ("statement", "separate", None, reason) in _not_run(result)


def test_agent_mode_shows_the_planner_s_points_to_the_statement_arms(tmp_path: Path,
                                                                     monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setenv("ELAN_HOME", str(tmp_path / "elan"))
    project, proved, ref, proof_inputs = _binding(tmp_path)
    _GoalFake(monkeypatch)
    stage = _Stage(monkeypatch)
    _GoalStage(monkeypatch)
    planned: list[tuple[list[str], tuple[guard_plan.Supplied, ...]]] = []
    lines = {"R/whole.reading": ("p = 17, where the theorem's premise `17 < p` fails",)}

    def planned_points(ts: targets.TargetSet, release: reference.Release, out: Path,
                       supplied: tuple[guard_plan.Supplied, ...]) -> dict[str, tuple[str, ...]]:
        planned.append(([t.id for t in ts.targets], supplied))
        return lines

    monkeypatch.setattr(statement_refute, "planned_points", planned_points)
    given = guard_plan.Supplied(theorem="T", claim="whole", alignment=["p"])
    cfg = _agent_cfg().model_copy(update={"audit": _agent_cfg().audit.model_copy(update={"guard_planner": True}),
                                          "guard_plan": (given,)})
    subject.run_proved(project, proved, ref, _claims(), cfg, tmp_path / "runs" / "T",
                       subject.Controls(60, 3, 5, 2, 17, agent_jobs=4), _info(), proof_inputs=proof_inputs)
    assert planned == [(["R/whole", "R/whole.reading"], (given,))]
    # Only the statement's refute arms are shown the points; the definitions arms are not.
    assert [(Path(str(call["out"])).parent.name, call["points"]) for call in stage.calls] == [
        ("definitions", None), ("definitions", None), ("refute", lines), ("refute", lines)]


def test_agent_mode_hands_each_surviving_edit_to_the_arms(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setenv("ELAN_HOME", str(tmp_path / "elan"))
    project, proved, ref, proof_inputs = _binding(tmp_path)
    fake = _GoalFake(monkeypatch)
    stage = _Stage(monkeypatch)
    cfg = _agent_cfg(steps=("statement",)).model_copy(update={"edits": (_recipe(tmp_path, "T"),)})
    subject.run_proved(project, proved, ref, _claims(), cfg, tmp_path / "runs" / "T",
                       subject.Controls(60, 3, 5, 2, 17, agent_jobs=2), _info(), proof_inputs=proof_inputs)
    assert [name for name, _ in fake.calls if name == "separate"] == ["separate"]
    survivors = fake.survivor_agents
    assert survivors is not None
    stage.calls.clear()
    ts = targets.oracle(ref.oracle, upstream="local")
    edit = tmp_path / "edits" / "e1"
    arms = survivors(ts, edit / "overlay", edit)
    assert [(arm.name, arm.path, arm.targets[:1], arm.certified) for arm in arms] == [
        (name, f"agent-{name}", ["R/fixed"], ["R/fixed"]) for name in ("codex", "claude")]
    assert arms[0].certificates == ["agent-codex/session-0001/accepted/certificate.json"]
    # The reference may import the solution at a survivor: its theorems are Γ.
    assert [(call["overlay"], call["forbidden_modules"], call["out"]) for call in stage.calls] == [
        (edit / "overlay", (), edit / f"agent-{name}") for name in ("codex", "claude")]


def test_mechanical_mode_records_neither_arms_nor_the_mode(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    def unexpected(*_: object, **__: object) -> None:
        raise AssertionError("a mechanical audit runs no arm")

    monkeypatch.setattr(agent_stage, "run_stage", unexpected)
    _, result = _subject(tmp_path, monkeypatch)
    saved = json.loads((tmp_path / "runs" / "T" / "audit.json").read_text())
    assert result.agents == [] and result.search == "mechanical"
    assert "agents" not in saved and "search" not in saved


def _open_subject(tmp_path: Path) -> tuple[Project, Subject]:
    project = Project(tmp_path / "project", "proj", "test", tmp_path / "toolchain")
    theorem = "Fixture.false_claim"
    d = published.Declaration(upstream="proj", solution_module="Fixture.Solution", theorem=theorem,
                              challenge_modules=("Fixture.Challenge",), comparator_configs=())
    return project, Subject(declaration=d, kind="open", axioms=("sorryAx",), constant=theorem)


@pytest.mark.parametrize("certify", [True, False])
def test_agent_mode_runs_the_arms_on_an_open_statement(tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
                                                       certify: bool) -> None:
    monkeypatch.setenv("ELAN_HOME", str(tmp_path / "elan"))
    project, opened = _open_subject(tmp_path)
    target = "proj/Fixture.false_claim"

    def unexpected(*_: object, **__: object) -> None:
        raise AssertionError("an agent-mode audit searches nothing")

    monkeypatch.setattr(Lean, "_timed", lambda *a, **kw: LeanResult("/work/project/lib", 0, 0))
    monkeypatch.setattr(loop, "run", unexpected)
    monkeypatch.setattr(loop, "signatures", lambda ts, *_: {
        t.const: targets.Signature(universes=0, binders=()) for t in ts.targets})
    stage = _Stage(monkeypatch, certify=certify)
    proving = _GoalStage(monkeypatch)
    out = tmp_path / "0001"
    result = subject.run_open(project, opened, _agent_cfg(steps=("statement",)), out,
                              subject.Controls(60, 3, 5, 2, 17, agent_jobs=2), _info(), mathlib=False)
    assert [(arm.name, arm.step, arm.path, arm.targets) for arm in result.agents if arm.direction == "refute"] == [
        (name, "statement", f"statement/refute/agent-{name}", [target]) for name in ("codex", "claude")]
    assert [(call["targets"], call["forbidden_modules"], call["jobs"]) for call in stage.calls] == [
        ([target], (), 2), ([target], (), 2)]
    assert result.search is None and not (out / OPEN_SEARCH).exists()
    if certify:
        assert result.refute == "refuted" and result.certificate == report.FileRef(
            input=report.open_input(out).id, path="statement/refute/agent-codex/session-0001/accepted/certificate.json")
        assert (result.prove, result.proof, proving.calls) == (None, None, [])
    else:
        # A statement no arm refuted is a goal to prove, as it stands.
        assert (result.refute, result.certificate) == ("no-finding", None)
        assert [(arm.name, arm.step, arm.path) for arm in result.agents if arm.direction == "prove"] == [
            (name, "statement", f"statement/prove/agent-{name}") for name in ("codex", "claude")]
        assert [(goal.kind, goal.target, goal.expected) for goal in proving.goals] == [
            ("prove", target, "type_of% @Fixture.false_claim")]
        assert result.prove == "proved" and result.proof == report.FileRef(
            input=report.open_input(out).id, path="statement/prove/agent-codex/session-0001/accepted/certificates/p.json")
    assert report.OpenStatementReport.model_validate_json(result.model_dump_json()) == result


def test_a_statement_refuted_and_proved_is_no_record() -> None:
    record = dict(subject="T", challenge_modules=["C"], hypotheses=None, search=None)
    ref = report.FileRef(input="open-0001", path="c.json")
    with pytest.raises(ValueError, match="T is both refuted and proved by agent arms"):
        report.OpenStatementReport(**record, refute="refuted", certificate=ref, prove="proved", proof=ref)
    with pytest.raises(ValueError, match="has a proof"):
        report.OpenStatementReport(**record, refute="no-finding", certificate=None, prove="proved")
    archived = report.OpenStatementReport(**record, refute="no-finding", certificate=None)
    assert "prove" not in archived.model_dump(mode="json") and "proof" not in archived.model_dump(mode="json")


def _arm_sessions(out: Path, arm: report.AgentArm, outcomes: Mapping[str, agent_stage.Outcome]) -> None:
    """The stage records of `arm` in `out`: one uncertified session per target, ended as `outcomes` says."""
    from refuto.search.agent.session import SessionRecord, SessionState

    (out / arm.path).mkdir(parents=True)
    (out / arm.path / agent_stage.REPLAY).write_text("")
    sessions = tuple(SessionRecord(target=t, outcome=o, state=SessionState(), seconds=0,
                                   reason="codex: at capacity" if o == "infra-error" else None)
                     for t, o in outcomes.items())
    (out / arm.path / agent_stage.SUMMARY).write_text(agent_stage.StageSummary(
        sessions=sessions, certified=(), invalid_sessions=(), not_attempted=(),
        usage=agent_stage.UsageTotals(sessions_reporting=0, input_tokens=0, cached_input_tokens=0, output_tokens=0,
                                      cost_usd=None)).model_dump_json())


@pytest.mark.parametrize(("codex", "claude", "worked", "verdict"), [
    ({"a": "infra-error", "b": "no-finding"}, {"a": "infra-error", "b": "no-finding"}, False, "infra-error"),
    ({"a": "infra-error", "b": "no-finding"}, {"a": "no-finding", "b": "no-finding"}, True, "clear"),
    ({"a": "failed", "b": "failed"}, {"a": "no-response", "b": "infra-error"}, False, "failed"),
])
def test_arms_work_their_goals_only_when_no_goal_is_left_to_an_infra_error(
    tmp_path: Path, codex: dict[str, agent_stage.Outcome], claude: dict[str, agent_stage.Outcome], worked: bool,
    verdict: str,
) -> None:
    """#384: a planted edit some of whose goals no session worked is `search-incomplete`, not `undetected`; an open
    statement no session worked is `infra-error`, not `no-finding`."""
    arms = [report.AgentArm(name=name, step="statement", path=f"statement/refute/agent-{name}", targets=["a", "b"])
            for name in ("codex", "claude")]
    for arm, outcomes in zip(arms, (codex, claude), strict=True):
        _arm_sessions(tmp_path, arm, outcomes)
    assert subject.arms_worked(tmp_path, arms) is worked
    attempts = [attempt for arm in arms for attempt in subject.refute_attempts(tmp_path, arm)]
    assert refute.verdicts(attempts, ["a"])["a"] == verdict
    assert subject.open_agent_outcome(refute.verdicts(attempts, ["a"])["a"]) == (
        "infra-error" if verdict == "infra-error" else "no-finding")


def test_an_open_subject_no_session_worked_replays_as_an_infra_error(tmp_path: Path) -> None:
    cfg = _agent_cfg(steps=("statement",))
    arms = [report.AgentArm(name=name, step="statement", path=f"statement/refute/agent-{name}", targets=["t"])
            for name in ("codex", "claude")]
    for arm in arms:
        _arm_sessions(tmp_path, arm, {"t": "infra-error"})
    result = report.OpenStatementReport(subject="T", challenge_modules=["C"], hypotheses=None, refute="infra-error",
                                        certificate=None, search=None, agents=arms)
    assert audit_replay._open_without_search(result, cfg, "open-0001", tmp_path) is None
    assert "does not follow" in str(audit_replay._open_without_search(
        result.model_copy(update={"refute": "no-finding"}), cfg, "open-0001", tmp_path))


def test_an_open_subject_replays_only_what_its_arms_imply(tmp_path: Path) -> None:

    cfg = _agent_cfg(steps=("statement",))
    certificate = "statement/refute/agent-codex/session-0001/accepted/certificate.json"
    arms = [report.AgentArm(name="codex", step="statement", path="statement/refute/agent-codex", targets=["t"],
                            certified=["t"], certificates=[certificate]),
            report.AgentArm(name="claude", step="statement", path="statement/refute/agent-claude", targets=["t"])]
    result = report.OpenStatementReport(subject="T", challenge_modules=["C"], hypotheses=None, refute="refuted",
                                        certificate=report.FileRef(input="open-0001", path=certificate), search=None,
                                        agents=arms)
    assert audit_replay._open_without_search(result, cfg, "open-0001", tmp_path) is None
    assert "not the arms' first" in str(audit_replay._open_without_search(result, cfg, "open-0002", tmp_path))
    assert "does not follow" in str(audit_replay._open_without_search(
        result.model_copy(update={"refute": "no-finding"}), cfg, "open-0001", tmp_path))
    assert "not the arms' first" in str(audit_replay._open_without_search(
        result.model_copy(update={"certificate": None}), cfg, "open-0001", tmp_path))
    assert "not the configured" in str(audit_replay._open_without_search(
        result.model_copy(update={"agents": arms[:1]}), cfg, "open-0001", tmp_path))
    mechanical = AuditConfig(audit=AuditTable(steps=("statement",)))
    assert "outside an agent-mode audit" in str(audit_replay._open_without_search(result, mechanical, "open-0001", tmp_path))


@pytest.mark.parametrize("damage", [None, "forbidden", "targets"])
def test_project_replay_rebuilds_the_goals_each_proved_arm_worked(tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
                                                                  damage: str | None) -> None:

    monkeypatch.setenv("ELAN_HOME", str(tmp_path / "elan"))
    package, proved, ref, proof_inputs = _binding(tmp_path)
    _GoalFake(monkeypatch)
    _Stage(monkeypatch)
    runs = tmp_path / "runs"
    out = runs / "T"
    cfg = _agent_cfg("fast")
    subject.run_proved(package, proved, ref, _claims(), cfg, out, subject.Controls(60, 3, 5, 2, 17, agent_jobs=4),
                       _info(), proof_inputs=proof_inputs)
    if damage == "forbidden":
        arm = out / "definitions" / "agent-codex" / agent_stage.AGENT_RUN
        record = agent_stage.AgentRun.model_validate_json(arm.read_text())
        arm.write_text(record.model_copy(update={"forbidden_modules": ()}).model_dump_json())
    elif damage == "targets":
        audit = report.AuditRecord.model_validate_json((out / "audit.json").read_text())
        first = audit.agents[0].model_copy(update={"targets": ["R/fixed", "R/sampled"]})
        (out / "audit.json").write_text(audit.model_copy(update={"agents": [first, *audit.agents[1:]]})
                                        .model_dump_json())
    replayed: list[list[str]] = []

    def replay_arm(ts: targets.TargetSet, out: Path, run: agent_stage.AgentRun, summary: agent_stage.StageSummary,
                   *_: object, shared_blocks: bool, overlay: Path | None) -> list[tuple[str, ReplayResult]]:
        assert overlay is None and shared_blocks
        replayed.append([t.id for t in ts.targets])
        return [(target, ReplayResult(status="refuted")) for target in summary.certified]

    monkeypatch.setattr(agent_stage, "replay_arm", replay_arm)
    # The prove direction's goals and arms are replayed apart (test_agent_mode_hands_prove_goals_...).
    from refuto.audit import replay as audit_replay
    monkeypatch.setattr(audit_replay, "_replay_goal_arms", lambda *_, **__: [])
    work = tmp_path / "work"
    work.mkdir()
    failures = audit_replay._replay_proved(runs, out, "T", package, Lean.__new__(Lean), 1, {ref.key(): ref},
                                            {ref.oracle: _claims()}, cfg, work)
    if damage is None:
        assert failures == [] and replayed == [["R/fixed"], ["R/fixed"], ["R/whole"], ["R/whole"]]
    elif damage == "forbidden":
        assert failures == [audit_replay.ReplayFailure(
            subject="T", step="definitions/agent-codex",
            reason="the recorded run does not match this audit's arm and project")]
    else:
        assert failures == [audit_replay.ReplayFailure(
            subject="T", step="definitions/agent-codex",
            reason="recorded targets ['R/fixed', 'R/sampled'], but the subject gives ['R/fixed']")]
    mechanical = AuditConfig(audit=AuditTable(tier="fast", steps=("definitions", "statement")))
    [mismatch] = audit_replay._replay_proved(runs, out, "T", package, Lean.__new__(Lean), 1, {ref.key(): ref},
                                              {ref.oracle: _claims()}, mechanical, work)
    assert "audited in agent mode" in mismatch.reason


class _GoalStage:
    """Stands in for agent_stage.run_goals: proves the first goal, and leaves the arm's records and certificate."""

    def __init__(self, monkeypatch: pytest.MonkeyPatch) -> None:
        self.calls: list[tuple[list[str], Path]] = []
        monkeypatch.setattr(agent_stage, "run_goals", self)

    def __call__(self, goals: list[HostGoal], config: AgentConfig, out: Path, *, package: Package,
                 project: ProjectRef | None, jobs: int, overlay: Path | None = None,
                 reuse: agent_stage.EarlierRun | None = None,
                 shared: agent_stage.SharedGoals | None = None) -> agent_stage.StageSummary:
        from refuto.kernel.proof import ProofArtifact, ProofExpression
        from refuto.search.agent.session import SessionRecord, SessionState

        ids = tuple(goal.id for goal in goals)
        self.calls.append((list(ids), out))
        self.shared = shared
        self.goals = list(goals)
        certificate = "session-0001/accepted/certificates/p.json"
        (out / "session-0001/accepted/certificates").mkdir(parents=True)
        (out / certificate).write_text(ProofArtifact(job_key="k", proof=ProofExpression(nodes=(("p",),)))
                                       .model_dump_json())
        (out / agent_stage.REPLAY).write_text(f"{ids[0]}\tproved\t{certificate}\tpropext\n")
        (out / agent_stage.AGENT_RUN).write_text(agent_stage.AgentRun(
            config=config, target_set="goals", targets=ids, directory=out.resolve(), overlay=overlay,
            forbidden_modules=(), jobs=jobs, project=project).model_dump_json())
        summary = agent_stage.StageSummary(
            sessions=(SessionRecord(target=ids[0], state=SessionState(certified=True), outcome="certified",
                                    seconds=0),),
            certified=ids[:1], certificates=(certificate,), invalid_sessions=(), not_attempted=(),
            usage=agent_stage.UsageTotals(sessions_reporting=0, input_tokens=0, cached_input_tokens=0,
                                          output_tokens=0, cost_usd=None))
        (out / agent_stage.SUMMARY).write_text(summary.model_dump_json())
        return summary


@pytest.mark.parametrize("step", ["hypotheses", "statement"])
def test_only_step_1_arms_share_sessions_across_the_subjects_of_a_run(tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
                                                                    step: report.AgentStep) -> None:
    monkeypatch.setenv("ELAN_HOME", str(tmp_path / "elan"))
    project, *_ = _binding(tmp_path)
    stage = _GoalStage(monkeypatch)
    controls = subject.Controls(60, 3, 5, 2, 17, shared=tmp_path / "shared-goals")
    goals = [HostGoal(kind="hypotheses", target="T", obligation="k", upstream="local", imports=("Lean",), preamble="",
                      expected="True")]
    subject.goal_agents(project, _agent_cfg(steps=("statement",)), controls, tmp_path, step,
                        "obligations" if step == "hypotheses" else "prove",
                        lambda _: None)(goals, tmp_path / "step")
    assert stage.shared == (agent_stage.SharedGoals(tmp_path / "shared-goals") if step == "hypotheses" else None)


@pytest.mark.parametrize("damage", [None, "record", "rejected"])
def test_agent_mode_hands_prove_goals_to_the_arms_and_replays_them(tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
                                                                  damage: str | None) -> None:
    from refuto.checks import statement_prove as prove

    monkeypatch.setenv("ELAN_HOME", str(tmp_path / "elan"))
    project, proved, ref, proof_inputs = _binding(tmp_path)
    fake = _GoalFake(monkeypatch)
    _Stage(monkeypatch)
    stage = _GoalStage(monkeypatch)
    out = tmp_path / "runs" / "T"
    cfg = _agent_cfg(steps=("statement",))
    subject.run_proved(project, proved, ref, _claims(), cfg, out, subject.Controls(60, 3, 5, 2, 17, agent_jobs=2),
                       _info(), proof_inputs=proof_inputs)
    hook = fake.prove_agents
    assert hook is not None
    goals = [HostGoal(kind="prove", target=t, upstream="local", imports=("Lean",), preamble="", expected="True")
             for t in ("R/whole", "R/other")]
    prove_dir = out / "statement" / "prove"
    proofs = hook(goals, prove_dir)
    certificate = "agent-codex/session-0001/accepted/certificates/p.json"
    assert {k: (v.by, v.certificate, v.axioms) for k, v in proofs.items()} == {
        "R/whole": ("codex", certificate, ("propext",))}
    assert [out_dir for _, out_dir in stage.calls] == [prove_dir / "agent-codex", prove_dir / "agent-claude"]
    audit = report.AuditRecord.model_validate_json((out / "audit.json").read_text())
    arms = [arm for arm in audit.agents if arm.direction == "prove"]
    assert [(arm.name, arm.step, arm.path, arm.targets, arm.certified) for arm in arms] == [
        (name, "statement", f"statement/prove/agent-{name}", ["R/whole", "R/other"], ["R/whole"])
        for name in ("codex", "claude")]
    jobs = [prove.Job(oracle="R.lean", path=tmp_path / "R.lean", claim=claim, upstream="local", solution_module="S",
                      theorem="T", challenge_modules=("C",)) for claim in ("whole", "other")]
    fields = dict(oracle="R.lean", upstream="local", solution_module="S", theorem="T", uses_theorem=None, seconds=None)
    records = [prove.ProvedRecord(claim="whole", outcome="proved", detail="propext", certificate=certificate,
                                  by="claude" if damage == "record" else "codex", **fields),
               prove.ProvedRecord(claim="other", outcome="undetermined", detail="no agent arm proved it",
                                  certificate=None, **fields)]
    (prove_dir / "proved.json").write_text(prove.ProvedReport(
        manifest="m", shapes="s", shapes_sha256="0", claims=2, counts={}, proved_without_theorem=0,
        records=records).model_dump_json())

    class Checker:
        def replay(self, artifact: object, work: Path) -> ReplayResult:
            return ReplayResult(status="rejected" if damage == "rejected" else "proved", axioms=("propext",))

    monkeypatch.setattr(prove, "project_jobs", lambda *_, **__: jobs)
    monkeypatch.setattr(prove, "goal", lambda job, label: goals[["whole", "other"].index(job.claim)])
    monkeypatch.setattr(agent_stage, "goal_checker", lambda *_: Checker())
    work = tmp_path / "work"
    work.mkdir()
    failures = audit_replay._replay_goal_arms(tmp_path / "runs", out, "T", audit.agents, cfg, project,
                                               Lean.__new__(Lean), work, binding=audit.binding, spelling=None,
                                               declarations=(), ran={"prove"})
    reasons = [f.reason for f in failures]
    if damage is None:
        assert reasons == []
    elif damage == "record":
        assert reasons == ["whole: proved.json does not record the arms' first proof, or its absence"]
    else:
        assert reasons == ["R/whole replayed as rejected", "R/whole replayed as rejected",
                           "whole: proved.json does not record the arms' first proof, or its absence"]


@pytest.mark.parametrize("damage", [None, "rejected", "both", "dropped", "refuted"])
def test_the_arms_prove_the_step_2_claims_they_did_not_refute_and_the_proofs_replay(
        tmp_path: Path, monkeypatch: pytest.MonkeyPatch, damage: str | None) -> None:

    monkeypatch.setenv("ELAN_HOME", str(tmp_path / "elan"))
    package, proved, ref, proof_inputs = _binding(tmp_path)
    _GoalFake(monkeypatch)
    _Stage(monkeypatch)
    _GoalStage(monkeypatch)
    runs = tmp_path / "runs"
    out = runs / "T"
    cfg = _agent_cfg(steps=("definitions",))
    audit = subject.run_proved(package, proved, ref, _claims(), cfg, out, subject.Controls(60, 3, 5, 2, 17, agent_jobs=2),
                               _info(), proof_inputs=proof_inputs)
    built = report.build(proof_inputs.references, proof_inputs.shapes, audits=[out], bindings_only=[ref.key()])
    [binding] = built.bindings
    assert [(p.claim, p.arm, p.axioms) for p in binding.steps[1].proved_claims] == [
        ("R/sampled", name, ["propext"]) for name in ("codex", "claude")]
    assert (built.counts.proved_claims, built.counts.proved_readings) == (1, 0)
    codex, claude, codex_proof, claude_proof = audit.agents
    changed = {
        "both": [codex, claude, codex_proof, claude_proof.model_copy(update={"targets": ["R/fixed"],
                                                                                 "certified": ["R/fixed"]})],
        "dropped": [codex, claude, codex_proof],
        # Nothing refuted: the prove arms should have been given both claims.
        "refuted": [arm.model_copy(update={"certified": [], "certificates": []}) for arm in (codex, claude)]
        + [codex_proof, claude_proof]}
    if damage in changed:
        (out / "audit.json").write_text(audit.model_copy(update={"agents": changed[damage]}).model_dump_json())
        audit = audit.model_copy(update={"agents": changed[damage]})

    class Checker:
        def replay(self, artifact: object, work: Path) -> ReplayResult:
            return ReplayResult(status="rejected" if damage == "rejected" else "proved", axioms=("propext",))

    checked: list[HostGoal] = []
    monkeypatch.setattr(agent_stage, "goal_checker", lambda goal, *_: checked.append(goal) or Checker())
    work = tmp_path / "work"
    work.mkdir()
    ts = targets.oracle(ref.oracle, upstream="local")
    bindings.select_claims(ts, ("fixed", "sampled"))
    failures = audit_replay.replay_claim_proofs(
        runs, out, "T", Path("definitions"), [a for a in audit.agents if a.direction == "refute"],
        [a for a in audit.agents if a.direction == "prove"], ts, cfg, package, Lean.__new__(Lean), work, overlay=None,
        forbidden_modules=("S",))
    reasons = [f.reason for f in failures]
    if damage is None:
        assert reasons == [] and [goal.id for goal in checked] == ["R/sampled"] * 2
    elif damage == "rejected":
        assert reasons == ["R/sampled replayed as rejected"] * 2
    elif damage == "both":
        assert reasons == ["R/fixed is both refuted and proved by agent arms at the same definitions"]
    elif damage == "dropped":
        assert reasons == ["the prove agent arms ['codex'] are not the configured ['codex', 'claude'] for 1 claims "
                           "no arm refuted"]
    else:
        assert reasons == ["recorded goals ['R/sampled'], but the record gives ['R/fixed', 'R/sampled']"] * 2


def test_a_step_that_ran_needs_its_records_and_one_that_did_not_has_none(tmp_path: Path) -> None:

    run = tmp_path / "runs" / "T"
    (run / "hypotheses").mkdir(parents=True)
    (run / "hypotheses" / "findings.jsonl").write_text("")
    project = Project(tmp_path / "project", "local", "test", tmp_path / "toolchain")
    binding = report.AuditBinding(upstream="local", solution_module="S", theorem="T")
    arm = report.AgentArm(name="codex", step="statement", path="statement/prove/agent-codex", targets=[],
                          direction="prove")

    def replay(ran: set[str], arms: list[report.AgentArm]) -> list[str]:
        return [f.reason for f in audit_replay._replay_goal_arms(
            tmp_path / "runs", run, "T", arms, _agent_cfg(), project, Lean.__new__(Lean), tmp_path,
            binding=binding, spelling=None, declarations=(), ran=ran)]  # type: ignore[arg-type]

    # Without obligations.jsonl a forged findings.jsonl would read on its own: the missing record fails.
    assert replay({"obligations"}, []) == ["the step ran, but obligations.jsonl is missing"]
    assert replay(set(), [arm]) == ["prove agent arms are recorded, but the step did not run"]


def test_forbidden_for_allows_shared_challenge_and_solution_module() -> None:
    separate = published.Declaration(upstream="u", solution_module="S", theorem="T", challenge_modules=("C",),
                                     comparator_configs=("C.json",))
    shared = published.Declaration(upstream="u", solution_module="M", theorem="T", challenge_modules=("M",),
                                   comparator_configs=())
    assert subject.forbidden_for(separate) == ("S",)
    assert subject.forbidden_for(shared) == ()


def test_referenced_foreign_axioms_subject_records_axioms_and_forwards_them(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    project, proved, ref, proof_inputs = _binding(tmp_path)
    foreign_subject = proved.model_copy(update={
        "kind": "open", "axioms": ("Ext.ax", "propext"), "foreign_axioms": ("Ext.ax",)})
    fake = _Fake(monkeypatch)
    out = tmp_path / "runs" / "T"
    cfg = AuditConfig(audit=AuditTable(tier="full", steps=report.STEPS), edits=(_recipe(tmp_path, "T"),),
                      search=SearchTable(heartbeats=1000, random_arm=False, strong_steps=True, batch=2, stall_after=4))
    record = subject.run_proved(project, foreign_subject, ref, _claims(), cfg, out,
                                subject.Controls(60, 3, 5, 2, 17), _info(), proof_inputs=proof_inputs)
    assert record.foreign_axioms == ("Ext.ax",)
    assert fake.prove_foreign_axioms == {("local", "S", "T"): ("Ext.ax",)}
    assert isinstance(fake.separate_permitted_axioms, tuple) and "Ext.ax" in fake.separate_permitted_axioms
