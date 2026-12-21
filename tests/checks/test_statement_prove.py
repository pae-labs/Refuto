import json
from pathlib import Path
from unittest.mock import MagicMock

import pytest

from conftest import FIXTURES
from refuto.checks import statement_prove
from refuto.checks.dispatch import Binders, ClaimRecord, OracleRecord
from refuto.kernel import targets
from refuto.kernel.lean import LeanResult, Upstream
from refuto.kernel.project import Project
from refuto.release.bindings import Reference, References
from refuto.release.published import Declaration

PUBLISHED = "Refuto.Fuzz.WholeFixture.published"


def job(claim: str = "right_reading") -> statement_prove.Job:
    return statement_prove.Job(oracle="fixtures/WholeStatement.lean", path=FIXTURES / "WholeStatement.lean", claim=claim,
                      upstream="openai-math", solution_module="Solution.Main", theorem=PUBLISHED,
                      challenge_modules=("Mathlib.Data.Nat.Basic",))


def test_imports_replace_the_challenge_by_the_solution() -> None:
    assert statement_prove.imports_with_solution(["Challenge.A", "Mathlib", "Challenge.B"], ("Challenge.A",), "Solution.A") == [
        *statement_prove.TACTIC_IMPORTS, "Solution.A", "Mathlib", "Challenge.B"]
    # Another challenge module the reference imports is replaced by its own solution module.
    assert statement_prove.imports_with_solution(["Challenge.A", "Mathlib", "Challenge.B"], ("Challenge.A",),
                                                 "Solution.A", {"Challenge.B": "Solution.B"}) == [
        *statement_prove.TACTIC_IMPORTS, "Solution.A", "Mathlib", "Solution.B"]
    with pytest.raises(ValueError, match="imports none of the challenges"):
        statement_prove.imports_with_solution(["Mathlib"], ("Challenge.A",), "Solution.A")


@pytest.mark.parametrize("imports", [(), ("Aesop",), ("Mathlib.Tactic.Tauto",), statement_prove.TACTIC_IMPORTS])
@pytest.mark.parametrize("foreign", [(), ("Extra.ax",)])
def test_statement_jobs_use_only_available_tactics(imports: tuple[str, ...], foreign: tuple[str, ...]) -> None:
    claim = job().model_copy(update={"tactic_imports": imports, "foreign_axioms": foreign})
    ts = targets.oracle(claim.path)
    text = statement_prove.render(ts, claim)
    proof = statement_prove.proof_job(ts, claim)
    assert proof.imports == ("Lean", *imports, "Solution.Main")
    assert statement_prove.file_imports(claim) == [*imports, "Solution.Main"]
    chain = "\n".join(proof.fixed_chain(100))
    for module, tactic in (("Mathlib.Tactic.Tauto", "tauto"), ("Aesop", "aesop")):
        assert (f"import {module}\n" in text) == (module in imports)
        assert (f"; {tactic})" in text) == (module in imports)
        assert (f"; {tactic})" in chain) == (module in imports)
    assert "simp_all" in text and "simp_all" in chain


def test_render_states_the_reading_and_reports_axioms_and_use() -> None:
    ts = targets.oracle(FIXTURES / "WholeStatement.lean")
    text = statement_prove.render(ts, job())
    name = f"Refuto.Fuzz.WholeFixture.right_reading{statement_prove.PROVED_SUFFIX}"
    assert "import Solution.Main\n" in text and "import Mathlib.Data.Nat.Basic\n" not in text
    assert f"theorem right_reading{statement_prove.PROVED_SUFFIX} : reading_of% (@right_reading) (@{PUBLISHED}) := by\n" in text
    assert f"#print axioms {name}\n" in text and f"#fuzz_uses {name} {PUBLISHED}\n" in text
    assert text.count("fuzz_step") >= len(statement_prove.steps(PUBLISHED))
    assert all(PUBLISHED in step for step in statement_prove.steps(PUBLISHED))
    assert text.rstrip().endswith("}\"")  # the kernel query is the last command


def test_uses_needs_exactly_one_record() -> None:
    assert statement_prove.uses_of("noise\nrefuto.uses\tA.p\ttrue\n", "A.p") is True
    assert statement_prove.uses_of("refuto.uses\tA.p\tfalse", "A.p") is False
    assert statement_prove.uses_of("refuto.uses\tB.p\ttrue", "A.p") is None
    assert statement_prove.uses_of("refuto.uses\tA.p\ttrue\nrefuto.uses\tA.p\ttrue", "A.p") is None


def test_unbuilt_release_imports_are_found(tmp_path: Path) -> None:
    up = Upstream("example", tmp_path, "release", ".")
    (up.host_dir / "Solution").mkdir(parents=True)
    (up.host_dir / "Solution" / "Main.lean").write_text("")
    (up.host_dir / "Challenge").mkdir()
    (up.host_dir / "Challenge" / "A.lean").write_text("")
    lib = up.host_dir / ".lake" / "build" / "lib" / "lean" / "Solution"
    lib.mkdir(parents=True)
    (lib / "Main.olean").write_text("")
    assert statement_prove.unbuilt_imports(up, ["Mathlib", "Solution.Main", "Challenge.A"]) == ["Challenge.A"]


def test_build_output_that_lake_does_not_find_current_is_not_tried(tmp_path: Path) -> None:
    up = Upstream("example", tmp_path, "release", ".")
    (up.host_dir / "Solution").mkdir(parents=True)
    (up.host_dir / "Solution" / "Main.lean").write_text("")
    lib = up.host_dir / ".lake" / "build" / "lib" / "lean" / "Solution"
    lib.mkdir(parents=True)
    (lib / "Main.olean").write_text("")
    lean = MagicMock(up=up)
    record = statement_prove.attempt(job(), lean, tmp_path / "out", "claims/0001", {"Solution.Main": False})
    assert record.outcome == "not-tried"
    assert record.detail == "build output not current for the checkout: Solution.Main"
    lean.run.assert_not_called()


def test_other_challenges_have_the_one_solution_published_against_them() -> None:
    def decl(solution: str, *challenges: str, upstream: str = "u") -> Declaration:
        return Declaration(upstream=upstream, solution_module=solution, theorem="T", challenge_modules=challenges,
                           comparator_configs=("c.json",))
    solutions = statement_prove.solutions_of(
        [decl("S.A", "C.A"), decl("S.B", "C.B"), decl("S.B2", "C.B"), decl("S.D", "C.D", upstream="other")], "u")
    assert solutions == {"C.A": "S.A"}  # C.B has two solution modules; C.D is another release's
    assert statement_prove.other_challenges(["C.A", "C.B", "Mathlib"], ("C.B",), solutions) == (("C.A", "S.A"),)
    assert statement_prove.other_challenges(["C.A"], ("C.A",), solutions) == ()


@pytest.mark.parametrize("built", [False, True])
def test_run_project_checks_the_selected_binding_in_its_lake_source_root(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, built: bool,
) -> None:
    root = tmp_path / "project"
    root.mkdir()
    project = Project(root, "proj", "toolchain", tmp_path / "toolchain")
    original = job()
    declaration = Declaration(upstream=project.label, solution_module=original.solution_module, theorem=original.theorem,
                              challenge_modules=original.challenge_modules, comparator_configs=("fixture.json",))
    oracle = tmp_path / "Reference.lean"
    oracle.write_text("\n".join(line for line in original.path.read_text().splitlines()
                                if not line.startswith("-- fuzz-upstream:")) + "\n")
    ref = Reference(upstream=project.label, solution_module=original.solution_module, theorem=original.theorem,
                    oracle=Path(oracle.name), claims=(original.claim,), manuscript_locator="p. 1")
    references = tmp_path / "references.json"
    first = ref.model_copy(update={"solution_module": "First"})
    references.write_text(References(references=[first, ref]).model_dump_json())
    shapes = tmp_path / "shapes.json"
    empty = Binders(binders=[], instantiable=False)
    shape = OracleRecord(oracle=oracle.name, upstream=project.label, declarations=[original.theorem], unknown=[],
                         claims=[ClaimRecord(claim=original.claim, shape="whole-statement", statement_of=original.theorem,
                                             signature=empty, reading=empty)])
    shapes.write_text(f"[{shape.model_dump_json()}]")
    monkeypatch.setattr(statement_prove.Lean, "_timed", lambda *a, **kw: LeanResult(
        "/work/project/vendor/pkg/custom-build/lib/lean", 0, 0))
    monkeypatch.setattr(statement_prove.Lean, "source_roots", lambda *a, **kw: [root / "vendor" / "pkg" / "src"])
    monkeypatch.setattr(statement_prove.Lean, "build_current", lambda *a: False)
    monkeypatch.setattr(statement_prove.Lean, "run",
                        lambda *a, **kw: pytest.fail("unbuilt or stale solution should not run Lean"))
    solution = root / "vendor" / "pkg" / "src" / "Solution"
    solution.mkdir(parents=True)
    (solution / "Main.lean").touch()
    if built:
        artifacts = root / "vendor" / "pkg" / "custom-build" / "lib" / "lean" / "Solution"
        artifacts.mkdir(parents=True)
        (artifacts / "Main.olean").touch()
    out = tmp_path / "out"
    statement_prove.run_project(references, shapes, out, 1, project=project,
                                declarations=[declaration.model_copy(update={"solution_module": "First"}), declaration],
                                only=[ref.key()])
    proved = statement_prove.ProvedReport.model_validate_json((out / "proved.json").read_text())
    [record] = proved.records
    assert (record.upstream, record.claim, record.outcome) == ("proj", original.claim, "not-tried")
    assert record.solution_module == "Solution.Main"
    if built:
        assert record.detail == "build output not current for the checkout: Solution.Main"
        assert proved.build_checks == [statement_prove.BuildCheck(
            upstream="proj", module="Solution.Main", current=False, log="builds/lake-no-build.Solution.Main.log")]
    else:
        assert record.detail == "no build output for Solution.Main"
        assert proved.build_checks == []


def test_agent_mode_records_the_arms_proofs_and_leaves_the_rest_undetermined(
        tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    from refuto.kernel.proof import GoalProof, HostGoal

    jobs = [statement_prove.Job(oracle="R.lean", path=tmp_path / "R.lean", claim=claim, upstream="u",
                                solution_module="S", theorem="T", challenge_modules=("C",))
            for claim in ("built", "unbuilt", "open")]

    def not_tried(job: statement_prove.Job, *_: object) -> statement_prove.ProvedRecord | None:
        if job.claim != "unbuilt":
            return None
        return statement_prove.ProvedRecord(oracle=job.oracle, claim=job.claim, upstream="u", solution_module="S",
                                            theorem="T", outcome="not-tried", detail="no build output",
                                            uses_theorem=None, certificate=None, seconds=None)

    monkeypatch.setattr(statement_prove, "_not_tried", not_tried)
    monkeypatch.setattr(statement_prove, "goal", lambda job, label: HostGoal(
        kind="prove", target=f"R/{job.claim}", upstream="u", imports=("Lean",), preamble="", expected="True"))
    given: list[str] = []

    def agents(goals: list[HostGoal], out: Path) -> dict[str, GoalProof]:
        given.extend(goal.id for goal in goals)
        return {"R/built": GoalProof(by="claude", certificate="agent-claude/session-0001/accepted/p.json", axioms=())}

    records = statement_prove._agent_records(jobs, {"u": None}, tmp_path, {"u": {}}, None, agents, "u")  # type: ignore[dict-item, arg-type]
    # A claim without current build output is not a goal; one no arm proved has no verdict.
    assert given == ["R/built", "R/open"]
    assert [(r.claim, r.outcome, r.by, r.certificate, r.detail) for r in records] == [
        ("built", "proved", "claude", "agent-claude/session-0001/accepted/p.json", "none"),
        ("unbuilt", "not-tried", None, None, "no build output"),
        ("open", "undetermined", None, None, "no agent arm proved it")]
    assert json.loads((tmp_path / "claims/0001/record.json").read_text())["by"] == "claude"


def test_foreign_axioms_render_and_proof_job_use_entailment_without_theorem_evidence() -> None:
    from refuto.checks.dispatch import Conjunct

    ts = targets.oracle(FIXTURES / "WholeStatement.lean")
    foreign = job().model_copy(update={
        "foreign_axioms": ("External.axiom_a",),
        "conjunct": Conjunct(path=[2, 1], statement="True"),
    })
    text = statement_prove.render(ts, foreign)
    name = f"Refuto.Fuzz.WholeFixture.right_reading{statement_prove.PROVED_SUFFIX}"
    assert f"theorem right_reading{statement_prove.PROVED_SUFFIX} : entailment_of% (@right_reading) (@{PUBLISHED}) := by\n" in text
    assert f"#print axioms {name}\n" in text
    assert "#fuzz_uses" not in text
    assert statement_prove.PROJECTED_EVIDENCE not in text
    built = statement_prove.proof_job(ts, foreign)
    assert built.designated_evidence is None
    assert built.expected == f"entailment_of% (@right_reading) (@{PUBLISHED})"
    assert statement_prove.PROJECTED_EVIDENCE not in built.preamble
