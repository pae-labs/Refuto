import json
import shutil
import time
from dataclasses import replace
from pathlib import Path
from types import SimpleNamespace

import pytest

from conftest import fixture_project, FIXTURES, STAGE0_ELAN, built_fixture, lake_build
from refuto.kernel import render
from refuto.kernel.lean import Lean, LeanInvocationError, LeanResult
from refuto.kernel.project import Project, ProjectRef, open_project
from refuto.kernel.proof import GOAL_STATEMENT, ProofWork, ReplayResult
from refuto.kernel.targets import Signature, Target, TargetSet
from refuto.search.agent import session, stage
from refuto.search.agent.adapters import AdapterResult, AgentConfig, Audit, Usage
from refuto.search.agent.session import AgentTarget, Outcome, SessionRecord, SessionState
from refuto.search.seen import CompletedProofRecord


def _fixture(*names: str) -> TargetSet:
    targets = [Target(name, f"Claim.{name}", name) for name in names]
    return TargetSet("fixture", "openai-math", [], {t.block: "" for t in targets}, targets)


def test_shared_block_view_is_refused_unless_kept() -> None:
    claims = [Target(name, f"Ref.{name}", "ref") for name in ("one", "two")]
    ts = TargetSet("R", "openai-math", ["Mathlib"], {"ref": "theorem one : True := sorry", "other": ""}, claims)
    with pytest.raises(ValueError, match="target-scoped"):
        stage.target_view(ts, "one", shared_blocks=False)
    view = stage.target_view(ts, "one", shared_blocks=True)
    assert view.targets == [claims[0]]
    assert view.blocks == {"ref": "theorem one : True := sorry"}


def _stub(monkeypatch: pytest.MonkeyPatch, sign: set[str] | None = None, *, lean_statements: bool = False) -> None:
    """Stub Lean, the signature and definitions passes; the statement pass too, unless `lean_statements` keeps the
    real one."""
    monkeypatch.setattr(stage, "wait_for_login", lambda _: None)
    monkeypatch.setattr(stage, "Lean", lambda *_: object())
    monkeypatch.setattr(stage, "definitions", lambda view, *_: {t.const: (f"def of {t.id}",) for t in view.targets})
    monkeypatch.setattr(stage.loop, "signatures",
                        lambda view, *_: {t.const: Signature(universes=0, binders=())
                                          for t in view.targets if sign is None or t.id in sign})
    if not lean_statements:
        monkeypatch.setattr(stage, "statements", lambda view, *_: {t.const: "False" for t in view.targets})


def _adapter(usage: Usage | None) -> AdapterResult:
    return AdapterResult(version="1", exit_status=0, transcript="t.jsonl", expired=False, stopped=False,
                         audit=Audit(terminal=True, usage=usage))


def test_pool_keeps_target_order_and_numbers_sessions_by_it(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    ts = _fixture("first", "missing", "second", "third")
    _stub(monkeypatch, {"first", "second", "third"})
    delays = {"first": 0.3, "second": 0.1, "third": 0.0}
    paths: dict[str, str] = {}

    def finish(job: AgentTarget, _config: AgentConfig, output: Path) -> SessionRecord:
        target, = job.targets.targets
        time.sleep(delays[target.id])
        paths[target.id] = output.name
        return SessionRecord(target=target.id, state=SessionState(), outcome="no-finding", seconds=0)

    monkeypatch.setattr(stage, "run_session", finish)
    out = tmp_path / "agent-codex"
    summary = stage.run_stage(ts, AgentConfig(adapter="codex"), out,
                              package=object(), shared_blocks=False, jobs=2)  # type: ignore[arg-type]
    assert [s.target for s in summary.sessions] == ["first", "second", "third"]
    assert paths == {"first": "session-0001", "second": "session-0002", "third": "session-0003"}
    assert summary.not_attempted == ("missing",)
    assert summary.certified == ()
    run = stage.AgentRun.model_validate_json((out / "agent.json").read_text())
    assert run.jobs == 2 and run.targets == ("first", "missing", "second", "third")
    assert stage.StageSummary.model_validate_json((out / "summary.json").read_text()) == summary
    assert (out / "replay.tsv").read_text() == ""


@pytest.mark.parametrize(("second", "worked"), [("no-finding", True), ("no-response", False)])
def test_a_session_without_a_model_answer_is_run_once_more_and_is_no_attempt(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, second: Outcome, worked: bool,
) -> None:
    _stub(monkeypatch)
    outcomes: list[Outcome] = ["no-response", second]

    def finish(job: AgentTarget, _config: AgentConfig, output: Path) -> SessionRecord:
        output.mkdir()
        (output / "try").write_text(str(len(outcomes)))
        return SessionRecord(target="a", state=SessionState(), outcome=outcomes.pop(0), seconds=0)

    monkeypatch.setattr(stage, "run_session", finish)
    out = tmp_path / "arm"
    summary = stage.run_stage(_fixture("a"), AgentConfig(adapter="codex"), out,
                              package=object(), shared_blocks=False)  # type: ignore[arg-type]
    assert [session.outcome for session in summary.sessions] == [second] and summary.worked() is worked
    assert (out / "no-response-0001" / "try").read_text() == "2" and (out / "session-0001" / "try").read_text() == "1"


def test_a_stage_copies_the_earlier_runs_session_and_replays_its_certificate_again(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    _stub(monkeypatch)
    ts, config = _fixture("kept", "new"), AgentConfig(adapter="codex")
    ran: list[str] = []
    replayed: list[Path] = []

    def certify(job: AgentTarget, settings: AgentConfig, output: Path) -> SessionRecord:
        ran.append(f"{output.parent.parent.name}/{job.targets.targets[0].id}")
        record = _certify(job, settings, output)
        session._write(output / "input.json", session._Job(target=job, config=settings, deadline=1.0))
        record = record.model_copy(update={"key": session.session_key("job", job, settings, "cli")})
        session._write(output / "session.json", record)
        return record

    def replay(_job: AgentTarget, _config: AgentConfig, certificate: Path, *_: object) -> ReplayResult:
        replayed.append(certificate)
        return ReplayResult(status="refuted", axioms=())

    monkeypatch.setattr(stage, "run_session", certify)
    monkeypatch.setattr(stage, "_replay", replay)
    monkeypatch.setattr(stage, "_checker", lambda *_: SimpleNamespace(job_key="job"))
    monkeypatch.setattr(stage, "stored_cli", lambda _: SimpleNamespace(sha256="cli"))

    def run(name: str, targets: TargetSet, earlier: str | None = None) -> stage.StageSummary:
        return stage.run_stage(
            targets, config, tmp_path / name / "arm", package=object(), shared_blocks=False,  # type: ignore[arg-type]
            reuse=None if earlier is None else stage.EarlierRun(tmp_path / name, tmp_path / earlier))

    run("first", replace(ts, targets=ts.targets[:1]))
    second = run("second", ts, "first")
    assert ran == ["first/kept", "second/new"]
    assert [s.reused_from for s in second.sessions] == [str(tmp_path / "first/arm/session-0001"), None]
    assert second.certified == ("kept", "new")
    shutil.rmtree(tmp_path / "first")
    assert all(path.is_file() for path in replayed[1:]) and len(replayed) == 3


def test_usage_totals_add_reported_counts_and_keep_cost_only_when_all_report_one(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    ts = _fixture("a", "b", "c")
    _stub(monkeypatch)
    usages = {"a": Usage(input_tokens=10, cached_input_tokens=4, output_tokens=2, cost_usd=0.5),
              "b": Usage(input_tokens=5, output_tokens=1, cost_usd=0.25), "c": None}

    def finish(job: AgentTarget, _config: AgentConfig, _output: Path) -> SessionRecord:
        target, = job.targets.targets
        return SessionRecord(target=target.id, state=SessionState(), outcome="no-finding", seconds=0,
                             adapter=_adapter(usages[target.id]))

    monkeypatch.setattr(stage, "run_session", finish)
    config = AgentConfig(adapter="claude-code")
    usage = stage.run_stage(ts, config, tmp_path / "all",
                            package=object(), shared_blocks=False).usage  # type: ignore[arg-type]
    assert usage == stage.UsageTotals(sessions_reporting=2, input_tokens=15, cached_input_tokens=4, output_tokens=3,
                                      cost_usd=0.75)
    usages["b"] = Usage(input_tokens=5, output_tokens=1)
    usage = stage.run_stage(ts, config, tmp_path / "partial",
                            package=object(), shared_blocks=False).usage  # type: ignore[arg-type]
    assert usage.sessions_reporting == 2 and usage.cost_usd is None


def test_only_a_replayed_certificate_counts(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    ts = _fixture("kept", "lost")
    _stub(monkeypatch)

    def replay(job: AgentTarget, *_: object) -> ReplayResult:
        if job.targets.targets[0].id == "kept":
            return ReplayResult(status="refuted", axioms=("Quot.sound", "propext"))  # traversal order
        return ReplayResult(status="rejected", detail="not a proof")

    monkeypatch.setattr(stage, "run_session", _certify)
    monkeypatch.setattr(stage, "_replay", replay)
    out = tmp_path / "agent"
    summary = stage.run_stage(ts, AgentConfig(adapter="codex"), out,
                              package=object(), shared_blocks=False)  # type: ignore[arg-type]
    assert summary.certified == ("kept",)
    assert summary.certificates == ("session-0001/accepted/certificates/kept-0.json",)
    # A refuted row records the replay's axiom report as recheck.tsv writes it, in `#print axioms` order.
    assert (out / "replay.tsv").read_text().splitlines() == [
        "kept\trefuted\tsession-0001/accepted/certificates/kept-0.json\tpropext Quot.sound",
        "lost\trejected\tsession-0002/accepted/certificates/lost-0.json",
    ]
    assert stage.read_replay(out / "replay.tsv") == [
        stage.ReplayRow(target="kept", status="refuted", certificate="session-0001/accepted/certificates/kept-0.json",
                        axioms=("propext", "Quot.sound")),
        stage.ReplayRow(target="lost", status="rejected", certificate="session-0002/accepted/certificates/lost-0.json"),
    ]


@pytest.mark.parametrize(("text", "axioms"), [
    ("t\trefuted\tc.json\tnone\n", ()),
    ("t\trefuted\tc.json\n", None),  # an archived run records no axioms
])
def test_replay_rows_read_recorded_or_archived_axioms(tmp_path: Path, text: str,
                                                      axioms: tuple[str, ...] | None) -> None:
    (tmp_path / "replay.tsv").write_text(text)
    [row] = stage.read_replay(tmp_path / "replay.tsv")
    assert row.axioms == axioms and row.line() == text


@pytest.mark.parametrize("text", [
    "t\trefuted\n",
    "t\trejected\tc.json\tnone\n",
    "t\trefuted\tc.json\t\n",
    "t\trefuted\tc.json\tpropext  Quot.sound\n",
    "t\trefuted\tc.json\tnone propext\n",
    "t\trefuted\tc.json\tnone\nu\trefuted\td.json\n",
    "t\trefuted\tc.json\tQuot.sound propext\n",
    "t\tdone\tc.json\n",
])
def test_a_malformed_replay_row_is_refused(tmp_path: Path, text: str) -> None:
    (tmp_path / "replay.tsv").write_text(text)
    with pytest.raises(ValueError):
        stage.read_replay(tmp_path / "replay.tsv")



def _certify(job: AgentTarget, _config: AgentConfig, output: Path, rows: int = 1) -> SessionRecord:
    """A certified session whose ledger holds `rows` accepted refutations of its target."""
    target, = job.targets.targets
    accepted = output / "accepted"
    (accepted / "certificates").mkdir(parents=True)
    lines = []
    for n in range(rows):
        (accepted / "certificates" / f"{target.id}-{n}.json").write_text("{}\n")
        lines.append(CompletedProofRecord(kind="refute", target=target.id, attempt_key=f"{target.id}-{n}",
                                          status="refuted", detail="", certificate=f"certificates/{target.id}-{n}.json",
                                          axioms=(), work=ProofWork()).model_dump_json() + "\n")
    (accepted / "seen.jsonl").write_text("".join(lines))
    return SessionRecord(target=target.id, state=SessionState(certified=True), outcome="certified", seconds=0)


def test_sessions_and_the_replay_checker_get_the_search_overlay(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    ts = _fixture("only")
    _stub(monkeypatch)
    overlay = tmp_path / "overlay"
    sessions: list[Path | None] = []
    checkers: list[Path | None] = []

    def finish(job: AgentTarget, config: AgentConfig, output: Path) -> SessionRecord:
        sessions.append(job.overlay)
        return _certify(job, config, output)

    class Checker:
        def __init__(self, *_: object, overlay: Path | None, **__: object) -> None:
            checkers.append(overlay)

        def replay(self, *_: object) -> ReplayResult:
            return ReplayResult(status="refuted")

    monkeypatch.setattr(stage, "run_session", finish)
    monkeypatch.setattr(stage, "ProofChecker", Checker)
    monkeypatch.setattr(stage.ProofArtifact, "model_validate_json", lambda *_: None)
    summary = stage.run_stage(ts, AgentConfig(adapter="codex"), tmp_path / "agent",
                              package=object(),  # type: ignore[arg-type]
                              overlay=overlay, shared_blocks=False)
    assert sessions == [overlay] and checkers == [overlay]
    assert summary.certified == ("only",)


def test_a_failed_session_stops_queued_sessions(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    ts = _fixture("first", "second", "third")
    _stub(monkeypatch)
    started: list[str] = []

    def finish(job: AgentTarget, _config: AgentConfig, _output: Path) -> SessionRecord:
        target, = job.targets.targets
        started.append(target.id)
        if target.id == "first":
            raise RuntimeError("proof service failed")
        time.sleep(0.3)
        return SessionRecord(target=target.id, state=SessionState(), outcome="no-finding", seconds=0)

    monkeypatch.setattr(stage, "run_session", finish)
    with pytest.raises(RuntimeError, match="proof service failed"):
        stage.run_stage(ts, AgentConfig(adapter="codex"), tmp_path / "agent",
                        package=object(), shared_blocks=False, jobs=2)  # type: ignore[arg-type]
    assert "third" not in started


@pytest.mark.parametrize("rows", [0, 2])
def test_a_certified_session_needs_exactly_one_accepted_certificate(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, rows: int,
) -> None:
    ts = _fixture("only")
    _stub(monkeypatch)
    monkeypatch.setattr(stage, "run_session",
                        lambda job, config, output: _certify(job, config, output, rows))
    with pytest.raises(RuntimeError, match="exactly one accepted certificate"):
        stage.run_stage(ts, AgentConfig(adapter="codex"), tmp_path / "agent",
                        package=object(), shared_blocks=False)  # type: ignore[arg-type]


class _StatementRunner:
    """A Lean runner that answers the statement pass with `output` and records the file it was given."""

    def __init__(self, output: str, returncode: int = 0) -> None:
        self.output = output
        self.returncode = returncode
        self.texts: list[str] = []

    def run(self, job: Path, text: str, overlay: Path | None = None, timeout: float = 30) -> LeanResult:
        self.texts.append(text)
        return LeanResult(self.output, self.returncode, 0.1)


def _statement_stage(tmp_path: Path, monkeypatch: pytest.MonkeyPatch, ts: TargetSet,
                     runner: _StatementRunner, sign: set[str] | None = None) -> dict[str, str | None]:
    """Run a stage whose signatures are stubbed and whose statement pass reads `runner`; each session's statement."""
    _stub(monkeypatch, sign, lean_statements=True)
    monkeypatch.setattr(stage, "Lean", lambda *_: runner)
    jobs: dict[str, str | None] = {}

    def finish(job: AgentTarget, _config: AgentConfig, _output: Path) -> SessionRecord:
        target, = job.targets.targets
        jobs[target.id] = job.statement
        assert job.definitions == (f"def of {target.id}",)
        return SessionRecord(target=target.id, state=SessionState(), outcome="no-finding", seconds=0)

    monkeypatch.setattr(stage, "run_session", finish)
    stage.run_stage(ts, AgentConfig(adapter="codex"), tmp_path / "agent",
                    package=object(), shared_blocks=False)  # type: ignore[arg-type]
    return jobs


def _statement_output(*records: tuple[str, str]) -> str:
    lines = [f"refuto.statement\t{json.dumps({'const': c, 'type': t}, ensure_ascii=False)}\n" for c, t in records]
    return f"unrelated\n{''.join(lines)}error: unknown\n{render.STATEMENTS_END}\n"


def _definitions_output(const: str, *definitions: str) -> str:
    return f"refuto.definitions.of\t{json.dumps({'const': const, 'definitions': definitions})}\n"


def test_definitions_pass_reads_every_target_and_refuses_a_missing_record(tmp_path: Path) -> None:
    ts = _fixture("a", "b")
    end = f"{render.STATEMENTS_END}\n"
    runner = _StatementRunner(_definitions_output("Claim.a", "def P : Prop :=\nTrue") + _definitions_output("Claim.b") + end)
    assert stage.definitions(ts, runner, tmp_path) == {"Claim.a": ("def P : Prop :=\nTrue",), "Claim.b": ()}
    with pytest.raises(RuntimeError, match="b: Lean did not print the definitions"):
        stage.definitions(ts, _StatementRunner(_definitions_output("Claim.a") + end), tmp_path / "missing")
    with pytest.raises(LeanInvocationError, match="definitions pass was stopped"):
        stage.definitions(ts, _StatementRunner("", 124), tmp_path / "stopped")


def test_definitions_pass_reads_a_closure_of_thousands_of_lines(tmp_path: Path) -> None:
    # Lean prints the whole closure as one record line, its line breaks escaped: its size alone does not lose it.
    closure = tuple(f"def D{k} : ℕ → ℕ :=\nfun n =>\n  have a := D{k - 1} (n + {k});\n  a * a + {k}"
                    for k in range(3000))
    record = json.dumps({"const": "Claim.a", "definitions": closure}, ensure_ascii=False)
    output = f"/job/Batch.lean:9:8: warning: declaration uses `sorry`\nrefuto.definitions.of\t{record}\n"
    assert sum(text.count("\n") + 1 for text in closure) == 12000
    found = stage.definitions(_fixture("a"), _StatementRunner(output + f"{render.STATEMENTS_END}\n"), tmp_path)
    assert found == {"Claim.a": closure}


def test_sessions_of_imported_declarations_get_the_statement_lean_prints(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    ts = _fixture("shown", "unsigned", "written")
    ts.targets[0] = Target("shown", "Claim.shown", "shown", spelling="Claim.«shown»")
    ts.blocks["written"] = "theorem Claim.written : False := sorry"
    runner = _StatementRunner(_statement_output(("Claim.shown", "∀ (n : Nat), n = 0")))
    jobs = _statement_stage(tmp_path, monkeypatch, ts, runner, sign={"shown", "written"})
    assert jobs == {"shown": "∀ (n : Nat), n = 0", "written": None}
    text, = runner.texts
    assert text.endswith("#fuzz_statement Claim.«shown»\n#fuzz_statements_end\n")


def test_a_signed_imported_declaration_without_a_statement_stops_the_stage(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    runner = _StatementRunner(_statement_output(("Claim.a", "False")))
    with pytest.raises(RuntimeError, match="b: no statement"):
        _statement_stage(tmp_path, monkeypatch, _fixture("a", "b"), runner)


def test_declarations_in_their_own_blocks_need_no_statement_pass(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    ts = _fixture("a", "b")
    ts.blocks.update(a="theorem Claim.a : False := sorry", b="theorem Claim.b : False := sorry")
    runner = _StatementRunner("")
    assert _statement_stage(tmp_path, monkeypatch, ts, runner) == {"a": None, "b": None}
    assert runner.texts == []


def test_a_stopped_statement_pass_is_not_a_missing_statement(tmp_path: Path) -> None:
    with pytest.raises(LeanInvocationError, match="statement pass was stopped"):
        stage.statements(_fixture("a"), _StatementRunner("", 124), tmp_path)


def test_a_project_reference_must_open_the_stage_package(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    package = Project(tmp_path / "root", "proj", "v", tmp_path / "toolchain")
    other = Project(tmp_path / "other", "proj", "v", tmp_path / "toolchain")
    ref = ProjectRef(root=tmp_path / "root", label="proj", elan=tmp_path / "elan")
    monkeypatch.setattr(ProjectRef, "open", lambda self: package)
    _stub(monkeypatch)
    sessions: list[ProjectRef | None] = []

    def finish(job: AgentTarget, _config: AgentConfig, _output: Path) -> SessionRecord:
        sessions.append(job.project)
        return SessionRecord(target=job.targets.targets[0].id, state=SessionState(), outcome="no-finding", seconds=0)

    monkeypatch.setattr(stage, "run_session", finish)
    with pytest.raises(ValueError, match="does not open"):
        stage.run_stage(_fixture("a"), AgentConfig(adapter="codex"), tmp_path / "wrong",
                        package=other, project=ref, shared_blocks=False)
    stage.run_stage(_fixture("a"), AgentConfig(adapter="codex"), tmp_path / "right",
                    package=package, project=ref, shared_blocks=False)
    assert sessions == [ref]
    assert stage.AgentRun.model_validate_json((tmp_path / "right" / "agent.json").read_text()).project == ref


@pytest.mark.lean
def test_statement_pass_prints_the_type_of_a_project_declaration(tmp_path: Path) -> None:
    project = open_project(built_fixture(tmp_path), "proj", elan=STAGE0_ELAN)
    ts = TargetSet("proj", "proj", ["Fixture.Challenge"], {"open": ""},
                   [Target("proj/false_claim", "Fixture.false_claim", "open"),
                    Target("proj/ℕ", "ℕ", "open", spelling="«ℕ»"),
                    Target("proj/missing", "Fixture.missing", "open")])
    found = stage.statements(ts, Lean(project, tmp_path / "cache"), tmp_path / "run")
    assert found == {"Fixture.false_claim": "∀ (n : Nat), n = 0", "ℕ": "∀ (n : Nat), True → n = 0"}


DEFINITIONS_MODULE: str = """
namespace Fixture.Defs
/-- SECRET comment -/
def double : Nat → Nat
  | 0 => 0
  | n + 1 => double n + 2  -- SECRET
structure Even where
  val : Nat
  even : ∃ k, val = double k
theorem secretLemma : double 1 = 2 := rfl
def two : Even := ⟨2, 1, secretLemma.symm⟩
def unrelated : Nat := 5
end Fixture.Defs
"""


@pytest.mark.lean
def test_definitions_pass_prints_the_projects_own_definitions_without_comments_or_proofs(tmp_path: Path) -> None:
    root = tmp_path / "project"
    shutil.copytree(FIXTURES / "project", root)
    (root / "Fixture" / "Defs.lean").write_text(DEFINITIONS_MODULE)
    lake_build(root, "Fixture.Defs")
    block = """
def here (e : Fixture.Defs.Even) : Prop := e.val = Fixture.Defs.double 1
theorem claim : here Fixture.Defs.two ∧ (1 : Nat) ≤ 2 := sorry
"""
    ts = TargetSet("proj", "proj", ["Fixture.Defs"], {"ref": block}, [Target("proj/claim", "claim", "ref")])
    found = stage.definitions(ts, Lean(open_project(root, "proj", elan=STAGE0_ELAN), tmp_path / "cache"), tmp_path / "run")
    texts = found["claim"]
    # Each definition comes after the ones it uses; core's, the block's own and unused ones are left out.
    assert [text.split(" : ")[0] for text in texts] == [
        "def Fixture.Defs.double", "structure Fixture.Defs.Even", "def Fixture.Defs.two"]
    assert "+ 2" in texts[0] and "brecOn" not in texts[0]
    assert "val := 2" in texts[2] and ".symm" not in texts[2]
    assert not any("SECRET" in text or "secretLemma" in text for text in texts)


# Lean cannot generate the unfolding equation of `choice` (a structural recursion by a dependent `match`
# under a tactic-mode `have`), as for `OAI.EditApproximation.triangularChoiceWithWork` (#226).
FAILING_EQUATION_MODULE: str = """
namespace Fixture.Eqn
def mass : Nat → Nat
  | 0 => 0
  | k + 1 => mass k + (k + 1)

def choice (K : Nat) : Fin (mass K) → Fin K × Nat := by
  have succ (K : Nat) : mass (K + 1) = mass K + (K + 1) := rfl
  exact fun integer => match K, integer with
    | 0, integer => Fin.elim0 integer
    | K + 1, integer =>
      if h : integer.val < mass K then
        let chosen := choice K ⟨integer.val, h⟩
        (chosen.1.castSucc, chosen.2 + 1)
      else (⟨K, by have := integer.isLt; simp only [succ] at this; omega⟩, 0)
end Fixture.Eqn
"""


@pytest.mark.lean
def test_a_recursive_definition_without_an_equation_prints_its_body(tmp_path: Path) -> None:
    root = tmp_path / "project"
    shutil.copytree(FIXTURES / "project", root)
    (root / "Fixture" / "Eqn.lean").write_text(FAILING_EQUATION_MODULE)
    lake_build(root, "Fixture.Eqn")
    block = "theorem claim : ∀ K i, (Fixture.Eqn.choice K i).2 = 0 := sorry\n"
    ts = TargetSet("proj", "proj", ["Fixture.Eqn"], {"ref": block}, [Target("proj/claim", "claim", "ref")])
    found = stage.definitions(ts, Lean(open_project(root, "proj", elan=STAGE0_ELAN), tmp_path / "cache"), tmp_path / "run")
    mass, choice = found["claim"]
    assert mass.startswith("def Fixture.Eqn.mass : Nat → Nat\nwith equation")
    # The body of the recursion, not only the name of its auxiliary functional.
    assert choice.startswith("def Fixture.Eqn.choice : (K : Nat) → Fin (Fixture.Eqn.mass K) → Fin K × Nat :=\n")
    assert "castSucc" in choice and "choice._f" not in choice


def test_goal_statements_read_one_record_per_goal_and_refuse_a_goal_lean_cannot_state(tmp_path: Path) -> None:
    from refuto.kernel.proof import HostGoal

    goals = [HostGoal(kind="hypotheses", target="T", obligation=key, upstream="openai-math", imports=("Lean",),
                      preamble="", expected="False") for key in ("a", "b")]
    stated = _statement_output((GOAL_STATEMENT, "False"))
    runner = _StatementRunner(_definitions_output(GOAL_STATEMENT, "def P : Prop :=\nFalse") + stated)
    text = stage.GoalText(statement="False", definitions=("def P : Prop :=\nFalse",))
    assert stage.goal_statements(goals, runner, tmp_path) == {"a": text, "b": text}
    assert [text for text in runner.texts] == [
        f"\n{render.STATEMENT.read_text()}{render.DEFINITIONS.read_text()}\n"
        f"def _root_.{GOAL_STATEMENT} : False := sorry\n"
        f"#fuzz_statement _root_.{GOAL_STATEMENT}\n#fuzz_definitions _root_.{GOAL_STATEMENT}\n"
        "#fuzz_statements_end\n"] * 2
    with pytest.raises(RuntimeError, match="a: Lean did not print the definitions"):
        stage.goal_statements(goals[:1], _StatementRunner(stated), tmp_path / "undefined")
    with pytest.raises(RuntimeError, match="a, b: the goal does not elaborate"):
        stage.goal_statements(goals, _StatementRunner(_statement_output(("Other.goal", "False"))), tmp_path / "unstated")
    with pytest.raises(LeanInvocationError, match="statement pass of a was stopped"):
        stage.goal_statements(goals, _StatementRunner("", 124), tmp_path / "stopped")


@pytest.mark.lean
def test_goal_statement_pass_prints_the_reading_and_the_obligation_elaborated(tmp_path: Path) -> None:
    from refuto.checks import hypotheses, statement_prove
    from refuto.kernel.proof import HostGoal

    body = """
namespace ProofFixture
theorem association : (type_of% @Nat.zero_le) ↔ (0 ≤ (0 : Nat) ∨ True) := sorry
end ProofFixture
"""
    target = Target("fixture/association", "ProofFixture.association", "fixture")
    ts = TargetSet("fixture", "openai-math", ["Fixture.Challenge"], {"fixture": body}, [target])
    reading = HostGoal.of(statement_prove.proof_job(ts, statement_prove.Job(
        oracle="fixture", path=Path("unused"), claim="association", upstream="openai-math",
        solution_module="Init", theorem="Nat.zero_le", challenge_modules=("Fixture.Challenge",))))
    obligation = hypotheses.Obligation(key="never-impossible", theorem="ProofFixture.impossible", kind="never",
                                      subject="impossible", statement="refuto_never% (@ProofFixture.impossible)", tactics=[])
    never = hypotheses.goal("openai-math", [], body + "\nabbrev ProofFixture.impossible : Prop := False\n", obligation)
    found = stage.goal_statements([reading, never], Lean(fixture_project(tmp_path), tmp_path / "cache"), tmp_path / "run")
    assert found == {reading.id: stage.GoalText(statement="0 ≤ 0 ∨ True", definitions=()),
                     never.id: stage.GoalText(statement="¬ProofFixture.impossible", definitions=())}


def test_goal_stage_certifies_only_proofs_that_replay(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    from refuto.kernel.proof import HostGoal, ProofArtifact, ProofExpression
    from refuto.search.agent.session import GoalTarget

    goals = [HostGoal(kind="hypotheses", target="T", obligation=key, upstream="openai-math", imports=("Lean",),
                      preamble="", expected="False") for key in ("a", "b", "c")]

    shown: list[tuple[str, tuple[str, ...]]] = []

    def finish(job: GoalTarget, _config: AgentConfig, output: Path) -> SessionRecord:
        shown.append((job.statement, job.definitions))
        if job.goal.id == "c":
            return SessionRecord(target=job.goal.id, state=SessionState(), outcome="no-finding", seconds=0)
        (output / "accepted" / "certificates").mkdir(parents=True)
        artifact = ProofArtifact(job_key=job.goal.id, proof=ProofExpression(nodes=(("proof",),)))
        (output / "accepted" / "certificates" / "p.json").write_text(artifact.model_dump_json())
        (output / "accepted" / "seen.jsonl").write_text(CompletedProofRecord(
            kind="hypotheses", target="T", attempt_key="x", status="proved", detail="",
            certificate="certificates/p.json", axioms=(), work=ProofWork()).model_dump_json() + "\n")
        return SessionRecord(target=job.goal.id, state=SessionState(certified=True), outcome="certified", seconds=0)

    class Checker:
        def replay(self, artifact: ProofArtifact, work: Path) -> ReplayResult:
            return ReplayResult(status="proved" if artifact.job_key == "a" else "rejected", axioms=("propext",))

    monkeypatch.setattr(stage, "run_session", finish)
    monkeypatch.setattr(stage, "goal_checker", lambda *_: Checker())
    monkeypatch.setattr(stage, "Lean", lambda *_: object())
    monkeypatch.setattr(stage, "goal_statements", lambda goals, *_: {
        g.id: stage.GoalText(statement="False", definitions=("def P",)) for g in goals})
    out = tmp_path / "arm"
    summary = stage.run_goals(goals, AgentConfig(adapter="codex"), out, package=object())  # type: ignore[arg-type]
    assert summary.certified == ("a",) and summary.certificates == ("session-0001/accepted/certificates/p.json",)
    assert summary.worked()
    assert [(r.target, r.status, r.axioms) for r in stage.read_replay(out / stage.REPLAY)] == [
        ("a", "proved", ("propext",)), ("b", "rejected", None)]
    assert json.loads((out / stage.AGENT_RUN).read_text())["targets"] == ["a", "b", "c"]
    assert shown == [("False", ("def P",))] * 3


# --- infrastructure failures (#384) ---------------------------------------------------------------------------------


def _infra(target: str, reason: str = "codex: Selected model is at capacity.") -> SessionRecord:
    return SessionRecord(target=target, state=SessionState(), outcome="infra-error", seconds=0, reason=reason)


def test_an_infra_error_session_is_tried_again_after_a_pause(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    _stub(monkeypatch)
    pauses: list[float] = []
    monkeypatch.setattr(stage, "INFRA_BACKOFF", (1.5, 2.5))
    monkeypatch.setattr(stage.time, "sleep", pauses.append)
    tries: list[SessionRecord] = [_infra("a"), _infra("a"), SessionRecord(
        target="a", state=SessionState(), outcome="no-finding", seconds=0)]

    def finish(job: AgentTarget, _config: AgentConfig, output: Path) -> SessionRecord:
        output.mkdir()
        (output / "try").write_text(str(len(tries)))
        return tries.pop(0)

    monkeypatch.setattr(stage, "run_session", finish)
    out = tmp_path / "arm"
    summary = stage.run_stage(_fixture("a"), AgentConfig(adapter="codex"), out,
                              package=object(), shared_blocks=False)  # type: ignore[arg-type]
    assert [s.outcome for s in summary.sessions] == ["no-finding"] and summary.infra_errors == ()
    assert pauses == [1.5, 2.5]
    assert [(out / name / "try").read_text() for name in ("infra-error-0001-1", "infra-error-0001-2", "session-0001")
            ] == ["3", "2", "1"]


def test_an_infra_error_on_every_try_is_recorded_and_the_other_sessions_go_on(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    _stub(monkeypatch)
    monkeypatch.setattr(stage, "INFRA_BACKOFF", (0.0, 0.0))
    ran: list[str] = []

    def finish(job: AgentTarget, _config: AgentConfig, output: Path) -> SessionRecord:
        target = job.targets.targets[0].id
        ran.append(target)
        output.mkdir()
        if target == "a":
            return _infra("a")
        return SessionRecord(target=target, state=SessionState(), outcome="no-finding", seconds=0)

    monkeypatch.setattr(stage, "run_session", finish)
    out = tmp_path / "arm"
    summary = stage.run_stage(_fixture("a", "b"), AgentConfig(adapter="codex"), out,
                              package=object(), shared_blocks=False, jobs=2)  # type: ignore[arg-type]
    assert sorted(ran) == ["a", "a", "a", "b"]
    assert [(s.target, s.outcome, s.reason) for s in summary.sessions] == [
        ("a", "infra-error", "codex: Selected model is at capacity."), ("b", "no-finding", None)]
    assert summary.infra_errors == ("a",) and summary.worked()
    assert stage.StageSummary.model_validate_json((out / stage.SUMMARY).read_bytes()) == summary
    # An infra-error is neither a verdict nor a search that found nothing.
    assert stage.target_outcomes(summary, [], ["a", "b"]) == {"a": "infra-error", "b": "no-finding"}
    assert {path.name for path in out.iterdir() if path.is_dir()} == {
        "infra-error-0001-1", "infra-error-0001-2", "session-0001", "session-0002"}


def test_a_sandbox_timeout_while_preparing_a_session_is_an_infra_error_tried_again(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The reuse check measures the goal's import closure: a sandboxed helper that times out there is one more
    infrastructure failure of the session."""
    from refuto.kernel.lean import SandboxTimeout

    _stub(monkeypatch)
    monkeypatch.setattr(stage, "INFRA_BACKOFF", (0.0,))
    monkeypatch.setattr(stage, "stored_cli", lambda _: SimpleNamespace(sha256="cli"))
    checks: list[str] = []

    def reuse(job: AgentTarget, *_: object) -> SessionRecord | None:
        checks.append(job.targets.targets[0].id)
        if len(checks) == 1:
            raise SandboxTimeout("a sandboxed metadata command timed out 2 times: git status")
        return None

    monkeypatch.setattr(stage, "reuse_session", reuse)
    monkeypatch.setattr(stage, "run_session", lambda job, _c, output: SessionRecord(
        target="a", state=SessionState(), outcome="no-finding", seconds=0))
    out = tmp_path / "arm"
    summary = stage.run_stage(_fixture("a"), AgentConfig(adapter="codex"), out, package=object(),  # type: ignore[arg-type]
                              shared_blocks=False, reuse=stage.EarlierRun(tmp_path, tmp_path / "earlier"))
    assert checks == ["a", "a"] and [s.outcome for s in summary.sessions] == ["no-finding"]
    first = SessionRecord.model_validate_json((out / "infra-error-0001-1" / "session.json").read_bytes())
    assert (first.outcome, first.reason) == ("infra-error", "a sandboxed metadata command timed out 2 times: git status")


def test_an_earlier_infra_error_session_is_not_reused(tmp_path: Path) -> None:
    """`--reuse-sessions` copies only a session that ran to an end: an infra-error one runs again."""
    target = AgentTarget(targets=_fixture("a"), signature=Signature(universes=0, binders=()))
    config = AgentConfig(adapter="codex")
    earlier = tmp_path / "earlier" / "session-0001"
    earlier.mkdir(parents=True)
    session._write(earlier / "input.json", session._Job(target=target, config=config, deadline=1.0))
    session._write(earlier / "session.json", _infra("a").model_copy(update={"key": "k"}))
    assert session.reuse_session(target, config, tmp_path / "new", tmp_path / "earlier", lambda: "job", "cli") is None
