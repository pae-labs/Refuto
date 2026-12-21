"""The subjects of one audit run share their step 1 agent sessions on one experiment (#308)."""
import os
import subprocess
import sys
from pathlib import Path
from threading import Lock
from types import SimpleNamespace

import pytest

from refuto.kernel.proof import HostGoal, ProofJob
from refuto.search.agent import stage
from refuto.search.agent.adapters import AgentConfig
from refuto.search.agent.session import (GoalTarget, Outcome, SessionRecord, SessionState, read_target, share_key,
                                         share_session)

CONFIG: AgentConfig = AgentConfig(adapter="codex")


def _goal(theorem: str, obligation: str, expected: str = "refuto_always% (@P)", unfold: tuple[str, ...] = ()) -> GoalTarget:
    return GoalTarget(goal=HostGoal(kind="hypotheses", target=theorem, obligation=obligation, upstream="proj",
                                    imports=("Lean",), preamble="def P (n : Nat) : Prop := True", expected=expected,
                                    unfold=unfold),
                      statement="∀ (n : Nat), P n")


class _Checker:
    """Stands in for a goal's ProofChecker: the goal key leaves out the theorem and obligation, the job key not."""

    def __init__(self, goal: HostGoal) -> None:
        self.goal_key = f"goal:{goal.expected}"
        self.job_key = f"job:{goal.target}:{goal.obligation}:{goal.expected}"


def _sessions(root: Path, goals: list[GoalTarget]) -> list[tuple[GoalTarget, Path]]:
    root.mkdir(parents=True)
    return [(g, root / f"session-{n:04d}") for n, g in enumerate(goals, 1)]


class _Runs:
    """Stands in for run_session: writes a finished session and counts the sessions that ran."""

    def __init__(self, outcomes: dict[str, Outcome] | None = None) -> None:
        self.ran: list[str] = []
        self.outcomes = outcomes or {}
        self.lock = Lock()

    def __call__(self, job: GoalTarget, config: AgentConfig, output: Path) -> SessionRecord:
        from refuto.search.agent import session

        with self.lock:
            self.ran.append(job.goal.id)
        output.mkdir()
        session._write(output / "input.json", session._Job(target=job, config=config, deadline=1.0))
        (output / session.JOB_KEY).write_text(_Checker(job.goal).job_key)
        record = SessionRecord(target=job.goal.id, outcome=self.outcomes.get(job.goal.id, "no-finding"),
                               state=SessionState(checks=2), seconds=7.0,
                               key=session.session_key(_Checker(job.goal).job_key, job, config, "cli"))
        session._write(output / "session.json", record)
        return record


@pytest.fixture
def runs(monkeypatch: pytest.MonkeyPatch) -> _Runs:
    found = _Runs()
    monkeypatch.setattr(stage, "run_session", found)
    monkeypatch.setattr(stage, "stored_cli", lambda _: SimpleNamespace(sha256="cli"))
    monkeypatch.setattr(stage, "wait_for_login", lambda _: None)
    return found


def _run(sessions: list[tuple[GoalTarget, Path]], shared: stage.SharedGoals | None,
         jobs: int = 1) -> tuple[SessionRecord, ...]:
    return stage._run_sessions(sessions, CONFIG, jobs, lambda job: _Checker(job.goal), None,  # type: ignore[arg-type,return-value]
                               shared)


def test_the_goal_key_leaves_out_only_the_theorem_and_the_obligation(tmp_path: Path) -> None:
    from refuto.kernel.proof import ProofChecker

    def checker(target: str, obligation: str, expected: str = "refuto_always% (@P)") -> ProofChecker:
        job = ProofJob(kind="hypotheses", target=target, obligation=obligation, upstream="u", imports=("Lean",),
                       preamble="p", expected=expected, fixed_chain=lambda _: [])
        made = ProofChecker(job, SimpleNamespace(name="u"), tmp_path)  # type: ignore[arg-type]
        made.__dict__["_input_key"] = "inputs"  # the build's closed inputs, which the test does not compile
        return made

    one, other = checker("A.one", "k1"), checker("B.two", "k2")
    assert one.goal_key == other.goal_key and one.job_key != other.job_key
    assert checker("A.one", "k1", "refuto_never% (@P)").goal_key != one.goal_key


def test_two_goals_that_differ_only_in_their_theorem_share_a_key() -> None:
    one, other = _goal("A.one", "k1"), _goal("B.two", "k2")
    assert share_key(one, CONFIG, "g", "cli") == share_key(other, CONFIG, "g", "cli")
    for changed in (share_key(_goal("A.one", "k1", unfold=("P",)), CONFIG, "g", "cli"),
                    share_key(one.model_copy(update={"statement": "True"}), CONFIG, "g", "cli"),
                    share_key(one, AgentConfig(adapter="codex", max_checks_per_target=3), "g", "cli"),
                    share_key(one, AgentConfig(adapter="claude-code"), "g", "cli"),
                    share_key(one, CONFIG, "another build", "cli"),
                    share_key(one, CONFIG, "g", "another cli")):
        assert changed != share_key(one, CONFIG, "g", "cli")


def test_a_shared_session_is_copied_under_each_goal_and_keeps_its_obligation_key(tmp_path: Path, runs: _Runs) -> None:
    goals = [_goal("A.one", "always-P-of-one"), _goal("A.one", "never-P-of-one", "refuto_never% (@P)")]
    peers = [_goal("A.two", "always-P-of-two"), _goal("A.two", "never-P-of-two", "refuto_never% (@P)")]
    shared = stage.SharedGoals(tmp_path / "shared", poll_seconds=0.01)
    first = _run(_sessions(tmp_path / "s1/arm", goals), shared)
    second = _run(_sessions(tmp_path / "s2/arm", peers), shared)
    assert runs.ran == ["always-P-of-one", "never-P-of-one"]  # the second subject started no session
    # Each subject's records name its own obligations, with the outcome of the session it copied.
    assert [(r.target, r.outcome, r.reused_from) for r in second] == [
        ("always-P-of-two", "no-finding", str(tmp_path / "s1/arm/session-0001")),
        ("never-P-of-two", "no-finding", str(tmp_path / "s1/arm/session-0002"))]
    assert [r.reused_from for r in first] == [None, None]
    copy = tmp_path / "s2/arm/session-0001"
    assert read_target(copy) == peers[0]
    assert (copy / "job_key").read_text() == _Checker(peers[0].goal).job_key
    assert SessionRecord.model_validate_json((copy / "session.json").read_bytes()) == second[0]

    # Without sharing the same goals give the same records, apart from where the session ran.
    alone = _run(_sessions(tmp_path / "alone/arm", peers), None)
    assert [r.model_copy(update={"reused_from": None}) for r in second] == list(alone)


def test_goals_of_another_experiment_run_their_own_sessions(tmp_path: Path, runs: _Runs) -> None:
    shared = stage.SharedGoals(tmp_path / "shared", poll_seconds=0.01)
    _run(_sessions(tmp_path / "s1/arm", [_goal("A.one", "k1")]), shared)
    records = _run(_sessions(tmp_path / "s2/arm", [_goal("A.two", "k2", unfold=("P",)),
                                                   _goal("A.two", "k3", "refuto_never% (@P)")]), shared)
    assert runs.ran == ["k1", "k2", "k3"] and all(r.reused_from is None for r in records)


@pytest.mark.parametrize("outcome", ["certified", "no-response", "failed"])
def test_a_peer_of_a_certified_or_unfinished_session_runs_its_own(tmp_path: Path, runs: _Runs,
                                                                 outcome: Outcome) -> None:
    runs.outcomes = {"k1": outcome}
    shared = stage.SharedGoals(tmp_path / "shared", poll_seconds=0.01)
    _run(_sessions(tmp_path / "s1/arm", [_goal("A.one", "k1")]), shared)
    records = _run(_sessions(tmp_path / "s2/arm", [_goal("A.two", "k2")]), shared)
    ran = ["k1", "k1", "k2"] if outcome == "no-response" else ["k1", "k2"]  # no-response is tried once more
    assert runs.ran == ran and records[0].reused_from is None


def test_concurrent_peers_wait_for_the_one_session(tmp_path: Path, runs: _Runs) -> None:
    shared = stage.SharedGoals(tmp_path / "shared", poll_seconds=0.01)
    goals = [_goal(f"A.t{n}", f"k{n}") for n in range(6)]
    records = _run(_sessions(tmp_path / "arm", goals), shared, jobs=6)
    assert len(runs.ran) == 1
    assert sorted(r.target for r in records) == [f"k{n}" for n in range(6)]
    assert sum(r.reused_from is None for r in records) == 1


def test_a_peer_of_a_session_whose_process_died_fails(tmp_path: Path) -> None:
    shared = stage.SharedGoals(tmp_path / "shared", poll_seconds=0.01)
    dead = subprocess.run([sys.executable, "-c", "import os; print(os.getpid())"], capture_output=True, text=True,
                          check=True)
    assert shared.claim("key")
    owner = tmp_path / "shared/key" / stage.SHARED_OWNER
    record = stage._Owner.model_validate_json(owner.read_bytes())
    stage._atomic(owner, record.model_copy(update={"pid": int(dead.stdout)}))
    assert not shared.claim("key")
    with pytest.raises(RuntimeError, match="stopped without a session"):
        shared.wait("key")
    shared.publish("key", None)
    assert shared.wait("key") is None
    assert os.getpid() == record.pid


def test_share_session_refuses_a_certified_session(tmp_path: Path, runs: _Runs) -> None:
    runs.outcomes = {"k1": "certified"}
    source = tmp_path / "s1/arm"
    _run(_sessions(source, [_goal("A.one", "k1")]), None)
    assert share_session(_goal("A.two", "k2"), CONFIG, tmp_path / "copy", source / "session-0001", "job", "cli") is None
    assert not (tmp_path / "copy").exists()
