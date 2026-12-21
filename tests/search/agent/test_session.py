import json
import socket
from http.client import HTTPConnection
from pathlib import Path
from threading import Thread
from time import monotonic, sleep
from typing import Any

import pytest

from refuto.kernel.proof import ProofRequest, ProofResult, RefuteRequest


class ScriptedCheck:
    def __init__(self, delay: float = 0.0) -> None:
        self.delay = delay
        self.targets: list[str] = []

    def __call__(self, request: RefuteRequest) -> ProofResult:
        self.targets.append(request.target)
        sleep(self.delay)
        return ProofResult(status="not-proved" if not self.delay else "refuted")


def call(socket_path: Path, route: str, method: str, params: dict[str, Any]) -> dict[str, Any]:
    body = json.dumps({"jsonrpc": "2.0", "id": 3, "method": method, "params": params}).encode()
    with socket.socket(socket.AF_UNIX) as sock:
        sock.settimeout(3)
        sock.connect(str(socket_path))
        connection = HTTPConnection("localhost", timeout=3)
        connection.sock = sock
        connection.request("POST", route, body=body, headers={"Content-Type": "application/json"})
        with connection.getresponse() as response:
            result: dict[str, Any] = json.load(response)
            return result


def test_host_scopes_checks_and_charges_rejected_and_repeated_requests(tmp_path: Path) -> None:
    from refuto.search.agent.session import Tools, mcp_server
    from refuto.search.seen import ProofLedger

    checked = ScriptedCheck()
    with ProofLedger(tmp_path) as ledger:
        tools = Tools("host-target", monotonic() + 5, 3, checked, None, ledger, "codex")
        proof_socket = tmp_path / "mcp.sock"
        with mcp_server(tools, proof_socket) as server:
            worker = Thread(target=server.serve_forever, kwargs={"poll_interval": 0.01})
            worker.start()
            try:
                listing = call(proof_socket, server.route, "tools/list", {})["result"]["tools"]
                assert {tool["name"] for tool in listing} == {"list_objects", "submit_refutation"}
                patch = {"patch": {"tactics": "skip"}}
                def submit(args: dict[str, Any]) -> str:
                    result = call(proof_socket, server.route, "tools/call", {"name": "submit_refutation", "arguments": args})
                    return str(result["result"]["structuredContent"]["status"])

                assert submit({**patch, "target": "other"}) == "rejected"
                assert submit(patch) == "not-proved"
                assert submit(patch) == "not-proved"
                assert submit(patch) == "check-limit"
            finally:
                server.shutdown()
                worker.join()
    assert checked.targets == ["host-target", "host-target"]
    assert tools.state.checks == 3
    assert (tmp_path / "seen.jsonl").read_text() == ""


def test_late_verdict_cannot_mark_the_session_certified(tmp_path: Path) -> None:
    from refuto.search.agent.session import Tools
    from refuto.search.seen import ProofLedger

    with ProofLedger(tmp_path) as ledger:
        checked = ScriptedCheck(delay=0.15)
        tools = Tools("one", monotonic() + 0.08, 2, checked, None, ledger, "codex")
        assert tools.submit({"patch": {"tactics": "skip"}})["status"] == "time-limit"
        assert not tools.state.certified
        assert checked.targets == ["one"]


def test_clean_exit_without_terminal_audit_cannot_publish_proof() -> None:
    from refuto.search.agent.adapters import AdapterResult, AgentConfig, Audit
    from refuto.search.agent.session import SessionState, _outcome

    adapter = AdapterResult(version="codex", exit_status=0, transcript="events", expired=False,
                            stopped=False, audit=Audit())
    state = SessionState(checks=1, settled_checks=1, tool_listed=True, certified=True)
    assert _outcome(adapter, state, AgentConfig(adapter="codex", model="model")) == "failed"


def test_a_pending_check_is_not_a_clean_miss() -> None:
    from refuto.search.agent.adapters import AdapterResult, AgentConfig, Audit
    from refuto.search.agent.session import SessionState, _outcome

    adapter = AdapterResult(version="codex", exit_status=0, transcript="events", expired=False,
                            stopped=False, audit=Audit(terminal=True))
    state = SessionState(checks=1, tool_listed=True)
    assert _outcome(adapter, state, AgentConfig(adapter="codex", model="model")) == "failed"


def test_certification_on_last_check_leaves_the_cli_time_to_report_usage() -> None:
    from refuto.search.agent.adapters import AgentConfig, AdapterResult, Audit
    from refuto.search.agent.session import SessionState, _outcome

    codex = AgentConfig(adapter="codex", max_checks_per_target=1)
    claude = AgentConfig(adapter="claude-code", max_checks_per_target=1)
    spent = SessionState(checks=1, settled_checks=1, tool_listed=True)
    certified = spent.model_copy(update={"certified": True})
    assert spent.should_stop_cli(codex)
    assert not certified.should_stop_cli(codex)
    assert spent.should_stop_cli(claude) and not certified.should_stop_cli(claude)
    expired = AdapterResult(version="codex", exit_status=-9, transcript="events", expired=True,
                            stopped=False, audit=Audit(submitted=True))
    assert _outcome(expired, certified, codex) == "certified"
    assert _outcome(expired, spent, codex) == "check-limit"
    untried = SessionState(tool_listed=True)
    assert _outcome(expired, untried, codex) == "time-limit"
    silent = expired.model_copy(update={"audit": Audit(responded=False)})
    assert _outcome(silent, untried, codex) == "no-response"
    # The deadline cut off the call in flight: the session ran out of time; it did not fail.
    cut = expired.model_copy(update={"audit": Audit(cut=True)})
    pending = SessionState(checks=1, tool_listed=True)
    assert _outcome(cut, pending, codex) == "time-limit"
    exited = cut.model_copy(update={"expired": False, "exit_status": 0, "audit": Audit(cut=True, terminal=True)})
    settled = SessionState(checks=1, settled_checks=1, tool_listed=True)
    unlimited = AgentConfig(adapter="codex")
    assert _outcome(exited, settled, unlimited) == "failed"
    assert _outcome(exited.model_copy(update={"audit": Audit(terminal=True)}), settled, unlimited) == "no-finding"
    expired_with_err = expired.model_copy(update={"audit": Audit(failed=True, submitted=True, responded=True)})
    assert _outcome(expired_with_err, untried, codex) == "time-limit"


def _agent_target(**fields: Any) -> Any:
    from refuto.kernel.targets import Signature, Target, TargetSet
    from refuto.search.agent.session import AgentTarget

    ts = TargetSet("proj", "proj", ["Fixture.Challenge"], {"open": ""},
                   [Target("proj/Fixture.false_claim", "Fixture.false_claim", "open")])
    return AgentTarget(targets=ts, signature=Signature(universes=0, binders=()), **fields)


def test_archived_agent_target_without_project_or_statement_loads() -> None:
    from refuto.search.agent.session import AgentTarget

    archived = json.loads(_agent_target().model_dump_json())
    del archived["project"], archived["statement"]
    job = AgentTarget.model_validate_json(json.dumps(archived))
    assert job.project is None and job.statement is None


def test_prompt_shows_the_statement_with_the_blocks() -> None:
    from refuto.search.agent.session import _prompt

    statement = "∀ (n : Nat), n = 0"
    prompt = _prompt(_agent_target(statement=statement))
    assert f"Statement of Fixture.false_claim: {statement}" in prompt
    assert prompt.startswith("Refute the original Lean declaration Fixture.false_claim as written.")
    assert "Statement of" not in _prompt(_agent_target())


def test_prompt_shows_the_definitions_behind_the_goal() -> None:
    from refuto.kernel.proof import HostGoal
    from refuto.search.agent.session import GoalTarget, _prompt

    definition = "def Fixture.Marker : Nat → Prop :=\nfun n => n = 0"
    goal = HostGoal(kind="hypotheses", target="T", obligation="a", upstream="proj", imports=("Lean",), preamble="",
                    expected="False")
    for with_definition, without in (
        (_agent_target(definitions=(definition,)), _agent_target()),
        (GoalTarget(goal=goal, statement="False", definitions=(definition,)), GoalTarget(goal=goal, statement="False")),
    ):
        assert _prompt(with_definition).endswith(f"{definition}\n")
        assert "own definitions" not in _prompt(without)


def test_a_claim_to_prove_has_its_own_task_and_a_reading_keeps_its() -> None:
    from refuto.kernel.proof import HostGoal
    from refuto.search.agent.session import GoalTarget, _prompt

    claim = HostGoal(kind="prove", target="R/c", upstream="proj", imports=("Lean", "C"), preamble="theorem c : True := sorry",
                     expected="type_of% @c")
    reading = claim.model_copy(update={"designated_evidence": "Pub.thm"})
    prompt = _prompt(GoalTarget(goal=claim, statement="1 + 1 = 2"))
    assert prompt.startswith("Prove the proposition below as it stands.") and "`1 + 1 = 2`" in prompt and "submit_proof" in prompt
    assert "may be true or false" in prompt and "theorem c : True := sorry" in prompt
    assert _prompt(GoalTarget(goal=reading, statement="P")).startswith("Prove the reading of a statement claim")


def test_worker_package_opens_the_project_when_one_is_given(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    from refuto.kernel import project
    from refuto.search.agent import session

    opened: list[tuple[Path, str, Path | None]] = []
    loaded: list[str] = []

    def open_project(root: Path, label: str | None = None, *, elan: Path | None = None,
                     lake_cache: Path | None = None, supplement: object = None) -> str:
        opened.append((root, str(label), elan))
        return "project"

    def load_upstream(name: str) -> str:
        loaded.append(name)
        return "upstream"

    monkeypatch.setattr(project, "open_project", open_project)
    monkeypatch.setattr(session, "load_upstream", load_upstream)
    ref = project.ProjectRef(root=tmp_path / "root", label="proj", elan=tmp_path / "elan")
    assert session._package(_agent_target(project=ref)) == "project"
    assert opened == [(tmp_path / "root", "proj", tmp_path / "elan")] and loaded == []
    assert session._package(_agent_target()) == "upstream"
    assert loaded == ["proj"]


@pytest.mark.lean
def test_session_checker_on_a_project_replays_a_refutation_of_an_open_statement(tmp_path: Path) -> None:
    from conftest import STAGE0_ELAN, built_fixture
    from refuto.kernel.lean import Lean
    from refuto.kernel.project import ProjectRef
    from refuto.kernel.proof import ProofPatch
    from refuto.kernel.targets import Target, TargetSet
    from refuto.search import loop
    from refuto.search.agent.adapters import AgentConfig
    from refuto.search.agent.session import AgentTarget, _checker, _package

    ref = ProjectRef(root=built_fixture(tmp_path), label="proj", elan=STAGE0_ELAN)
    ts = TargetSet("proj", "proj", ["Fixture.Challenge"], {"open": ""},
                   [Target("proj/false_claim", "Fixture.false_claim", "open")])
    sig = loop.signatures(ts, Lean(ref.open(), tmp_path / "cache"), tmp_path / "run")["Fixture.false_claim"]
    job = AgentTarget(targets=ts, signature=sig, project=ref)
    checker = _checker(job, _package(job), tmp_path / "views", AgentConfig(adapter="codex"), None)
    for tactics, status in (("exact absurd (h 1) (by decide)", "refuted"),
                            ("exact absurd (h 0) (by decide)", "not-proved")):
        result = checker.check(RefuteRequest(target="proj/false_claim", patch=ProofPatch(tactics=tactics)),
                               tmp_path / "work")
        assert result.status == status, result.detail


def test_a_goal_session_offers_only_submit_proof_and_checks_the_host_goal(tmp_path: Path) -> None:
    from refuto.kernel.proof import HostGoal, ProveRequest
    from refuto.search.agent.session import Tools, mcp_server
    from refuto.search.seen import ProofLedger

    goal = HostGoal(kind="prove", target="R/w", upstream="u", imports=("Lean",), preamble="", expected="True")
    requests: list[object] = []

    def check(request: object) -> ProofResult:
        requests.append(request)
        return ProofResult(status="not-proved")

    with ProofLedger(tmp_path) as ledger:
        tools = Tools(goal.target, monotonic() + 5, 3, check, None, ledger, "codex")  # type: ignore[arg-type]
        tools.goal = goal
        proof_socket = tmp_path / "mcp.sock"
        with mcp_server(tools, proof_socket) as server:
            worker = Thread(target=server.serve_forever, kwargs={"poll_interval": 0.01})
            worker.start()
            try:
                listing = call(proof_socket, server.route, "tools/list", {})["result"]["tools"]
                assert [tool["name"] for tool in listing] == ["submit_proof"]
                patch = {"patch": {"tactics": "trivial"}}
                for name in ("submit_refutation", "list_objects"):
                    assert "error" in call(proof_socket, server.route, "tools/call", {"name": name, "arguments": patch})
                result = call(proof_socket, server.route, "tools/call", {"name": "submit_proof", "arguments": patch})
                assert result["result"]["structuredContent"]["status"] == "not-proved"
            finally:
                server.shutdown()
                worker.join()
    assert [type(r) for r in requests] == [ProveRequest]
    assert requests[0] == ProveRequest(target="R/w", patch={"tactics": "trivial"})  # type: ignore[arg-type]


def test_a_host_goal_has_the_job_key_of_the_job_it_came_from() -> None:
    from refuto.kernel.proof import HostGoal, ProofJob

    job = ProofJob(kind="hypotheses", target="T", obligation="k", upstream="u", imports=("Lean",), preamble="p",
                   expected="False", fixed_chain=lambda hb: ["simp"], unfold=("f",), designated_evidence=None)
    goal = HostGoal.of(job)
    rebuilt = goal.job()
    assert goal.id == "k" and rebuilt.fixed_chain(1) == []
    for field in ("kind", "target", "obligation", "upstream", "imports", "preamble", "expected", "opens",
                  "namespace", "unfold", "forbidden_modules", "designated_evidence"):
        assert getattr(rebuilt, field) == getattr(job, field)


def _finished(arm: Path, target: Any, config: Any, *, job_key: str = "job", cli: str = "cli", outcome: Any = "no-finding",
              name: str = "session-0001", keyed: bool = True) -> Path:
    """A session as `run_session` leaves it."""
    from refuto.search.agent import session

    path = arm / name
    path.mkdir(parents=True)
    session._write(path / "input.json", session._Job(target=target, config=config, deadline=1.0))
    session._write(path / "session.json", session.SessionRecord(
        target=target.goal.id if isinstance(target, session.GoalTarget) else target.targets.targets[0].id,
        state=session.SessionState(checks=3), outcome=outcome, seconds=5,
        key=session.session_key(job_key, target, config, cli) if keyed else None))
    (path / "transcript.jsonl").write_text("{}\n")
    return path


def test_a_finished_session_is_copied_when_nothing_it_depends_on_changed(tmp_path: Path) -> None:
    from refuto.kernel.project import ProjectRef
    from refuto.search.agent.adapters import AgentConfig
    from refuto.search.agent.session import SessionRecord, read_target, reuse_session

    config = AgentConfig(adapter="codex")
    old = _agent_target(overlay=tmp_path / "old/overlay", project=ProjectRef(root=tmp_path / "a", label="proj", elan=tmp_path))
    new = old.model_copy(update={"overlay": tmp_path / "new/overlay"})
    source = _finished(tmp_path / "old", old, config, name="session-0002")
    (tmp_path / "new").mkdir()
    output = tmp_path / "new" / "session-0001"
    record = reuse_session(new, config, output, tmp_path / "old", lambda: "job", "cli")
    assert record is not None and record.outcome == "no-finding" and record.reused_from == str(source)
    assert SessionRecord.model_validate_json((output / "session.json").read_bytes()) == record
    assert read_target(output) == new and read_target(source) == old  # replay rebuilds this run's target
    assert (output / "transcript.jsonl").exists() and [p.name for p in output.parent.iterdir()] == ["session-0001"]
    # A run that reuses this one names the session that did the work.
    again = reuse_session(new, config, tmp_path / "third", tmp_path / "new", lambda: "job", "cli")
    assert again is not None and again.reused_from == str(source)


def test_a_finished_session_on_a_claim_to_prove_is_reused(tmp_path: Path) -> None:
    from refuto.kernel.proof import HostGoal
    from refuto.search.agent.adapters import AgentConfig
    from refuto.search.agent.session import GoalTarget, reuse_session

    config = AgentConfig(adapter="codex")
    goal = HostGoal(kind="prove", target="R/c", upstream="proj", imports=("Lean",), preamble="", expected="type_of% @R.c")
    old = GoalTarget(goal=goal, statement="True", overlay=tmp_path / "old/overlay")
    source = _finished(tmp_path / "old", old, config, outcome="certified")
    (tmp_path / "new").mkdir()
    new = old.model_copy(update={"overlay": tmp_path / "new/overlay"})
    record = reuse_session(new, config, tmp_path / "new/session-0001", tmp_path / "old", lambda: "job", "cli")
    assert record is not None and (record.outcome, record.reused_from) == ("certified", str(source))


@pytest.mark.parametrize("change", ["job", "cli", "config", "definitions", "outcome", "unkeyed", "unfinished", "absent"])
def test_a_session_of_another_experiment_is_not_reused(tmp_path: Path, change: str) -> None:
    from refuto.search.agent.adapters import AgentConfig
    from refuto.search.agent.session import reuse_session

    config, target = AgentConfig(adapter="codex"), _agent_target(definitions=("def P",))
    if change != "absent":
        path = _finished(tmp_path / "old", target, config, keyed=change != "unkeyed",
                         outcome="no-response" if change == "outcome" else "no-finding")
        if change == "unfinished":
            (path / "session.json").unlink()
    wanted = target.model_copy(update={"definitions": ("def Q",)}) if change == "definitions" else target
    limits = AgentConfig(adapter="codex", max_checks_per_target=3) if change == "config" else config
    measured: list[str] = []

    def job_key() -> str:
        measured.append(change)
        return "other" if change == "job" else "job"

    assert reuse_session(wanted, limits, tmp_path / "session-0001", tmp_path / "old", job_key,
                         "other" if change == "cli" else "cli") is None
    assert not (tmp_path / "session-0001").exists()
    # The compiled modules are measured only when everything cheaper agrees.
    assert measured == ([change] if change in ("job", "cli") else [])


def test_check_seconds_sets_proof_limit_capped_by_target_budget(tmp_path: Path) -> None:
    from types import SimpleNamespace
    from refuto.kernel.proof import HostGoal
    from refuto.search.agent.adapters import AgentConfig
    from refuto.search.agent.stage import goal_checker

    goal = HostGoal(kind="prove", target="R/c", upstream="proj", imports=("Lean",), preamble="", expected="True")
    pkg = SimpleNamespace(name="proj")
    wide = goal_checker(goal, AgentConfig(adapter="codex", max_seconds_per_target=1800, check_seconds=120),
                        pkg, tmp_path, None)  # type: ignore[arg-type]
    capped = goal_checker(goal, AgentConfig(adapter="codex", max_seconds_per_target=45, check_seconds=120),
                          pkg, tmp_path, None)  # type: ignore[arg-type]
    assert wide.limits.seconds == 120
    assert capped.limits.seconds == 45


def test_concurrent_tool_calls_return_busy_without_charging_budget(tmp_path: Path) -> None:
    from threading import Event
    from refuto.search.agent.session import Tools, mcp_server
    from refuto.search.seen import ProofLedger

    entered, release = Event(), Event()

    def slow_check(request: ProofRequest) -> ProofResult:
        entered.set()
        release.wait(timeout=3)
        return ProofResult(status="not-proved")

    with ProofLedger(tmp_path) as ledger:
        tools = Tools("host-target", monotonic() + 5, 3, slow_check, None, ledger, "codex")
        proof_socket = tmp_path / "mcp.sock"
        with mcp_server(tools, proof_socket) as server:
            worker = Thread(target=server.serve_forever, kwargs={"poll_interval": 0.01})
            worker.start()
            try:
                patch = {"patch": {"tactics": "skip"}}
                first_reply: dict[str, Any] = {}

                def run_first() -> None:
                    first_reply["data"] = call(proof_socket, server.route, "tools/call",
                                               {"name": "submit_refutation", "arguments": patch})

                first = Thread(target=run_first)
                first.start()
                assert entered.wait(timeout=2)
                second = call(proof_socket, server.route, "tools/call",
                              {"name": "submit_refutation", "arguments": patch})
                assert second["result"]["structuredContent"]["status"] == "busy"
                listing = call(proof_socket, server.route, "tools/call",
                               {"name": "list_objects", "arguments": {"binder": "x"}})
                assert listing["result"]["structuredContent"]["status"] == "busy"
                release.set()
                first.join(timeout=2)
                assert first_reply["data"]["result"]["structuredContent"]["status"] == "not-proved"
            finally:
                server.shutdown()
                worker.join()
    assert (tools.state.checks, tools.state.settled_checks, tools.state.list_queries) == (1, 1, 0)


def test_stop_drains_in_flight_check_before_serve_exits(tmp_path: Path) -> None:
    from threading import Event
    from refuto.search.agent.session import Tools, _serve
    from refuto.search.seen import ProofLedger

    entered, release = Event(), Event()

    def slow_check(request: ProofRequest) -> ProofResult:
        entered.set()
        release.wait(timeout=3)
        return ProofResult(status="not-proved")

    with ProofLedger(tmp_path / "proofs") as ledger:
        tools = Tools("host-target", monotonic() + 5, 3, slow_check, None, ledger, "codex")
        proof_socket = tmp_path / "mcp.sock"
        served = Thread(target=_serve, args=(tmp_path, proof_socket, tools, monotonic() + 5))
        served.start()
        endpoint = tmp_path / "endpoint"
        while not endpoint.exists():
            sleep(0.01)
        route = endpoint.read_text()
        caller = Thread(target=call, args=(proof_socket, route, "tools/call",
                                           {"name": "submit_refutation", "arguments": {"patch": {"tactics": "skip"}}}))
        caller.start()
        assert entered.wait(timeout=2)
        (tmp_path / "stop").touch()
        sleep(0.15)
        assert served.is_alive()  # still waiting for the in-flight check to settle
        release.set()
        served.join(timeout=2)
        caller.join(timeout=2)
        assert not served.is_alive()
    assert (tools.state.checks, tools.state.settled_checks) == (1, 1)


def test_fatal_check_error_propagates_out_of_threaded_serve(tmp_path: Path) -> None:
    from refuto.search.agent.session import Tools, _serve
    from refuto.search.seen import ProofLedger

    def broken_check(request: ProofRequest) -> ProofResult:
        raise RuntimeError("lean crashed")

    caught: list[BaseException] = []
    with ProofLedger(tmp_path / "proofs") as ledger:
        tools = Tools("host-target", monotonic() + 5, 3, broken_check, None, ledger, "codex")
        proof_socket = tmp_path / "mcp.sock"

        def run_serve() -> None:
            try:
                _serve(tmp_path, proof_socket, tools, monotonic() + 5)
            except BaseException as exc:
                caught.append(exc)

        served = Thread(target=run_serve)
        served.start()
        endpoint = tmp_path / "endpoint"
        while not endpoint.exists():
            sleep(0.01)
        route = endpoint.read_text()
        try:
            call(proof_socket, route, "tools/call",
                 {"name": "submit_refutation", "arguments": {"patch": {"tactics": "skip"}}})
        except Exception:
            pass
        served.join(timeout=2)
        assert not served.is_alive()
    assert len(caught) == 1 and isinstance(caught[0], RuntimeError) and "lean crashed" in str(caught[0])


def test_a_stopped_object_listing_is_an_interrupted_reply_not_a_session_failure(tmp_path: Path) -> None:
    from refuto.kernel.lean import LeanResult
    from refuto.kernel.targets import Binder, FixedType, Signature, Target, TargetSet
    from refuto.search.agent.session import Tools
    from refuto.search.object_source import ObjectSource
    from refuto.search.seen import ProofLedger

    class Stopped:
        def run(self, job: Path, text: str, overlay: Path | None = None, timeout: float = 900) -> LeanResult:
            return LeanResult("", 124, timeout)

    target = Target("objects", "RefutoObjectFixture", "objects")
    targets = TargetSet("objects", "openai-math", [], {"objects": "def RefutoObjectFixture (n : Nat) : Prop := True"},
                        [target])
    n = Binder(name="n", info="explicit", is_prop=False, type="Nat", type_spec=FixedType(name="Nat"))
    objects = ObjectSource(targets, target, Signature(universes=0, binders=(n,)), Stopped(), tmp_path / "objects")
    with ProofLedger(tmp_path / "proofs") as ledger:
        tools = Tools(target.id, monotonic() + 5, 3, ScriptedCheck(), objects, ledger, "codex")
        reply = tools.list_objects({"binder": "n", "layer": 0})
        assert reply["status"] == "interrupted"
        assert "time or resource limit" in str(reply["detail"])
        assert tools.list_objects({"binder": "n", "layer": 0})["status"] == "interrupted"
    assert (tools.state.list_queries, tools.state.checks) == (2, 0)


@pytest.mark.parametrize("adapter", ["codex", "claude-code", "omp"])
def test_check_seconds_bounds_a_check_for_every_adapter(adapter: str) -> None:
    """Codex once had a fixed 75 s cap; its tool calls wait `tool_timeout_sec`, which covers the check (#365)."""
    from refuto.search.agent.adapters import AgentConfig, tool_timeout_sec
    from refuto.search.agent.session import _check_limit

    config = AgentConfig.model_validate({"adapter": adapter, "check_seconds": 120, "max_seconds_per_target": 1800})
    assert _check_limit(config) == 120 < tool_timeout_sec(config)
    short = AgentConfig.model_validate({"adapter": adapter, "check_seconds": 120, "max_seconds_per_target": 90})
    assert _check_limit(short) == 90


# --- infrastructure failures (#384) ---------------------------------------------------------------------------------

# Stand-ins for the proof service's process, run as `PYTHON -m MODULE OUTPUT SOCKET`: $3 is the session directory.
_SERVICE_TIMES_OUT_BEFORE_STARTUP: str = 'printf "a sandboxed metadata command timed out\\n" > "$3/infra-error"; exit 1\n'
_SERVICE_TIMES_OUT_IN_SESSION: str = (
    'printf /route > "$3/endpoint"; printf key > "$3/job_key"; sleep 0.3\n'
    'printf "a sandboxed metadata command timed out\\n" > "$3/infra-error"; exit 1\n')
_SERVICE_SERVES: str = ('printf /route > "$3/endpoint"; printf key > "$3/job_key"\n'
                        'while [ ! -e "$3/stop" ]; do sleep 0.02; done\n')
_SERVICE_CRASHES: str = 'echo "a bug" >&2; exit 1\n'


def _service(tmp_path: Path, monkeypatch: pytest.MonkeyPatch, body: str) -> None:
    """Start `body` as the session's proof service, in place of Refuto's worker."""
    import sys

    from refuto.search.agent import session

    script = tmp_path / "service.sh"
    script.write_text(f"#!/bin/sh\n{body}")
    script.chmod(0o755)
    monkeypatch.setattr(sys, "executable", str(script))
    monkeypatch.setattr(session, "default_work", lambda: tmp_path)


def _stops_when_told(*, exit_status: int = 0, capacity: str | None = None) -> Any:
    """A vendor CLI stand-in: it waits until the host would stop it; with `capacity`, it reports that error at once."""
    from refuto.search.agent.adapters import AdapterResult, Audit

    def run(*args: Any) -> AdapterResult:
        deadline, finished = args[5], args[6]
        while capacity is None and not finished() and monotonic() < deadline:
            sleep(0.02)
        return AdapterResult(version="1", exit_status=exit_status, transcript="t", expired=False,
                             stopped=capacity is None, audit=Audit(failed=capacity is not None, capacity=capacity))
    return run


def test_a_proof_service_timeout_before_startup_is_an_infra_error(tmp_path: Path,
                                                                    monkeypatch: pytest.MonkeyPatch) -> None:
    from refuto.search.agent.adapters import AgentConfig
    from refuto.search.agent.session import SessionRecord, run_session

    _service(tmp_path, monkeypatch, _SERVICE_TIMES_OUT_BEFORE_STARTUP)
    record = run_session(_agent_target(), AgentConfig(adapter="codex", max_seconds_per_target=30), tmp_path / "s")
    assert record.outcome == "infra-error" and record.adapter is None
    assert record.reason == "proof service: a sandboxed metadata command timed out"
    assert SessionRecord.model_validate_json((tmp_path / "s" / "session.json").read_bytes()) == record


def test_a_proof_service_timeout_during_the_session_stops_the_cli_and_is_an_infra_error(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    from refuto.search.agent import session
    from refuto.search.agent.adapters import AgentConfig

    _service(tmp_path, monkeypatch, _SERVICE_TIMES_OUT_IN_SESSION)
    monkeypatch.setattr(session, "run_adapter", _stops_when_told(exit_status=-9))
    record = session.run_session(_agent_target(), AgentConfig(adapter="codex", max_seconds_per_target=30),
                                 tmp_path / "s")
    assert record.outcome == "infra-error" and record.adapter is not None and record.adapter.stopped
    assert record.reason == "proof service: a sandboxed metadata command timed out"


def test_a_vendor_at_capacity_is_an_infra_error_with_its_message(tmp_path: Path,
                                                                 monkeypatch: pytest.MonkeyPatch) -> None:
    from refuto.search.agent import session
    from refuto.search.agent.adapters import AgentConfig

    _service(tmp_path, monkeypatch, _SERVICE_SERVES)
    monkeypatch.setattr(session, "run_adapter", _stops_when_told(exit_status=1, capacity="Selected model is at capacity."))
    record = session.run_session(_agent_target(), AgentConfig(adapter="codex", max_seconds_per_target=30),
                                 tmp_path / "s")
    assert (record.outcome, record.reason) == ("infra-error", "codex: Selected model is at capacity.")


def test_any_other_proof_service_failure_still_stops_the_run(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    from refuto.search.agent.adapters import AgentConfig
    from refuto.search.agent.session import SessionRecord, run_session

    _service(tmp_path, monkeypatch, _SERVICE_CRASHES)
    with pytest.raises(RuntimeError, match="proof service failed before startup"):
        run_session(_agent_target(), AgentConfig(adapter="codex", max_seconds_per_target=30), tmp_path / "s")
    assert SessionRecord.model_validate_json((tmp_path / "s" / "session.json").read_bytes()).outcome == "failed"


def test_the_proof_service_names_only_a_sandbox_timeout_as_an_infra_error(tmp_path: Path,
                                                                         monkeypatch: pytest.MonkeyPatch) -> None:
    from refuto.kernel.lean import SandboxTimeout
    from refuto.search.agent import session

    def times_out(path: Path, socket_path: Path) -> None:
        raise SandboxTimeout("git status timed out")

    monkeypatch.setattr(session, "_worker", times_out)
    with pytest.raises(SandboxTimeout):
        session._main(tmp_path, tmp_path / "sock")
    assert (tmp_path / session.INFRA_ERROR).read_text() == "git status timed out\n"

    def breaks(path: Path, socket_path: Path) -> None:
        raise ValueError("a bug")

    (tmp_path / session.INFRA_ERROR).unlink()
    monkeypatch.setattr(session, "_worker", breaks)
    with pytest.raises(ValueError):
        session._main(tmp_path, tmp_path / "sock")
    assert not (tmp_path / session.INFRA_ERROR).exists()


def test_a_capacity_error_turns_only_a_failed_session_into_an_infra_error() -> None:
    from refuto.search.agent.adapters import AdapterResult, AgentConfig, Audit
    from refuto.search.agent.session import SessionRecord, SessionState, _outcome

    codex = AgentConfig(adapter="codex")
    at_capacity = AdapterResult(version="codex", exit_status=1, transcript="t", expired=False, stopped=False,
                                audit=Audit(terminal=True, failed=True, capacity="at capacity"))
    assert _outcome(at_capacity, SessionState(), codex) == "infra-error"
    certified = SessionState(checks=1, settled_checks=1, tool_listed=True, certified=True)
    recovered = at_capacity.model_copy(update={"exit_status": 0, "audit": Audit(
        terminal=True, submitted=True, capacity="at capacity")})
    assert _outcome(recovered, certified, codex) == "certified"
    with pytest.raises(ValueError, match="records its reason"):
        SessionRecord(target="t", outcome="infra-error", state=SessionState(), seconds=0)
    with pytest.raises(ValueError, match="records its reason"):
        SessionRecord(target="t", outcome="failed", state=SessionState(), seconds=0, reason="why")
