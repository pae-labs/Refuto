"""Target-scoped MCP protocol, proof budget and session lifecycle."""
from __future__ import annotations

import json
import os
import secrets
import shutil
import subprocess
import sys
import time
from collections.abc import Callable, Iterator
from contextlib import contextmanager, suppress
from hashlib import sha256
from http.server import BaseHTTPRequestHandler
from pathlib import Path
from socketserver import ThreadingUnixStreamServer
from tempfile import TemporaryDirectory
from threading import Event, Lock, Timer
from typing import Literal

from pydantic import BaseModel, ConfigDict, Field, JsonValue, ValidationError, model_validator

from ...kernel.compat import COMPAT
from ...kernel.lean import Lean, LeanResult, Package, SandboxTimeout, default_work, load_upstream
from ...kernel.proof import (EXPR, VERIFIER, WORKER, AssignmentInterrupted, AssignmentKey, AssignmentResolver, HostGoal,
                             InvalidAssignment, NoteLeanRun, ProofChecker, ProofLimits, ProofPatch, ProofRequest,
                             ProofResult, RefuteRequest, refute_job)
from ...kernel.project import ProjectRef
from ...kernel.proof_view import clean_detail
from ...kernel.targets import Signature, TargetSet
from .. import catalog
from ..object_source import (InvalidObjectSelection, ObjectKey, ObjectQuery, ObjectQueryLimit, ObjectSource,
                             ObjectValidationInterrupted, named_objects_version)
from ..seen import ProofLedger, ProposalRecord
from .adapters import PROOF_TOOLS, TOOLS, AdapterResult, AgentConfig, run_adapter

MAX_REQUEST: int = 65536
PROTOCOLS: tuple[str, ...] = ("2025-11-25", "2025-06-18", "2025-03-26")
BUSY_DETAIL: str = "another tool call is already running; submit one call at a time and wait for its reply"
# `infra-error`: the session met an infrastructure failure, not a fault of the agent or the goal: the vendor said
# its model is at capacity or overloaded, or a sandboxed metadata command of the proof service outlived its timeout
# on every try (kernel.lean.SandboxTimeout). `SessionRecord.reason` says which. It is no verdict and no search.
Outcome = Literal["certified", "no-finding", "check-limit", "time-limit", "no-response", "invalid-isolation", "failed",
                  "infra-error"]


# The session outcomes in which the agent ran to an end on its goal: a verdict, or a search it gave up or ran out of.
WORKED: frozenset[str] = frozenset({"certified", "no-finding", "check-limit", "time-limit"})
JOB_KEY: str = "job_key"  # the proof service's `ProofChecker.job_key`, written before the CLI starts
INFRA_ERROR: str = "infra-error"  # the proof service's reason for stopping on an infrastructure failure


class _Record(BaseModel):
    model_config = ConfigDict(frozen=True, extra="forbid")


class RefutationProposal(_Record):
    patch: ProofPatch
    assignment: tuple[AssignmentKey, ...] | None = None


class SessionState(_Record):
    checks: int = 0
    settled_checks: int = 0
    list_queries: int = 0
    tool_listed: bool = False
    certified: bool = False

    def should_stop_cli(self, config: AgentConfig) -> bool:
        # After a certificate the proof tools are closed; the CLI ends its turn, which is when it reports usage.
        return not self.certified and self.settled_checks >= config.max_checks_per_target


class SessionRecord(_Record):
    target: str
    outcome: Outcome
    state: SessionState
    seconds: float
    adapter: AdapterResult | None = None
    key: str | None = None  # `session_key`; None when the CLI never started, and in records from before it existed
    reused_from: str | None = None  # the session directory this one was copied from
    # The infrastructure failure an `infra-error` session met; None for every other outcome
    reason: str | None = Field(default=None, exclude_if=lambda value: value is None)

    @model_validator(mode="after")
    def _reason_of_an_infra_error(self) -> SessionRecord:
        if (self.reason is not None) != (self.outcome == "infra-error"):
            raise ValueError(f"{self.target}: an infra-error session, and only one, records its reason")
        return self


class AgentTarget(_Record):
    targets: TargetSet
    signature: Signature
    forbidden_modules: tuple[str, ...] = ()
    overlay: Path | None = None  # the edited definitions checked against; the proof view and job key depend on it
    project: ProjectRef | None = None  # the audited project; None: the registry upstream `targets.upstream`
    statement: str | None = None  # the declaration's type as Lean prints it; None: not shown to the agent
    definitions: tuple[str, ...] = ()  # the project's own definitions the statement uses, as Lean prints them
    points: tuple[str, ...] = ()  # the guard planner's points for the target (checks.guard_plan.describe), shown


class GoalTarget(_Record):
    """A prove or hypotheses goal: the session submits proofs of `goal.expected`, which `statement` shows as
    Lean prints it, with `reading_of%` and the `refuto_*%` terms elaborated. It has no objects to list."""

    goal: HostGoal
    statement: str
    definitions: tuple[str, ...] = ()  # the project's own definitions the goal uses, as Lean prints them
    overlay: Path | None = None
    project: ProjectRef | None = None


class _Job(_Record):
    target: AgentTarget | GoalTarget
    config: AgentConfig
    deadline: float


class _Call(_Record):
    jsonrpc: Literal["2.0"]
    id: str | int | None = None
    method: str
    params: dict[str, JsonValue] | None = None


def _write(path: Path, model: BaseModel) -> None:
    temporary = path.with_suffix(".tmp")
    temporary.write_text(model.model_dump_json() + "\n", encoding="utf-8")
    temporary.replace(path)


def _state(path: Path) -> SessionState:
    return SessionState.model_validate_json(path.read_bytes()) if path.exists() else SessionState()


class ProofProposal(_Record):
    patch: ProofPatch


class Tools:
    def __init__(self, target: str, deadline: float, max_checks: int, check: Callable[[ProofRequest], ProofResult],
                 objects: ObjectSource | None, ledger: ProofLedger, source: str,
                 checkpoint: Callable[[SessionState], None] | None = None) -> None:
        self.target = target
        self.deadline = deadline
        self.max_checks = max_checks
        self.check = check
        self.objects = objects
        self.ledger = ledger
        self.source = source
        self.state = SessionState()
        self._checkpoint = checkpoint
        self.goal: HostGoal | None = None  # set for a prove or hypotheses goal
        self._busy = Lock()
        self._state_lock = Lock()

    def _update(self, **fields: bool | int) -> None:
        with self._state_lock:
            self.state = self.state.model_copy(update=fields)
            if self._checkpoint is not None:
                self._checkpoint(self.state)

    def listed(self) -> None:
        with self._state_lock:
            if not self.state.tool_listed:
                self.state = self.state.model_copy(update={"tool_listed": True})
                if self._checkpoint is not None:
                    self._checkpoint(self.state)

    def _closed(self) -> str | None:
        if time.monotonic() >= self.deadline:
            return "time-limit"
        if self.state.certified:
            return "certified"
        if self.state.checks >= self.max_checks:
            return "check-limit"
        return None

    def list_objects(self, arguments: JsonValue) -> dict[str, JsonValue]:
        if not self._busy.acquire(blocking=False):
            return {"status": "busy", "detail": BUSY_DETAIL}
        try:
            if closed := self._closed():
                return {"status": closed}
            self._update(list_queries=self.state.list_queries + 1)
            if self.objects is None:
                raise RuntimeError("object source is not connected")
            try:
                query = ObjectQuery.model_validate(arguments)
                page = self.objects.list_objects(query)
            except (ValidationError, InvalidObjectSelection, ObjectQueryLimit) as error:
                return {"status": "rejected", "detail": _diagnostic(error)}
            except ObjectValidationInterrupted as error:
                # Like a stopped submission: no answer, and the session goes on.
                return {"status": "interrupted", "detail": clean_detail(str(error))}
            return {"status": "ok", **page.model_dump(mode="json")}
        finally:
            self._busy.release()

    def submit(self, arguments: JsonValue) -> dict[str, JsonValue]:
        if not self._busy.acquire(blocking=False):
            return {"status": "busy", "detail": BUSY_DETAIL}
        try:
            if closed := self._closed():
                return {"status": closed}
            start = time.monotonic()
            self._update(checks=self.state.checks + 1)
            try:
                if self.goal is None:
                    candidate = RefutationProposal.model_validate_json(json.dumps(arguments))
                    request: ProofRequest = RefuteRequest(target=self.target, patch=candidate.patch,
                                                          assignment=candidate.assignment)
                else:
                    request = self.goal.request(ProofProposal.model_validate_json(json.dumps(arguments)).patch)
            except ValidationError as error:
                detail = _diagnostic(error)
                self.ledger.record(ProposalRecord(source=self.source, status="rejected", detail=detail,
                                                  seconds=time.monotonic() - start))
                self._update(settled_checks=self.state.settled_checks + 1)
                return {"status": "rejected", "detail": detail}
            result = self.check(request)
            if time.monotonic() >= self.deadline:
                return {"status": "time-limit"}
            certified = result.status == ("refuted" if self.goal is None else "proved")
            if certified and result.artifact is None:
                raise RuntimeError("the verifier reported a proof without a certificate")
            self._update(settled_checks=self.state.settled_checks + 1, certified=self.state.certified or certified)
            return {"status": result.status, "detail": clean_detail(result.detail)}
        finally:
            self._busy.release()


def _diagnostic(error: ValidationError | InvalidObjectSelection | ObjectQueryLimit) -> str:
    if isinstance(error, ValidationError):
        return clean_detail(error.json(include_input=False, include_url=False))
    return clean_detail(str(error))


class _Server(ThreadingUnixStreamServer):
    def __init__(self, tools: Tools, socket_path: Path) -> None:
        self.tools = tools
        self.route = f"/{secrets.token_urlsafe(24)}"
        self._error_lock = Lock()
        self._fatal_error: BaseException | None = None
        super().__init__(str(socket_path), _Handler)
        socket_path.chmod(0o600)

    def handle_error(self, request: object, client_address: object) -> None:
        # A Lean or ledger failure is a session failure, not a tool's negative answer.
        _, error, _ = sys.exc_info()
        if error is not None:
            with self._error_lock:
                if self._fatal_error is None:
                    self._fatal_error = error

    def raise_if_failed(self) -> None:
        with self._error_lock:
            error = self._fatal_error
        if error is not None:
            raise error


class _Handler(BaseHTTPRequestHandler):
    server: _Server

    def setup(self) -> None:
        super().setup()
        self.connection.settimeout(max(0.1, min(10, self.server.tools.deadline - time.monotonic())))

    def log_message(self, format: str, *args: object) -> None:
        return

    def _reply(self, status: int, body: dict[str, JsonValue] | None = None) -> None:
        raw = b"" if body is None else json.dumps(body, ensure_ascii=False).encode()
        try:
            self.send_response(status)
            if raw:
                self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(raw)))
            self.send_header("Connection", "close")
            self.end_headers()
            if raw:
                self.wfile.write(raw)
        except (ConnectionError, TimeoutError):
            pass  # The vendor may close the HTTP connection while the session shuts down.

    def do_GET(self) -> None:
        self._reply(405 if self.path == self.server.route else 404)

    def do_POST(self) -> None:
        if self.path != self.server.route or self.headers.get("Origin") is not None:
            self._reply(404)
            return
        value = self.headers.get("Content-Length", "")
        if not value.isascii() or not value.isdecimal() or len(value) > 6 or not 0 < int(value) <= MAX_REQUEST:
            self._reply(413)
            return
        try:
            request = _Call.model_validate_json(self.rfile.read(int(value)))
        except ValidationError:
            self._reply(400, {"jsonrpc": "2.0", "id": None, "error": {"code": -32600, "message": "Invalid request"}})
            return
        if request.id is None:
            self._reply(202)
            return
        response: dict[str, JsonValue] = {"jsonrpc": "2.0", "id": request.id}
        params = request.params or {}
        tools = self.server.tools
        match request.method:
            case "initialize":
                protocol = params.get("protocolVersion")
                response["result"] = {"protocolVersion": protocol if protocol in PROTOCOLS else PROTOCOLS[0],
                                      "capabilities": {"tools": {}},
                                      "serverInfo": {"name": "refuto", "version": "1"}}
            case "tools/list":
                tools.listed()
                response["result"] = {"tools": [
                    {"name": "list_objects", "description": "List permitted typed objects for one binder.",
                     "inputSchema": ObjectQuery.model_json_schema()},
                    {"name": "submit_refutation", "description": "Check a Lean proof of the assigned refutation goal.",
                     "inputSchema": RefutationProposal.model_json_schema()},
                ] if tools.goal is None else [
                    {"name": "submit_proof", "description": "Check a Lean proof of the assigned goal.",
                     "inputSchema": ProofProposal.model_json_schema()},
                ]}
            case "tools/call":
                name, arguments = params.get("name"), params.get("arguments", {})
                if name == "list_objects" and tools.goal is None:
                    result = tools.list_objects(arguments)
                elif name == ("submit_refutation" if tools.goal is None else "submit_proof"):
                    result = tools.submit(arguments)
                else:
                    self._reply(200, {**response, "error": {"code": -32602, "message": "Unknown tool"}})
                    return
                response["result"] = {"structuredContent": result,
                                      "content": [{"type": "text", "text": json.dumps(result, ensure_ascii=False)}]}
            case "ping":
                response["result"] = {}
            case _:
                response["error"] = {"code": -32601, "message": "Method not found"}
        self._reply(200, response)


@contextmanager
def mcp_server(tools: Tools, socket_path: Path) -> Iterator[_Server]:
    with _Server(tools, socket_path) as server:
        yield server


class _ObjectRunner:
    def __init__(self, lean: Lean, deadline: float) -> None:
        self.lean = lean
        self.deadline = deadline
        self.observe: NoteLeanRun | None = None

    def run(self, job: Path, text: str, overlay: Path | None = None, timeout: float = 30) -> LeanResult:
        remaining = self.deadline - time.monotonic()
        result = self.lean.run(job, text, overlay, timeout=min(timeout, max(0.05, remaining)))
        if self.observe is not None:
            self.observe(result)
        return result


def _package(job: AgentTarget) -> Package:
    """The package the session checks proofs in: the audited project, or the target set's registry upstream."""
    return job.project.open() if job.project is not None else load_upstream(job.targets.upstream)


def _check_limit(config: AgentConfig) -> int:
    # Every adapter, Codex included, waits `tool_timeout_sec` (check_seconds plus a transport margin) for a call:
    # Codex 0.172.0 returns tool results after 90, 150 and 300 s with that set (#365).
    return min(config.check_seconds, config.max_seconds_per_target)


def _checker(job: AgentTarget, package: Package, views: Path, config: AgentConfig,
             resolve: AssignmentResolver | None) -> ProofChecker:
    """The session's trusted checker for the one target of `job`."""
    ts = job.targets
    target, = ts.targets
    trusted = refute_job(ts, target, job.signature, catalog_context=f"{catalog.version()}:{named_objects_version()}",
                         resolve=resolve, forbidden_modules=job.forbidden_modules)
    return ProofChecker(trusted, package, views, overlay=job.overlay,
                        limits=ProofLimits(seconds=_check_limit(config)))


def _goal_worker(path: Path, socket_path: Path, job: _Job, target: GoalTarget) -> None:
    goal = target.goal
    package = target.project.open() if target.project is not None else load_upstream(goal.upstream)
    checker = ProofChecker(goal.job(), package, path.parent / "views", overlay=target.overlay,
                           limits=ProofLimits(seconds=_check_limit(job.config)))
    # Check the allowed import closure before any untrusted client enters the session.
    (path / JOB_KEY).write_text(checker.job_key, encoding="utf-8")
    with ProofLedger(path / "proofs") as ledger:
        def check(request: ProofRequest) -> ProofResult:
            return ledger.check(checker, request, source=job.config.adapter, work=path / "work", deadline=job.deadline)

        tools = Tools(goal.target, job.deadline, job.config.max_checks_per_target, check, None, ledger,
                      job.config.adapter, lambda state: _write(path / "state.json", state))
        tools.goal = goal
        _serve(path, socket_path, tools, job.deadline)


def _serve(path: Path, socket_path: Path, tools: Tools, deadline: float) -> None:
    stop = path / "stop"
    with mcp_server(tools, socket_path) as server:
        server.timeout = 0.1
        (path / "endpoint.tmp").write_text(server.route, encoding="utf-8")
        (path / "endpoint.tmp").replace(path / "endpoint")
        while time.monotonic() < deadline and not stop.exists():
            server.handle_request()
            server.raise_if_failed()
    server.raise_if_failed()


def _worker(path: Path, socket_path: Path) -> None:
    job = _Job.model_validate_json((path / "input.json").read_bytes())
    if isinstance(job.target, GoalTarget):
        _goal_worker(path, socket_path, job, job.target)
        return
    ts, sig = job.target.targets, job.target.signature
    target, = ts.targets
    package = _package(job.target)
    lean = _ObjectRunner(Lean(package, path.parent / "cache"), job.deadline)
    overlay = job.target.overlay
    objects = ObjectSource(ts, target, sig, lean, path / "objects", overlay=overlay,
                           timeout=min(job.config.check_seconds, job.config.max_seconds_per_target))

    def resolve(keys: tuple[AssignmentKey, ...], observe: NoteLeanRun) -> catalog.Assignment:
        lean.observe = observe
        try:
            return objects.resolve(tuple(ObjectKey.model_validate(key.model_dump()) for key in keys))
        except (InvalidObjectSelection, ObjectQueryLimit, ValidationError) as e:
            raise InvalidAssignment(_diagnostic(e)) from e
        except ObjectValidationInterrupted as e:
            raise AssignmentInterrupted(clean_detail(str(e))) from e
        finally:
            lean.observe = None

    checker = _checker(job.target, package, path.parent / "views", job.config, resolve)
    # Check the allowed import closure before any untrusted client enters the session.
    (path / JOB_KEY).write_text(checker.job_key, encoding="utf-8")
    with ProofLedger(path / "proofs") as ledger:
        def check(request: ProofRequest) -> ProofResult:
            return ledger.check(checker, request, source=job.config.adapter, work=path / "work", deadline=job.deadline)

        tools = Tools(target.id, job.deadline, job.config.max_checks_per_target, check, objects, ledger,
                      job.config.adapter, lambda state: _write(path / "state.json", state))
        _serve(path, socket_path, tools, job.deadline)


def read_target(output: Path) -> AgentTarget | GoalTarget:
    """The target a session in `output` was given, as its `input.json` records it."""
    return _Job.model_validate_json((output / "input.json").read_bytes()).target


_GOAL_TASKS: dict[str, str] = {
    "prove": "Prove the reading of a statement claim: the manuscript's side of the claim, stated below as Lean "
             "prints it, from the published development.",
    "hypotheses": "Prove the proposition below about the published theorem's hypotheses or predicates.",
}


# A prove goal without designated evidence is a step 2 claim or an open statement (checks.definitions.prove_goal).
_CLAIM_TASK: str = (
    "Prove the proposition below as it stands. It may be true or false. The project or the source below declares it, "
    "and perhaps propositions like it, with a proof that does not count: one by `sorry`, or one that uses axioms "
    "other than Lean's standard three. A proof that cites such a declaration is rejected.")


def _definitions(definitions: tuple[str, ...]) -> str:
    if not definitions:
        return ""
    return ("\n\nThe project's own definitions behind the goal, as Lean prints them after elaboration "
            "(proofs are omitted):\n\n" + "\n\n".join(definitions) + "\n")


def _goal_prompt(target: GoalTarget) -> str:
    goal = target.goal
    task = _CLAIM_TASK if goal.kind == "prove" and goal.designated_evidence is None else _GOAL_TASKS[goal.kind]
    return (
        f"{task} Your goal is `{target.statement}`. Submit a Lean proof for independent replay. "
        "Use only the `submit_proof` tool on `refuto`, with `patch.tactics` containing Lean tactics. Do not write "
        "files or run commands. Use the tool replies to revise your proof. Stop after the tool reports a replayed "
        "proof, or when you cannot find one.\n\n"
        f"Allowed imports: {', '.join(goal.imports)}\n\n{goal.preamble}{_definitions(target.definitions)}"
    )


def _points(points: tuple[str, ...]) -> str:
    if not points:
        return ""
    return ("\n\nThe published theorem, which is proved, states the same conclusion under other premises, so a "
            "counterexample, if there is one, lies where one of the theorem's premises fails. At each of these "
            "values Lean proved that the statement's premises on those variables hold and the named premise of the "
            "theorem fails. They are places to test, not counterexamples:\n\n"
            + "\n".join(f"- {point}" for point in points) + "\n")


def _prompt(job: AgentTarget | GoalTarget) -> str:
    if isinstance(job, GoalTarget):
        return _goal_prompt(job)
    ts = job.targets
    target, = ts.targets
    source = "\n".join(ts.blocks[block] for block in target.blocks)
    if job.statement is not None:
        source = f"Statement of {target.const}: {job.statement}\n\n{source}"
    return (
        f"Refute the original Lean declaration {target.const} as written. Let P be its statement. "
        "Your goal is False under the assumption `h : P`. Submit a proof of `P → False` for independent replay. "
        "A counterexample can be part of the proof; finding or reporting one is not a separate goal. "
        "Pointing out a gap in a proof of P does not refute P. Use only the two tools on `refuto`. "
        "Call `submit_refutation` with `patch.tactics` containing Lean tactics. Assignment keys are optional; "
        "use `list_objects` only if helpful. Do not write files or run commands. Use the tool replies to revise "
        "your proof. Stop after the tool reports a replayed refutation, or when you cannot find one.\n\n"
        f"Allowed imports: {', '.join(ts.imports)}\n\n{source}{_definitions(job.definitions)}{_points(job.points)}"
    )


def session_key(job_key: str, target: AgentTarget | GoalTarget, config: AgentConfig, cli_sha256: str) -> str:
    """What a session depends on, by content: two sessions with one key are two tries of one experiment.

    `job_key` covers the goal and the compiled import closure, an edit's overlay included, and holds no path. The
    rest is what the agent is told, its limits and model, the CLI, and the checker and object list that answer it."""
    parts = [job_key, _prompt(target), config.model_dump_json(), cli_sha256, EXPR.read_text(), WORKER.read_text(),
             VERIFIER.read_text(), COMPAT.read_text(), catalog.version(), named_objects_version()]
    return sha256(json.dumps(parts).encode()).hexdigest()


def _placed(target: AgentTarget | GoalTarget) -> AgentTarget | GoalTarget:
    """`target` without where its project and overlay are."""
    return target.model_copy(update={"overlay": None, "project": None})


def reuse_session(target: AgentTarget | GoalTarget, config: AgentConfig, output: Path, earlier: Path,
                  job_key: Callable[[], str], cli_sha256: str) -> SessionRecord | None:
    """Copy to `output` a session of the arm directory `earlier` that ran to an end on the same experiment.

    None if there is none. `job_key` is called only when everything else agrees: it measures compiled modules.
    The copy names `target` as this run has it, and its certificate still has to replay here."""
    target_id = target.goal.id if isinstance(target, GoalTarget) else target.targets.targets[0].id
    for path in sorted(earlier.glob("session-*")):
        if not (path / "session.json").is_file():
            continue  # the earlier run was stopped during this session
        record = SessionRecord.model_validate_json((path / "session.json").read_bytes())
        if record.target != target_id or record.key is None or record.outcome not in WORKED:
            continue
        job = _Job.model_validate_json((path / "input.json").read_bytes())
        if (job.config != config or _placed(job.target) != _placed(target)
                or record.key != session_key(job_key(), target, config, cli_sha256)):
            continue
        record = record.model_copy(update={"reused_from": record.reused_from or str(path)})
        copy = output.with_name(f"copying-{output.name}")
        shutil.copytree(path, copy, symlinks=True)
        _write(copy / "input.json", job.model_copy(update={"target": target}))
        _write(copy / "session.json", record)
        copy.rename(output)
        return record
    return None


def share_key(target: GoalTarget, config: AgentConfig, goal_key: str, cli_sha256: str) -> str:
    """What a session on `target` depends on, by content, without the theorem and obligation the goal names.

    `goal_key` is the checker's `ProofChecker.goal_key`. Two hypotheses goals of one build with one share key are
    one experiment: the agent is told the same, and its checker accepts the same proofs (#308)."""
    anonymous = _placed(target).model_dump_json(exclude={"goal": {"target", "obligation"}})
    return sha256(json.dumps([session_key(goal_key, target, config, cli_sha256), anonymous]).encode()).hexdigest()


def share_session(target: GoalTarget, config: AgentConfig, output: Path, source: Path, job_key: str,
                  cli_sha256: str) -> SessionRecord | None:
    """Copy to `output` the session in `source`, which another goal of this run with the same `share_key` ran.

    None unless that session ran to an end without a certificate: a certificate is scoped to its own goal's
    `job_key`, so a certified goal's peers run their own sessions. The copy names `target` and is keyed by
    `job_key`, this goal's own, so a later run can reuse it as this goal's session."""
    record = SessionRecord.model_validate_json((source / "session.json").read_bytes())
    if record.outcome not in WORKED or record.outcome == "certified":
        return None
    job = _Job.model_validate_json((source / "input.json").read_bytes())
    record = record.model_copy(update={"target": target.goal.id,
                                       "key": session_key(job_key, target, config, cli_sha256),
                                       "reused_from": record.reused_from or str(source)})
    copy = output.with_name(f"copying-{output.name}")
    shutil.copytree(source, copy, symlinks=True)
    _write(copy / "input.json", job.model_copy(update={"target": target}))
    (copy / JOB_KEY).write_text(job_key, encoding="utf-8")
    _write(copy / "session.json", record)
    copy.rename(output)
    return record


def run_session(target: AgentTarget | GoalTarget, config: AgentConfig, output: Path) -> SessionRecord:
    start = time.monotonic()
    deadline = start + config.max_seconds_per_target
    target_id = target.goal.id if isinstance(target, GoalTarget) else target.targets.targets[0].id
    output.mkdir(mode=0o700)
    _write(output / "input.json", _Job(target=target, config=config, deadline=deadline))
    state_path = output / "state.json"
    adapter: AdapterResult | None = None
    outcome: Outcome = "failed"
    reason: str | None = None
    # The worker gets no HOME or XDG_CACHE_HOME: name the work directory this process resolved.
    env = {"PATH": os.defpath, "LANG": "C.UTF-8", "REFUTO_STAGE0_RUNTIME": "bwrap",
           "REFUTO_STAGE0_WORK": str(default_work())}
    try:
        with TemporaryDirectory(prefix="refuto-mcp-", dir="/tmp") as socket_dir, (output / "worker.log").open("xb") as err:
            proof_socket = Path(socket_dir) / "mcp.sock"
            proc = subprocess.Popen([sys.executable, "-m", __name__, str(output), str(proof_socket)],
                                    env=env, stdin=subprocess.DEVNULL, stdout=err, stderr=err)
            cutoff = Event()

            def expire_worker() -> None:
                if proc.poll() is None:
                    cutoff.set()
                    with suppress(ProcessLookupError):
                        proc.kill()

            timer = Timer(max(0, deadline - time.monotonic()), expire_worker)
            timer.start()
            try:
                endpoint_file = output / "endpoint"
                while not endpoint_file.exists() and proc.poll() is None and time.monotonic() < deadline:
                    time.sleep(0.025)
                if time.monotonic() >= deadline:
                    outcome = "time-limit"
                elif proc.poll() is not None:
                    if (output / INFRA_ERROR).is_file():
                        outcome, reason = "infra-error", _service_reason(output)
                    else:
                        raise RuntimeError(f"proof service failed before startup; see {output / 'worker.log'}")
                else:
                    def finished() -> bool:
                        status = _state(state_path)
                        if proc.poll() not in (None, 0) and not cutoff.is_set():
                            if (output / INFRA_ERROR).is_file():
                                return True  # stop the CLI: the session ends as an infra-error
                            raise RuntimeError(f"proof service failed; see {output / 'worker.log'}")
                        return status.should_stop_cli(config)

                    tools = PROOF_TOOLS if isinstance(target, GoalTarget) else TOOLS
                    adapter = run_adapter(config, endpoint_file.read_text(), proof_socket, _prompt(target),
                                          output, deadline, finished, tools)
                    if not adapter.expired and not adapter.stopped and proc.poll() is None:
                        (output / "stop").touch()
                        proc.wait()
                    service_failed = proc.poll() not in (None, 0) and not cutoff.is_set()
                    if service_failed and not (output / INFRA_ERROR).is_file():
                        raise RuntimeError(f"proof service failed; see {output / 'worker.log'}")
                    if cutoff.is_set() and not adapter.expired:
                        adapter = adapter.model_copy(update={"expired": True})
                    state = _state(state_path)
                    outcome = _outcome(adapter, state, config)
                    if service_failed and outcome != "certified":
                        outcome, reason = "infra-error", _service_reason(output)
                    elif outcome == "infra-error":
                        reason = f"{config.adapter}: {adapter.audit.capacity}"
                    if outcome == "certified":
                        (output / "proofs").rename(output / "accepted")
                    elif outcome == "failed":
                        raise RuntimeError(f"{config.adapter} did not finish a valid session; see {output}")
            finally:
                timer.cancel()
                timer.join()
                if proc.poll() is None:
                    proc.kill()
                proc.wait()
    finally:
        key = None
        if adapter is not None and adapter.cli_sha256 is not None:
            key = session_key((output / JOB_KEY).read_text(encoding="utf-8"), target, config, adapter.cli_sha256)
        record = SessionRecord(target=target_id, outcome=outcome, state=_state(state_path),
                               seconds=time.monotonic() - start, adapter=adapter, key=key, reason=reason)
        _write(output / "session.json", record)
    return record


def _service_reason(output: Path) -> str:
    return f"proof service: {(output / INFRA_ERROR).read_text(encoding='utf-8').strip()}"


def _outcome(adapter: AdapterResult, state: SessionState, config: AgentConfig) -> Outcome:
    """How the session ended, from its transcript's audit and the proof service's state. A session that would fail
    while the vendor reported that its model is at capacity or overloaded ended on the vendor's infrastructure."""
    outcome = _ended(adapter, state, config)
    return "infra-error" if outcome == "failed" and adapter.audit.capacity is not None else outcome


def _ended(adapter: AdapterResult, state: SessionState, config: AgentConfig) -> Outcome:
    audit = adapter.audit
    if audit.violation is not None:
        if not state.tool_listed and adapter.exit_status != 0 and not adapter.expired:
            return "failed"
        return "invalid-isolation"
    clean_exit = adapter.exit_status == 0 and audit.terminal
    host_ended = adapter.stopped or adapter.expired
    if state.tool_listed and state.certified and audit.submitted and (clean_exit or host_ended):
        return "certified"
    if audit.failed or (audit.cut and not host_ended):
        if adapter.expired and state.tool_listed and audit.responded:
            return "time-limit"
        return "failed"
    if state.tool_listed and (clean_exit or host_ended):
        if state.certified:
            return "certified" if audit.submitted else "failed"
        if state.settled_checks >= config.max_checks_per_target:
            return "check-limit"
    if adapter.expired:
        # The vendor sent no model event before the deadline: the goal was not tried.
        return "time-limit" if audit.responded else "no-response"
    if state.tool_listed and clean_exit and state.checks == state.settled_checks:
        return "no-finding"
    return "failed"


def _main(path: Path, socket_path: Path) -> None:
    """The proof service's process: on an infrastructure failure it writes the reason to `INFRA_ERROR` and stops."""
    try:
        _worker(path, socket_path)
    except SandboxTimeout as error:
        (path / INFRA_ERROR).write_text(f"{error}\n", encoding="utf-8")
        raise


if __name__ == "__main__":
    _main(Path(sys.argv[1]), Path(sys.argv[2]))
