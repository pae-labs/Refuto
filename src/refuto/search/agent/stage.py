"""Run one vendor agent arm on every target of a target set and replay what it certifies."""
from __future__ import annotations

import os
import socket
import time
from collections.abc import Callable, Mapping, Sequence
from concurrent.futures import CancelledError, ThreadPoolExecutor
from dataclasses import dataclass, replace
from pathlib import Path
from threading import Event
from typing import Literal

from pydantic import BaseModel, ConfigDict, Field, ValidationError, model_validator

from ...kernel import render
from ...kernel.lean import Lean, LeanInvocationError, Package, SandboxTimeout, reached
from ...kernel.project import ProjectRef
from ...kernel.axioms import print_order
from ...kernel.proof import (GOAL_STATEMENT, HostGoal, ProofArtifact, ProofChecker, ProofKind, ProofLimits,
                             ReplayResult, ReplayStatus, refute_job, render_goal_statement, replay_settled)
from ...kernel.targets import TargetSet, parse_definitions, parse_statements
from .. import catalog, loop
from ..object_source import named_objects_version
from ..seen import CompletedProofRecord
from .adapters import AgentConfig, wait_for_login
from .binaries import stored_cli
from .session import (WORKED, AgentTarget, Outcome, GoalTarget, SessionRecord, SessionState, read_target, reuse_session,
                      run_session, share_key, share_session)

AGENT_RUN: str = "agent.json"
ACCEPTED: frozenset[str] = frozenset({"refuted", "proved"})  # the replay statuses that certify a goal
SUMMARY: str = "summary.json"
REPLAY: str = "replay.tsv"
# Seconds to wait before each further try of a session that ended as `infra-error`: two more tries, the vendor's
# capacity or the host's load given minutes to recover.
INFRA_BACKOFF: tuple[float, ...] = (60.0, 300.0)


class _Record(BaseModel):
    model_config = ConfigDict(frozen=True, extra="forbid")


class AgentRun(_Record):
    config: AgentConfig
    target_set: str
    targets: tuple[str, ...]
    directory: Path  # the stage directory when the arm ran; a moved run compares its overlay by position
    overlay: Path | None
    forbidden_modules: tuple[str, ...]
    jobs: int
    project: ProjectRef | None = None


class UsageTotals(_Record):
    sessions_reporting: int
    input_tokens: int
    cached_input_tokens: int
    output_tokens: int
    cost_usd: float | None  # None unless every reporting session gave a cost


class ReplayRow(_Record):
    """One line of replay.tsv: target, replay status, certificate (relative to the stage directory), and for a
    `refuted` row the replay's axiom report, written as recheck.tsv writes it: in `#print axioms` order,
    space-separated, `none` when empty. The checker collects axioms in traversal order; the row sorts them.

    An archived run wrote no axiom column; its rows read with `axioms` None."""
    target: str
    status: ReplayStatus
    certificate: str
    axioms: tuple[str, ...] | None = None

    @model_validator(mode="after")
    def _axioms_of_a_refutation(self) -> ReplayRow:
        if self.axioms is not None and (self.status not in ACCEPTED or self.axioms != print_order(self.axioms)
                                        or not all(self.axioms) or "none" in self.axioms):
            raise ValueError(f"{self.target}: only a refuted or proved row records axioms, in `#print axioms` order")
        return self

    def line(self) -> str:
        fields = [self.target, self.status, self.certificate]
        if self.axioms is not None:
            fields.append(" ".join(self.axioms) or "none")
        return "\t".join(fields) + "\n"


def read_replay(path: Path) -> list[ReplayRow]:
    """The rows of a stage's replay.tsv. Raises ValueError (a ValidationError among them) on a malformed row, or
    when only some `refuted` rows record their axioms."""
    rows: list[ReplayRow] = []
    for line in path.read_text().splitlines():
        fields = line.split("\t")
        if len(fields) not in (3, 4) or not all(fields):
            raise ValueError(f"{path}: malformed row {line!r}")
        axioms: tuple[str, ...] | None = None
        if len(fields) == 4:
            axioms = () if fields[3] == "none" else tuple(fields[3].split(" "))
        rows.append(ReplayRow.model_validate(
            {"target": fields[0], "status": fields[1], "certificate": fields[2], "axioms": axioms}))
    if len({row.axioms is None for row in rows if row.status in ACCEPTED}) > 1:
        raise ValueError(f"{path}: only some refuted or proved rows record their axioms")
    return rows


class StageSummary(_Record):
    sessions: tuple[SessionRecord, ...]
    certified: tuple[str, ...]  # targets whose accepted certificate replayed as `refuted`
    # the replayed certificate of each certified target, in the same order, relative to the stage directory
    certificates: tuple[str, ...] = ()
    invalid_sessions: tuple[str, ...]
    not_attempted: tuple[str, ...]
    usage: UsageTotals
    # targets whose session ended as `infra-error` on every try, in order
    infra_errors: tuple[str, ...] = Field(default=(), exclude_if=lambda value: not value)

    def worked(self) -> bool:
        """Whether some session ran to an end on its goal, rather than failing or never starting."""
        return any(session.outcome in WORKED for session in self.sessions)


# How one arm's session on one refute target ended, as evidence about that target alone:
#   refuted            its certificate replayed as `refuted`
#   replay-unresolved  it claimed a certificate whose fresh replay did not settle (interrupted, or never replayed)
#   no-finding         it ran to an end without a certificate
#   cut-off            a time or check limit stopped it without a certificate
#   failed             it failed, broke isolation, or its certificate was rejected on replay
#   no-response        the model never answered, even when the session was run once more
#   infra-error        an infrastructure failure ended it on every try (`SessionRecord.reason`): no verdict, no search
#   not-attempted      the arm ran no session on it (no Lean signature)
type TargetOutcome = Literal["refuted", "replay-unresolved", "no-finding", "cut-off", "failed", "no-response",
                             "infra-error", "not-attempted"]
_SESSION_OUTCOME: dict[Outcome, TargetOutcome] = {
    "no-finding": "no-finding", "check-limit": "cut-off", "time-limit": "cut-off", "no-response": "no-response",
    "invalid-isolation": "failed", "failed": "failed", "infra-error": "infra-error"}
_REPLAY_OUTCOME: dict[ReplayStatus, TargetOutcome] = {
    "refuted": "refuted", "interrupted": "replay-unresolved", "rejected": "failed", "proved": "failed"}


def target_outcomes(summary: StageSummary, replay: Sequence[ReplayRow],
                    targets: Sequence[str]) -> dict[str, TargetOutcome]:
    """How the arm's session on each of `targets` ended (`TargetOutcome`), read from its summary and replay.tsv."""
    sessions = {session.target: session.outcome for session in summary.sessions}
    replayed = {row.target: row.status for row in replay}
    outcomes: dict[str, TargetOutcome] = {}
    for target in targets:
        outcome = sessions.get(target)
        if outcome is None:
            outcomes[target] = "not-attempted"
        elif outcome == "certified":
            status = replayed.get(target)
            outcomes[target] = "replay-unresolved" if status is None else _REPLAY_OUTCOME[status]
        else:
            outcomes[target] = _SESSION_OUTCOME[outcome]
    return outcomes


def target_view(ts: TargetSet, target_id: str, *, shared_blocks: bool) -> TargetSet:
    """One target with only its own blocks. A shared block is kept only when `shared_blocks` is set."""
    target = next(t for t in ts.targets if t.id == target_id)
    siblings = [t.id for t in ts.targets if t.id != target_id and t.block in target.blocks]
    if siblings and not shared_blocks:
        raise ValueError(f"{target_id}: target source also includes {', '.join(siblings)}; use a target-scoped source")
    return replace(ts, targets=[target], blocks={name: ts.blocks[name] for name in target.blocks})


def statements(ts: TargetSet, lean: loop.Runner, run_dir: Path, overlay: Path | None = None) -> dict[str, str]:
    """The type of each target's declaration, pretty-printed, by constant; a name Lean cannot resolve is missing."""
    job = run_dir / "statement"
    res = lean.run(job, render.render_statements(ts), overlay)
    log = job / "lean.log"
    if not reached(res, f"{render.STATEMENTS_END}\n", log):
        raise LeanInvocationError(f"the statement pass was stopped (exit status {res.returncode}); see {log}")
    return parse_statements(res.output)


def definitions(ts: TargetSet, lean: loop.Runner, run_dir: Path, overlay: Path | None = None) -> dict[str, tuple[str, ...]]:
    """The project's own definitions each target's statement uses, as Lean prints them, by constant. With an overlay
    they are the edited ones."""
    job = run_dir / "definitions"
    res = lean.run(job, render.render_definitions(ts), overlay)
    log = job / "lean.log"
    if not reached(res, f"{render.STATEMENTS_END}\n", log):
        raise LeanInvocationError(f"the definitions pass was stopped (exit status {res.returncode}); see {log}")
    found = parse_definitions(res.output)
    if missing := [t.id for t in ts.targets if t.const not in found]:
        raise RuntimeError(f"{', '.join(missing)}: Lean did not print the definitions of the statement; see {log}")
    return found


def _accepted(session: Path, target_id: str, kind: ProofKind = "refute") -> Path | None:
    """The session's one accepted certificate of `target_id` for a job of `kind`; None unless its ledger holds
    exactly one."""
    rows = [CompletedProofRecord.model_validate_json(line)
            for line in (session / "accepted" / "seen.jsonl").read_text(encoding="utf-8").splitlines() if line.strip()]
    status = "refuted" if kind == "refute" else "proved"
    certificates = [row.certificate for row in rows
                    if row.kind == kind and row.target == target_id and row.status == status]
    if len(certificates) != 1 or certificates[0] is None:
        return None
    return session / "accepted" / certificates[0]


def _accepted_certificate(session: Path, target_id: str, kind: ProofKind = "refute") -> Path:
    certificate = _accepted(session, target_id, kind)
    if certificate is None:
        raise RuntimeError(f"{session}: a certified session must hold exactly one accepted certificate")
    return certificate


def _checker(job: AgentTarget, config: AgentConfig, package: Package, cache: Path) -> ProofChecker:
    """A checker for the one target of `job` that shares nothing with the session."""
    ts = job.targets
    target, = ts.targets
    trusted = refute_job(ts, target, job.signature, catalog_context=f"{catalog.version()}:{named_objects_version()}",
                         forbidden_modules=job.forbidden_modules)
    return ProofChecker(trusted, package, cache, overlay=job.overlay,
                        limits=ProofLimits(seconds=min(config.check_seconds, config.max_seconds_per_target)))


def _replay(job: AgentTarget, config: AgentConfig, certificate: Path, package: Package, cache: Path,
            work: Path) -> ReplayResult:
    """Replay one accepted certificate in a checker that shares nothing with the session."""
    artifact = ProofArtifact.model_validate_json(certificate.read_bytes())
    return replay_settled(_checker(job, config, package, cache), artifact, work)


def _rejected(detail: str) -> ReplayResult:
    return ReplayResult(status="rejected", detail=detail)


def replay_arm(ts: TargetSet, out: Path, run: AgentRun, summary: StageSummary, package: Package, work: Path, *,
               shared_blocks: bool, overlay: Path | None) -> list[tuple[str, ReplayResult]]:
    """Replay again each certificate `summary` lists for the arm in `out`: (target, result) in its order.

    `ts` is the searched target set rebuilt by the caller, and `run` the arm's record, whose configuration,
    overlay and forbidden modules the caller has checked. `overlay` is where the recorded overlay is now (the
    run directory may have moved since); the replay compiles against it. Each job is built from `ts` and a
    signature Lean computes now; a session whose recorded target differs (its overlay aside from `run.overlay`),
    or a certificate its ledger does not hold, is `rejected`. Each replay runs in a fresh checker and cache
    under `work`."""
    if not summary.certified:
        return []
    known = set(run.targets) & {t.id for t in ts.targets}
    if (len(summary.certified) != len(summary.certificates) or len(set(summary.certified)) != len(summary.certified)
            or not set(summary.certified) <= known):
        return [(target, _rejected("the summary does not list one certificate per target the arm was given"))
                for target in summary.certified]
    lean = Lean(package, work / "cache")
    certified = replace(ts, targets=[t for t in ts.targets if t.id in set(summary.certified)])
    sigs = loop.signatures(certified, lean, work / "signatures", overlay)
    rows: list[tuple[str, ReplayResult]] = []
    for n, (target_id, relative) in enumerate(zip(summary.certified, summary.certificates, strict=True), 1):
        parts = Path(relative).parts
        session = (out / parts[0]).resolve() if parts else out.resolve()
        certificate = (out / relative).resolve()
        if (session.parent != out.resolve() or not session.name.startswith("session-")
                or not certificate.is_relative_to(session / "accepted")):
            rows.append((target_id, _rejected(f"{relative}: not an accepted certificate of a session of the arm")))
            continue
        view = target_view(ts, target_id, shared_blocks=shared_blocks)
        sig = sigs.get(view.targets[0].const)
        if sig is None:
            rows.append((target_id, _rejected("the rebuilt target has no signature")))
            continue
        recorded = read_target(session)
        if not isinstance(recorded, AgentTarget):
            rows.append((target_id, _rejected(f"{session.name}: the session was given no refute goal")))
            continue
        job = AgentTarget(targets=view, signature=sig, forbidden_modules=run.forbidden_modules, overlay=overlay,
                          project=run.project, statement=recorded.statement, definitions=recorded.definitions,
                          points=recorded.points)
        if recorded.overlay != run.overlay or recorded.model_copy(update={"overlay": overlay}) != job:
            rows.append((target_id, _rejected(f"{session.name}: the session's target differs from the rebuilt one")))
            continue
        accepted = _accepted(session, target_id)
        if accepted is None or accepted.resolve() != certificate:
            rows.append((target_id, _rejected(f"{relative}: not the certificate the session accepted")))
            continue
        try:
            artifact = ProofArtifact.model_validate_json(certificate.read_bytes())
        except ValidationError:
            rows.append((target_id, _rejected(f"{relative}: not a proof artifact")))
            continue
        result = replay_settled(_checker(job, run.config, package, work / "views"), artifact, work / f"replay-{n:04d}")
        rows.append((target_id, result))
    return rows


def _usage(records: tuple[SessionRecord, ...]) -> UsageTotals:
    usages = [r.adapter.audit.usage for r in records if r.adapter is not None and r.adapter.audit.usage is not None]
    costs = [u.cost_usd for u in usages]
    return UsageTotals(sessions_reporting=len(usages),
                       input_tokens=sum(u.input_tokens or 0 for u in usages),
                       cached_input_tokens=sum(u.cached_input_tokens or 0 for u in usages),
                       output_tokens=sum(u.output_tokens or 0 for u in usages),
                       cost_usd=sum(c for c in costs if c is not None) if usages and None not in costs else None)


@dataclass(frozen=True)
class EarlierRun:
    """An audit run whose finished sessions may stand in for this run's, arm directory by arm directory."""

    run: Path  # this run's directory
    earlier: Path

    def arm(self, out: Path) -> Path:
        """Where the earlier run has the arm that this run puts in `out`."""
        return self.earlier / out.resolve().relative_to(self.run.resolve())


class _Owner(_Record):
    host: str
    pid: int


class _Shared(_Record):
    session: Path | None  # None: the owner stopped without a session its peers may copy


SHARED_OWNER: str = "owner.json"
SHARED_SESSION: str = "session.json"


@dataclass(frozen=True)
class SharedGoals:
    """The hypotheses goals that the subjects of one audit run have started, one directory per `share_key` (#308).

    The first session to claim a key runs, and then names its session directory; a later session with that key
    waits for it and copies it (`share_session`). The directory belongs to one run, so one build, and the key
    covers the arm, so arms and builds never share. Claims are directories, which subject processes create
    atomically."""

    directory: Path
    poll_seconds: float = 5.0

    def claim(self, key: str) -> bool:
        """Whether this process now owns `key`; False when another session claimed it first."""
        self.directory.mkdir(parents=True, exist_ok=True)
        slot = self.directory / key
        try:
            slot.mkdir()
        except FileExistsError:
            return False
        _atomic(slot / SHARED_OWNER, _Owner(host=socket.gethostname(), pid=os.getpid()))
        return True

    def publish(self, key: str, session: Path | None) -> None:
        _atomic(self.directory / key / SHARED_SESSION, _Shared(session=session))

    def wait(self, key: str) -> Path | None:
        """The session directory the owner of `key` published, once it has. Raises when the owner's process is
        gone without publishing: its subject stopped, and a peer must not report a session nobody finished."""
        slot = self.directory / key
        while True:
            if (slot / SHARED_SESSION).is_file():
                return _Shared.model_validate_json((slot / SHARED_SESSION).read_bytes()).session
            if (slot / SHARED_OWNER).is_file():
                owner = _Owner.model_validate_json((slot / SHARED_OWNER).read_bytes())
                if owner.host == socket.gethostname() and not _alive(owner.pid) and not (slot / SHARED_SESSION).is_file():
                    raise RuntimeError(f"{slot}: the process {owner.pid} that ran this goal stopped without a session")
            time.sleep(self.poll_seconds)


def _atomic(path: Path, model: BaseModel) -> None:
    temporary = path.with_name(f"{path.name}.tmp")
    temporary.write_text(model.model_dump_json() + "\n", encoding="utf-8")
    temporary.replace(path)


def _alive(pid: int) -> bool:
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return False
    except PermissionError:
        return True
    return True


def _run_sessions[T: (AgentTarget, GoalTarget)](sessions: Sequence[tuple[T, Path]], config: AgentConfig, jobs: int,
                                                 checker: Callable[[T], ProofChecker],
                                                 earlier: Path | None,
                                                 shared: SharedGoals | None = None) -> tuple[SessionRecord, ...]:
    """Run the sessions, `jobs` at a time; their records in order. A failed session ends the stage. A session in
    which the model never answered is run once more; the first try is kept as `no-response-NNNN`. A session that
    ends as `infra-error`, or whose reuse or sharing meets a SandboxTimeout, is run again after each pause of
    `INFRA_BACKOFF`, each such try kept as `infra-error-NNNN-K`; when the last try ends so too, its record stands and
    the other sessions go on.

    With `earlier`, the arm's directory in an earlier run, a session that ran to an end there on the same
    experiment is copied instead (`reuse_session`). With `shared`, a hypotheses goal that another session of the
    run claimed under the same `share_key` waits for that session and copies it (`share_session`); if it cannot,
    it runs its own. `checker` is the checker of a session's goal."""
    failed = Event()

    def attempt(job: T, path: Path) -> SessionRecord:
        # A worker freed by a failure must not start the next queued session.
        if failed.is_set():
            raise CancelledError
        owned: str | None = None
        published: Path | None = None
        try:
            if shared is not None and isinstance(job, GoalTarget) and job.goal.kind == "hypotheses":
                try:
                    own = checker(job)
                except SandboxTimeout:
                    # Without its checker the goal cannot share; its own session meets the failure as data.
                    return run(job, path)
                cli = stored_cli(config.adapter).sha256
                key = share_key(job, config, own.goal_key, cli)
                if shared.claim(key):
                    owned = key
                elif (source := shared.wait(key)) is not None:
                    copied = share_session(job, config, path, source, own.job_key, cli)
                    if copied is not None:
                        return copied
            record = run(job, path)
            published = path
            return record
        except BaseException:
            failed.set()
            raise
        finally:
            if owned is not None and shared is not None:
                shared.publish(owned, published)

    def run(job: T, path: Path) -> SessionRecord:
        number = path.name.removeprefix("session-")
        for n, pause in enumerate((*INFRA_BACKOFF, None), 1):
            try:
                record = once(job, path)
            except SandboxTimeout as error:
                record = _infra_record(job, path, f"{error}")
            if record.outcome != "infra-error" or pause is None:
                return record
            path.rename(path.with_name(f"infra-error-{number}-{n}"))
            time.sleep(pause)
        raise AssertionError("unreachable: the last try returns")

    def once(job: T, path: Path) -> SessionRecord:
        if earlier is not None:
            reused = reuse_session(job, config, path, earlier, lambda: checker(job).job_key,
                                   stored_cli(config.adapter).sha256)
            if reused is not None:
                return reused
        wait_for_login(config)
        record = run_session(job, config, path)
        silent = path.with_name(path.name.replace("session-", "no-response-", 1))
        if record.outcome == "no-response" and not silent.exists():
            path.rename(silent)
            wait_for_login(config)
            record = run_session(job, config, path)
        return record

    with ThreadPoolExecutor(jobs) as pool:
        futures = [pool.submit(attempt, job, path) for job, path in sessions]
        try:
            # Futures resolve in submission order, so the first failure re-raised is the real one.
            return tuple(future.result() for future in futures)
        except BaseException:
            pool.shutdown(cancel_futures=True)
            raise


def _infra_record(job: AgentTarget | GoalTarget, path: Path, reason: str) -> SessionRecord:
    """The record, in the new session directory `path`, of a session that never started: preparing it (the reuse
    check or the shared goal's checker) met an infrastructure failure."""
    target = job.goal.id if isinstance(job, GoalTarget) else job.targets.targets[0].id
    record = SessionRecord(target=target, outcome="infra-error", state=SessionState(), seconds=0.0, reason=reason)
    path.mkdir(mode=0o700)
    (path / "session.json").write_text(record.model_dump_json() + "\n", encoding="utf-8")
    return record


def goal_checker(goal: HostGoal, config: AgentConfig, package: Package, cache: Path,
                 overlay: Path | None) -> ProofChecker:
    """A checker for `goal` that shares nothing with the session."""
    return ProofChecker(goal.job(), package, cache, overlay=overlay,
                        limits=ProofLimits(seconds=min(config.check_seconds, config.max_seconds_per_target)))


class GoalText(_Record):
    statement: str  # the goal as Lean prints it
    definitions: tuple[str, ...]  # the project's own definitions it uses


def goal_statements(goals: Sequence[HostGoal], lean: loop.Runner, run_dir: Path, jobs: int = 1,
                    overlay: Path | None = None) -> dict[str, GoalText]:
    """What each goal's prompt states, by `HostGoal.id`: one statement pass per goal, `jobs` at a time.

    A goal Lean cannot state stops the stage: the checker could not state it either, so no proof of it could count."""
    def state(item: tuple[int, HostGoal]) -> tuple[str, GoalText | None]:
        n, goal = item
        job_dir = run_dir / "statement" / f"goal-{n:04d}"
        res = lean.run(job_dir, render_goal_statement(goal.job()), overlay)
        log = job_dir / "lean.log"
        if not reached(res, f"{render.STATEMENTS_END}\n", log):
            raise LeanInvocationError(f"the statement pass of {goal.id} was stopped (exit status {res.returncode}); "
                                      f"see {log}")
        statement = parse_statements(res.output).get(GOAL_STATEMENT)
        if statement is None:
            return goal.id, None
        used = parse_definitions(res.output).get(GOAL_STATEMENT)
        if used is None:
            raise RuntimeError(f"{goal.id}: Lean did not print the definitions of the goal; see {log}")
        return goal.id, GoalText(statement=statement, definitions=used)

    with ThreadPoolExecutor(jobs) as pool:
        found = dict(pool.map(state, enumerate(goals, 1)))
    if missing := [g for g, text in found.items() if text is None]:
        raise RuntimeError(f"{', '.join(missing)}: the goal does not elaborate; see {run_dir / 'statement'}")
    return {g: text for g, text in found.items() if text is not None}


def run_goals(goals: Sequence[HostGoal], config: AgentConfig, out: Path, *, package: Package,
              project: ProjectRef | None = None, overlay: Path | None = None, jobs: int = 1,
              reuse: EarlierRun | None = None, shared: SharedGoals | None = None) -> StageSummary:
    """Run one agent arm on every prove or hypotheses goal, `jobs` sessions at a time, into `out`; with `shared`,
    a hypotheses goal shares its session with the run's other goals of the same experiment (`_run_sessions`).

    Certified are the goals (`HostGoal.id`) whose accepted certificate replays as `proved` in a fresh checker."""
    if project is not None and project.open() != package:
        raise ValueError(f"{project.root}: the project reference does not open the stage's package")
    out.mkdir(parents=True, exist_ok=True)
    run = AgentRun(config=config, target_set="goals", targets=tuple(goal.id for goal in goals),
                   directory=out.resolve(), overlay=overlay, forbidden_modules=(), jobs=jobs, project=project)
    with (out / AGENT_RUN).open("x", encoding="utf-8") as f:
        f.write(run.model_dump_json(indent=2) + "\n")
    texts = goal_statements(goals, Lean(package, out / "cache"), out, jobs, overlay) if goals else {}
    sessions = [(GoalTarget(goal=goal, statement=texts[goal.id].statement, definitions=texts[goal.id].definitions,
                            overlay=overlay, project=project), out / f"session-{n:04d}") for n, goal in enumerate(goals, 1)]
    records = _run_sessions(
        sessions, config, jobs, lambda job: goal_checker(job.goal, config, package, out / "views", overlay),
        reuse.arm(out) if reuse is not None else None, shared)
    replayed: list[ReplayRow] = []
    for (job, path), record in zip(sessions, records, strict=True):
        if record.outcome != "certified":
            continue
        certificate = _accepted_certificate(path, job.goal.target, job.goal.kind)
        artifact = ProofArtifact.model_validate_json(certificate.read_bytes())
        result = replay_settled(goal_checker(job.goal, config, package, out / "replay" / "views", overlay),
                                artifact, out / "replay" / path.name)
        replayed.append(ReplayRow(target=job.goal.id, status=result.status,
                                  certificate=str(certificate.relative_to(out)),
                                  axioms=print_order(result.axioms) if result.status == "proved" else None))
    (out / REPLAY).write_text("".join(row.line() for row in replayed))
    proved = [row for row in replayed if row.status == "proved"]
    summary = StageSummary(sessions=records, certified=tuple(row.target for row in proved),
                           certificates=tuple(row.certificate for row in proved),
                           invalid_sessions=tuple(r.target for r in records if r.outcome == "invalid-isolation"),
                           not_attempted=(), usage=_usage(records),
                           infra_errors=tuple(r.target for r in records if r.outcome == "infra-error"))
    (out / SUMMARY).write_text(summary.model_dump_json(indent=2) + "\n")
    return summary


def run_stage(ts: TargetSet, config: AgentConfig, out: Path, *, package: Package, project: ProjectRef | None = None,
              overlay: Path | None = None, forbidden_modules: tuple[str, ...] = (), shared_blocks: bool,
              jobs: int = 1, reuse: EarlierRun | None = None,
              points: Mapping[str, tuple[str, ...]] | None = None) -> StageSummary:
    """Run one agent arm on every target of `ts`, `jobs` sessions at a time, into `out`. `points`, by target id,
    are the guard planner's points each target's prompt shows (checks.guard_plan.describe).

    A target without a Lean signature is not attempted. `package` is what the stage itself runs Lean in. For a
    project audit it is the opened project, and `project` says how each session's proof service opens it again."""
    if project is not None and project.open() != package:
        raise ValueError(f"{project.root}: the project reference does not open the stage's package")
    target_ids = tuple(t.id for t in ts.targets)
    not_attempted: list[str] = []
    views = [target_view(ts, target, shared_blocks=shared_blocks) for target in target_ids]
    out.mkdir(parents=True, exist_ok=True)
    run = AgentRun(config=config, target_set=ts.name, targets=target_ids, directory=out.resolve(), overlay=overlay,
                   forbidden_modules=forbidden_modules, jobs=jobs, project=project)
    with (out / AGENT_RUN).open("x", encoding="utf-8") as f:
        f.write(run.model_dump_json(indent=2) + "\n")
    sessions: list[tuple[AgentTarget, Path]] = []
    if views:
        lean = Lean(package, out / "cache")
        attempted = replace(ts, targets=[view.targets[0] for view in views])
        sigs = loop.signatures(attempted, lean, out, overlay)
        # An imported declaration (an empty own block) is not in the source the prompt shows.
        unseen = [t for t in attempted.targets if t.const in sigs and not ts.blocks[t.block].strip()]
        types = statements(replace(ts, targets=unseen), lean, out, overlay) if unseen else {}
        signed = [t for t in attempted.targets if t.const in sigs]
        used = definitions(replace(ts, targets=signed), lean, out, overlay) if signed else {}
        if missing := [t.id for t in unseen if t.const not in types]:
            raise RuntimeError(f"{', '.join(missing)}: no statement for a declaration that has a signature; "
                               f"see {out / 'statement' / 'lean.log'}")
        for view in views:
            t = view.targets[0]
            sig = sigs.get(t.const)
            if sig is None:
                not_attempted.append(t.id)
                continue
            job = AgentTarget(targets=view, signature=sig, forbidden_modules=forbidden_modules, overlay=overlay,
                              project=project, statement=types.get(t.const), definitions=used[t.const],
                              points=(points or {}).get(t.id, ()))
            sessions.append((job, out / f"session-{len(sessions) + 1:04d}"))

    records = _run_sessions(sessions, config, jobs, lambda job: _checker(job, config, package, out / "views"),
                            reuse.arm(out) if reuse is not None else None)
    replayed: list[ReplayRow] = []
    for (job, path), record in zip(sessions, records, strict=True):
        if record.outcome != "certified":
            continue
        certificate = _accepted_certificate(path, record.target)
        result = _replay(job, config, certificate, package, out / "replay" / "views", out / "replay" / path.name)
        replayed.append(ReplayRow(target=record.target, status=result.status,
                                  certificate=str(certificate.relative_to(out)),
                                  axioms=print_order(result.axioms) if result.status == "refuted" else None))
    (out / REPLAY).write_text("".join(row.line() for row in replayed))
    refuted = [row for row in replayed if row.status == "refuted"]
    summary = StageSummary(sessions=records, certified=tuple(row.target for row in refuted),
                           certificates=tuple(row.certificate for row in refuted),
                           invalid_sessions=tuple(r.target for r in records if r.outcome == "invalid-isolation"),
                           not_attempted=tuple(not_attempted), usage=_usage(records),
                           infra_errors=tuple(r.target for r in records if r.outcome == "infra-error"))
    (out / SUMMARY).write_text(summary.model_dump_json(indent=2) + "\n")
    return summary
