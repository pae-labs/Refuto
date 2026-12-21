"""Replay the arm certificates of an agent-mode project audit against another build of the same project.

Every goal an agent arm proves names declarations of the audited project: a statement, its negation, or a step 1
obligation about one theorem. Rebuilt against another build, such as the commit that fixed an error, the same goal
names that build's declarations. A certificate whose proof term still checks there does not depend on what changed
between the two builds. One that is rejected there shows nothing more: the term may use the change, or only the
old spelling of something the change kept. A goal the other build cannot state at all, because the change removed
or renamed a declaration it names, is reported as `unavailable`.
"""
from __future__ import annotations

import tempfile
from collections.abc import Iterator
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Literal

from ..kernel.lean import LeanInvocationError
from ..kernel.project import Project, ProjectError, ProjectRef
from ..kernel.proof import ProofArtifact, ProofChecker, ProofJob, ReplayStatus, refute_job, replay_settled
from ..search.agent.session import AgentTarget, GoalTarget, read_target
from . import report
from .project import _OPEN_FILE, _PLAN_FILE, PROJECT_FILE, ProjectAuditRecord, _inside, _WorkerPlan
from .report import _Model


class TransferRow(_Model):
    """One arm certificate replayed against the other build."""

    subject: str  # the subject's run directory, relative to the audit
    arm: str
    direction: report.AgentDirection
    goal: str  # the target id, or the obligation key of a step 1 goal
    certificate: str  # relative to the audit run directory
    # `refuted` or `proved`: the same proof term checks against the goal rebuilt at the other build. `rejected`: the
    # verifier refused the term there. `interrupted`: a resource limit stopped the check, which is no verdict.
    # `unavailable`: Lean reported no result, as when the goal names a declaration the other build does not have.
    status: TransferStatus
    detail: str


type TransferStatus = ReplayStatus | Literal["unavailable"]


def _no_verdict(exc: LeanInvocationError) -> str:
    """Why Lean reported no result: the lines it printed that name an error, or else the first line."""
    errors = [line for line in str(exc).splitlines() if "error" in line and "error code" not in line]
    return "\n".join(errors[:5]) or str(exc).splitlines()[0]


class _Certificate(_Model):
    subject: str
    arm: str
    direction: report.AgentDirection
    goal: str
    certificate: str
    session: str  # the session directory that accepted it, relative to the audit run directory


def _certificates(out: Path, state: ProjectAuditRecord) -> Iterator[_Certificate]:
    """Every certificate the arms of the audited subjects certified, in subject and config order."""
    for entry in state.subjects:
        if entry.status != "audited":
            continue
        path = _inside(out, entry.run)
        if entry.kind == "open":
            arms = report.OpenStatementReport.model_validate_json(_inside(out, path / _OPEN_FILE).read_bytes()).agents
        else:
            arms = report.AuditRecord.model_validate_json(_inside(out, path / report.AUDIT_FILE).read_bytes()).agents
        for arm in arms:
            for goal, certificate in zip(arm.certified, arm.certificates, strict=True):
                inside = Path(certificate).relative_to(arm.path)
                yield _Certificate(subject=entry.run, arm=arm.name, direction=arm.direction, goal=goal,
                                   certificate=(Path(entry.run) / certificate).as_posix(),
                                   session=(Path(entry.run) / arm.path / inside.parts[0]).as_posix())


def _job(target: AgentTarget | GoalTarget) -> ProofJob:
    if isinstance(target, GoalTarget):
        return target.goal.job()
    goal, = target.targets.targets
    # A replay resolves no assignment, so the catalog it would resolve against does not enter the job.
    return refute_job(target.targets, goal, target.signature, catalog_context="",
                      forbidden_modules=target.forbidden_modules)


def _transfer(out: Path, item: _Certificate, other: Path, work: Path, number: int) -> TransferRow:
    target = read_target(_inside(out, item.session))
    if target.project is None or target.overlay is not None:
        raise ValueError(f"{item.session}: only a goal on the audited project itself, without an overlay, "
                         f"can be rebuilt at another build")
    artifact = ProofArtifact.model_validate_json(_inside(out, item.certificate).read_bytes())
    job = _job(target)
    audited = ProofChecker(job, target.project.open(), work / "views")
    if audited.job_key != artifact.job_key:
        raise ValueError(f"{item.certificate}: the goal its session records does not rebuild the certificate's job at "
                         f"the audited build; the build changed, or the record is not the certificate's")
    elsewhere: Project = ProjectRef(root=other, label=target.project.label, elan=target.project.elan).open()
    checker = ProofChecker(job, elsewhere, work / "views")
    try:
        result = replay_settled(checker, ProofArtifact(job_key=checker.job_key, proof=artifact.proof),
                                work / f"replay-{number:04d}")
    except LeanInvocationError as exc:
        return TransferRow(subject=item.subject, arm=item.arm, direction=item.direction, goal=item.goal,
                           certificate=item.certificate, status="unavailable", detail=_no_verdict(exc))
    return TransferRow(subject=item.subject, arm=item.arm, direction=item.direction, goal=item.goal,
                       certificate=item.certificate, status=result.status, detail=result.detail)


def transfer(out: Path, other: Path, jobs: int) -> list[TransferRow]:
    """Replay each arm certificate of the agent-mode project audit in `out` against the build in `other`, `jobs` at a
    time; one row per certificate, in subject and config order.

    Each goal is rebuilt from its session's record and must give the certificate's job key at the audited build first,
    so the audited build has to be the one the audit ran on."""
    out = out.resolve()
    other = other.resolve()
    state = ProjectAuditRecord.model_validate_json(_inside(out, PROJECT_FILE).read_bytes())
    if _WorkerPlan.model_validate_json(_inside(out, _PLAN_FILE).read_bytes()).config.audit.search != "agent":
        raise ProjectError(f"{out}: a mechanical audit has no arm certificates to replay at another build")
    if other == Path(state.project.path).resolve():
        raise ProjectError(f"{other}: this is the audited build; give another build of the project")
    items = list(_certificates(out, state))
    # Proof views beside the output share the file system of the run, as `replay` keeps them.
    with tempfile.TemporaryDirectory(prefix="transfer-", dir=out) as tmp, ThreadPoolExecutor(jobs) as pool:
        return list(pool.map(lambda pair: _transfer(out, pair[1], other, Path(tmp), pair[0]), enumerate(items, 1)))
