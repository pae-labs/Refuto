"""The goals a project audit worked, its attempts on them, and the proofs it claims (docs/pipeline-en.md, "Replay").

Each step of a subject writes, beside its own records, the goals it built to `goals.jsonl` and the attempts made
on them to `attempts.jsonl`. They are read off the step's records as the subject finishes, so they change no goal,
prover or verdict; they reuse the identities the records already have: the obligation key of step 1, the target id
of a search or agent goal (with the candidate key of each finding), and the claim id of a reading.

`claims(out)` lists one `ProofClaim` per certified attempt that cites a certificate. A step without the two files
(an archived run, or a subject that stopped) is read from the same records it would have been written from, and its
claims are marked `reconstructed`.
"""
from __future__ import annotations

import json
from collections.abc import Callable, Sequence
from functools import partial
from pathlib import Path
from typing import Literal

from pydantic import BaseModel, ConfigDict, Field

from ..checks import hypotheses, statement_prove, statement_separate
from ..kernel import runinfo
from ..search import loop
from ..search.agent import stage as agent_stage
from . import report

GOALS: str = "goals.jsonl"
ATTEMPTS: str = "attempts.jsonl"

# The kind of goal: an obligation of step 1, a claim or reading to refute or prove, or a reading at an edit.
type GoalKind = hypotheses.ObligationKind | Literal["refute", "prove", "separation"]
type GoalDirection = Literal["obligations", "refute", "prove", "separate"]
DIRECTIONS: tuple[GoalDirection, ...] = ("obligations", "refute", "prove", "separate")
# Who attempted it: the mechanical search, a fixed tactic chain (step 1's, or step 3's proof of a reading), or an
# agent arm.
type ProverKind = Literal["search", "fixed-chain", "agent"]
# certified: a certificate replayed; no-finding: the prover ended without one; cut-off: a budget or limit stopped it;
# error: it failed, met an infrastructure failure (`infra-error`), or its certificate did not replay.
type AttemptOutcome = Literal["certified", "no-finding", "cut-off", "error"]
# What a claimed proof establishes: a step 1 obligation, the refutation of a claim or reading, a proof of one, or a
# separation witness at an edit.
type ClaimKind = Literal["obligation", "refutation", "proof", "separation"]
type ClaimSource = Literal["records", "reconstructed"]

_DIRECTION: dict[ClaimKind, GoalDirection] = {
    "obligation": "obligations", "refutation": "refute", "proof": "prove", "separation": "separate"}
# How a step 1 check, and a fixed-chain proof of a reading, ended, as an attempt's outcome.
_OBLIGATION_OUTCOME: dict[hypotheses.ObligationStatus, AttemptOutcome] = {
    "refuted": "certified", "not-refuted": "no-finding", "unfinished": "cut-off", "error": "error"}
_PROOF_OUTCOME: dict[str, AttemptOutcome] = {"proved": "certified", "not-proved": "no-finding",
                                             "undetermined": "cut-off"}


class _Model(BaseModel):
    model_config = ConfigDict(extra="forbid", frozen=True)


class GoalUse(_Model):
    """Where a goal bears on a theorem: the theorem, and for a predicate's obligation its occurrences."""

    theorem: str
    occurrences: list[hypotheses.Occurrence] = Field(default_factory=list, exclude_if=lambda value: not value)


class Goal(_Model):
    """One goal a step built, keyed by `id` (with `edit` at a separation)."""

    id: str  # the obligation key, the search or agent target id, or the claim's target id
    step: report.AgentStep
    direction: GoalDirection
    kind: GoalKind
    target: str  # the theorem an obligation is about, or the target id
    statement: str | None = Field(default=None, exclude_if=lambda value: value is None)  # Lean text, where recorded
    imports: list[str] = Field(default_factory=list, exclude_if=lambda value: not value)
    config: str | None = Field(default=None, exclude_if=lambda value: value is None)  # the search configuration
    edit: str | None = Field(default=None, exclude_if=lambda value: value is None)
    uses: list[GoalUse] = Field(default_factory=list, exclude_if=lambda value: not value)


class Attempt(_Model):
    """One prover's attempt on one goal."""

    goal: str
    edit: str | None = Field(default=None, exclude_if=lambda value: value is None)
    prover: ProverKind
    arm: str | None = Field(default=None, exclude_if=lambda value: value is None)  # the agent arm
    outcome: AttemptOutcome
    key: str | None = Field(default=None, exclude_if=lambda value: value is None)  # a finding's candidate key
    assignment: str | None = Field(default=None, exclude_if=lambda value: value is None)  # as findings.tsv has it
    certificate: str | None = Field(default=None, exclude_if=lambda value: value is None)  # relative to the subject


class ProofClaim(_Model):
    """A proof the run claims: a certified attempt and the goal it proves."""

    kind: ClaimKind
    subject: str  # the subject's run directory, relative to OUT
    step: str  # the step directory, relative to the subject
    goal: str
    target: str
    edit: str | None = None
    prover: ProverKind
    arm: str | None = None
    key: str | None = None
    assignment: str | None = None
    certificate: str  # relative to the subject's run directory
    source: ClaimSource

    @property
    def direction(self) -> GoalDirection:
        return _DIRECTION[self.kind]

    def where(self) -> str:
        """The target, goal and edit, for a reader."""
        goal = "" if self.goal == self.target else f" (goal {self.goal})"
        edit = "" if self.edit is None else f" at edit {self.edit}"
        return f"{self.target}{goal}{edit}"


type StepRecords = tuple[list[Goal], list[Attempt]]


def _jsonl[M: BaseModel](path: Path, model: type[M]) -> list[M]:
    return [model.model_validate_json(line) for line in path.read_text().splitlines() if line]


def _agent_attempts(subject_dir: Path, arm: report.AgentArm | statement_separate.SeparationArm,
                    edit: str | None = None) -> list[Attempt]:
    """The attempts of one arm on each goal it was given; `certificates` are relative to the subject."""
    certified = dict(zip(arm.certified, arm.certificates, strict=True))
    try:
        sessions = {row.target: row.outcome for row in agent_stage.StageSummary.model_validate_json(
            (subject_dir / arm.path / agent_stage.SUMMARY).read_bytes()).sessions}
    except FileNotFoundError:
        sessions = {}
    rows: list[Attempt] = []
    for target in arm.targets:
        outcome: AttemptOutcome
        if target in certified:
            outcome = "certified"
        else:
            match sessions.get(target):
                case "no-finding":
                    outcome = "no-finding"
                case "check-limit" | "time-limit" | None:
                    outcome = "cut-off"
                case _:
                    outcome = "error"  # failed, an infra-error, or a certificate that did not replay
        rows.append(Attempt(goal=target, edit=edit, prover="agent", arm=arm.name, outcome=outcome,
                            certificate=certified.get(target)))
    return rows


def _hypotheses(subject_dir: Path, step: Path, arms: Sequence[report.AgentArm]) -> StepRecords:
    """Step 1: each obligation is a goal, worked by the arms that were given it or else by the fixed chain."""
    base = subject_dir / step
    binding = report.AuditBinding.model_validate_json((base / report.BINDING_FILE).read_bytes())
    occurrences: dict[tuple[str, str], list[hypotheses.Occurrence]] = {}
    for line in (base / "plan.jsonl").read_text().splitlines():
        row = json.loads(line) if line else {}
        if "occurrences" in row:
            # A strict record: its tuples validate from JSON arrays only in JSON mode.
            predicate = hypotheses.PlanPredicate.model_validate_json(line)
            occurrences[(predicate.theorem, predicate.const)] = list(predicate.occurrences)
    cited = {finding.certificate for finding in _jsonl(base / "findings.jsonl", hypotheses.Finding)
             if finding.certificate is not None}
    given = {target for arm in arms for target in arm.targets}
    goals: list[Goal] = []
    attempts: list[Attempt] = []
    for row in _jsonl(base / "obligations.jsonl", hypotheses.Checked):
        ob = row.obligation
        goals.append(Goal(id=ob.key, step="hypotheses", direction="obligations", kind=ob.kind, target=ob.theorem,
                          statement=ob.statement, imports=[binding.solution_module],
                          uses=[GoalUse(theorem=ob.theorem, occurrences=occurrences.get((ob.theorem, ob.subject), [])
                                        if ob.kind in ("always", "never", "opaque") else [])]))
        if ob.key in given:
            continue  # the arms' attempts follow
        outcome = _OBLIGATION_OUTCOME[row.status]
        certificate = hypotheses.certificate_path(ob).as_posix()
        attempts.append(Attempt(goal=ob.key, prover="fixed-chain", outcome=outcome,
                                certificate=(step / certificate).as_posix()
                                if outcome == "certified" and certificate in cited else None))
    for arm in arms:
        attempts += [row for row in _agent_attempts(subject_dir, arm) if row.goal in {g.id for g in goals}]
    return goals, attempts


def _search(subject_dir: Path, search: Path, step: report.AgentStep) -> StepRecords:
    """A mechanical search: each target is a goal; each finding a certified attempt, with its candidate key."""
    base = subject_dir / search
    bounds = loop.Bounds.model_validate_json((base / loop.BOUNDS).read_bytes()).targets
    config = runinfo.load(base).config
    goals = [Goal(id=bound.target, step=step, direction="refute", kind="refute", target=bound.target, config=config)
             for bound in bounds]
    attempts: list[Attempt] = []
    found: set[str] = set()
    for line in (base / "findings.tsv").read_text().splitlines():
        target, key, _, _, _, assignment = line.split("\t", 5)
        found.add(target)
        attempts.append(Attempt(goal=target, prover="search", outcome="certified", key=key, assignment=assignment,
                                certificate=(search / "findings" / f"{key}.lean").as_posix()))
    attempts += [Attempt(goal=bound.target, prover="search", outcome="no-finding" if bound.complete else "cut-off")
                 for bound in bounds if bound.target not in found]
    return goals, attempts


def _arm_goals(arms: Sequence[report.AgentArm], kind: Literal["refute", "prove"]) -> list[Goal]:
    ids = list(dict.fromkeys(target for arm in arms for target in arm.targets))
    step = arms[0].step
    return [Goal(id=target, step=step, direction=kind, kind=kind, target=target) for target in ids]


def _proved(subject_dir: Path, path: Path, arms: Sequence[report.AgentArm]) -> StepRecords:
    """Step 3's proofs of the readings in `path`: each claim is a goal, proved by the fixed chain or by the arms."""
    proved = statement_prove.ProvedReport.model_validate_json((subject_dir / path).read_bytes())
    goals: list[Goal] = []
    attempts: list[Attempt] = []
    for row in proved.records:
        goal = f"{Path(row.oracle).stem}/{row.claim}"
        goals.append(Goal(id=goal, step="statement", direction="prove", kind="prove", target=goal))
        if arms or row.outcome == "not-tried":
            continue
        outcome = _PROOF_OUTCOME[row.outcome]
        attempts.append(Attempt(goal=goal, prover="fixed-chain", outcome=outcome,
                                certificate=(path.parent / row.certificate).as_posix()
                                if row.certificate is not None and row.by is None else None))
    for arm in arms:
        attempts += _agent_attempts(subject_dir, arm)
    return goals, attempts


def _separation(subject_dir: Path, path: Path) -> StepRecords:
    """A separation run: each target searched at a surviving edit is a goal; each separation a certified attempt."""
    step = path.parent
    separation = statement_separate.SeparationReport.model_validate_json((subject_dir / path).read_bytes())
    goals: list[Goal] = []
    attempts: list[Attempt] = []
    for edit in separation.records:
        given = edit.search_targets if edit.search_targets is not None else edit.searched
        if not given and not edit.separations:
            continue
        ids = list(dict.fromkeys([*given, *(hit.claim for hit in edit.separations)]))
        goals += [Goal(id=target, step="statement", direction="separate", kind="separation", target=target,
                       config=edit.search_config, edit=edit.id) for target in ids]
        if edit.agents:
            for arm in edit.agents:
                rows = _agent_attempts(subject_dir, arm.model_copy(update={
                    "path": (step / arm.path).as_posix(),
                    "certificates": [(step / c).as_posix() for c in arm.certificates]}), edit=edit.id)
                attempts += rows
            continue
        found = {hit.claim for hit in edit.separations}
        attempts += [Attempt(goal=hit.claim, edit=edit.id, prover="search", outcome="certified", key=hit.key,
                             assignment=hit.assignment, certificate=(step / hit.certificate).as_posix())
                     for hit in edit.separations]
        attempts += [Attempt(goal=target, edit=edit.id, prover="search",
                             outcome="no-finding" if edit.status == "survivor" else "cut-off")
                     for target in given if target not in found]
    return goals, attempts


def _by_step(arms: Sequence[report.AgentArm]) -> dict[str, list[report.AgentArm]]:
    grouped: dict[str, list[report.AgentArm]] = {}
    for arm in arms:
        grouped.setdefault(Path(arm.path).parent.as_posix(), []).append(arm)
    return grouped


class Unread(_Model):
    """A step whose records do not read: what it claims cannot be listed."""

    subject: str
    step: str
    reason: str


def step_records(subject_dir: Path, record: report.AuditRecord | report.OpenStatementReport
                 ) -> dict[str, StepRecords | str]:
    """Per step directory of the subject in `subject_dir`, the goals and attempts its records give, or why they do
    not read."""
    readers: dict[str, Callable[[], StepRecords]] = {}
    arms = _by_step(record.agents)
    obligations = [arm for arm in record.agents if arm.direction == "obligations"]
    if isinstance(record, report.AuditRecord):
        for item in record.inputs:
            path = Path(item.path)
            match item.kind:
                case "hypotheses":
                    readers[item.path] = partial(_hypotheses, subject_dir, path, obligations)
                case "research":
                    readers[item.path] = partial(_search, subject_dir, path / "search",
                                                 "definitions" if item.path == "definitions" else "statement")
                case "proved":
                    readers[path.parent.as_posix()] = partial(_proved, subject_dir, path,
                                                              arms.pop(path.parent.as_posix(), []))
                case "separation":
                    readers[path.parent.as_posix()] = partial(_separation, subject_dir, path)
    else:
        if record.hypotheses is not None:
            readers["hypotheses"] = partial(_hypotheses, subject_dir, Path("hypotheses"), obligations)
        if record.search is not None:
            readers["statement/refute"] = partial(_search, subject_dir, Path("statement/refute/search"), "statement")
    arms.pop("hypotheses", None)
    for step, mine in arms.items():
        readers[step] = partial(_with_arms, readers.get(step), subject_dir, mine)
    steps: dict[str, StepRecords | str] = {}
    for step, read in readers.items():
        try:
            steps[step] = read()
        except (OSError, ValueError) as exc:
            steps[step] = f"the records of {step} do not read: {exc}"
    return steps


def _with_arms(read: Callable[[], StepRecords] | None, subject_dir: Path, arms: Sequence[report.AgentArm]
               ) -> StepRecords:
    """The records `read` gives (none if None), with the goals and attempts of the arms that ran in the step."""
    goals, attempts = read() if read is not None else ([], [])
    known = {goal.id for goal in goals}
    kind: Literal["refute", "prove"] = "refute" if arms[0].direction == "refute" else "prove"
    return ([*goals, *(goal for goal in _arm_goals(arms, kind) if goal.id not in known)],
            [*attempts, *(row for arm in arms for row in _agent_attempts(subject_dir, arm))])


def subject_record(subject_dir: Path) -> report.AuditRecord | report.OpenStatementReport | None:
    """The record of the subject in `subject_dir`; None if it wrote none."""
    if (subject_dir / report.AUDIT_FILE).is_file():
        return report.AuditRecord.model_validate_json((subject_dir / report.AUDIT_FILE).read_bytes())
    if (subject_dir / "open.json").is_file():
        return report.OpenStatementReport.model_validate_json((subject_dir / "open.json").read_bytes())
    return None


def write_records(subject_dir: Path, record: report.AuditRecord | report.OpenStatementReport,
                  only: Sequence[str] | None = None) -> None:
    """Write goals.jsonl and attempts.jsonl in each step directory of a finished subject (or the steps `only`)."""
    for step, records in step_records(subject_dir, record).items():
        if isinstance(records, str) or (only is not None and step not in only):
            continue  # an incomplete step: a replay reads it as it is
        goals, attempts = records
        base = subject_dir / step
        (base / GOALS).write_text("".join(goal.model_dump_json() + "\n" for goal in goals))
        (base / ATTEMPTS).write_text("".join(row.model_dump_json() + "\n" for row in attempts))


def read_records(base: Path) -> StepRecords | None:
    """The goals and attempts a step wrote; None for a step that wrote none."""
    if not (base / ATTEMPTS).is_file() or not (base / GOALS).is_file():
        return None
    return _jsonl(base / GOALS, Goal), _jsonl(base / ATTEMPTS, Attempt)


def _kind(goal: Goal) -> ClaimKind:
    match goal.direction:
        case "obligations":
            return "obligation"
        case "refute":
            return "refutation"
        case "prove":
            return "proof"
    return "separation"


def subject_claims(subject_dir: Path, run: str, record: report.AuditRecord | report.OpenStatementReport
                   ) -> tuple[list[ProofClaim], list[Unread]]:
    """The claims of one subject, labelled with its run directory `run`, and the steps whose records do not read."""
    found: list[ProofClaim] = []
    unread: list[Unread] = []
    for step, derived in step_records(subject_dir, record).items():
        try:
            recorded = read_records(subject_dir / step)
        except (OSError, ValueError) as exc:
            unread.append(Unread(subject=run, step=step, reason=f"{GOALS} or {ATTEMPTS} does not read: {exc}"))
            continue
        source: ClaimSource = "records"
        if recorded is None:
            if isinstance(derived, str):
                unread.append(Unread(subject=run, step=step, reason=derived))
                continue
            recorded, source = derived, "reconstructed"
        goals, attempts = recorded
        retired = hypotheses.retired_goals(subject_dir / step) if step == "hypotheses" else frozenset()
        by_id = {(goal.id, goal.edit): goal for goal in goals}
        for row in attempts:
            goal = by_id.get((row.goal, row.edit))
            if row.outcome != "certified" or row.certificate is None or row.goal in retired or goal is None:
                continue
            found.append(ProofClaim(kind=_kind(goal), subject=run, step=step, goal=goal.id, target=goal.target,
                                    edit=row.edit, prover=row.prover, arm=row.arm, key=row.key,
                                    assignment=row.assignment, certificate=row.certificate, source=source))
    return found, unread


def read_claims(out: Path) -> tuple[list[ProofClaim], list[Unread]]:
    """Every proof a project audit in `out` claims, subject by subject, and the steps whose records do not read."""
    from .project import PROJECT_FILE, ProjectAuditRecord, _inside

    out = out.resolve()
    state = ProjectAuditRecord.model_validate_json(_inside(out, PROJECT_FILE).read_bytes())
    found: list[ProofClaim] = []
    unread: list[Unread] = []
    for entry in state.subjects:
        subject_dir = _inside(out, entry.run)
        try:
            record = subject_record(subject_dir) if subject_dir.is_dir() else None
        except (OSError, ValueError) as exc:
            unread.append(Unread(subject=entry.run, step="", reason=f"the subject's record does not read: {exc}"))
            continue
        if record is not None:
            mine, missing = subject_claims(subject_dir, entry.run, record)
            found += mine
            unread += missing
    return found, unread


def claims(out: Path) -> list[ProofClaim]:
    """Every proof a project audit in `out` claims, from its records (`read_claims` also says what did not read)."""
    return read_claims(out)[0]
