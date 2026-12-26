"""Replay a persisted project audit, and rederive its step 1 records under the current rules."""
from __future__ import annotations

import os
import shutil
import tempfile
from collections import Counter
from collections.abc import Callable, Collection, Iterator, Sequence
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field, replace
from itertools import count
from pathlib import Path
from typing import Literal, Protocol

from pydantic import Field, TypeAdapter

from .. import manifest
from ..checks import (definitions, dispatch, frozen_readings, gamma, hypotheses, published_guards, statement_prove,
                      statement_refute)
from ..checks import statement_protect, statement_separate
from ..checks.subjects import Subject
from ..kernel import runinfo, targets
from ..kernel.axioms import ALLOWED, KERNEL_REPORT, axioms_of, print_order, verdict
from ..kernel.compat import adapt
from ..kernel.lean import Lean, LeanInvocationError, reached
from ..kernel.project import Project, ProjectError
from ..kernel.proof import GoalProof, HostGoal, ProofArtifact, replay_settled
from ..release import bindings, edits
from ..release.published import Declaration
from ..search import loop, refute
from ..search.agent import stage as agent_stage
from ..search.agent.adapters import AgentConfig
from ..search.recorded import AssignmentCheck
from ..search.seen import candidate_key
from . import claims as claims_records
from . import report, subject
from .claims import DIRECTIONS, ClaimKind, GoalDirection, ProofClaim, ProverKind, read_claims
from .config import AgentEntry, AuditConfig, EditsTable, Tier
from .project import (_OPEN_FILE, _PLAN_FILE, PROJECT_FILE, REFERENCES_FILE, SHAPES_FILE, ProjectAuditRecord,
                      SubjectEntry, _inputs, _inside, _References, _report, _Shapes, _uses_binding_audit,
                      BuildCheck, _WorkerPlan, build_changes)
from .report import _Model


class ReplayFailure(_Model):
    """One reason a replay fails: where, and what did not match."""
    subject: str | None  # the subject's run directory relative to OUT, or a planted sample; None for the audit
    step: str | None  # the step or agent-arm directory within the subject, or None for the whole subject
    reason: str

    def line(self) -> str:
        return ": ".join(part for part in (self.subject, self.step, self.reason) if part is not None)


# checked: the proof checks against its rebuilt goal; failed: it is missing, or does not; unsupported: this replay
# has no checker for it, so it says nothing about the proof.
type CheckStatus = Literal["checked", "failed", "unsupported"]
# kernel: a fresh Lean process checked the certificate here; record-replay: the step's record replay, which rebuilds
# its goals and replays each certificate in a fresh process, checked it; none: nothing did.
type Checker = Literal["kernel", "record-replay", "none"]


class ClaimCheck(_Model):
    """What replay found for one claimed proof."""

    claim: ProofClaim
    status: CheckStatus
    checker: Checker
    reason: str | None = None
    axioms: list[str] | None = None  # the fresh kernel's axiom report, where this replay read one
    extra_axioms: list[str] = []  # those outside propext, Classical.choice and Quot.sound
    # How far a checked certificate of a search was compared with its recorded assignment (search.recorded).
    assignment: AssignmentCheck | None = Field(default=None, exclude_if=lambda value: value is None)

    def line(self) -> str:
        return f"{self.claim.where()}: {self.reason}" if self.reason else self.claim.where()


class ClaimCounts(_Model):
    expected: int = 0
    checked: int = 0
    failed: int = 0
    unsupported: int = 0


def counts(checks: Sequence[ClaimCheck]) -> dict[GoalDirection, ClaimCounts]:
    """Expected, checked, failed and unsupported claims, by direction (obligations, refute, prove, separate)."""
    rows: dict[GoalDirection, ClaimCounts] = {direction: ClaimCounts() for direction in DIRECTIONS}
    for row in checks:
        before = rows[row.claim.direction]
        rows[row.claim.direction] = before.model_copy(update={
            "expected": before.expected + 1, row.status: getattr(before, row.status) + 1})
    return rows


class ReplayOutcome(_Model):
    changed: bool  # the project build changed, so the replay is refused or void
    build: str = ""  # with `changed`, how the build changed: the modules and the reason (`BuildCheck.reason`)
    search: report.SearchMode = "mechanical"  # who worked the goals of the replayed audit
    failures: tuple[ReplayFailure, ...] = ()
    # One check per claimed proof (claims.read_claims); None where the replay listed no claims (a planted audit).
    claims: tuple[ClaimCheck, ...] | None = None

    @property
    def status(self) -> int:
        """0 if every check replays, 1 for replay failures, 2 for a changed build."""
        return 2 if self.changed else int(bool(self.failures))

_ASSIGNMENT = TypeAdapter(list[tuple[str, str]])


def _recheck(out: Path, path: Path, lean: Lean, jobs: int, ts: targets.TargetSet, *,
             config: str, overlay: Path | None = None, expected: set[tuple[str, str]] | None = None,
             first: tuple[str, str] | None = None, same_version: bool = True, verify: bool = True) -> list[str]:
    """Why the search in `path` does not replay with these targets and configuration; empty if it does.

    `same_version` as in `loop.recheck`. Without `verify` only the records are checked, for a caller whose claims
    check every certificate themselves (`_separation_witness`)."""
    constants = {t.id: t.const for t in ts.targets}
    path = _inside(out, path)
    bounds = loop.Bounds.model_validate_json(_inside(out, path / loop.BOUNDS).read_bytes())
    recorded = {row.target for row in bounds.targets}
    if not recorded or len(recorded) != len(bounds.targets) or recorded != constants.keys():
        return [f"{loop.BOUNDS} records targets {sorted(row.target for row in bounds.targets)}, "
                f"not the rebuilt {sorted(constants)}"]
    summary = loop.Summary.model_validate_json(_inside(out, path / "summary.json").read_bytes())
    if summary.targets != len(recorded):
        return [f"summary.json counts {summary.targets} targets, but {loop.BOUNDS} records {len(recorded)}"]
    if runinfo.load(path).config != config:
        return ["the recorded search configuration differs from the rebuilt one"]
    certificates = [_inside(out, cert).stem for cert in _inside(out, path / "findings").glob("*.lean")]
    _inside(out, path / "findings.tsv")
    _inside(out, path / loop.RECHECK)
    if verify:
        loop.recheck(path, lean, overlay, jobs, target_set=ts, same_version=same_version)
    try:
        hits = loop.confirmed_findings(path) if verify else loop.recorded_findings(path)
        if sorted(certificates) != sorted(row[1] for row in hits):
            raise ValueError(f"{path}: certificate replay failed or is incomplete")
    except ValueError as exc:
        rows = [line.split("\t", 2) for line in (path / loop.RECHECK).read_text().splitlines()] if verify else []
        return [f"certificate {row[0]} replayed as {row[1]}" + (f": {row[2]}" if row[2] else "")
                for row in rows if len(row) == 3 and row[1] != "refuted"] or [str(exc)]
    for target, key, _, _, _, assignment in hits:
        if target not in constants:
            return [f"certificate {key} refutes {target}, which is not a rebuilt target"]
        try:
            rebuilt = candidate_key(config, constants[target], _ASSIGNMENT.validate_json(assignment))
        except ValueError as exc:
            return [f"certificate {key} records a malformed assignment: {exc}"]
        if rebuilt != key:
            return [f"certificate {key} does not match its recorded candidate, whose key is {rebuilt}"]
    found = {row[0] for row in hits}
    if len(found) != summary.found:
        return [f"summary.json records {summary.found} refuted targets, but the certificates refute {len(found)}"]
    if first is not None:
        if not hits:
            return [f"the recorded certificate {first[1]} for {first[0]} is not among the replayed certificates"]
        if tuple(hits[0][:2]) != first:
            return [f"the recorded certificate {first[1]} for {first[0]} is not the search's first, "
                    f"{hits[0][1]} for {hits[0][0]}"]
        return []
    if expected is not None and (replayed := {(row[0], row[1]) for row in hits}) != expected:
        return [f"the certificates {sorted(replayed)} are not the recorded {sorted(expected)}"]
    return []


def recheck_search(out: Path, path: Path, lean: Lean, jobs: int, ts: targets.TargetSet, *,
                   config: str, overlay: Path, expected: set[tuple[str, str]] | None = None) -> list[str]:
    """Replay an overlay search with the same candidate, target and witness checks as a subject audit; return
    why it does not replay, empty if it does. `overlay` is the edit compiled again, not the run's."""
    if not overlay.is_dir():
        raise FileNotFoundError(overlay)
    return _recheck(out, path, lean, jobs, ts, config=config, overlay=overlay, expected=expected)


def _replay_proved(out: Path, path: Path, run: str, project: Project, lean: Lean, jobs: int,
                   refs: _References, shapes: _Shapes, cfg: AuditConfig, work: Path,
                   challenges: tuple[str, ...] = (), spelling: str | None = None,
                   declarations: tuple[Declaration, ...] = (),
                   tactic_imports: tuple[str, ...] = statement_prove.TACTIC_IMPORTS,
                   foreign_axioms: tuple[str, ...] = (),
                   claimed: Collection[ProofClaim] = ()) -> list[ReplayFailure]:
    """Why the proved or referenced foreign-axiom subject recorded in `path`, labelled `run` in failures, does not
    replay.

    `challenges` are the subject's challenge modules, which an agent-mode separation's goals replace by the
    solution when they read the reference against it. The certificates of an edit's search whose separations are all
    among the `claimed` proofs are left to the check of those claims, which compiles the edit again."""
    witnessed = {(claim.step, claim.edit, claim.target, claim.key, claim.assignment, claim.certificate)
                 for claim in claimed if claim.subject == run and (claim.kind, claim.prover) == ("separation", "search")}
    audit = report.AuditRecord.model_validate_json(_inside(out, path / report.AUDIT_FILE).read_bytes())
    ref = refs.get(audit.binding.key())
    failures: list[ReplayFailure] = []
    if audit.foreign_axioms != foreign_axioms:
        return replay_failures(run, None, [
            f"{report.AUDIT_FILE} records foreign axioms {list(audit.foreign_axioms)}, but the subject's proof uses "
            f"{list(foreign_axioms)}"])
    if audit.search != cfg.audit.search:
        return replay_failures(run, None, [f"the subject was audited in {audit.search} mode, but the config sets "
                                           f"{cfg.audit.search}"])
    for item in audit.inputs:
        if item.kind == "protection":
            # Checked again from the run's copied inputs, against the same project build.
            protect_dir = _inside(out, path / item.path).parent
            replayed = statement_protect.replay(protect_dir, upstream=project)
            failures += [ReplayFailure(subject=run, step=Path(item.path).parent.as_posix(), reason=reason)
                         for reason in replayed.mismatches]
            continue
        if item.kind not in ("research", "separation"):
            continue
        if ref is None:
            raise ValueError(f"{path}: search has no saved reference")
        routes = subject.plan(ref, shapes[ref.oracle])
        ts = targets.oracle(ref.oracle, upstream=project.label)
        location = _inside(out, path / item.path)
        if item.kind == "separation":
            bindings.select_claims(ts, ref.claims)
            allowed = {name: const for t in ts.targets for name, const in (
                (t.id, t.const), (t.id + targets.READING_SUFFIX, t.const + targets.READING_SUFFIX))}
            separation = statement_separate.SeparationReport.model_validate_json(location.read_bytes())
            separate = Path(item.path).parent.as_posix()
            if any(edit.agents for edit in separation.records) and cfg.audit.search != "agent":
                return [*failures, ReplayFailure(subject=run, step=separate, reason=(
                    "agent arms are recorded in a separation outside an agent-mode audit"))]
            base = replace(ts, targets=ts.targets.copy(), blocks=ts.blocks.copy(), imports=ts.imports.copy())
            if separation.against == "solution":
                base.imports = statement_separate.against_solution(
                    base.imports, challenges, audit.binding.solution_module)
            frozen: frozen_readings.FrozenReference | None = None
            if separation.sample.startswith("published:"):
                try:
                    frozen = frozen_readings.verified(base, separation.declaration, lean, location.parent / "frozen",
                                                      Path(tempfile.mkdtemp(dir=work)))
                except (OSError, ValueError, LeanInvocationError) as exc:
                    return [*failures, ReplayFailure(subject=run, step=separate, reason=(
                        f"the frozen readings do not replay: {exc}"))]
            failures += replay_failures(run, separate, control_failures(separation, location.parent))
            gated_out = statement_separate.gated_out(separation)
            for edit in separation.records:
                worked_on = edit.status in ("survivor", "search-incomplete") and bool(edit.agents)
                if cfg.audit.search == "agent" and (worked_on or edit.status == "survivor"):
                    failures += _replay_survivor_arms(out, location.parent, run, Path(separate), separation, edit,
                                                      base, project, lean, cfg, work, frozen)
                elif edit.agents or (edit.summary is None and edit.separations):
                    failures += replay_failures(run, separate, [
                        f"edit {edit.id}: agent arms or separations are recorded at an edit with status "
                        f"{edit.status}"])
                elif edit.summary is not None:
                    fuzz = _inside(out, location.parent / "edits" / edits.relative_file(edit.id) / "fuzz")
                    overlay = _inside(out, fuzz.parent / "overlay")
                    if not overlay.is_dir():
                        raise FileNotFoundError(overlay)
                    selected = set(edit.search_targets or [])
                    if edit.id != "identity" and selected & gated_out:
                        failures += replay_failures(run, separate, [
                            f"edit {edit.id}: searches {sorted(selected & gated_out)}, which the identity row "
                            f"refuted"])
                        continue
                    if not selected or not selected <= allowed.keys() or not set(edit.searched) <= selected or not edit.search_config:
                        failures.append(ReplayFailure(
                            subject=run, step=separate,
                            reason=f"edit {edit.id}: the recorded search targets {sorted(selected)}, searched "
                                   f"{sorted(edit.searched)} and configuration are not a search of the reference's "
                                   f"claims"))
                        return failures
                    if any(hit.key is None or hit.assignment is None or hit.by is not None
                           for hit in edit.separations):
                        failures += replay_failures(run, separate, [
                            f"edit {edit.id}: records an agent separation beside a mechanical search"])
                        continue
                    expected = {(hit.claim, hit.key) for hit in edit.separations if hit.key is not None}
                    try:
                        goals = statement_separate.survivor_goals(
                            base, lean, location.parent, edit, separation.declaration,
                            Path(tempfile.mkdtemp(dir=work)), frozen, overlay=overlay, excluded=gated_out)
                    except (dispatch.ReferenceContentError, ValueError, LeanInvocationError) as exc:
                        failures += replay_failures(run, separate, [f"the goals do not rebuild: {exc}"], edit=edit.id)
                        continue
                    rebuilt_ids = {t.id for t in goals.targets}
                    if rebuilt_ids != selected:
                        failures += replay_failures(run, separate, [
                            f"the recorded search targets {sorted(selected)} are not the rebuilt "
                            f"{sorted(rebuilt_ids)}"], edit=edit.id)
                        continue
                    hits = {(separate, edit.id, hit.claim, hit.key, hit.assignment, f"{separate}/{hit.certificate}")
                            for hit in edit.separations}
                    failures += replay_failures(run, separate, _recheck(
                        out, fuzz, lean, jobs, goals, overlay=overlay, config=edit.search_config, expected=expected,
                        same_version=edit.search_config == _search_config(goals, cfg),
                        verify=not hits <= witnessed), edit=edit.id)
            continue
        step = _SEARCH_STEPS.get(Path(item.path).as_posix())
        if step is None:
            raise ValueError(f"{path}: unknown project search step {item.path}")
        config = _proved_targets(ts, ref, shapes[ref.oracle], routes, audit.tier, step, cfg)
        failures += replay_failures(run, Path(item.path).as_posix(), _recheck(
            out, location / "search", lean, jobs, ts, config=config))
    refuting = [arm for arm in audit.agents if arm.direction == "refute"]
    proving = [arm for arm in audit.agents if (arm.direction, arm.step) == ("prove", "definitions")]
    if (audit.agents and audit.search != "agent") or ((refuting or proving) and ref is None):
        return [*failures, ReplayFailure(subject=run, step=None, reason=(
            "agent arms are recorded outside an agent-mode audit of a subject with a reference"))]
    if audit.search == "agent":
        kinds = {item.kind for item in audit.inputs}
        steps: tuple[tuple[report.AgentDirection, str], ...] = (("obligations", "hypotheses"), ("prove", "proved"))
        ran = {direction for direction, kind in steps if kind in kinds}
        failures += _replay_goal_arms(out, path, run, audit.agents, cfg, project, lean, work, binding=audit.binding,
                                      spelling=spelling, declarations=declarations, ran=ran, tactic_imports=tactic_imports,
                                      foreign_axioms=audit.foreign_axioms)
    forbidden = () if audit.binding.solution_module in challenges else (audit.binding.solution_module,)
    for step_dir, step in _AGENT_STEPS.items():
        arms = [arm for arm in refuting if arm.step == step]
        if not arms:
            if step == "definitions" and proving:
                failures += replay_failures(run, step_dir, ["prove arms are recorded without refute arms"])
            continue
        assert ref is not None
        ts = targets.oracle(ref.oracle, upstream=project.label)
        _proved_targets(ts, ref, shapes[ref.oracle], subject.plan(ref, shapes[ref.oracle]), audit.tier, step, cfg)
        failures += _replay_arms(out, path, run, Path(step_dir), step, arms, ts, project, cfg, work,
                                 forbidden_modules=forbidden)
        if step == "definitions":
            failures += replay_claim_proofs(out, path, run, Path(step_dir), arms, proving, ts, cfg, project, lean, work,
                                            overlay=None, forbidden_modules=forbidden)
    return failures


def replay_claim_proofs(out: Path, run: Path, label: str, step_dir: Path, refuting: Sequence[report.AgentArm],
                        proving: Sequence[report.AgentArm], ts: targets.TargetSet, cfg: AuditConfig, project: Project,
                        lean: Lean, work: Path, *, overlay: Path | None, forbidden_modules: tuple[str, ...],
                        recorded_overlay: Path | None = None) -> list[ReplayFailure]:
    """Why the prove arms in `run/step_dir/prove` do not replay; failures name `label`.

    The goals are rebuilt: the targets of `ts` (step 2's claims, or an open statement) that no arm of `refuting` certified, each to prove as it stands against
    `overlay` (`recorded_overlay` as in `check_arm`). The configured arms, in order, must have been given exactly those, and none when there is none. Their
    certificates must replay as `proved`. A claim both refuted and proved is a failure of its own."""
    base = step_dir / "prove"

    def fail(reason: str, where: Path = base) -> list[ReplayFailure]:
        return [ReplayFailure(subject=label, step=where.as_posix(), reason=reason)]

    refuted = {target for arm in refuting for target in arm.certified}
    if both := sorted(refuted & {target for arm in proving for target in arm.certified}):
        return fail(f"{', '.join(both)} is both refuted and proved by agent arms at the same definitions")
    scratch = Path(tempfile.mkdtemp(dir=work))
    try:
        goals = definitions.prove_goals(ts, lean, scratch / "goals", refuted, overlay=overlay,
                                        forbidden_modules=forbidden_modules)
    except (OSError, ValueError, LeanInvocationError) as exc:
        return fail(f"the prove goals do not rebuild: {exc}")
    names = [agent.name for agent in cfg.agents] if goals else []
    if [arm.name for arm in proving] != names:
        return fail(f"the prove agent arms {[arm.name for arm in proving]} are not the configured {names} "
                    f"for {len(goals)} claims no arm refuted")
    by_id = {goal.id: goal for goal in goals}
    failures: list[ReplayFailure] = []
    for agent, arm in zip(cfg.agents if goals else (), proving, strict=True):
        where = base / f"agent-{arm.name}"
        try:
            reason = _goal_arm(out, run, agent, arm, where, list(by_id), by_id, project, scratch, overlay,
                               recorded_overlay=recorded_overlay)
        except (OSError, ValueError) as exc:
            reason = f"the arm's records do not read: {exc}"
        if reason is not None:
            failures += fail(reason, where)
    return failures


_GOAL_STEPS: dict[report.AgentDirection, tuple[report.AgentStep, Path, str]] = {
    "obligations": ("hypotheses", Path("hypotheses"), "obligations.jsonl"),
    "prove": ("statement", Path("statement/prove"), "proved.json")}


def _replay_goal_arms(out: Path, run: Path, label: str, arms: Sequence[report.AgentArm], cfg: AuditConfig,
                      project: Project, lean: Lean, work: Path, *, binding: report.AuditBinding,
                      spelling: str | None, declarations: Sequence[Declaration],
                      ran: Collection[report.AgentDirection],
                      tactic_imports: tuple[str, ...] = statement_prove.TACTIC_IMPORTS,
                      foreign_axioms: tuple[str, ...] = ()) -> list[ReplayFailure]:
    """Why the prove and step 1 records of an agent-mode subject in `run` and their arms do not replay; failures
    name the subject `label`.

    `ran` names the directions the subject's own record says ran; each must have its record files, and no
    other direction may have arms or records. For each that ran the goals are rebuilt: the obligations Lean plans again for the binding's theorem, and the prove jobs of its claims. The
    configured arms, in order, must have been given exactly the goals the record says were tried (all
    obligations; the claims not `not-tried`), and none when there is none. Each arm's certificates must replay
    as `proved` against the rebuilt goals, with the axioms its replay.tsv recorded. The record must be exactly
    what the run writes for the arms' first proofs: the obligations and findings of step 1 recomputed from the
    plan, and in proved.json each tried claim `proved` by its first proof or `undetermined`."""
    failures: list[ReplayFailure] = []
    names = [agent.name for agent in cfg.agents]
    constant = binding.constant or binding.theorem
    spellings = {} if spelling is None else {constant: spelling}
    for direction, (step, step_dir, record) in _GOAL_STEPS.items():
        mine = [arm for arm in arms if (arm.direction, arm.step) == (direction, step)]
        base = _inside(out, run / step_dir)

        def fail(reason: str, where: Path = step_dir) -> None:
            failures.append(ReplayFailure(subject=label, step=where.as_posix(), reason=reason))
        if direction not in ran:
            if mine:
                fail(f"{direction} agent arms are recorded, but the step did not run")
            continue
        files = (record, "findings.jsonl") if direction == "obligations" else (record,)
        if missing := [name for name in files if not (base / name).is_file()]:
            fail(f"the step ran, but {', '.join(missing)} is missing")
            continue
        scratch = Path(tempfile.mkdtemp(dir=work))
        # Goals a rederived run's arms worked that the current rules no longer derive (`refuto rederive`).
        retired = hypotheses.retired_goals(base) if direction == "obligations" else frozenset()
        try:
            if direction == "obligations":
                plan = hypotheses.replan(lean, scratch / "plan", [binding.solution_module], "\n", [constant],
                                         spellings=spellings)
                # The goals as the run built them: with the helper text its recorded keys hash.
                helpers = hypotheses.recorded_helpers(base, plan, [constant], spellings)
                goals = [hypotheses.goal(project.name, [binding.solution_module], "\n", ob, helpers)
                         for ob in hypotheses.planned_obligations(plan, [constant], spellings, helpers)]
                tried = [goal.id for goal in goals]
                fixed = hypotheses.check_fixed(lean, scratch / "fixed", [binding.solution_module], "\n", plan,
                                               [constant], spellings, helpers=helpers)
            else:
                jobs = statement_prove.project_jobs(
                    out / REFERENCES_FILE, out / SHAPES_FILE, label=project.label,
                    declarations=declarations, only=(binding.key(),), tactic_imports=tactic_imports,
                    foreign_axioms={binding.key(): foreign_axioms} if foreign_axioms else None)
                goals = [statement_prove.goal(job, project.label) for job in jobs]
                proved = statement_prove.ProvedReport.model_validate_json((base / record).read_bytes()).records
                if len(proved) != len(jobs):
                    fail(f"{record} records {len(proved)} claims, not the {len(jobs)} rebuilt")
                    continue
                tried = [goal.id for goal, row in zip(goals, proved, strict=True) if row.outcome != "not-tried"]
        except (OSError, ValueError, TimeoutError, LeanInvocationError) as exc:
            fail(f"the {direction} goals do not rebuild: {exc}")
            continue
        worked = bool(tried or retired)
        if [(arm.name, arm.step) for arm in mine] != ([(name, step) for name in names] if worked else []):
            fail(f"the {direction} agent arms {[arm.name for arm in mine]} are not the configured {names} "
                 f"for {len(tried)} goals")
            continue
        by_id = {goal.id: goal for goal in goals}
        first: dict[str, GoalProof] = {}
        for agent, arm in zip(cfg.agents if worked else (), mine, strict=True):
            where = step_dir / f"agent-{arm.name}"
            try:
                reason = _goal_arm(out, run, agent, arm, where, tried, by_id, project, scratch, retired=retired)
            except (OSError, ValueError) as exc:
                reason = f"the arm's records do not read: {exc}"
            if reason is not None:
                fail(reason, where)
                continue
            for goal_id, proof in _arm_proofs(out, run, step_dir, arm).items():
                if goal_id not in retired:
                    first.setdefault(goal_id, proof)
        try:
            if direction == "obligations":
                reason = _obligation_records(base, plan, constant, spellings, first, fixed, binding.solution_module,
                                             helpers)
            else:
                reason = _prove_records(base, jobs, goals, first)
        except (OSError, ValueError) as exc:
            reason = f"the {record} records do not read: {exc}"
        if reason is not None:
            fail(reason)
    return failures


def _arm_proofs(out: Path, run: Path, step_dir: Path, arm: report.AgentArm) -> dict[str, GoalProof]:
    """The goals a prove or hypotheses arm certified, each with its certificate relative to `step_dir` and the axioms
    its replay.tsv recorded."""
    rows = agent_stage.read_replay(_inside(out, run / step_dir / f"agent-{arm.name}" / agent_stage.REPLAY))
    axioms = {row.target: row.axioms or () for row in rows if row.status == "proved"}
    return {goal_id: GoalProof(by=arm.name, certificate=Path(certificate).relative_to(step_dir).as_posix(),
                               axioms=axioms[goal_id])
            for goal_id, certificate in zip(arm.certified, arm.certificates, strict=True)}


def _goal_arm(out: Path, run: Path, agent: AgentEntry, arm: report.AgentArm, where: Path, tried: Sequence[str],
              goals: dict[str, HostGoal], project: Project, work: Path, overlay: Path | None = None, *,
              retired: Collection[str] = frozenset(), recorded_overlay: Path | None = None) -> str | None:
    """Why one prove or hypotheses arm does not replay against the rebuilt `goals`, checked against `overlay`
    (`recorded_overlay` as in `check_arm`); None if it does. The arm was given the `retired` goals too, which are not replayed."""
    if arm.path != where.as_posix():
        return f"recorded directory {arm.path}, not {where.as_posix()}"
    if [t for t in arm.targets if t not in retired] != list(tried) or not set(retired) <= set(arm.targets):
        return f"recorded goals {arm.targets}, but the record gives {list(tried)}" + (
            f" and the retired {sorted(retired)}" if retired else "")
    arm_dir = _inside(out, run / where)
    record = agent_stage.AgentRun.model_validate_json(_inside(out, arm_dir / agent_stage.AGENT_RUN).read_bytes())
    summary = agent_stage.StageSummary.model_validate_json(_inside(out, arm_dir / agent_stage.SUMMARY).read_bytes())
    recorded_project = record.project
    if (record.config != AgentConfig.model_validate(agent.model_dump(exclude={"name"}))
            or list(record.targets) != arm.targets or not _same_overlay(record, recorded_overlay or overlay, arm_dir)
            or recorded_project is None
            or (recorded_project.root, recorded_project.label) != (audited_root(project), project.label)):
        return "the recorded run does not match this audit's arm and project"
    rows = [row for row in agent_stage.read_replay(_inside(out, arm_dir / agent_stage.REPLAY))
            if row.status == "proved"]
    certificates = [(where / c).as_posix() for c in summary.certificates]
    if (arm.certified != list(summary.certified) or arm.certificates != certificates
            or [(row.target, row.certificate) for row in rows]
            != list(zip(summary.certified, summary.certificates, strict=True))):
        return "the recorded certificates differ from the arm's summary and replay"
    failed: list[str] = []
    for n, row in enumerate(rows, 1):
        if row.target in retired:
            continue
        certificate = _inside(out, arm_dir / row.certificate)
        if not certificate.resolve().is_relative_to(arm_dir.resolve()) or "accepted" not in Path(row.certificate).parts:
            failed.append(f"{row.certificate}: not an accepted certificate of a session of the arm")
            continue
        artifact = ProofArtifact.model_validate_json(certificate.read_bytes())
        checker = agent_stage.goal_checker(goals[row.target], record.config, project, work / "views", overlay)
        result = replay_settled(checker, artifact, work / f"replay-{arm.name}-{n:04d}")
        if result.status != "proved":
            failed.append(f"{row.target} replayed as {result.status}" + (f": {result.detail}" if result.detail else ""))
        elif row.axioms is None or row.axioms != print_order(result.axioms):
            failed.append(f"{row.target} replayed with axioms {list(print_order(result.axioms))}, "
                          f"but {agent_stage.REPLAY} records {row.axioms}")
    return "; ".join(failed) or None


def _obligation_records(base: Path, plan: hypotheses.Plan, constant: str, spellings: dict[str, str],
                        first: dict[str, GoalProof], fixed: Sequence[hypotheses.Checked], module: str,
                        helpers: hypotheses.HelperText) -> str | None:
    """Why step 1's obligations.jsonl and findings.jsonl are not what the run writes for `first` and the fixed-chain
    checks `fixed`, which the caller just ran again with the `helpers` text; None if they are."""
    checked, findings = hypotheses.agent_records(plan, [constant], spellings, first, fixed, helpers)
    for row in fixed:
        path = base / hypotheses.certificate_path(row.obligation)
        if row.status == "refuted" and (not path.is_file() or path.read_text() != hypotheses.certificate(
                [module], "\n", row.obligation, hypotheses.DEFAULT_HEARTBEATS, helpers)):
            return f"{path.name} is not the certificate of its {row.obligation.kind} check"
    recorded_checked = [hypotheses.Checked.model_validate_json(line)
                        for line in (base / "obligations.jsonl").read_text().splitlines() if line]
    recorded_findings = [hypotheses.Finding.model_validate_json(line)
                         for line in (base / "findings.jsonl").read_text().splitlines() if line]
    if recorded_checked != checked:
        return "obligations.jsonl is not the rebuilt obligations as the arms left them"
    if recorded_findings != findings:
        return "findings.jsonl is not what the arms' proofs give"
    return None


def _prove_records(base: Path, jobs: Sequence[statement_prove.Job], goals: Sequence[HostGoal],
                   first: dict[str, GoalProof]) -> str | None:
    """Why proved.json is not what the run writes for `first`; None if it is."""
    records = statement_prove.ProvedReport.model_validate_json((base / "proved.json").read_bytes()).records
    for job, goal, row in zip(jobs, goals, records, strict=True):
        fields = dict(oracle=job.oracle, claim=job.claim, upstream=job.upstream, solution_module=job.solution_module,
                      theorem=job.theorem, conjunct=job.conjunct)
        if row.outcome == "not-tried":
            if row.model_dump(include=set(fields)) != fields:
                return f"{job.claim}: the record is not of the rebuilt claim"
            continue
        found = first.get(goal.id)
        expected = (statement_prove.ProvedRecord(**fields, outcome="proved", detail=" ".join(found.axioms) or "none",
                                                 uses_theorem=None, certificate=found.certificate, seconds=None,
                                                 by=found.by)
                    if found is not None else
                    statement_prove.ProvedRecord(**fields, outcome="undetermined", detail="no agent arm proved it",
                                                 uses_theorem=None, certificate=None, seconds=None))
        if row != expected:
            return f"{job.claim}: proved.json does not record the arms' first proof, or its absence"
    return None


def _replay_survivor_arms(out: Path, run_dir: Path, label: str | None, step: Path,
                          separation: statement_separate.SeparationReport, edit: statement_separate.EditRecord,
                          base: targets.TargetSet, project: Project, lean: Lean, cfg: AuditConfig,
                          work: Path, frozen: frozen_readings.FrozenReference | None = None, *,
                          rebuilt: Path | None = None) -> list[ReplayFailure]:
    """Why the agent arms an agent-mode separation run in `run_dir` recorded at one surviving `edit` do not
    replay; failures name the subject `label` and the step `step`.

    Every configured arm, in order, must have worked the edit's goals rebuilt from `base` and the edit's
    overlay; the edit is a survivor exactly when some arm's session ran to an end, as each arm's summary on
    disk says; the edit's separations must be exactly the arms' certificates; and each arm must pass
    `check_arm`, checked against the overlay: `rebuilt`, the edit compiled again, or else the one the run left. The
    reference may import the solution, so no module is
    forbidden."""
    def failure(reason: str) -> list[ReplayFailure]:
        return [ReplayFailure(subject=label, step=step.as_posix(), reason=f"edit {edit.id}: {reason}")]

    names = [agent.name for agent in cfg.agents]
    if [arm.name for arm in edit.agents] != names:
        return failure(f"the agent arms {[arm.name for arm in edit.agents]} are not the configured {names}")
    if edit.summary is not None:
        return failure("records a mechanical search beside its agent arms")
    worked = [subject.arm_summary(run_dir, arm).worked() for arm in edit.agents]
    status = "survivor" if any(worked) else "search-incomplete"
    if [arm.worked for arm in edit.agents] != worked or edit.status != status:
        return failure(f"{edit.status}, but the arms' sessions give {status}")
    for given in edit.agents:
        if given.outcomes is not None and given.outcomes != statement_separate.arm_outcomes(run_dir, given):
            return failure(f"arm {given.name}: the recorded outcomes are not those of its sessions and replay")
    hits = sorted((hit.claim, hit.certificate, hit.by or "") for hit in edit.separations)
    certified = sorted((target, certificate, arm.name) for arm in edit.agents
                       for target, certificate in zip(arm.certified, arm.certificates, strict=True))
    if hits != certified or any(hit.key is not None or hit.assignment is not None for hit in edit.separations):
        return failure("the recorded separations are not the arms' certificates")
    overlay = _inside(out, run_dir / "edits" / edit.id / "overlay")
    with tempfile.TemporaryDirectory(prefix="refuto-replay-goals-", dir=work) as scratch:
        try:
            ts = statement_separate.survivor_goals(base, lean, run_dir, edit, separation.declaration, Path(scratch),
                                                   frozen, overlay=rebuilt,
                                                   excluded=statement_separate.gated_out(separation))
        except (dispatch.ReferenceContentError, ValueError) as exc:
            return failure(f"the goals do not rebuild: {exc}")
        if [t.id for t in ts.targets] != edit.search_targets or edit.searched != edit.search_targets:
            return failure(f"the recorded goals {edit.search_targets} are not the rebuilt "
                           f"{[t.id for t in ts.targets]}")
        failures: list[ReplayFailure] = []
        for agent, recorded in zip(cfg.agents, edit.agents, strict=True):
            arm = report.AgentArm(step="statement", **recorded.model_dump(exclude={"worked", "outcomes"}))
            reason = check_arm(out, run_dir, Path("edits") / edit.id, agent, arm, ts, project, Path(scratch),
                               overlay=rebuilt or overlay, recorded_overlay=overlay, forbidden_modules=())
            if reason is not None:
                failures += [ReplayFailure(subject=label, step=(step / "edits" / edit.id / f"agent-{arm.name}")
                                           .as_posix(), reason=reason)]
    return failures


def control_failures(separation: statement_separate.SeparationReport, run_dir: Path) -> list[str]:
    """Why the per-reading identity controls a separation run in `run_dir` records do not follow from its identity
    row, and why its `identity_clean` and separation count do not follow from them. A record without controls
    (written before them) is checked only where they can be rebuilt; where they cannot, every control is
    `unknown` and nothing is checked."""
    identity, *rest = separation.records
    if identity.id != "identity":
        return ["the first edit is not the identity row"]
    if separation.controls is None:
        return []
    rebuilt = statement_separate.controls_of(identity)
    if rebuilt != separation.controls:
        return [f"the recorded controls {separation.controls} are not the identity row's {rebuilt}"]
    clean = (not statement_separate.stops_edits(identity, statement_separate.identity_reproduced(run_dir, identity),
                                                separation.control_gate)
             and all(status == "clear" for status in rebuilt.values()))
    reasons: list[str] = []
    if separation.identity_clean != clean:
        reasons.append(f"identity_clean is {separation.identity_clean}, but the controls give {clean}")
    counted = sum(any(statement_separate.control_of(rebuilt, hit.claim) == "clear" for hit in edit.separations)
                  for edit in rest if edit.status == "survivor")
    if separation.counts.with_separation != counted:
        reasons.append(f"{separation.counts.with_separation} edits are counted with a separation, but only {counted} "
                       f"separate a reading whose identity control is clear")
    return reasons


def replay_failures(run: str | None, step: str | None, reasons: Sequence[str], *, edit: str | None = None
                    ) -> list[ReplayFailure]:
    """The failures of `run`'s `step`, one per reason, for the edit `edit` if given."""
    prefix = "" if edit is None else f"edit {edit}: "
    return [ReplayFailure(subject=run, step=step, reason=f"{prefix}{reason}") for reason in reasons]


_SEARCH_STEPS: dict[str, report.AgentStep] = {"definitions": "definitions", "statement/refute": "statement"}
_AGENT_STEPS: dict[str, report.AgentStep] = _SEARCH_STEPS  # an agent arm's step directory: the search's, unsearched


def _proved_targets(ts: targets.TargetSet, ref: bindings.Reference, records: list[dispatch.ClaimRecord],
                    routes: subject.Plan, tier: Tier, step: report.AgentStep, cfg: AuditConfig) -> str:
    """Narrow the reference's target set `ts` in place to the targets a proved subject's `step` searched, as
    definitions.run and statement_refute.run (or their `goals` in agent mode) leave it; return the search's
    configuration."""
    skipped: set[str] = set()
    if step == "definitions":
        claims = routes.definitions if tier == "full" else [
            claim for claim in routes.definitions if claim not in routes.sampled]
        bindings.select_claims(ts, tuple(claims))
    else:
        bindings.select_claims(ts, tuple(routes.statement))
        statement_refute.select(ts, records, ref.theorem)
        if tier == "fast":
            skipped = {f"{ts.name}/{claim}{targets.READING_SUFFIX}" for claim in routes.sampled_readings}
    config = _search_config(ts, cfg)
    # Like statement_refute.run, hash before omitting fast-tier readings.
    if skipped:
        ts.targets = [t for t in ts.targets if t.id not in skipped]
    return config


def _replay_arms(out: Path, run: Path, label: str, step_dir: Path, step: report.AgentStep,
                 arms: Sequence[report.AgentArm], ts: targets.TargetSet, project: Project, cfg: AuditConfig,
                 work: Path, *, forbidden_modules: tuple[str, ...]) -> list[ReplayFailure]:
    """Check the arms a subject recorded in `run/step_dir`, run on `ts`; failures name the subject `label`.

    Each configured arm must be recorded in order, and pass `check_arm`."""
    names = [agent.name for agent in cfg.agents]
    if [arm.name for arm in arms] != names:
        return [ReplayFailure(subject=label, step=step_dir.as_posix(), reason=(
            f"the {step} agent arms {[arm.name for arm in arms]} are not the configured {names}"))]
    failures: list[ReplayFailure] = []
    for agent, arm in zip(cfg.agents, arms, strict=True):
        reason = check_arm(out, run, step_dir, agent, arm, ts, project, work, overlay=None,
                           forbidden_modules=forbidden_modules)
        if reason is not None:
            failures.append(ReplayFailure(subject=label, step=(step_dir / f"agent-{arm.name}").as_posix(),
                                          reason=reason))
    return failures


def check_arm(out: Path, run: Path, step_dir: Path, agent: AgentEntry, arm: report.AgentArm, ts: targets.TargetSet,
              project: Project, work: Path, *, overlay: Path | None, forbidden_modules: tuple[str, ...],
              recorded_overlay: Path | None = None) -> str | None:
    """Why one recorded arm, run in `run/step_dir` on the targets of `ts`, does not replay; None if it does.

    The arm must have recorded its configuration, exactly the targets of `ts`, this project, `overlay` (by its
    place relative to the arm directory) and `forbidden_modules`, and its certificates must replay as `refuted`
    again, with `overlay`, against targets rebuilt from `ts`. Where `overlay` was compiled again for the replay,
    `recorded_overlay` is the place the arm must have recorded instead."""
    relative = step_dir / f"agent-{arm.name}"
    if arm.path != relative.as_posix():
        return f"recorded directory {arm.path}, not {relative.as_posix()}"
    expected = [t.id for t in ts.targets]
    if arm.targets != expected:
        return f"recorded targets {arm.targets}, but the subject gives {expected}"
    arm_dir = _inside(out, run / relative)
    record = agent_stage.AgentRun.model_validate_json(_inside(out, arm_dir / agent_stage.AGENT_RUN).read_bytes())
    summary = agent_stage.StageSummary.model_validate_json(_inside(out, arm_dir / agent_stage.SUMMARY).read_bytes())
    recorded_project = record.project
    if (record.config != AgentConfig.model_validate(agent.model_dump(exclude={"name"}))
            or record.target_set != ts.name or list(record.targets) != expected
            or not _same_overlay(record, recorded_overlay or overlay, arm_dir) or record.forbidden_modules != forbidden_modules
            or recorded_project is None
            or (recorded_project.root, recorded_project.label) != (audited_root(project), project.label)):
        return "the recorded run does not match this audit's arm and project"
    ledger = _inside(out, arm_dir / agent_stage.REPLAY)
    try:
        replayed = [row for row in agent_stage.read_replay(ledger) if row.status == "refuted"]
    except ValueError:
        return f"{agent_stage.REPLAY} has a malformed row"
    certificates = [(relative / certificate).as_posix() for certificate in summary.certificates]
    if (arm.certified != list(summary.certified) or arm.certificates != certificates
            or [(row.target, row.certificate) for row in replayed]
            != list(zip(summary.certified, summary.certificates, strict=True))):
        return "the recorded certificates differ from the arm's summary and replay"
    rows = agent_stage.replay_arm(ts, arm_dir, record, summary, project, Path(tempfile.mkdtemp(dir=work)),
                                  shared_blocks=True, overlay=overlay)
    failed: list[str] = []
    # An archived replay.tsv records no axioms; the report then reads them as not recorded.
    for (target, result), row in zip(rows, replayed, strict=True):
        if result.status != "refuted":
            failed.append(f"{target} replayed as {result.status}" + (f": {result.detail}" if result.detail else ""))
        elif row.axioms is not None and row.axioms != print_order(result.axioms):
            failed.append(f"{target} replayed with axioms {list(print_order(result.axioms))}, "
                          f"but {agent_stage.REPLAY} records {list(row.axioms)}")
    return "; ".join(failed) or None


def _same_overlay(record: agent_stage.AgentRun, overlay: Path | None, arm_dir: Path) -> bool:
    """Whether the arm recorded `overlay`, the overlay now at that place relative to the arm directory.

    The record holds absolute paths, so an audit directory moved since compares by position."""
    if overlay is None or record.overlay is None:
        return overlay is None and record.overlay is None
    return (Path(os.path.relpath(record.overlay, record.directory))
            == Path(os.path.relpath(overlay, arm_dir)))


def _open_targets(project: Project, selected: Subject, mathlib: bool) -> targets.TargetSet:
    declaration = selected.declaration.model_copy(update={
        "theorem": selected.constant or selected.declaration.theorem,
        "challenge_modules": (selected.challenge_module,) if selected.challenge_module else selected.declaration.challenge_modules,
    })
    return statement_refute.open_target_set(project.label, declaration, mathlib=mathlib, spelling=selected.spelling,
                                            toolchain=project.toolchain)


def _search_config(ts: targets.TargetSet, cfg: AuditConfig) -> str:
    search = cfg.search
    return loop.search_config(ts, search.heartbeats, search.random_arm, search.strong_steps)


type ProjectWitnesses = Callable[[Path, Project, Lean, int, ProjectAuditRecord], list[ReplayFailure]]


@dataclass(frozen=True)
class RelocatedProject(Project):
    """The audited build, replayed where it was not audited (an export, audit/export.py). Lean runs with
    `search_path`, the LEAN_PATH Lake gave where the build was audited, so neither a proof view nor anything else
    asks Lake for it; `audited` is the root `project.json` records, which the agent arms' records name."""

    audited: Path = Path()
    search_path: str = ""

    @property
    def lean_path(self) -> str:
        return self.search_path


def audited_root(project: Project) -> Path:
    """Where `project` was audited: the root an agent arm's record names (`agent_stage.AgentRun.project`)."""
    return project.audited if isinstance(project, RelocatedProject) else project.root


class BuildSource(Protocol):
    """The build a replay runs Lean in: the audited project (`LocalBuild`) or an export of it (audit/export.py)."""

    @property
    def root(self) -> Path: ...  # the package root on the host, which the replay must not write into

    def open(self, state: ProjectAuditRecord, cache: Path) -> BuildCheck:
        """The build as a project, and the recorded modules whose compiled import closure it does not reproduce, with
        the reason; no project when it cannot be opened at all."""
        ...

    def lean(self, project: Project, cache: Path) -> Lean: ...


@dataclass(frozen=True)
class LocalBuild:
    """The project the audit recorded, reopened and remeasured where it was (`project.build_changes`)."""

    root: Path

    def open(self, state: ProjectAuditRecord, cache: Path) -> BuildCheck:
        return build_changes(state.project, state.label, cache)

    def lean(self, project: Project, cache: Path) -> Lean:
        return Lean(project, cache)


def replay(out: Path, jobs: int, *, witnesses: ProjectWitnesses | None = None,
           search: report.SearchMode | None = None, build: BuildSource | None = None) -> ReplayOutcome:
    """Refuse a changed build, otherwise replay a persisted project audit: the record replay checks the search
    certificates of a mechanical one, and every arm certificate and the `restates` checks of an agent-mode one; then
    each proof the run claims (claims.read_claims) is checked (`check`) against its rebuilt goal.

    `search` is the audit's mode where `witnesses` reads the records; otherwise the audit's own plan gives it.
    `build` is the build Lean runs in: by default the project `project.json` names; an export gives its own."""
    out = out.resolve()
    state = ProjectAuditRecord.model_validate_json(_inside(out, PROJECT_FILE).read_bytes())
    if state.changed:
        return ReplayOutcome(changed=True)
    # What the run claims is read off its records before any Lean runs (no witnesses: a planted audit's records
    # are its own).
    found, unread = read_claims(out) if witnesses is None else ([], [])
    source = build if build is not None else LocalBuild(Path(state.project.path).resolve())
    root = source.root.resolve()
    if out.is_relative_to(root):
        raise ProjectError(f"{out}: output is inside the project {root}")
    # A cache beside the already-validated output does not touch the project.
    with tempfile.TemporaryDirectory(prefix="provenance-", dir=out) as tmp:
        checked = source.open(state, Path(tmp))
        project = checked.project
        if project is None or checked.changed:
            return ReplayOutcome(changed=True, build=checked.reason)
        lean = source.lean(project, Path(tmp) / "lean")
        checks: tuple[ClaimCheck, ...] | None = None
        if witnesses is not None:
            failures = witnesses(out, project, lean, jobs, state)
        else:
            failures = _replay_subjects(out, state, project, lean, jobs, Path(tmp), found)
            failures += [ReplayFailure(subject=row.subject, step=row.step or None, reason=row.reason)
                         for row in unread]
            replay_build = ReplayBuild(out=out, project=project, lean=lean, work=Path(tmp), state=state,
                                       worker=_WorkerPlan.model_validate_json(_inside(out, _PLAN_FILE).read_bytes()),
                                       record_failures=tuple(failures))
            checks = tuple(check(claim, replay_build) for claim in found)
            # The record replay already reported the failures of the claims it checked.
            failures += [ReplayFailure(subject=row.claim.subject, step=row.claim.step, reason=row.line())
                         for row in checks if row.status == "failed" and row.checker != "record-replay"]
        after = source.open(state, Path(tmp))
        if search is None:
            search = _WorkerPlan.model_validate_json(_inside(out, _PLAN_FILE).read_bytes()).config.audit.search
        moved = after.project is None or bool(after.changed)
        return ReplayOutcome(changed=moved, build=after.reason if moved else "", search=search,
                             failures=tuple(failures), claims=checks)


def _replay_subjects(out: Path, state: ProjectAuditRecord, project: Project, lean: Lean, jobs: int, work: Path,
                     claimed: Collection[ProofClaim] = ()) -> list[ReplayFailure]:
    worker = _WorkerPlan.model_validate_json(_inside(out, _PLAN_FILE).read_bytes())
    refs, shapes = _inputs(out)
    failures: list[ReplayFailure] = []
    for entry in state.subjects:
        if entry.status != "audited":
            failures += replay_failures(entry.run, None, [
                f"{entry.theorem} was not audited; its status is {entry.status}"])
            if entry.status == "queued":
                continue
        path = _inside(out, entry.run)
        selected = worker.subjects[entry.number - 1]
        if _uses_binding_audit(selected, refs):
            if (path / report.AUDIT_FILE).is_file() or entry.status == "audited":
                failures += _replay_proved(
                    out, path, entry.run, project, lean, jobs, refs, shapes, worker.config, work,
                    challenges=selected.declaration.challenge_modules,
                    spelling=selected.spelling, declarations=worker.declarations, tactic_imports=worker.tactic_imports,
                    foreign_axioms=selected.foreign_axioms, claimed=claimed)
            continue
        if entry.status != "audited" and not (path / _OPEN_FILE).is_file():
            search_dir = _inside(out, path / subject.OPEN_SEARCH)
            if (search_dir / "summary.json").is_file():
                ts = _open_targets(project, selected, worker.mathlib)
                # Rewrites recheck.tsv for inspection; the subject has already failed for its status.
                _recheck(out, search_dir, lean, jobs, ts,
                         config=_search_config(ts, worker.config))
            continue
        result = report.OpenStatementReport.model_validate_json(_inside(out, path / _OPEN_FILE).read_bytes())
        if selected.unfinished or result.not_run is not None:
            if not selected.unfinished or result != subject.unfinished_report(selected):
                failures += replay_failures(entry.run, None, [
                    f"{_OPEN_FILE} is not the record of a subject whose statement is "
                    + ("unfinished" if selected.unfinished else "complete")])
            continue
        if result.foreign_axioms != selected.foreign_axioms:
            failures += replay_failures(entry.run, None, [
                f"{_OPEN_FILE} records foreign axioms {list(result.foreign_axioms)}, but the subject's proof uses "
                f"{list(selected.foreign_axioms)}"])
            continue
        obligations = [arm for arm in result.agents if arm.direction == "obligations"]
        proving = [arm for arm in result.agents if arm.direction == "prove"]
        if worker.config.audit.search != "agent" and (obligations or proving):
            failures += replay_failures(entry.run, None, ["agent arms are recorded outside an agent-mode audit"])
            continue
        if worker.config.audit.search == "agent" and "hypotheses" not in worker.config.audit.steps and (
                obligations or result.hypotheses is not None):
            failures += replay_failures(entry.run, None, ["step 1 records are present, but the step did not run"])
            continue
        if worker.config.audit.search == "agent" and "hypotheses" in worker.config.audit.steps:
            if (result.subject != selected.declaration.theorem or result.constant != selected.constant
                    or result.spelling != selected.spelling or result.challenge_modules != [selected.challenge_module]
                    or selected.challenge_module is None):
                failures += replay_failures(entry.run, None, [
                    f"{_OPEN_FILE} records a subject, constant, spelling or challenge module other than the planned "
                    f"subject {selected.declaration.theorem}"])
                continue
            # Step 1 of an open subject reads the challenge itself, as run_open built its binding.
            constant = selected.constant or selected.declaration.theorem
            failures += _replay_goal_arms(out, path, entry.run, obligations, worker.config, project, lean, work,
                                          binding=report.AuditBinding(
                                              upstream=project.label, solution_module=selected.challenge_module,
                                              theorem=selected.declaration.theorem,
                                              constant=constant if constant != selected.declaration.theorem else None),
                                          spelling=selected.spelling, declarations=(), ran={"obligations"})
            try:
                recomputed: report.StepReport | None = report.open_hypotheses(
                    path, report.open_input(path).id, selected.challenge_module, selected.declaration.theorem,
                    label=project.label)
            except (OSError, ValueError) as exc:
                failures += replay_failures(entry.run, "hypotheses", [f"the hypotheses run does not read: {exc}"])
                continue
            if result.hypotheses != recomputed:
                failures += replay_failures(entry.run, "hypotheses", [
                    f"{_OPEN_FILE} records a step 1 result other than its hypotheses run gives"])
        result = result.model_copy(update={"agents": [a for a in result.agents if a.direction == "refute"]})
        if (result.prove, result.proof) != subject.open_proof(proving, report.open_input(path).id):
            failures += replay_failures(entry.run, _OPEN_PROVE_STEP, [
                f"the recorded prove outcome {result.prove} does not follow from the arms' certificates"])
            continue
        if proving and "statement" not in worker.config.audit.steps:
            failures += replay_failures(entry.run, _OPEN_PROVE_STEP, [
                "prove arms are recorded, but the statement step did not run"])
            continue
        if result.search is not None and worker.config.audit.search == "agent":
            failures += replay_failures(entry.run, _OPEN_STEP, [
                "a mechanical statement search is recorded in an agent-mode audit"])
            continue
        if result.search is None:
            if reason := _open_without_search(result, worker.config, report.open_input(path).id, path):
                failures += replay_failures(entry.run, _OPEN_STEP, [reason])
                continue
            if not result.agents:
                continue
        if (result.subject != selected.declaration.theorem
                or result.constant != selected.constant or result.spelling != selected.spelling
                or result.challenge_modules != [selected.challenge_module]
                or result.mathlib != worker.mathlib):
            failures += replay_failures(entry.run, None, [
                f"{_OPEN_FILE} records a subject, constant, spelling, challenge module or Mathlib mode "
                f"other than the planned subject {selected.declaration.theorem}"])
            continue
        ts = _open_targets(project, selected, worker.mathlib)
        [target] = ts.targets
        if result.search is None:
            if any(arm.step != "statement" for arm in result.agents):
                failures += replay_failures(entry.run, _OPEN_STEP, [
                    "an open subject's agent arms work only its statement goal"])
                continue
            broken = _replay_arms(out, path, entry.run, subject.OPEN_SEARCH.parent, "statement", result.agents,
                                  ts, project, worker.config, work, forbidden_modules=())
            if broken:  # the prove goals follow from the refute arms' records
                failures += broken
                continue
            failures += replay_claim_proofs(out, path, entry.run, subject.OPEN_PROVE.parent, result.agents, proving, ts,
                                            worker.config, project, lean, work, overlay=None, forbidden_modules=())
            continue
        first: tuple[str, str] | None = None
        if result.refute == "refuted":
            cert = result.certificate
            if cert is None or cert.input != report.open_input(path).id:
                failures += replay_failures(entry.run, _OPEN_STEP, [
                    "the recorded refute outcome has no certificate of the subject's search"])
                continue
            relative = Path(cert.path)
            if relative != subject.OPEN_SEARCH / "findings" / f"{relative.stem}.lean":
                failures += replay_failures(entry.run, _OPEN_STEP, [
                    f"the recorded certificate {cert.path} is not a finding of the statement search"])
                continue
            first = (target.id, relative.stem)
        elif result.certificate is not None:
            failures += replay_failures(entry.run, _OPEN_STEP, [
                f"the recorded refute outcome {result.refute} carries a certificate"])
            continue
        if result.search.target != target.id:
            failures += replay_failures(entry.run, _OPEN_STEP, [
                f"the recorded search target {result.search.target} is not the rebuilt {target.id}"])
            continue
        failures += replay_failures(entry.run, _OPEN_STEP, _recheck(
            out, path / subject.OPEN_SEARCH, lean, jobs, ts,
            config=_search_config(ts, worker.config), first=first, expected=set()))
        if result.agents:
            failures += replay_failures(entry.run, _OPEN_STEP, [
                "agent arms are recorded beside a mechanical statement search"])
    return failures


_OPEN_STEP: str = subject.OPEN_SEARCH.parent.as_posix()
_OPEN_PROVE_STEP: str = subject.OPEN_PROVE.as_posix()


def _open_agent_outcome(run: Path, arms: Sequence[report.AgentArm]) -> report.OpenOutcome | None:
    """The refute outcome of an open statement that the refute `arms` (recorded in the subject directory `run`)
    worked without a certificate (`subject.open_agent_outcome`); None when their records do not read, which
    `_replay_arms` reports."""
    try:
        attempts = [attempt for arm in arms for attempt in subject.refute_attempts(run, arm)]
    except (OSError, ValueError):
        return None
    verdicts = refute.verdicts(attempts, list(dict.fromkeys(target for arm in arms for target in arm.targets)))
    return subject.open_agent_outcome(
        "infra-error" if verdicts and set(verdicts.values()) == {"infra-error"} else "clear")


def _open_without_search(result: report.OpenStatementReport, cfg: AuditConfig, input_id: str,
                         run: Path) -> str | None:
    """Why an open subject that recorded no statement search does not replay, apart from its agent arms; None if
    it does. `run` is the subject's run directory.

    In an agent-mode audit with the statement step, its arms worked the statement: `refuted` with the first
    certificate of any arm, `infra-error` when every arm's session on it ended so, `no-finding` otherwise
    (`subject.open_agent_outcome`)."""
    if cfg.audit.search == "agent" and "statement" in cfg.audit.steps:
        certificates = [path for arm in result.agents for path in arm.certificates]
        names = [agent.name for agent in cfg.agents]
        if [arm.name for arm in result.agents] != names:
            return f"the statement agent arms {[arm.name for arm in result.agents]} are not the configured {names}"
        outcome: report.OpenOutcome | None = "refuted" if certificates else _open_agent_outcome(run, result.agents)
        if outcome is not None and result.refute != outcome:
            return (f"the recorded refute outcome {result.refute} does not follow from the arms' certificates and "
                    f"sessions ({outcome})")
        recorded = result.certificate
        expected = report.FileRef(input=input_id, path=certificates[0]) if certificates else None
        if recorded != expected:
            return f"the recorded certificate {recorded} is not the arms' first"
        return None
    if result.agents:
        return "agent arms are recorded outside an agent-mode audit"
    if result.certificate is not None or result.refute is not None:
        return "a refute outcome or certificate is recorded without the statement search"
    if "statement" in cfg.audit.steps:
        return "the configured statement step recorded no search"
    return None


# rederived: the records were rewritten; not-run: step 1 did not run, nothing to rewrite; left: left as it was.
type RederiveOutcome = Literal["rederived", "not-run", "left"]


class RederivedSubject(_Model):
    """What `rederive` did to one subject's step 1 records."""

    subject: str  # the subject's run directory relative to OUT
    outcome: RederiveOutcome
    summary: hypotheses.Summary | None = None  # the rewritten counts
    retired: list[str] = []  # goals the arms worked that the current rules no longer derive
    reason: str | None = None  # why the subject was left as it was


REPORT_BEFORE_REDERIVE: str = "report.before-rederive.json"


def rederive(out: Path, jobs: int) -> list[RederivedSubject]:
    """Rewrite the step 1 records of a persisted audit as the current rules derive them from what it recorded, then
    report.json; no session runs, no obligation is checked again, and `refuto replay` checks the result.

    In an agent-mode audit the arms' proofs are taken as they were (`hypotheses.rederive`, which runs the fixed-chain
    checks again); in a mechanical one, each obligation's recorded check (`hypotheses.rederive_fixed`). Every subject
    whose step 1 finished is rewritten, including one whose audit failed in a later step: the report reads its step 1
    records. A subject is left as it was, with the reason, when the rules now derive a goal no prover was given, or
    when the result would change which later steps ran: the fast tier gated them on step 1, or a contradiction the
    rules now find would have. A subject rewritten before is reported as it is, so an interrupted rederive can run
    again. The report the audit wrote is kept as report.before-rederive.json; an audit that stopped before writing one
    gets none."""
    out = out.resolve()
    if any((out / name).is_file() for name in (report.PLANTED_PLAN_FILE, report.PLANTED_AUDIT_FILE)):
        raise ProjectError(f"{out} is a planted audit, which has no step 1 to rederive")
    state = ProjectAuditRecord.model_validate_json(_inside(out, PROJECT_FILE).read_bytes())
    worker = _WorkerPlan.model_validate_json(_inside(out, _PLAN_FILE).read_bytes())
    if "hypotheses" not in worker.config.audit.steps:
        raise ProjectError(f"{out}: step 1 did not run, so there is nothing to rederive; audit the project again")
    if state.changed:
        raise ProjectError(f"{out}: the project build changed during the audit")
    root = Path(state.project.path).resolve()
    if out.is_relative_to(root):
        raise ProjectError(f"{out}: output is inside the project {root}")
    referenced = {r.key() for r in bindings.References.model_validate_json(
        _inside(out, REFERENCES_FILE).read_bytes()).references}
    step_dir = Path("hypotheses")
    agent_mode = worker.config.audit.search == "agent"

    def one(entry: SubjectEntry, lean: Lean, label: str) -> RederivedSubject:
        path = _inside(out, entry.run)
        selected = worker.subjects[entry.number - 1]
        base = _inside(out, path / step_dir)
        if (base / hypotheses.REDERIVE_DIR / "before").is_dir():
            done = hypotheses.Summary.model_validate_json((base / "summary.json").read_bytes())
            return RederivedSubject(subject=entry.run, outcome="rederived", summary=done,
                                    retired=sorted(hypotheses.retired_goals(base)))
        if not (base / "findings.jsonl").is_file():
            return RederivedSubject(subject=entry.run, outcome="not-run")
        opened: report.OpenStatementReport | None = None
        admit: hypotheses.Admit | None = None
        if _uses_binding_audit(selected, referenced):
            if not (path / report.AUDIT_FILE).is_file():
                return RederivedSubject(subject=entry.run, outcome="not-run")
            audit = report.AuditRecord.model_validate_json(_inside(out, path / report.AUDIT_FILE).read_bytes())
            if not any(item.kind == "hypotheses" for item in audit.inputs):
                return RederivedSubject(subject=entry.run, outcome="not-run")
            if any(note.reason == "gated" for note in audit.not_run):
                return RederivedSubject(subject=entry.run, outcome="left",
                                        reason="the fast tier gated the later steps on step 1; audit the subject "
                                               "again to run them")
            if (audit.tier == "fast" and any(step in audit.steps for step in ("definitions", "statement"))
                    and not any(note.reason in ("no-reference", "no-source") for note in audit.not_run)):
                admit = _ungated
            binding, arms = audit.binding, audit.agents
            record: report.AuditRecord | report.OpenStatementReport = audit
        else:
            if not (path / _OPEN_FILE).is_file():
                return RederivedSubject(subject=entry.run, outcome="not-run")
            opened = report.OpenStatementReport.model_validate_json(_inside(out, path / _OPEN_FILE).read_bytes())
            if opened.hypotheses is None or selected.challenge_module is None:
                return RederivedSubject(subject=entry.run, outcome="not-run")
            # Step 1 of an open subject reads the challenge itself, as run_open built its binding.
            constant = selected.constant or selected.declaration.theorem
            binding = report.AuditBinding(upstream=label, solution_module=selected.challenge_module,
                                          theorem=selected.declaration.theorem,
                                          constant=constant if constant != selected.declaration.theorem else None)
            arms = opened.agents
            record = opened
        arms = [arm for arm in arms if arm.direction == "obligations"]
        given = arms[0].targets if arms else []
        if any(arm.targets != given for arm in arms):
            return RederivedSubject(subject=entry.run, outcome="left", reason="the arms were given different goals")
        proofs: dict[str, GoalProof] = {}
        constant = binding.constant or binding.theorem
        spellings = {} if selected.spelling is None else {constant: selected.spelling}
        try:
            for arm in arms:  # in config order, as the run took the first proof of each goal
                for goal_id, proof in _arm_proofs(out, path, step_dir, arm).items():
                    proofs.setdefault(goal_id, proof)
            if agent_mode:
                summary = hypotheses.rederive(lean, base, [binding.solution_module], "\n", [constant], proofs=proofs,
                                              given=given, spellings=spellings, admit=admit)
            else:
                summary = hypotheses.rederive_fixed(lean, base, [binding.solution_module], "\n", [constant],
                                                    spellings=spellings, admit=admit)
        except (OSError, ValueError, TimeoutError, LeanInvocationError) as exc:
            return RederivedSubject(subject=entry.run, outcome="left", reason=str(exc))
        before = base / hypotheses.REDERIVE_DIR / "before"
        for name in (claims_records.GOALS, claims_records.ATTEMPTS):  # the goals of the records just replaced
            if (base / name).is_file():
                (base / name).replace(before / name)
        if opened is not None:
            # open.json holds the step 1 result read off the run: read it again.
            (before / _OPEN_FILE).write_bytes((path / _OPEN_FILE).read_bytes())
            record = opened.model_copy(update={"hypotheses": report.open_hypotheses(
                path, report.open_input(path).id, binding.solution_module, binding.theorem, label=label)})
            subject.write_checkpoint(path / _OPEN_FILE, record)
        claims_records.write_records(path, record, only=[step_dir.as_posix()])
        return RederivedSubject(subject=entry.run, outcome="rederived", summary=summary,
                                retired=sorted(hypotheses.retired_goals(base)))

    with tempfile.TemporaryDirectory(prefix="rederive-", dir=out) as tmp:
        checked = build_changes(state.project, state.label, Path(tmp))
        project = checked.project
        if project is None or checked.changed:
            raise ProjectError(f"{checked.message()}; cannot rederive")
        lean = Lean(project, Path(tmp) / "lean")
        started = [entry for entry in state.subjects if entry.status != "queued"]
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            rows = list(pool.map(lambda entry: one(entry, lean, project.label), started))
    # An audit that stopped before its report has none to rewrite.
    if any(row.outcome == "rederived" for row in rows) and (
            (out / "report.json").is_file() or (out / REPORT_BEFORE_REDERIVE).is_file()):
        kept = out / REPORT_BEFORE_REDERIVE
        if not kept.exists():
            (out / "report.json").replace(kept)
        _report(out, state.subjects, worker.subjects)
    return rows


def _ungated(findings: Sequence[hypotheses.Finding]) -> str | None:
    """Why a fast-tier subject whose later steps ran cannot take these step 1 findings: a contradiction gates them."""
    if any(report.hypotheses_form(finding) == "contradiction" for finding in findings):
        return ("the current rules find a contradiction, so the fast tier would not have run the later steps; "
                "audit the subject again")
    return None


# --- claimed proofs ---------------------------------------------------------------------------------------------


@dataclass(frozen=True)
class _SeparationRun:
    """What the claims of one separation run share: its record, the reference's claims with their imports as the run
    read them, and for a published-guarded run its frozen readings, frozen again in this build and equal to the
    recorded ones (frozen_readings.verified)."""

    report: statement_separate.SeparationReport
    solution: str  # the binding's solution module
    base: targets.TargetSet
    frozen: frozen_readings.FrozenReference | None


@dataclass(frozen=True)
class _EditSource:
    """Where one edit of a separation run comes from: a recipe, or a published-guarded run's screening."""

    key: tuple[object, ...]  # the same for two claims exactly when they share the rebuild
    edit: edits.Edit
    solution: str
    theorem: str  # the solution's declaration, whose members a retained theory selects
    proof: Callable[[Path], edits.ProofCheck]  # the chain's proof check, with its job in the given directory
    readings: tuple[str, ...] | None  # a screened edit: the reading ids it reaches; None for a recipe edit


@dataclass(frozen=True)
class _Rebuilt:
    """An edit applied and compiled again in a fresh overlay, with the constants of the reference's targets there."""

    overlay: Path
    constants: dict[str, str]  # target id (claims and their readings) -> constant
    readings: tuple[str, ...] | None = None  # a screened edit: the reading ids it reaches (`_EditSource.readings`)


@dataclass(frozen=True)
class _SearchedGoals:
    """The goals the search at one edit had, rebuilt at the rebuilt edit, with the signatures Lean gives them."""

    ts: targets.TargetSet
    signatures: dict[str, targets.Signature]


@dataclass
class ReplayBuild:
    """The original build and the run records the checkers of claims read; it caches what several claims share."""

    out: Path
    project: Project
    lean: Lean
    work: Path
    state: ProjectAuditRecord
    worker: _WorkerPlan
    # Failures of the record replay (`_replay_subjects`), which checks the search and agent certificates.
    record_failures: Sequence[ReplayFailure] = ()
    jobs: Iterator[int] = field(default_factory=lambda: count(1))
    plans: dict[tuple[str, str], hypotheses.Plan] = field(default_factory=dict)
    edits: dict[tuple[object, ...], _Rebuilt | ClaimCheck] = field(default_factory=dict)
    runs: dict[tuple[str, str], _SeparationRun | str] = field(default_factory=dict)  # by subject and step
    goals: dict[tuple[str, str, str | None], _SearchedGoals | str] = field(default_factory=dict)  # and edit

    def subject_dir(self, claim: ProofClaim) -> Path:
        return _inside(self.out, claim.subject)

    def selected(self, claim: ProofClaim) -> Subject:
        [entry] = [entry for entry in self.state.subjects if entry.run == claim.subject]
        return self.worker.subjects[entry.number - 1]

    def job(self) -> Path:
        return self.work / "claims" / f"{next(self.jobs):05d}"


type ClaimChecker = Callable[[ProofClaim, ReplayBuild], ClaimCheck]


def _failed(claim: ProofClaim, reason: str, checker: Checker = "kernel") -> ClaimCheck:
    return ClaimCheck(claim=claim, status="failed", checker=checker,
                      reason=f"{reason} ({claim.subject}/{claim.certificate})")


def _kernel(claim: ProofClaim, build: ReplayBuild, text: str, name: str, *, overlay: Path | None,
            timeout: float, clean: bool = False) -> ClaimCheck:
    """Check the declaration `name` of the Lean file `text` in a fresh sandboxed Lean process: one axiom report,
    the three standard axioms, and the kernel has it; with `clean`, as a search's certificate, Lean also exits 0."""
    job = build.job()
    try:
        res = build.lean.run(job, text, overlay, timeout=timeout)
        finished = reached(res, f"{KERNEL_REPORT}{name}\t", job / "lean.log")
    except LeanInvocationError as exc:
        return _failed(claim, f"Lean did not run: {exc}")
    if not finished or (clean and res.returncode != 0):
        return _failed(claim, f"Lean exited {res.returncode} before checking the proof; see {job / 'lean.log'}")
    axioms = axioms_of(res.output, name)
    extra = sorted(set(axioms or ()) - ALLOWED)
    status, detail = verdict(res.output, name)
    if status != "refuted":  # `refuted` names a checked proof: standard axioms, in the kernel
        return _failed(claim, f"the certificate does not check: {detail}").model_copy(
            update={"axioms": axioms, "extra_axioms": extra})
    return ClaimCheck(claim=claim, status="checked", checker="kernel", axioms=axioms, extra_axioms=extra)


def _fixed_obligation(claim: ProofClaim, build: ReplayBuild) -> ClaimCheck:
    """A step 1 certificate of the fixed chain: rebuild the obligation from the theorem and the current plan, with
    the helper text whose key it has (`hypotheses.HELPER_TEXTS`), require the certificate to be that obligation's,
    and check it."""
    base = build.subject_dir(claim) / claim.step
    binding = report.AuditBinding.model_validate_json((base / report.BINDING_FILE).read_bytes())
    constant = binding.constant or binding.theorem
    spelling = build.selected(claim).spelling
    spellings = {} if spelling is None else {constant: spelling}
    plan = build.plans.get((claim.subject, claim.step))
    if plan is None:
        try:
            plan = hypotheses.replan(build.lean, build.job(), [binding.solution_module], "\n", [constant],
                                     spellings=spellings)
        except (OSError, ValueError, TimeoutError, LeanInvocationError) as exc:
            return _failed(claim, f"the obligations of {constant} do not rebuild: {exc}")
        build.plans[(claim.subject, claim.step)] = plan
    rebuilt = {ob.key: (ob, helpers) for helpers in hypotheses.HELPER_TEXTS
               for ob in hypotheses.obligations(plan.theorems[constant], plan.predicates[constant],
                                                spelling=spellings.get(constant), helpers=helpers)}
    if claim.goal not in rebuilt:
        return _failed(claim, f"the current plan of {constant} builds no obligation {claim.goal}, with any helper "
                              f"text it knows ({', '.join(hypotheses.HELPER_TEXTS)})")
    ob, helpers = rebuilt[claim.goal]
    text = hypotheses.certificate([binding.solution_module], "\n", ob, hypotheses.DEFAULT_HEARTBEATS, helpers)
    if (build.subject_dir(claim) / claim.certificate).read_text() != text:
        return _failed(claim, f"the certificate is not that of the rebuilt {ob.kind} obligation")
    return _kernel(claim, build, text, hypotheses.obligation_name(ob), overlay=None, timeout=hypotheses.FILE_TIMEOUT)


def _fixed_proof(claim: ProofClaim, build: ReplayBuild) -> ClaimCheck:
    """Step 3's fixed-chain proof of a reading: rebuild the claim's job from the saved reference and the binding,
    require the certificate to be its file, and check it."""
    audit = report.AuditRecord.model_validate_json((build.subject_dir(claim) / report.AUDIT_FILE).read_bytes())
    key = audit.binding.key()
    label = build.project.label
    jobs = statement_prove.project_jobs(build.out / REFERENCES_FILE, build.out / SHAPES_FILE, label=label,
                                        declarations=build.worker.declarations, only=(key,),
                                        tactic_imports=build.worker.tactic_imports,
                                        foreign_axioms={key: audit.foreign_axioms} if audit.foreign_axioms else None)
    job = next((job for job in jobs if f"{Path(job.oracle).stem}/{job.claim}" == claim.goal), None)
    if job is None:
        return _failed(claim, f"the saved reference has no statement claim {claim.goal} of {audit.binding.theorem}")
    ts = targets.oracle(job.path, upstream=label)
    text = statement_prove.render(ts, job)
    if (build.subject_dir(claim) / claim.certificate).read_text() not in (text, adapt(text, build.project.toolchain)):
        return _failed(claim, "the certificate is not the rebuilt proof file of the reading")
    return _kernel(claim, build, text, statement_prove.theorem_name(ts, job.claim), overlay=None,
                   timeout=statement_prove.TIMEOUT)


def _recorded_edit(build: ReplayBuild, claim: ProofClaim) -> tuple[statement_separate.SeparationReport, EditsTable]:
    """The separation run of `claim` and the configured recipe it ran."""
    separation = statement_separate.SeparationReport.model_validate_json(
        (build.subject_dir(claim) / claim.step / "separation.json").read_bytes())
    if separation.recipe_path is None:
        raise ValueError("the separation records no recipe")
    # The recipe is OUT/recipes/NNNN/<name>; OUT may have moved since.
    snapshot = Path(*Path(separation.recipe_path).parts[-3:])
    entries = [entry for entry in build.worker.config.edits if Path(entry.sample) == snapshot]
    if len(entries) != 1:
        raise ValueError(f"the recipe {snapshot} is not one the audit configured")
    return separation, entries[0]


def separation_run(claim: ProofClaim, build: ReplayBuild) -> _SeparationRun | str:
    """The separation run of the witness `claim` (`_SeparationRun`), read once per run; a string says why it does
    not replay."""
    key = (claim.subject, claim.step)
    if key not in build.runs:
        build.runs[key] = _read_separation_run(claim, build)
    return build.runs[key]


def _read_separation_run(claim: ProofClaim, build: ReplayBuild) -> _SeparationRun | str:
    run_dir = build.subject_dir(claim) / claim.step
    separation = statement_separate.SeparationReport.model_validate_json((run_dir / "separation.json").read_bytes())
    binding = report.AuditRecord.model_validate_json(
        (build.subject_dir(claim) / report.AUDIT_FILE).read_bytes()).binding
    ref = _inputs(build.out)[0][binding.key()]
    base = targets.oracle(ref.oracle, upstream=build.project.label)
    bindings.select_claims(base, ref.claims)
    if separation.against == "solution":
        base.imports = statement_separate.against_solution(
            base.imports, build.selected(claim).declaration.challenge_modules, binding.solution_module)
    frozen: frozen_readings.FrozenReference | None = None
    if separation.sample.startswith("published:"):
        try:
            frozen = frozen_readings.verified(base, separation.declaration, build.lean, run_dir / "frozen", build.job())
        except (ValueError, LeanInvocationError) as exc:
            return f"the frozen readings do not replay: {exc}"
    return _SeparationRun(report=separation, solution=binding.solution_module, base=base, frozen=frozen)


def edit_source(claim: ProofClaim, build: ReplayBuild, run: _SeparationRun) -> _EditSource | str:
    """Where the edit of the witness `claim` comes from: the configured recipe its run ran, or for a published-guarded
    run the screening attempt, built with the sources and Lean options `layout.json` records, as
    statement_separate.run_published built it; a string says why there is none."""
    if run.frozen is None:
        try:
            _, entry = _recorded_edit(build, claim)
            recipe = edits.recipe(_inside(build.out, entry.sample))
        except (OSError, ValueError, manifest.Bad) as exc:
            return f"the edit does not rebuild: {exc}"
        which: edits.EditSelection = "guarded" if Path(claim.step).name.endswith("-guarded") else entry.selection
        chosen = [e for e in edits.edits_of(recipe, which) if e.id == claim.edit]
        if len(chosen) != 1:
            return f"the recipe has no edit {claim.edit} in its {which} edits"
        [edit] = chosen

        def recipe_proof(job: Path) -> edits.ProofCheck:
            return edits.ProofCheck(build.lean, build.project, recipe.solution_module, recipe.chain, job,
                                    entry.lean_options)
        return _EditSource(key=(tuple(recipe.chain), recipe.solution_module, edit.prog, tuple(entry.lean_options),
                                claim.subject, claim.step),
                           edit=edit, solution=recipe.solution_module,
                           theorem=recipe.solution_declaration, proof=recipe_proof, readings=None)
    run_dir = build.subject_dir(claim) / claim.step
    screening = published_guards.Screening.model_validate_json(
        (run_dir / published_guards.SCREENING_FILE).read_bytes())
    layout = published_guards.Layout.model_validate_json((run_dir / published_guards.LAYOUT_FILE).read_bytes())
    attempts = [attempt for attempt in screening.attempts if attempt.id == claim.edit]
    if screening.status != "eligible" or len(attempts) != 1:
        return f"the screening has no edit {claim.edit}"
    [attempt] = attempts
    chain = [attempt.module.replace(".", "/") + ".lean"]
    solution = run.solution

    def screened_proof(job: Path) -> edits.ProofCheck:
        graph = edits.import_closures(edits.read_imports(build.lean, job / "closure", solution))
        return edits.ProofCheck(build.lean, build.project, solution, chain, job, (), graph=graph,
                                sources=dict(layout.source_files), module_options=dict(layout.lean_options))
    return _EditSource(key=(tuple(chain), solution, attempt.sed, claim.subject, claim.step),
                       edit=attempt.edit(), solution=solution, theorem=run.report.declaration, proof=screened_proof,
                       readings=tuple(attempt.readings))


def _layout_failure(build: ReplayBuild, proof: edits.ProofCheck, job: Path) -> str | None:
    """Why the sources `layout.json` gives for the files a screened edit recompiles are not those Lake's search
    roots give in this build; None if they are."""
    roots = build.lean.source_roots(job)
    for file in dict.fromkeys([*proof.chain, *proof.files]):
        module = file.removesuffix(".lean").replace("/", ".")
        found, _ = published_guards.source_files(build.project.root, roots, [module])
        if found.get(module) != proof.source(file):
            return (f"{published_guards.LAYOUT_FILE} gives {proof.source(file)} as the source of {module}, but the "
                    f"build gives {found.get(module)}")
    return None


def _rebuild(claim: ProofClaim, build: ReplayBuild) -> _Rebuilt | ClaimCheck:
    """Apply the claim's edit (`edit_source`) to a fresh copy of its chain, compile it and the published proof again,
    and recompute the edit's Γ against the run's original theorems; once per distinct edit of a chain. Under the
    `main` and `interface` theories the members are selected again from the original proof and must be the recorded
    ones; the chain is built with Retain.lean and Γ is those members alone (statement_separate.edit_gamma)."""
    run = separation_run(claim, build)
    if isinstance(run, str):
        return _failed(claim, run)
    source = edit_source(claim, build, run)
    if isinstance(source, str):
        return _failed(claim, source)
    records = [row for row in run.report.records if row.id == claim.edit]
    if len(records) != 1:
        return _failed(claim, f"the separation records no edit {claim.edit}")
    [record] = records
    # A recipe is applied as it is now: a changed recipe is caught by the rebuild. A screened edit is the screening's.
    if source.readings is not None and record.sed != source.edit.prog:
        return _failed(claim, f"the recorded edit {claim.edit} is not the one its screening gives")
    if source.key in build.edits:
        return build.edits[source.key]
    mdir = build.work / "edits" / f"{len(build.edits) + 1:04d}"
    mdir.mkdir(parents=True)
    src, overlay = mdir / "src", mdir / "overlay"
    result: _Rebuilt | ClaimCheck
    try:
        proof = source.proof(mdir)
        run_dir = build.subject_dir(claim) / claim.step
        baseline = gamma.Snapshot.model_validate_json((run_dir / gamma.BASELINE).read_bytes())
        modules = statement_separate.gamma_modules(proof)
        members = run.report.members
        if source.readings is not None and (moved := _layout_failure(build, proof, mdir / "layout")) is not None:
            raise ValueError(moved)
        if members is not None:
            if run.report.theory in (None, "module"):
                raise ValueError("members are recorded without a retained theory")
            if statement_separate.select_members(build.lean, run.report.theory, source.theorem, source.solution,
                                                 mdir) != members:
                raise ValueError("the members selected again from the original proof are not the recorded ones")
            proof.compiler = statement_separate.retain_compiler(build.lean, baseline, modules)
        for file in dict.fromkeys([*proof.chain, *proof.files]):
            destination = src / edits.relative_file(file)
            destination.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(edits.package_source(build.project, proof.source(file)), destination)
        if source.edit.prog:
            edits.sed(source.edit.prog, src / proof.chain[0])
        proof.prepare(overlay)
        broken = next((file for file in proof.chain if not proof.compile(src, file, overlay, mdir)), None)
        proved = proof.check(source.edit, src, overlay, mdir) if broken is None else None
        if broken is not None:
            result = _failed(claim, f"{broken} no longer compiles under edit {source.edit.id}")
        elif proved != "yes":
            result = _failed(claim, f"the published proof no longer compiles under edit {source.edit.id}: {proved}")
        else:
            comparison, _ = statement_separate.edit_gamma(build.lean, modules, baseline, members, overlay,
                                                          mdir / "gamma")
            recorded = gamma.load(run_dir, record.gamma) if record.gamma is not None else None
            # The model checks too: a legacy record has none, and its rebuild, from the same snapshot, has none. The
            # reference's runs again only where the run ran it, against the run's snapshot of the reference.
            checked = None if recorded is None or recorded.reference is None else gamma.reference_check(
                build.lean, statement_separate.gamma_reference(run.base), baseline, comparison,
                gamma.ReferenceSnapshot.model_validate_json((run_dir / gamma.REFERENCE_BASELINE).read_bytes()),
                overlay, mdir / "gamma-reference", recorded.reference.elaborated)
            if recorded is None or ((recorded.rows, recorded.axioms, recorded.model, recorded.reference)
                                    != (comparison.rows, comparison.axioms, comparison.model, checked)):
                result = _failed(claim, f"Γ at the rebuilt edit {source.edit.id} is not the recorded comparison")
            else:
                result = _Rebuilt(overlay=overlay, readings=source.readings, constants={
                    name: const for t in run.base.targets for name, const in (
                        (t.id, t.const), (t.id + targets.READING_SUFFIX, t.const + targets.READING_SUFFIX))})
    except (OSError, ValueError, LeanInvocationError, manifest.Bad) as exc:
        result = _failed(claim, f"edit {source.edit.id} does not rebuild: {exc}")
    build.edits[source.key] = result
    return result


def _edit_record(claim: ProofClaim, build: ReplayBuild) -> tuple[_SeparationRun, statement_separate.EditRecord]:
    """The run and the edit record of a witness whose edit rebuilt (`_rebuild`)."""
    run = separation_run(claim, build)
    if isinstance(run, str):
        raise ValueError(run)
    [record] = [row for row in run.report.records if row.id == claim.edit]
    return run, record


def _searched_goals(claim: ProofClaim, build: ReplayBuild, rebuilt: _Rebuilt) -> _SearchedGoals | str:
    """The goals the search at the edit of `claim` had (`_SearchedGoals`), read once per edit; a string says why they
    do not rebuild."""
    key = (claim.subject, claim.step, claim.edit)
    if key not in build.goals:
        build.goals[key] = _read_searched_goals(claim, build, rebuilt)
    return build.goals[key]


def _read_searched_goals(claim: ProofClaim, build: ReplayBuild, rebuilt: _Rebuilt) -> _SearchedGoals | str:
    run, record = _edit_record(claim, build)
    try:
        if run.frozen is None:
            goals = statement_separate.survivor_goals(
                run.base, build.lean, build.subject_dir(claim) / claim.step, record, run.report.declaration,
                build.job(), None, overlay=rebuilt.overlay, excluded=statement_separate.gated_out(run.report))
        else:
            goals = run.frozen.select(rebuilt.readings)
            if claim.edit != "identity":
                statement_separate.without_targets(goals, statement_separate.gated_out(run.report))
            if _search_config(goals, build.worker.config) != record.search_config:
                return (f"the recorded search configuration at edit {claim.edit} is not that of the frozen readings "
                        f"the edit reaches")
        return _SearchedGoals(goals, loop.signatures(goals, build.lean, build.job(), rebuilt.overlay))
    except (dispatch.ReferenceContentError, ValueError, LeanInvocationError) as exc:
        return f"the goals at the rebuilt edit {claim.edit} do not rebuild: {exc}"


def _separation_witness(claim: ProofClaim, build: ReplayBuild) -> ClaimCheck:
    """A search's separation witness: rebuild its edit (`_rebuild`), rebuild the goals the edit searched, check its
    candidate key against the recorded search configuration, and verify its certificate (`loop.verify_certificate`)
    against the rebuilt goal with the rebuilt overlay in front of the build.

    A published-guarded run searched the frozen readings the edit reaches: the recorded configuration must be theirs,
    and the certificate a candidate of the frozen reading."""
    rebuilt = _rebuild(claim, build)
    if isinstance(rebuilt, ClaimCheck):
        return rebuilt.model_copy(update={"claim": claim})
    run, record = _edit_record(claim, build)
    if claim.key is None or claim.assignment is None or record.search_config is None:
        return _failed(claim, f"{claim.target} is not a search witness of a recorded configuration")
    text = (build.subject_dir(claim) / claim.certificate).read_text()
    if run.frozen is None and claim.target not in rebuilt.constants:
        return _failed(claim, f"{claim.target} is not a search target of the reference")
    goals = _searched_goals(claim, build, rebuilt)
    if isinstance(goals, str):
        return _failed(claim, goals)
    found = [t for t in goals.ts.targets if t.id == claim.target]
    if len(found) != 1:
        return _failed(claim, f"{claim.target} is not a rebuilt search target at edit {claim.edit}"
                       if run.frozen is None else f"{claim.target} is not a frozen reading the edit reaches")
    [target] = found
    try:
        assignment = _ASSIGNMENT.validate_json(claim.assignment)
    except ValueError as exc:
        return _failed(claim, f"the recorded assignment is malformed: {exc}")
    if (key := candidate_key(record.search_config, target.const, assignment)) != claim.key:
        return _failed(claim, f"certificate {claim.key} is not the recorded candidate, whose key is {key}")
    try:
        result = loop.verify_certificate(
            build.lean, rebuilt.overlay, goals.ts, target, claim.key, text,
            signature=goals.signatures.get(target.const), assignment=assignment,
            same_version=record.search_config == _search_config(goals.ts, build.worker.config))
    except LeanInvocationError as exc:
        return _failed(claim, f"Lean did not run: {exc}")
    extra = sorted(set(result.axioms or ()) - ALLOWED)
    if result.status != "refuted":
        return _failed(claim, f"the certificate does not check: {result.detail}").model_copy(
            update={"axioms": result.axioms, "extra_axioms": extra})
    return ClaimCheck(claim=claim, status="checked", checker="kernel", axioms=result.axioms, extra_axioms=extra,
                      assignment=result.assignment)


def _agent_witness(claim: ProofClaim, build: ReplayBuild) -> ClaimCheck:
    """An agent arm's separation witness: rebuild its edit (`_rebuild`), rebuild the goals the arms were given at the
    rebuilt overlay (statement_separate.survivor_goals: the frozen readings of a published-guarded run, else the
    readings Lean gives there), and replay the arm's accepted certificate in a fresh checker against its goal. The
    session must have been given that goal, at the overlay the edit left (agent_stage.replay_arm)."""
    rebuilt = _rebuild(claim, build)
    if isinstance(rebuilt, ClaimCheck):
        return rebuilt.model_copy(update={"claim": claim})
    run, record = _edit_record(claim, build)
    arms = [arm for arm in record.agents if arm.name == claim.arm]
    if len(arms) != 1:
        return _failed(claim, f"edit {claim.edit} records no arm {claim.arm}")
    [arm] = arms
    certified = dict(zip(arm.certified, arm.certificates, strict=True))
    cited = certified.get(claim.target)
    if cited is None or Path(claim.step) / cited != Path(claim.certificate):
        return _failed(claim, f"the certificate is not the one arm {arm.name} records for {claim.target}")
    run_dir = build.subject_dir(claim) / claim.step
    arm_dir = _inside(build.out, Path(claim.subject) / claim.step / arm.path)
    record_run = agent_stage.AgentRun.model_validate_json((arm_dir / agent_stage.AGENT_RUN).read_bytes())
    summary = agent_stage.StageSummary.model_validate_json((arm_dir / agent_stage.SUMMARY).read_bytes())
    try:
        goals = statement_separate.survivor_goals(run.base, build.lean, run_dir, record, run.report.declaration,
                                                  build.job(), run.frozen, overlay=rebuilt.overlay,
                                                  excluded=statement_separate.gated_out(run.report))
        one = summary.model_copy(update={"certified": (claim.target,),
                                         "certificates": (Path(cited).relative_to(arm.path).as_posix(),)})
        [(_, result)] = agent_stage.replay_arm(goals, arm_dir, record_run, one, build.project, build.job(),
                                               shared_blocks=True, overlay=rebuilt.overlay)
    except LeanInvocationError as exc:
        return _failed(claim, f"the goals at the rebuilt edit {claim.edit} do not rebuild: {exc}")
    if result.status != "refuted":
        return _failed(claim, f"the certificate replayed as {result.status}"
                              + (f": {result.detail}" if result.detail else ""))
    axioms = list(print_order(result.axioms))
    extra = sorted(set(axioms) - ALLOWED)
    if extra:
        return _failed(claim, "the certificate uses axioms outside the standard three").model_copy(
            update={"axioms": axioms, "extra_axioms": extra})
    return ClaimCheck(claim=claim, status="checked", checker="kernel", axioms=axioms)


def _within(path: str, root: str) -> bool:
    return path == root or path.startswith(f"{root}/")


def _by_record_replay(claim: ProofClaim, build: ReplayBuild) -> ClaimCheck:
    """A search or agent certificate: the step's record replay checked it; its failures at the claim's step count."""
    reasons = [failure.reason for failure in build.record_failures
               if failure.subject == claim.subject
               and (failure.step is None or _within(claim.step, failure.step) or _within(failure.step, claim.step))]
    if reasons:
        return _failed(claim, "; ".join(reasons), "record-replay")
    assignment: AssignmentCheck | None = None
    if claim.prover == "search" and claim.key is not None:
        search_dir = _inside(build.out, Path(claim.subject) / claim.certificate).parent.parent
        assignment = loop.assignment_checks(search_dir).get(claim.key)
    return ClaimCheck(claim=claim, status="checked", checker="record-replay", assignment=assignment)


# One checker per kind of claim and prover.
CHECKERS: dict[tuple[ClaimKind, ProverKind], ClaimChecker] = {
    ("obligation", "fixed-chain"): _fixed_obligation,
    ("obligation", "agent"): _by_record_replay,
    ("refutation", "search"): _by_record_replay,
    ("refutation", "agent"): _by_record_replay,
    ("proof", "fixed-chain"): _fixed_proof,
    ("proof", "agent"): _by_record_replay,
    ("separation", "search"): _separation_witness,
    ("separation", "agent"): _agent_witness,
}


def check(claim: ProofClaim, build: ReplayBuild) -> ClaimCheck:
    """Check one claimed proof against the goal rebuilt from the run's records, in the original build.

    A missing certificate fails. A claim no checker covers is `unsupported`, which is no failure and no check."""
    certificate = _inside(build.out, Path(claim.subject) / claim.certificate)
    if not certificate.is_file():
        return _failed(claim, "the cited certificate is missing")
    checker = CHECKERS.get((claim.kind, claim.prover))
    if checker is None:
        return ClaimCheck(claim=claim, status="unsupported", checker="none",
                          reason=f"no checker for a {claim.kind} by {claim.prover}")
    try:
        return checker(claim, build)
    except (OSError, ValueError) as exc:
        return _failed(claim, f"the records of the claim do not read: {exc}")


def claim_lines(checks: Sequence[ClaimCheck]) -> list[str]:
    """What a replay of claimed proofs found, for a reader: counts by direction, then each unsupported claim and
    each proof that uses an axiom outside the standard three."""
    total = ClaimCounts(expected=len(checks), checked=sum(row.status == "checked" for row in checks),
                        failed=sum(row.status == "failed" for row in checks),
                        unsupported=sum(row.status == "unsupported" for row in checks))
    lines = [f"Claimed proofs: {total.expected} expected, {total.checked} checked, {total.failed} failed, "
             f"{total.unsupported} unsupported."]
    lines += [f"  {direction}: {row.expected} expected, {row.checked} checked, {row.failed} failed, "
              f"{row.unsupported} unsupported" for direction, row in counts(checks).items() if row.expected]
    lines += [f"Unsupported: {row.claim.subject}: {row.claim.step}: {row.line()}"
              for row in checks if row.status == "unsupported"]
    lines += [f"Extra axioms: {row.claim.subject}: {row.claim.step}: {row.claim.where()}: {' '.join(row.extra_axioms)}"
              for row in checks if row.extra_axioms]
    if reconstructed := sum(row.claim.source == "reconstructed" for row in checks):
        lines.append(f"{reconstructed} claims were read from records written before goals.jsonl and attempts.jsonl.")
    if partial := Counter(row.assignment for row in checks if row.assignment not in (None, "rebuilt")):
        lines.append(f"{partial.total()} checked refutations were not fully compared with their recorded assignments: "
                     + ", ".join(f"{number} {check}" for check, number in sorted(partial.items(), key=str)) + ".")
    lines.append("Replay checks recorded proofs only: it does not finish interrupted work, and a run without "
                 "findings is not shown to have no counterexample.")
    return lines
