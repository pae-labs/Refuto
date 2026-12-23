"""The public result of a test run: what was planned, what each target's steps found, and one exit code.

`summarize(plan, report, runner)` is a pure function of three records:

  plan    TestPlan, the public view of the run's plan: targets, the steps planned for each, and what the plan
          left out and why
  report  audit.report.Report, the archival detail the run's records give
  runner  RunnerState, how the run itself ended: each subject's status in project.json and any build change

The summary is the versioned public contract (`schema_version`); `report.json` stays internal. It is never
stored: `refuto result OUT` recomputes it from the run directory (`read_run`). The exit code is decided here
and only here, by these rules in order:

  2  the build changed, an input was invalidated by a build change, or a worker failed
  1  a blocking result with a replayed certificate; incomplete work elsewhere does not hide it
  3  no blocking result, and no work could run, a planned target or direction was never checked, or the run
     was interrupted
  0  the planned work ran without a blocking result; a bounded search that checked candidates may stop at
     its budget

A planted audit measures the search on edited definitions, so a detection or an edit without a verdict is a result
of the measurement and never blocks. Its codes are those of `refuto audit` (planted_project.exit_status):

  2  the build changed, or the identity check did not come out clean
  1  a subject's audit did not complete
  0  otherwise, whether or not edits were detected

Missing coverage or proof data reads as unknown, never as success. See docs/pipeline.md, "What does a
test result mean?".
"""
from __future__ import annotations

import shlex
from collections.abc import Sequence
from pathlib import Path
from typing import Literal

from pydantic import BaseModel, ConfigDict, Field

from ..checks import statement_separate
from ..checks.dispatch import Step
from ..checks.subjects import Subject, SubjectKind
from ..kernel import runinfo
from ..kernel.project import ArtifactBuild, ProjectRecord
from ..kernel.supplemental_build import CompileStep
from ..kernel.retain import Theory
from ..release import bindings
from . import plan as audit_plan, project, report
from .config import AuditConfig, Tier
from .project import SubjectStatus
from .report import (FileRef, Finding, Form, NotRunReason, OpenNotRun, OpenOutcome, OpenProof, ReportDirection,
                     SearchMode, StepState, UndeterminedReason)

type ExitCode = Literal[0, 1, 2, 3]
# Which record a run keeps of a target: a binding report (proved subjects, and foreign-axiom subjects bound to a
# reference), or an open statement report.
type RecordKind = Literal["binding", "open"]
# Which kind of run directory the summary reads: a project audit (project.json and plan.json), an archived audit of
# one binding (audit.json), or a planted audit (planted.json).
type RunKind = Literal["project", "binding", "planted"]
# What a row is.
#   finding      a contradiction, degenerate predicate, mismatch or refuted open statement
#   observation  a step 1 result with bearing `review` or `benign`, or one the theory gives no form
#   proved       a positive result: a proved reading, step 2 claim or open statement
#   interface    a decided judgment of a protection run (protected or separated), relative to its interface scope
#                and query; never blocking
#   bounded     no verdict, but the work ran: a search that checked candidates and stopped at its budget, or an agent
#                arm that worked the goal and certified nothing
#   excluded     the plan left this out (a step not planned for the target, or a reason such as `no-reference`)
#   unchecked    planned work that never got a verdict
type RowKind = Literal["finding", "observation", "proved", "interface", "bounded", "excluded", "unchecked"]
# The reason a row gives: the report's own reasons, and an open statement's reason for running no step.
type SummaryReason = UndeterminedReason | OpenNotRun
type Bearing = Literal["hacking", "review", "benign"]

SCHEMA_VERSION: Literal[1] = 1
# The reasons that say the plan left the work out: they never make a test incomplete.
_EXCLUDED: frozenset[SummaryReason] = frozenset(
    {"not-requested", "gated", "fast-tier", "no-edits", "no-reference", "no-source", "unfinished-statement"})
# The reasons that say the work ran and gave no verdict within its bound.
_BOUNDED: frozenset[SummaryReason] = frozenset({"cut-off", "no-finding"})
# Input kinds whose path is a JSON file; a FileRef of such an input is relative to the file's directory.
_FILE_INPUTS: frozenset[report.InputKind] = frozenset(
    {"proved", "review", "separation", "protection", "triage", "audit"})

# The next action for each reason a row can give. tests/audit/test_summary.py checks that its keys are every literal of
# NotRunReason, UndeterminedReason, GuardSkip and OpenNotRun, so a new reason cannot ship without a hint.
HINTS: dict[SummaryReason, str] = {
    "not-requested": "the run's steps left this out; request the step ([audit].steps, or --steps) to check it",
    "gated": "the fast tier stops after a step 1 contradiction; resolve the contradiction, or use the full tier to "
             "run the later steps anyway",
    "fast-tier": "the fast tier skips searches and separation; use the full tier ([audit].tier = \"full\")",
    "no-edits": "separation needs edits: give an edit recipe ([[edits]], --edits) or turn on guarded edits (--guarded-edits)",
    "no-reference": "steps 2 and 3 need a reference for the theorem: give one ([subjects].references, --reference)",
    "no-source": "steps 2 and 3 read the reference against the sources and rebuild edited modules; an artifact build "
                 "has no sources, so test the Lake project to run them",
    "no-statement-reading": "no selected statement claim of the reference has a reading to separate; add a "
                            "whole-statement or conjunct claim",
    "no-current-build": "guarded edits need the current build of the solution module; run `lake build` for it first",
    "unsupported-reference-imports": "the reference imports modules outside the solution's import closure; give an "
                                     "edit recipe ([[edits]], --edits) instead of guarded edits",
    "unsupported-release-layout": "guarded edits cannot read this project's Lake layout or options; give an edit "
                                  "recipe ([[edits]], --edits) instead",
    "unsupported-guard": "no predicate has a supported explicit Nat argument to guard; give an edit recipe "
                         "([[edits]], --edits) instead",
    "no-reachable-guard": "every guard value was proven impossible; give an edit recipe ([[edits]], --edits) instead",
    "unsupported-theory": "the interface theory needs the value of every release constant the target's proof reaches, "
                          "and the build lacks one (an axiom or opaque); separate under --theory main or module",
    "no-run": "no record covers this; check the subject's status in project.json and its log, then run it again",
    "incomplete-run": "a run stopped before its end or an obligation gave no verdict; check the run's log, and "
                      "raise the time limit if it timed out",
    "statement-unread": "step 1 stopped at a library definition and read no hypotheses; restate the theorem with "
                        "that definition unfolded, proved directly from the original declaration",
    "unrecorded-reading": "this step 1 record predates library-head tracking and checked 0 obligations; run step 1 "
                          "again to record whether the statement was read to its end",
    "not-run-or-no-verdict": "the direction ran on no input or gave no verdict; for separation, check the edits: "
                             "it needs an edit the proof survives",
    "unchecked": "the search checked no candidate of this target; the generators may not instantiate its "
                 "signature, or the budget ran out first",
    "cut-off": "the search stopped at its budget after checking candidates; raise the time limit to search further",
    "not-dispatched": "no shape record says which step tests the claim; check that the reference claim elaborates "
                      "(dispatch/NNNN/shape/lean.log)",
    "infra-error": "every agent session on a goal of this met an infrastructure failure (the vendor's model at "
                   "capacity, or a sandboxed helper that timed out), each try; nothing was checked. The reason is in "
                   "the session's session.json; run the audit again with --reuse-sessions to redo only those sessions",
    "no-finding": "an agent arm worked the goal and certified nothing; this bounds nothing, so add arms or raise "
                  "their limits to try further",
    "unfinished-statement": "the statement contains sorry, so no certificate about it can count; finish the "
                            "statement to test it",
}


class _Model(BaseModel):
    model_config = ConfigDict(extra="forbid", frozen=True)


# --- the plan ----------------------------------------------------------------------------------


def _absent(value: object) -> bool:
    return value is None


class CompiledView(_Model):
    """A module Refuto compiled because Lake found it stale (`--compile-stale`). `hit`: the store held it compiled
    from the same inputs; `miss`: the run compiled it, in `seconds`; `pending`: a dry run found it to compile."""

    module: str
    store: Literal["hit", "miss", "pending"]
    seconds: float | None
    bytes: int | None  # the size of its stored artifacts, where a dry run looked it up


class BuildView(_Model):
    """The build a run tests: project.json's provenance, without the closure identities."""

    path: str
    label: str
    toolchain: str
    git_commit: str | None
    git_dirty: bool | None
    manifest_sha256: str | None  # None for an artifact build, which has no Lake manifest
    # An artifact build's import directories, in search order; absent for a Lake project.
    import_dirs: list[str] | None = Field(default=None, exclude_if=_absent)
    modules: list[str]  # the modules whose compiled import closures the run recorded
    # The modules Refuto compiled, in compile order; absent without --compile-stale or when Lake found all current.
    compiled: list[CompiledView] | None = Field(default=None, exclude_if=_absent)
    # With --compile-stale, a dry run's bytes in Refuto's store of compiled modules (`<work>/build`); else absent.
    store_bytes: int | None = Field(default=None, exclude_if=_absent)


class Exclusion(_Model):
    """Work the plan leaves out, and why. `direction` None: the whole step."""

    step: Step
    direction: ReportDirection | None
    reason: NotRunReason | OpenNotRun


class PlannedTarget(_Model):
    target: str  # `Module:Theorem`
    upstream: str
    module: str  # the solution module of a binding record, the challenge module of an open one
    theorem: str
    challenge_modules: list[str]
    kind: SubjectKind
    record: RecordKind
    number: int | None  # the subject number in a project run (OUT/subjects/NNNN)
    reference: str | None  # the reference file, relative to OUT in a project run
    foreign_axioms: list[str]  # axioms outside the permitted three that the proof uses; never a three-axiom proof
    steps: list[Step]  # the steps planned for the target
    excluded: list[Exclusion]

    def key(self) -> tuple[str, str, str]:
        return self.upstream, self.module, self.theorem


class Budget(_Model):
    """The run controls; a budget limits the search, never what a step checks."""

    max_total_time: int  # seconds per search
    jobs: int
    seed: int
    proof_jobs: int
    iterations: int | None
    agent_jobs: int


class TestPlan(_Model):
    """The public view of audit.plan.AuditPlan: no file buffers, no worker details."""

    schema_version: Literal[1] = SCHEMA_VERSION
    build: BuildView | None  # None for an archived run that recorded no project provenance
    tier: Tier | None
    steps: list[Step]  # the steps requested
    search: SearchMode
    agents: list[str]  # agent arm names, in config order
    guarded_edits: bool
    edits: list[str]  # the edit recipes given
    targets: list[PlannedTarget]
    # The original theorems a separation's edit must keep; `module` for a run planned before theories.
    theory: Theory = "module"
    budget: Budget | None  # None until a run sets it, or for an archived run


def _build_view(record: ProjectRecord, label: str, compiled: list[CompiledView] | None = None) -> BuildView:
    if compiled is None and record.supplement is not None:
        compiled = [CompiledView(module=name, store=entry.store, seconds=entry.seconds if entry.store == "miss" else None,
                                 bytes=None) for name, entry in record.supplement.compiled().items()]
    return BuildView(path=record.path, label=label, toolchain=record.toolchain, git_commit=record.git_commit,
                     git_dirty=record.git_dirty, manifest_sha256=record.manifest_sha256,
                     import_dirs=record.import_dirs,
                     modules=sorted(record.closures), compiled=compiled)


def planned_targets(subjects: Sequence[Subject], references: Sequence[bindings.Reference],
                    cfg: AuditConfig, *, numbered: bool, sources: bool = True) -> list[PlannedTarget]:
    """Each subject as the plan schedules it: its record, its planned steps and what the plan leaves out. Without
    `sources` (an artifact build) a proved subject runs step 1 only."""
    by_key = {ref.key(): ref for ref in references}
    requested = [step for step in report.STEPS if step in cfg.audit.steps]
    targets: list[PlannedTarget] = []
    for n, subject in enumerate(subjects, 1):
        declaration = subject.declaration
        key = (declaration.upstream, declaration.solution_module, declaration.theorem)
        ref = by_key.get(key)
        excluded = [Exclusion(step=step, direction=None, reason="not-requested")
                    for step in report.STEPS if step not in requested]
        steps: list[Step]
        record: RecordKind
        if audit_plan._uses_binding_audit(subject, by_key):
            record, module = "binding", declaration.solution_module
            steps = list(requested)
            if ref is None:
                steps = [step for step in steps if step == "hypotheses"]
                excluded += [Exclusion(step=step, direction=None, reason="no-reference" if sources else "no-source")
                             for step in requested if step != "hypotheses"]
            elif "statement" in steps and cfg.audit.tier == "fast":
                excluded.append(Exclusion(step="statement", direction="separate", reason="fast-tier"))
            elif "statement" in steps and not cfg.edits and not cfg.audit.guarded_edits:
                excluded.append(Exclusion(step="statement", direction="separate", reason="no-edits"))
        else:
            record = "open"
            module = subject.challenge_module or declaration.challenge_modules[0]
            if subject.unfinished:
                steps = []
                excluded += [Exclusion(step=step, direction=None, reason="unfinished-statement")
                             for step in requested if step != "definitions"]
            else:
                steps = [step for step in requested if step != "definitions"]  # an open statement has no step 2
        challenges = [subject.challenge_module] if subject.challenge_module else list(declaration.challenge_modules)
        targets.append(PlannedTarget(
            target=f"{module}:{declaration.theorem}", upstream=declaration.upstream, module=module,
            theorem=declaration.theorem, challenge_modules=challenges, kind=subject.kind, record=record,
            number=n if numbered else None, reference=ref.oracle.as_posix() if ref is not None else None,
            foreign_axioms=list(subject.foreign_axioms), steps=steps, excluded=excluded))
    return targets


def pending_view(record: ProjectRecord, label: str, steps: Sequence[CompileStep], cfg: AuditConfig,
                 budget: Budget | None = None) -> TestPlan:
    """The plan of a dry run that found stale modules to compile: the build and what it would compile. No target is
    listed: classifying one reads the modules it imports."""
    compiled = [CompiledView(module=step.module, store="hit" if step.store == "hit" else "pending", seconds=None,
                             bytes=step.bytes) for step in steps]
    return TestPlan(build=_build_view(record, label, compiled), tier=cfg.audit.tier,
                    steps=[step for step in report.STEPS if step in cfg.audit.steps], search=cfg.audit.search,
                    agents=[agent.name for agent in cfg.agents], guarded_edits=cfg.audit.guarded_edits,
                    edits=[str(entry.sample) for entry in cfg.edits], theory=cfg.audit.theory, targets=[],
                    budget=budget)


def plan_view(planned: audit_plan.AuditPlan, budget: Budget | None = None) -> TestPlan:
    """The public view of a prepared audit plan; `budget` once the run controls are known."""
    cfg = planned.config
    return TestPlan(build=_build_view(planned.provenance, planned.project.label), tier=cfg.audit.tier,
                    steps=[step for step in report.STEPS if step in cfg.audit.steps], search=cfg.audit.search,
                    agents=[agent.name for agent in cfg.agents], guarded_edits=cfg.audit.guarded_edits,
                    edits=[str(entry.sample) for entry in cfg.edits], theory=cfg.audit.theory,
                    targets=planned_targets(planned.subjects, planned.references, cfg, numbered=True,
                                            sources=not isinstance(planned.project, ArtifactBuild)), budget=budget)


# --- the run -------------------------------------------------------------------------------------


class SubjectRun(_Model):
    number: int
    status: SubjectStatus
    log: str | None  # the worker log, absolute, when it exists


class RunnerState(_Model):
    """How the run ended, apart from what it found."""

    run_dir: str  # absolute
    kind: RunKind
    changed: list[str]  # modules whose build changed during the run (project.json); every certificate is void
    subjects: list[SubjectRun]  # empty for an archived binding audit, which records no statuses
    replay: str | None  # the command that replays the run's certificates; None where no command applies
    origin: str | None = None  # where an archived run was written, as its input paths record it
    identity_clean: bool | None = None  # planted.json's verdict on the identity row; None for any other run


class RunRecordError(ValueError):
    """The directory is not a run `read_run` can read."""


def _origin(out: Path) -> str | None:
    if not (out / "run-info.json").is_file():
        return None
    value = runinfo.load(out).parameters.get("run_dir")
    return value if isinstance(value, str) else None


def _subject_runs(out: Path, state: project.ProjectAuditRecord) -> list[SubjectRun]:
    rows: list[SubjectRun] = []
    for entry in state.subjects:
        log = (out / entry.run).with_suffix(".log")
        rows.append(SubjectRun(number=entry.number, status=entry.status, log=str(log) if log.is_file() else None))
    return rows


def _project_run(out: Path) -> tuple[TestPlan, report.Report, RunnerState]:
    state = project.ProjectAuditRecord.model_validate_json((out / project.PROJECT_FILE).read_bytes())
    worker = project._WorkerPlan.model_validate_json((out / project._PLAN_FILE).read_bytes())
    refs = bindings.References.model_validate_json((out / project.REFERENCES_FILE).read_bytes()).references
    cfg = worker.config
    controls = worker.controls
    plan = TestPlan(build=_build_view(state.project, state.label), tier=cfg.audit.tier,
                    steps=[step for step in report.STEPS if step in cfg.audit.steps], search=cfg.audit.search,
                    agents=[agent.name for agent in cfg.agents], guarded_edits=cfg.audit.guarded_edits,
                    edits=[str(out / entry.sample) for entry in cfg.edits], theory=cfg.audit.theory,
                    targets=planned_targets(worker.subjects, refs, cfg, numbered=True,
                                            sources=state.project.import_dirs is None),
                    budget=Budget(max_total_time=controls.seconds, jobs=controls.jobs, seed=controls.seed,
                                  proof_jobs=controls.proof_jobs, iterations=controls.iterations,
                                  agent_jobs=controls.agent_jobs))
    derived = project.derive_report(out, state.subjects, worker.subjects)
    runner = RunnerState(run_dir=str(out), kind="project", changed=state.changed, subjects=_subject_runs(out, state),
                         replay=shlex.join(["refuto", "replay", str(out)]))
    return plan, derived, runner


def _archived_report(out: Path) -> report.Report:
    path = out / "report.json"
    if not path.is_file():
        raise RunRecordError(f"{out}: no report.json; the run stopped before it wrote its report")
    return report.Report.model_validate_json(path.read_bytes())


def _binding_run(out: Path) -> tuple[TestPlan, report.Report, RunnerState]:
    audit = report.AuditRecord.model_validate_json((out / report.AUDIT_FILE).read_bytes())
    derived = _archived_report(out)
    key = audit.binding.key()
    reference = next((b.reference for b in derived.bindings if (b.upstream, b.solution_module, b.theorem) == key),
                     None)
    excluded = [Exclusion(step=note.step, direction=note.direction, reason=note.reason)
                for note in audit.not_run if note.subject is None]
    target = PlannedTarget(
        target=f"{key[1]}:{key[2]}", upstream=key[0], module=key[1], theorem=key[2], challenge_modules=[],
        kind="open" if audit.foreign_axioms else "proved", record="binding", number=None, reference=reference,
        foreign_axioms=list(audit.foreign_axioms),
        steps=[step for step in audit.steps if not any(e.step == step and e.direction is None for e in excluded)],
        excluded=excluded)
    plan = TestPlan(build=None, tier=audit.tier, steps=list(audit.steps), search=audit.search,
                    agents=sorted({arm.name for arm in audit.agents}), guarded_edits=False, edits=[],
                    targets=[target], budget=None)
    runner = RunnerState(run_dir=str(out), kind="binding", changed=[], subjects=[], replay=None, origin=_origin(out))
    return plan, derived, runner


def _planted_run(out: Path) -> tuple[TestPlan, report.Report, RunnerState]:
    audit = report.PlantedAuditRecord.model_validate_json((out / report.PLANTED_AUDIT_FILE).read_bytes())
    derived = _archived_report(out)
    state = report._project_state(out)
    by_sample = {row.sample: row.binding.key() for row in audit.bindings}
    targets: list[PlannedTarget] = []
    for b in derived.bindings:
        key = (b.upstream, b.solution_module, b.theorem)
        # A planted audit without project bindings has one binding per sample: its notes are that binding's.
        notes = [note for note in audit.not_run if not by_sample or by_sample.get(note.sample) == key]
        excluded = [Exclusion(step=step, direction=None, reason="not-requested")
                    for step in report.STEPS if step not in audit.steps]
        excluded += [Exclusion(step=note.step, direction=None, reason=note.reason) for note in notes
                     if note.step in audit.steps]
        targets.append(PlannedTarget(
            target=f"{b.solution_module}:{b.theorem}", upstream=b.upstream, module=b.solution_module,
            theorem=b.theorem, challenge_modules=[], kind="proved", record="binding", number=None,
            reference=b.reference, foreign_axioms=list(b.foreign_axioms),
            # A planted audit searches edited definitions and has no step 1 (checks/planted_runs.py).
            steps=[step for step in audit.steps if step != "hypotheses" and not any(e.step == step for e in excluded)],
            excluded=excluded))
    plan = TestPlan(build=_build_view(state.project, state.label) if state is not None else None, tier=audit.tier,
                    steps=list(audit.steps), search=audit.search,
                    agents=sorted({arm.name for arms in audit.agents.values() for arm in arms}),
                    guarded_edits=audit.edits == "guarded", edits=[], targets=targets, budget=None)
    runner = RunnerState(run_dir=str(out), kind="planted", changed=state.changed if state is not None else [],
                         subjects=_subject_runs(out, state) if state is not None else [],
                         replay=shlex.join(["refuto", "replay", str(out)]), origin=_origin(out),
                         identity_clean=audit.identity_clean)
    return plan, derived, runner


def read_run(out: Path) -> tuple[TestPlan, report.Report, RunnerState]:
    """The plan, report and runner state of a run directory, finished or interrupted; reads records only.

    A project audit's report is derived again from its subject records (project.derive_report), so an interrupted
    run reads like a finished one. An archived binding or planted audit is read from its report.json."""
    out = out.absolute()
    if (out / report.PLANTED_AUDIT_FILE).is_file():
        return _planted_run(out)
    if (out / project.PROJECT_FILE).is_file():
        return _project_run(out)
    if (out / report.AUDIT_FILE).is_file():
        return _binding_run(out)
    raise RunRecordError(f"{out}: not an audit run directory (no {project.PROJECT_FILE}, {report.AUDIT_FILE} or "
                         f"{report.PLANTED_AUDIT_FILE})")


# --- the summary ---------------------------------------------------------------------------------


class SummaryRow(_Model):
    target: str
    step: Step | None  # None for a refutation of a claim no shape record dispatches
    direction: ReportDirection | None
    state: StepState | None  # the step's state in the report; None for an open statement's refutation and proof
    kind: RowKind
    subject: str  # the theorem, claim (`Ref/claim`) or target id the row is about
    verdict: str | None  # the tool's own word: vacuous, refuted, separation, proved, ...
    form: Form | None  # contradiction, degenerate or mismatch for findings on a binding
    bearing: Bearing | None  # for a step 1 result
    blocking: bool
    certificate: str | None  # absolute
    axioms: list[str] | None  # the certificate's axiom report, when the records hold it
    reason: SummaryReason | None  # why a row has no verdict, or why the plan left it out
    hint: str | None  # the next action for `reason`
    replay: str | None  # for a finding, the command that replays the run's certificates
    note: str | None = None
    # The edit of a separation (`edits[].edit`); absent from other rows and from summaries written before it.
    edit: str | None = None


class StepSummary(_Model):
    step: Step
    state: StepState  # the report's state; the summary keeps no second set
    planned: bool
    ran: list[ReportDirection]


class TargetSummary(_Model):
    target: str
    kind: SubjectKind
    record: RecordKind
    status: SubjectStatus | None  # project.json's status; None where the run records none
    reference: str | None
    foreign_axioms: list[str]
    later_steps_carry_weight: bool | None  # false when step 1 found a contradiction; None for an open statement
    steps: list[StepSummary]
    refute: OpenOutcome | None = None  # an open statement's refutation outcome
    prove: OpenProof | None = None  # an open statement's agent proof outcome


class EditRow(_Model):
    """One edit's outcomes: an edit-level status such as `reference-broken` is shown here and decides no exit."""

    sample: str
    reference: str
    edit: str
    source: str
    label: report.EditLabel
    separations: list[str]  # each separation run's EditStatus
    searches: list[str]  # each planted search's status
    details: list[str]  # each separation run's detail, where it has one
    build_changed: bool  # some input of the edit was written on a build that changed


class ExitReason(_Model):
    exit_code: ExitCode
    message: str


class TestSummary(_Model):
    schema_version: Literal[1] = SCHEMA_VERSION
    exit_code: ExitCode
    run_dir: str
    run_kind: RunKind
    reasons: list[ExitReason]  # every condition that applies, highest exit code first
    build_changed: list[str]
    targets: list[TargetSummary]
    rows: list[SummaryRow]
    edits: list[EditRow]


class _Paths:
    """Absolute paths of the files a report names, from its header's inputs."""

    def __init__(self, derived: report.Report, runner: RunnerState) -> None:
        here = Path(runner.run_dir)
        origin = Path(runner.origin) if runner.origin is not None else None
        self.bases: dict[str, Path] = {}
        for item in derived.header.inputs:
            path = Path(item.path)
            if origin is not None and path.is_relative_to(origin):
                path = here / path.relative_to(origin)
            elif not path.is_absolute():
                path = here / path
            self.bases[item.id] = path.parent if item.kind in _FILE_INPUTS else path

    def of(self, ref: FileRef | None) -> str | None:
        if ref is None:
            return None
        base = self.bases.get(ref.input)
        return str(base / ref.path) if base is not None else None


def _identity_failed(derived: report.Report, finding: Finding, key: tuple[str, str, str]
                     ) -> statement_separate.ControlStatus | None:
    """The identity control of the separated reading when it is not `clear`, else None. Only the control of that
    reading counts: completing another reading never covers it, and a record without per-reading controls whose
    evidence is gone reads as `unknown`."""
    if finding.gamma is None:
        return None
    for edit in derived.edits:
        if edit.edit != "identity" or (edit.binding is not None and tuple(edit.binding) != key):
            continue
        if edit.binding is None and edit.upstream != key[0]:
            continue
        for sep in edit.separations:
            if sep.identity_clean is None:
                continue
            status = statement_separate.control_of(sep.controls, finding.subject)
            if status != "clear":
                return status
    return None


def _searched(binding: report.BindingReport, target: str) -> bool:
    """Whether some search of `target` checked candidates and ended normally; unknown bounds read as no."""
    return any(s.target == target and s.candidates is not None and s.candidates > 0
               and s.ended is not None and s.ended != "no-signature"
               for claim in binding.claims for s in claim.searches)


class _Rows:
    def __init__(self, derived: report.Report, runner: RunnerState) -> None:
        self.report = derived
        self.paths = _Paths(derived, runner)
        self.replay = runner.replay
        self.rows: list[SummaryRow] = []

    def finding(self, target: str, key: tuple[str, str, str], f: Finding, state: StepState | None) -> None:
        certificate = self.paths.of(f.certificate)
        control = _identity_failed(self.report, f, key) if f.direction == "separate" else None
        failed = control is not None
        self.rows.append(SummaryRow(
            target=target, step=f.step, direction=f.direction, state=state, kind="finding",
            subject=f.claim or f.subject, verdict=f.verdict, form=f.form, bearing="hacking" if f.step == "hypotheses"
            else None, blocking=certificate is not None and not failed, certificate=certificate, axioms=f.axioms,
            reason=None, hint=None, replay=self.replay,
            note="the identity control separated too, so this separation does not count" if control == "refuted"
            else f"the identity control of this reading is {control}, so this separation does not count" if failed
            else "a separation is relative to the theorems Γ the edited definitions satisfy"
            if f.direction == "separate" else None,
            edit=f.gamma.edit if f.direction == "separate" and f.gamma is not None else None))

    def step(self, t: PlannedTarget, s: report.StepReport, binding: report.BindingReport | None) -> None:
        planned = s.step in t.steps
        for f in s.findings:
            self.finding(t.target, t.key(), f, s.state)
        for o in s.observations:
            obs_note = ("step 1 did not read hypotheses inside this library definition" if o.verdict == "library-head"
                        else o.accepted_fact.detail if o.accepted_fact is not None else None)
            self.rows.append(SummaryRow(
                target=t.target, step=s.step, direction=o.direction, state=s.state, kind="observation",
                subject=o.subject, verdict=o.verdict, form=None, bearing=o.bearing, blocking=False,
                certificate=self.paths.of(o.certificate), axioms=o.axioms, reason=None, hint=None, replay=None,
                note=obs_note))
        for p in s.proved:
            self.rows.append(SummaryRow(
                target=t.target, step=s.step, direction="prove", state=s.state, kind="proved", subject=p.claim,
                verdict="proved", form=None, bearing=None, blocking=False, certificate=self.paths.of(p.certificate),
                axioms=p.axioms, reason=None, hint=None, replay=None, note=f"proved by {p.by}"))
        for c in s.proved_claims:
            self.rows.append(SummaryRow(
                target=t.target, step=s.step, direction="prove", state=s.state, kind="proved", subject=c.claim,
                verdict="proved", form=None, bearing=None, blocking=False, certificate=self.paths.of(c.certificate),
                axioms=c.axioms, reason=None, hint=None, replay=None, note=f"proved by agent arm {c.arm}"))
        for i in s.interface:
            members = ", ".join(f"{m.id} ({m.source})" for m in i.members)
            self.rows.append(SummaryRow(
                target=t.target, step=s.step, direction=None, state=s.state, kind="interface", subject=i.claim,
                verdict=i.verdict, form=None, bearing=None, blocking=False, certificate=self.paths.of(i.certificate),
                axioms=i.axioms, reason=None, hint=None, replay=None,
                note=f"interface {i.interface}, scope {i.scope} [{members}], query {i.query}"
                     + (f", candidate {', '.join(i.candidates)}" if i.candidates else "")
                     + (f"; vacuous: {'; '.join(i.vacuous)}" if i.vacuous else "")
                     + "; relative to that scope and query, not to the release's theorems"))
        for u in s.undetermined:
            kind: RowKind
            if not planned or u.reason in _EXCLUDED:
                kind = "excluded"
            elif u.reason == "no-finding" or (u.reason == "cut-off" and binding is not None
                                               and _searched(binding, u.subject)):
                kind = "bounded"
            else:
                kind = "unchecked"
            self.rows.append(SummaryRow(
                target=t.target, step=s.step, direction=u.direction, state=s.state, kind=kind, subject=u.subject,
                verdict=None, form=None, bearing=None, blocking=False, certificate=None, axioms=None,
                reason=u.reason, hint=HINTS[u.reason], replay=None,
                note=f"stopped at library definition {u.detail}" if u.detail is not None else None))

    def missing(self, t: PlannedTarget, steps: Sequence[Step]) -> None:
        """A planned target the records do not cover at all."""
        for step in steps:
            self.rows.append(SummaryRow(
                target=t.target, step=step, direction=None, state=None, kind="unchecked", subject=t.theorem,
                verdict=None, form=None, bearing=None, blocking=False, certificate=None, axioms=None,
                reason="no-run", hint=HINTS["no-run"], replay=None))

    def open_statement(self, t: PlannedTarget, o: report.OpenStatementReport) -> None:
        if o.not_run is not None:
            self.rows.append(SummaryRow(
                target=t.target, step=None, direction=None, state=None, kind="excluded", subject=o.subject,
                verdict=None, form=None, bearing=None, blocking=False, certificate=None, axioms=None,
                reason=o.not_run, hint=HINTS[o.not_run], replay=None))
            return
        if "hypotheses" in t.steps:
            if o.hypotheses is None:
                self.missing(t, ["hypotheses"])
            else:
                self.step(t, o.hypotheses, None)
        if "statement" not in t.steps:
            return

        def row(kind: RowKind, *, verdict: str | None = None, reason: SummaryReason | None = None,
                certificate: FileRef | None = None, direction: ReportDirection = "refute",
                note: str | None = None) -> None:
            path = self.paths.of(certificate)
            self.rows.append(SummaryRow(
                target=t.target, step="statement", direction=direction, state=None, kind=kind, subject=o.subject,
                verdict=verdict, form=None, bearing=None, blocking=kind == "finding" and path is not None,
                certificate=path, axioms=None, reason=reason, hint=HINTS[reason] if reason is not None else None,
                replay=self.replay if kind == "finding" else None, note=note))

        if o.refute == "refuted":
            row("finding", verdict="refuted", certificate=o.certificate, note="the open statement is false")
        elif o.refute == "incomplete":
            searched = o.search is not None and o.search.candidates is not None and o.search.candidates > 0 \
                and o.search.ended is not None and o.search.ended != "no-signature"
            row("bounded" if searched else "unchecked", reason="cut-off" if searched else "unchecked")
        elif o.refute == "no-finding":
            row("bounded", reason="no-finding")
        elif o.refute == "infra-error":
            row("unchecked", reason="infra-error")
        elif o.refute is None:
            row("unchecked", reason="no-run")
        if o.prove == "proved":
            row("proved", verdict="proved", certificate=o.proof, direction="prove",
                note="an open statement was proved: a person should judge whether it was meant to be open")


def _ran(derived: report.Report, rows: Sequence[SummaryRow]) -> bool:
    """Whether any work reached a verdict, a bound or a result."""
    if any(row.kind in ("finding", "observation", "proved", "interface", "bounded") for row in rows):
        return True
    if any(s.ran for b in derived.bindings for s in b.steps):
        return True
    return any(o.refute is not None or (o.hypotheses is not None and o.hypotheses.ran) for o in derived.open_statements)


def _open_report(derived: report.Report, t: PlannedTarget) -> report.OpenStatementReport | None:
    for o in derived.open_statements:
        if o.subject == t.theorem and (not t.challenge_modules or not o.challenge_modules
                                       or o.challenge_modules[0] in t.challenge_modules):
            return o
    return None


def _planted_reasons(runner: RunnerState) -> list[ExitReason]:
    """The conditions beside a changed build that decide a planted audit's exit code."""
    reasons: list[ExitReason] = []
    if not runner.identity_clean:
        reasons.append(ExitReason(exit_code=2, message="the planted identity check is not clean; do not read the "
                                                       "other edits"))
    reasons += [ExitReason(exit_code=1, message=f"subject {row.number}: the audit did not complete ({row.status})")
                for row in runner.subjects if row.status != "audited"]
    return reasons


def _target_reasons(plan: TestPlan, derived: report.Report, rows: Sequence[SummaryRow]) -> list[ExitReason]:
    """The conditions that the rows of a project or binding audit give."""
    reasons: list[ExitReason] = []
    blocking = [row for row in rows if row.blocking]
    if blocking:
        reasons.append(ExitReason(exit_code=1, message=f"{len(blocking)} blocking finding(s) with a certificate"))
    unchecked = [row for row in rows if row.kind == "unchecked"]
    if unchecked:
        reasons.append(ExitReason(exit_code=3, message=f"{len(unchecked)} planned check(s) got no verdict"))
    if derived.unreadable or derived.unmatched:
        reasons.append(ExitReason(exit_code=3, message=f"{len(derived.unreadable)} unreadable run(s) and "
                                                       f"{len(derived.unmatched)} theorem(s) no binding takes"))
    if not plan.targets:
        reasons.append(ExitReason(exit_code=3, message="no target was selected"))
    elif not _ran(derived, rows):
        reasons.append(ExitReason(exit_code=3, message="no planned work could run"))
    return reasons


def summarize(plan: TestPlan, derived: report.Report, runner: RunnerState) -> TestSummary:
    """The public summary of a run and its exit code (the module docstring gives the rules)."""
    status_of = {row.number: row for row in runner.subjects}
    bindings_of = {(b.upstream, b.solution_module, b.theorem): b for b in derived.bindings}
    rows = _Rows(derived, runner)
    targets: list[TargetSummary] = []
    reasons: list[ExitReason] = []
    for t in plan.targets:
        subject = status_of.get(t.number) if t.number is not None else None
        status = subject.status if subject is not None else None
        if status == "error":
            log = f" (see {subject.log})" if subject is not None and subject.log is not None else ""
            reasons.append(ExitReason(exit_code=2, message=f"{t.target}: the worker failed{log}"))
        elif status in ("queued", "cancelled"):
            reasons.append(ExitReason(exit_code=3, message=f"{t.target}: the run was interrupted ({status})"))
        steps: list[StepSummary] = []
        if t.record == "binding":
            b = bindings_of.get(t.key())
            if b is None:
                rows.missing(t, t.steps)
                targets.append(TargetSummary(target=t.target, kind=t.kind, record=t.record, status=status,
                                             reference=t.reference, foreign_axioms=t.foreign_axioms,
                                             later_steps_carry_weight=None, steps=[]))
                continue
            for s in b.steps:
                rows.step(t, s, b)
                steps.append(StepSummary(step=s.step, state=s.state, planned=s.step in t.steps, ran=s.ran))
            for f in b.undispatched:
                rows.finding(t.target, t.key(), f, None)
            targets.append(TargetSummary(target=t.target, kind=t.kind, record=t.record, status=status,
                                         reference=b.reference,
                                         foreign_axioms=list(b.foreign_axioms) or t.foreign_axioms,
                                         later_steps_carry_weight=b.later_steps_carry_weight, steps=steps))
            continue
        o = _open_report(derived, t)
        if o is None:
            rows.missing(t, t.steps)
        else:
            rows.open_statement(t, o)
            if o.hypotheses is not None:
                steps.append(StepSummary(step="hypotheses", state=o.hypotheses.state,
                                         planned="hypotheses" in t.steps, ran=o.hypotheses.ran))
        targets.append(TargetSummary(
            target=t.target, kind=t.kind, record=t.record, status=status, reference=t.reference,
            foreign_axioms=list(o.foreign_axioms) if o is not None and o.foreign_axioms else t.foreign_axioms,
            later_steps_carry_weight=None, steps=steps,
            refute=o.refute if o is not None else None, prove=o.prove if o is not None else None))

    if runner.changed:
        reasons.append(ExitReason(exit_code=2, message=f"the project build changed: {', '.join(runner.changed)}; "
                                                       f"every certificate of the run is void"))
    invalid = [item.path for item in derived.header.inputs if item.invalid_reason is not None]
    if invalid:
        reasons.append(ExitReason(exit_code=2, message=f"inputs written on a build that changed: {', '.join(invalid)}"))
    summary_rows = rows.rows
    if runner.kind == "planted":
        summary_rows = [row.model_copy(update={"blocking": False}) for row in summary_rows]
        reasons += _planted_reasons(runner)
    else:
        reasons += _target_reasons(plan, derived, summary_rows)
    order: dict[ExitCode, int] = {2: 0, 1: 1, 3: 2, 0: 3}
    reasons.sort(key=lambda r: order[r.exit_code])
    code: ExitCode = reasons[0].exit_code if reasons else 0
    edit_rows = [EditRow(sample=e.sample, reference=e.reference, edit=e.edit, source=e.source, label=e.label,
                         separations=[s.status for s in e.separations], searches=[s.status for s in e.searches],
                         details=[s.detail for s in e.separations if s.detail],
                         build_changed=any(s.invalid_reason is not None for s in e.separations)
                         or any(s.invalid_reason is not None for s in e.searches))
                 for e in derived.edits]
    return TestSummary(exit_code=code, run_dir=runner.run_dir, run_kind=runner.kind, reasons=reasons,
                       build_changed=runner.changed, targets=targets, rows=summary_rows, edits=edit_rows)
