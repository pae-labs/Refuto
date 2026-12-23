"""Run the checks for one subject of a prebuilt Lake project."""
from __future__ import annotations

from collections.abc import Callable, Collection, Iterator, Mapping, Sequence
from dataclasses import dataclass
from os.path import normpath
from pathlib import Path
from stat import S_ISREG

from ..checks import definitions, dispatch, hypotheses, reference as reference_check
from ..checks import statement_protect, statement_prove, statement_refute, statement_separate
from ..checks.subjects import Subject, SubjectError, query_declarations
from ..kernel import runinfo, targets
from ..kernel.axioms import ALLOWED
from ..kernel.lean import Lean
from ..kernel.proof import GoalAgents, GoalProof, HostGoal
from ..kernel.project import Project, ProjectRef, elan_home, has_package
from ..release import bindings
from ..release.edits import recipe
from ..release.published import Declaration
from ..search import loop, refute
from ..search.agent import stage as agent_stage
from ..search.agent.adapters import AgentConfig
from . import claims, report
from .config import AgentEntry, AuditConfig
from .report import AuditBinding, AuditInput, AuditRecord, NotRun

SEPARATION_SECONDS: int = 900  # per surviving edit, `refuto separation`'s default

# Told the step or direction (`hypotheses`, `statement/separate`) a subject starts next; `refuto test` prints it.
type Progress = Callable[[str], None]


def quiet(step: str) -> None:
    """Progress that nobody reads."""


def forbidden_for(declaration: Declaration) -> tuple[str, ...]:
    """Modules an agent arm's refute or step 2 prove view must not load: the solution when distinct from the challenge."""
    return () if declaration.solution_module in declaration.challenge_modules else (declaration.solution_module,)
OPEN_SEARCH: Path = Path("statement/refute/search")
OPEN_PROVE: Path = Path("statement/prove")  # the arms that try to prove an open statement no arm refuted


@dataclass(frozen=True)
class Controls:
    seconds: int
    jobs: int
    seed: int
    proof_jobs: int
    iterations: int | None
    agent_jobs: int = 1
    reuse: agent_stage.EarlierRun | None = None  # whose finished agent sessions to copy
    # Where the subjects of one project audit share their step 1 agent sessions (agent_stage.SharedGoals); None:
    # every goal runs its own session.
    shared: Path | None = None


@dataclass(frozen=True)
class ProofInputs:
    """The audit-wide snapshots and declaration inventory read by statement proof jobs."""

    references: Path
    shapes: Path
    declarations: tuple[Declaration, ...]
    tactic_imports: tuple[str, ...] = statement_prove.TACTIC_IMPORTS


@dataclass(frozen=True)
class Plan:
    definitions: list[str]
    sampled: list[str]
    statement: list[str]
    sampled_readings: list[str]


def plan(ref: bindings.Reference, records: list[dispatch.ClaimRecord] | None) -> Plan:
    if records is None:
        raise ValueError(f"no shape record for {ref.oracle}")
    by_claim = {record.claim: record for record in records}
    if ref.claims is not None:
        missing = [claim for claim in ref.claims if claim not in by_claim]
        if missing:
            raise ValueError(f"no shape record for {ref.oracle} claim(s) {', '.join(missing)}")
        records = [by_claim[claim] for claim in ref.claims]
    step2 = [r for r in records if dispatch.step_of(r.shape) == "definitions"]
    step3 = [r for r in records if r.shape in dispatch.STATEMENT_SHAPES and r.statement_of == ref.theorem]
    return Plan([r.claim for r in step2], [r.claim for r in step2 if r.shape == "instantiable"],
                [r.claim for r in step3], [r.claim for r in step3 if r.reading is not None and r.reading.instantiable])


@dataclass
class _Run:
    out: Path
    record: AuditRecord

    def save(self) -> None:
        write_checkpoint(self.out / report.AUDIT_FILE, self.record)

    def add(self, item: AuditInput) -> None:
        self.record = self.record.model_copy(update={"inputs": [*self.record.inputs, item]})
        self.save()

    def skip(self, step: dispatch.Step, reason: report.NotRunReason, *, direction: report.ReportDirection | None = None,
             subject: str | None = None) -> None:
        note = NotRun(step=step, direction=direction, subject=subject, reason=reason)
        self.record = self.record.model_copy(update={"not_run": [*self.record.not_run, note]})
        self.save()

    def arm(self, arm: report.AgentArm) -> None:
        self.record = self.record.model_copy(update={"agents": [*self.record.agents, arm]})
        self.save()


def write_checkpoint(path: Path, result: report.AuditRecord | report.OpenStatementReport) -> None:
    """Publish a complete subject record without truncating the last valid checkpoint."""
    staging = path.with_suffix(".tmp")
    staging.write_text(result.model_dump_json(indent=2) + "\n")
    staging.replace(path)


def _run_hypotheses(lean: Lean, out: Path, binding: AuditBinding, spelling: str | None, controls: Controls,
                    agents: GoalAgents | None = None) -> None:
    """Run step 1 on the binding's theorem: a mechanical run within the time and jobs of `controls`, or `agents`, whose
    arms have their own limits."""
    constant = binding.constant or binding.theorem
    spellings = {} if spelling is None else {constant: spelling}
    if agents is None:
        hypotheses.run(lean, out, [binding.solution_module], "\n", [constant], spellings=spellings,
                       seconds=controls.seconds, jobs=controls.jobs)
    else:
        hypotheses.run(lean, out, [binding.solution_module], "\n", [constant], spellings=spellings, agents=agents,
                       upstream=lean.up.name)


def _hypotheses(project: Project, binding: AuditBinding, out: Path, spelling: str | None, controls: Controls,
                agents: GoalAgents | None = None) -> bool:
    out.mkdir()
    (out / report.BINDING_FILE).write_text(binding.model_dump_json(indent=2) + "\n")
    _run_hypotheses(Lean(project, out / "cache"), out, binding, spelling, controls, agents)
    findings = [hypotheses.Finding.model_validate_json(line)
                for line in (out / "findings.jsonl").read_text().splitlines() if line]
    return any(report.hypotheses_form(f) == "contradiction" for f in findings)


def _target_set(project: Project, ref: bindings.Reference, claims: tuple[str, ...] | None) -> targets.TargetSet:
    ts = targets.oracle(ref.oracle, upstream=project.label)
    bindings.select_claims(ts, claims)
    return ts


def agent_arm(project: Project, ts: targets.TargetSet, out: Path, step_dir: Path, step: report.AgentStep,
              agent: AgentEntry, *, controls: Controls, overlay: Path | None = None,
              forbidden_modules: tuple[str, ...] = (),
              points: Mapping[str, tuple[str, ...]] | None = None) -> report.AgentArm:
    """Run `agent` on every target of `ts`, in `out/step_dir/agent-<name>`, its prompts showing `points` (by
    target id); the record's paths are relative to `out`."""
    path = step_dir / f"agent-{agent.name}"
    # Workers open the project with the default elan (project.run_subject); sessions open it the same way.
    ref = ProjectRef.of(project, elan_home())
    summary = agent_stage.run_stage(
        ts, AgentConfig.model_validate(agent.model_dump(exclude={"name"})), out / path, package=project,
        project=ref, overlay=overlay, forbidden_modules=forbidden_modules, shared_blocks=True,
        jobs=controls.agent_jobs, reuse=controls.reuse, points=points)
    return report.AgentArm(name=agent.name, step=step, path=path.as_posix(), targets=[t.id for t in ts.targets],
                           certified=list(summary.certified),
                           certificates=[(path / certificate).as_posix() for certificate in summary.certificates])


def agent_arms(project: Project, ts: targets.TargetSet, out: Path, step_dir: Path, step: report.AgentStep, *,
               cfg: AuditConfig, controls: Controls, overlay: Path | None = None,
               forbidden_modules: tuple[str, ...] = (),
               points: Mapping[str, tuple[str, ...]] | None = None) -> Iterator[report.AgentArm]:
    """Run each arm of `cfg` in order on the targets of `ts` (`agent_arm`)."""
    for agent in cfg.agents:
        yield agent_arm(project, ts, out, step_dir, step, agent, controls=controls, overlay=overlay,
                        forbidden_modules=forbidden_modules, points=points)


def arm_summary(out: Path, arm: report.AgentArm | statement_separate.SeparationArm) -> agent_stage.StageSummary:
    """The stage summary of the arm recorded in `out/arm.path`."""
    return agent_stage.StageSummary.model_validate_json((out / arm.path / agent_stage.SUMMARY).read_bytes())


def refute_attempts(out: Path, arm: report.AgentArm) -> list[refute.RefuteAttempt]:
    """The attempts of the refute arm recorded in `out/arm.path`, one per target it was given: a target the record
    lists as certified is refuted, and any other ended as its session did."""
    outcomes = agent_stage.target_outcomes(arm_summary(out, arm),
                                           agent_stage.read_replay(out / arm.path / agent_stage.REPLAY), arm.targets)
    certified = set(arm.certified)
    return refute.arm_attempts(arm.name, {target: "refuted" if target in certified else outcome
                                          for target, outcome in outcomes.items()},
                               arm.certified, arm.certificates)


@dataclass(frozen=True)
class Arms:
    """An agent-mode audit's arms, in order, on the refute goals of one step (`agent_arm`), in
    `out/step_dir/agent-<name>`, where `out` is the subject's run directory. Each arm's record, its paths relative
    to `out`, goes to `record`."""

    project: Project
    cfg: AuditConfig
    controls: Controls
    step_dir: Path
    step: report.AgentStep
    record: Callable[[report.AgentArm], None]
    overlay: Path | None = None
    forbidden_modules: tuple[str, ...] = ()
    points: Mapping[str, tuple[str, ...]] | None = None  # the guard planner's points, by target, for the prompts

    def prove(self, ts: targets.TargetSet, out: Path) -> list[refute.RefuteAttempt]:
        attempts: list[refute.RefuteAttempt] = []
        for arm in agent_arms(self.project, ts, out, self.step_dir, self.step, cfg=self.cfg, controls=self.controls,
                              overlay=self.overlay, forbidden_modules=self.forbidden_modules, points=self.points):
            self.record(arm)
            attempts += refute_attempts(out, arm)
        return attempts


def goal_agents(project: Project, cfg: AuditConfig, controls: Controls, run: Path, step: report.AgentStep,
                direction: report.AgentDirection, record: Callable[[report.AgentArm], None], *,
                overlay: Path | None = None) -> GoalAgents:
    """Each arm of `cfg`, in order, on prove or hypotheses goals (agent_stage.run_goals), with `record` given
    each arm's record, its paths relative to the run directory `run`."""
    ref = ProjectRef.of(project, elan_home())
    shared = (agent_stage.SharedGoals(controls.shared) if controls.shared is not None and step == "hypotheses"
              else None)

    def work(goals: Sequence[HostGoal], out: Path) -> dict[str, GoalProof]:
        proofs: dict[str, GoalProof] = {}
        for agent in cfg.agents:
            arm_dir = out / f"agent-{agent.name}"
            summary = agent_stage.run_goals(goals, AgentConfig.model_validate(agent.model_dump(exclude={"name"})),
                                            arm_dir, package=project, project=ref, overlay=overlay,
                                            jobs=controls.agent_jobs,
                                            reuse=controls.reuse, shared=shared)
            path = arm_dir.relative_to(run)
            record(report.AgentArm(name=agent.name, step=step, path=path.as_posix(), targets=[g.id for g in goals],
                                   certified=list(summary.certified), direction=direction,
                                   certificates=[(path / c).as_posix() for c in summary.certificates]))
            axioms = {row.target: row.axioms for row in agent_stage.read_replay(arm_dir / agent_stage.REPLAY)
                      if row.status == "proved"}
            for goal_id, certificate in zip(summary.certified, summary.certificates, strict=True):
                proofs.setdefault(goal_id, GoalProof(by=agent.name, certificate=f"agent-{agent.name}/{certificate}",
                                                     axioms=axioms.get(goal_id) or ()))
        return proofs
    return work


def prove_unrefuted(project: Project, ts: targets.TargetSet, lean: Lean, run: Path, step_dir: Path,
                    refuting: Sequence[report.AgentArm], record: Callable[[report.AgentArm], None], *,
                    cfg: AuditConfig, controls: Controls, step: report.AgentStep = "definitions",
                    overlay: Path | None = None, forbidden_modules: tuple[str, ...] = ()) -> None:
    """Have each arm of `cfg`, in order, try to prove the targets of `ts` that no arm of `refuting` refuted (step 2's
    claims, or an open statement), in `run/step_dir/prove/agent-<name>`, against what the refute goals were checked
    against."""
    out = run / step_dir / "prove"
    goals = definitions.prove_goals(ts, lean, out, {t for arm in refuting for t in arm.certified}, overlay=overlay,
                                    forbidden_modules=forbidden_modules)
    if goals:
        goal_agents(project, cfg, controls, run, step, "prove", record, overlay=overlay)(goals, out)


def survivor_agents(project: Project, cfg: AuditConfig, controls: Controls) -> statement_separate.SurvivorAgents:
    """Each arm of `cfg`, in order, on the goals of one surviving edit (`agent_arm`). The reference is read
    against the edited definitions and may import the solution: its theorems are those of Γ."""
    def run(ts: targets.TargetSet, overlay: Path, out: Path) -> list[statement_separate.SeparationArm]:
        return [statement_separate.SeparationArm(
                    **arm.model_dump(exclude={"step"}), worked=arm_summary(out, arm).worked(),
                    outcomes=agent_stage.target_outcomes(arm_summary(out, arm), agent_stage.read_replay(
                        out / arm.path / agent_stage.REPLAY), arm.targets))
                for arm in agent_arms(project, ts, out, Path(), "statement", cfg=cfg, controls=controls,
                                      overlay=overlay)]
    return run


def _separate(project: Project, declaration: Declaration, ref: bindings.Reference, statement_claims: list[str],
              state: _Run, cfg: AuditConfig, controls: Controls, info: runinfo.RunInfo, *,
              foreign_axioms: tuple[str, ...] = (), progress: Progress = quiet) -> None:
    if cfg.audit.tier == "fast":
        state.skip("statement", "fast-tier", direction="separate")
        return

    samples = [(sample, entry) for entry in cfg.edits
               if ((sample := recipe(entry.sample)).solution_module, sample.solution_declaration)
               == (declaration.solution_module, declaration.theorem)]
    if not samples and not cfg.audit.guarded_edits:
        state.skip("statement", "no-edits", direction="separate")
        return

    progress("statement/separate")
    search = cfg.search
    agents = survivor_agents(project, cfg, controls) if cfg.audit.search == "agent" else None
    budget = loop.Budget(seconds=SEPARATION_SECONDS, iterations=controls.iterations, stall_after=search.stall_after)
    sep_info = info.model_copy(update={"config": loop.search_config(
        _target_set(project, ref, ref.claims), search.heartbeats, search.random_arm, search.strong_steps)})
    permitted: Collection[str] = (*ALLOWED, *foreign_axioms) if foreign_axioms else ALLOWED
    sep_dir = Path("statement/separate")
    if not samples:
        path = sep_dir / "published-guarded"
        try:
            screened = statement_separate.run_published(
                ref, project, state.out / path, budget, declaration=declaration, statement_claims=statement_claims,
                batch_size=search.batch, jobs=controls.jobs, seed=controls.seed, info=sep_info,
                proof_jobs=controls.proof_jobs, heartbeats=search.heartbeats, random_arm=search.random_arm,
                strong_steps=search.strong_steps, agents=agents, permitted_axioms=permitted,
                theory=cfg.audit.theory, planner=cfg.audit.guard_planner, supplied=cfg.guard_plan)
        except statement_separate.UnsupportedTheory:
            state.skip("statement", "unsupported-theory", direction="separate")
            return
        if screened.status == "eligible":
            state.add(AuditInput(kind="separation", path=(path / "separation.json").as_posix()))
        else:
            state.skip("statement", screened.status, direction="separate")
        return

    for index, (sample, entry) in enumerate(samples, start=1):
        # Several recipes can share a stem; keep sample identity separate from the directory name.
        name = f"{index}-{sample.name}"
        selections = [(entry.selection, name)]
        if cfg.audit.guarded_edits and entry.selection != "guarded":
            selections.append(("guarded", f"{name}-guarded"))
        for which, name in selections:
            path = sep_dir / name
            # Even an unclean identity row is a result: the report reads it.
            try:
                statement_separate.run(
                    sample, project, ref.oracle, state.out / path, budget, which=which, declaration=declaration,
                    claims=ref.claims, batch_size=search.batch, jobs=controls.jobs, seed=controls.seed,
                    lean_options=entry.lean_options, info=sep_info, proof_jobs=controls.proof_jobs,
                    heartbeats=search.heartbeats, random_arm=search.random_arm, strong_steps=search.strong_steps,
                    agents=agents, permitted_axioms=permitted, theory=cfg.audit.theory)
            except statement_separate.UnsupportedTheory:
                # The selection depends on the target alone: no recipe of it can run.
                state.skip("statement", "unsupported-theory", direction="separate")
                return
            state.add(AuditInput(kind="separation", path=(path / "separation.json").as_posix()))


PROTECT_DIR: Path = Path("statement/protect")


def protection_specs(cfg: AuditConfig, declaration: Declaration) -> list[Path]:
    """The [[protection]] specs whose binding is this declaration, in config order."""
    specs: list[Path] = []
    for entry in cfg.protection:
        binding = statement_protect.load_spec(entry.spec).background.binding
        if binding is not None and (binding.solution_module, binding.theorem) == (
                declaration.solution_module, declaration.theorem):
            specs.append(entry.spec)
    return specs


def _protect(project: Project, declaration: Declaration, state: _Run, cfg: AuditConfig, *,
             progress: Progress = quiet) -> None:
    """Check each protection spec bound to the declaration against the project's own build. A spec that cannot be
    used, or a run with both judgments accepted, stops the subject: neither is a verdict."""
    specs = protection_specs(cfg, declaration)
    if specs:
        progress("statement/protect")
    for index, spec in enumerate(specs, start=1):
        path = PROTECT_DIR / f"{index}-{spec.parent.name}"
        statement_protect.run(spec, state.out / path, upstream=project)
        state.add(AuditInput(kind="protection", path=(path / statement_protect.RECORD).as_posix()))


def run_proved(project: Project, subject: Subject, reference: bindings.Reference | None,
               records: list[dispatch.ClaimRecord] | None, cfg: AuditConfig, out: Path, controls: Controls,
               info: runinfo.RunInfo, *, proof_inputs: ProofInputs | None = None,
               progress: Progress = quiet) -> AuditRecord:
    """Audit a proved declaration into a fresh directory; proof jobs read the audit-wide snapshots. Each step
    directory then gets the goals it worked and the attempts on them (claims.write_records). `progress` is told
    each step or direction as it starts."""
    record = _run_proved(project, subject, reference, records, cfg, out, controls, info, proof_inputs=proof_inputs,
                         progress=progress)
    claims.write_records(out, record)
    return record


def _run_proved(project: Project, subject: Subject, reference: bindings.Reference | None,
                records: list[dispatch.ClaimRecord] | None, cfg: AuditConfig, out: Path, controls: Controls,
                info: runinfo.RunInfo, *, proof_inputs: ProofInputs | None = None,
                progress: Progress = quiet) -> AuditRecord:
    ref = reference
    declaration = subject.declaration
    binding = AuditBinding(upstream=project.label, solution_module=declaration.solution_module,
                           theorem=declaration.theorem,
                           constant=subject.constant if subject.constant != declaration.theorem else None)
    the_plan = plan(ref, records) if ref is not None else None
    if out.resolve().is_relative_to(project.root.resolve()):
        raise ValueError(f"{out}: output must be outside the project")
    wanted = [step for step in report.STEPS if step in cfg.audit.steps]
    tier = cfg.audit.tier
    out.mkdir(parents=True, exist_ok=False)
    runinfo.write(out, info)
    state = _Run(out, AuditRecord(binding=binding, tier=tier, steps=wanted, inputs=[], not_run=[],
                                  search=cfg.audit.search, foreign_axioms=subject.foreign_axioms))
    state.save()
    for step in report.STEPS:
        if step not in wanted and (ref is not None or step == "hypotheses"):
            state.skip(step, "not-requested")

    agent_mode = cfg.audit.search == "agent"
    gated = False
    if "hypotheses" in wanted:
        progress("hypotheses")
        obligations = (goal_agents(project, cfg, controls, out, "hypotheses", "obligations", state.arm)
                       if agent_mode else None)
        gated = _hypotheses(project, binding, out / "hypotheses", subject.spelling, controls,
                            obligations) and tier == "fast"
        state.add(AuditInput(kind="hypotheses", path="hypotheses"))
    if ref is None or the_plan is None:
        state.skip("definitions", "no-reference" if project.has_sources else "no-source")
        state.skip("statement", "no-reference" if project.has_sources else "no-source")
        return state.record
    if gated:
        for later in ("definitions", "statement"):
            if later in wanted:
                state.skip(later, "gated")
        return state.record

    search = cfg.search
    budget = loop.Budget(seconds=controls.seconds, iterations=controls.iterations, stall_after=search.stall_after)
    sampled = tier == "full"
    stem = ref.oracle.stem
    forbidden = forbidden_for(declaration)
    if "definitions" in wanted and the_plan.definitions:
        if not sampled:
            for claim in the_plan.sampled:
                state.skip("definitions", "fast-tier", direction="refute", subject=f"{stem}/{claim}")
        if sampled or len(the_plan.definitions) > len(the_plan.sampled):
            progress("definitions")
            ts = _target_set(project, ref, tuple(the_plan.definitions))
            run_dir = out / "definitions"
            release = reference_check.prepare_project(ts, project, declaration, run_dir)
            if cfg.audit.search == "agent":
                if definitions.goals(ts, release, run_dir, sampled=sampled):
                    refuting: list[report.AgentArm] = []

                    def record(arm: report.AgentArm) -> None:
                        state.arm(arm)
                        refuting.append(arm)
                    arms: refute.Prover = Arms(project, cfg, controls, Path("definitions"), "definitions", record,
                                               overlay=release.overlay, forbidden_modules=forbidden)
                    arms.prove(ts, out)
                    prove_unrefuted(project, ts, release.lean, out, Path("definitions"), refuting, state.arm, cfg=cfg,
                                    controls=controls, overlay=release.overlay,
                                    forbidden_modules=forbidden)
            else:
                step_info = info.model_copy(update={"config": loop.search_config(
                    ts, search.heartbeats, search.random_arm, search.strong_steps)})
                if definitions.run(ts, release, run_dir, budget, batch_size=search.batch, seed=controls.seed,
                                   info=step_info, sampled=sampled, heartbeats=search.heartbeats,
                                   random_arm=search.random_arm, strong_steps=search.strong_steps) is not None:
                    state.add(AuditInput(kind="research", path="definitions"))

    if "statement" in wanted:
        if the_plan.statement:
            if proof_inputs is None:
                raise ValueError("statement proof needs the audit-wide reference and shape snapshots and declarations")
            if not sampled:
                for claim in the_plan.sampled_readings:
                    state.skip("statement", "fast-tier", direction="refute",
                               subject=f"{stem}/{claim}{targets.READING_SUFFIX}")
            progress("statement/refute")
            ts = _target_set(project, ref, tuple(the_plan.statement))
            run_dir = out / "statement" / "refute"
            release = reference_check.prepare_project(ts, project, declaration, run_dir)
            if cfg.audit.search == "agent":
                if statement_refute.goals(ts, release, run_dir, sampled=sampled):
                    points = statement_refute.planned_points(ts, release, run_dir, cfg.guard_plan) \
                        if cfg.audit.guard_planner else None
                    statement_arms: refute.Prover = Arms(project, cfg, controls, Path("statement/refute"),
                                                         "statement", state.arm, overlay=release.overlay,
                                                         forbidden_modules=forbidden, points=points)
                    statement_arms.prove(ts, out)
            elif statement_refute.run(ts, release, run_dir, budget, batch_size=search.batch, seed=controls.seed,
                                      info=info, sampled=sampled, heartbeats=search.heartbeats,
                                      random_arm=search.random_arm, strong_steps=search.strong_steps,
                                      planner=cfg.audit.guard_planner, supplied=cfg.guard_plan) is not None:
                state.add(AuditInput(kind="research", path="statement/refute"))
            progress("statement/prove")
            statement_prove.run_project(
                proof_inputs.references, proof_inputs.shapes, out / "statement" / "prove",
                controls.jobs, project=project, declarations=proof_inputs.declarations,
                tactic_imports=proof_inputs.tactic_imports,
                only=(binding.key(),),
                agents=goal_agents(project, cfg, controls, out, "statement", "prove",
                                   state.arm) if agent_mode else None,
                foreign_axioms={binding.key(): subject.foreign_axioms} if subject.foreign_axioms else None)
            state.add(AuditInput(kind="proved", path="statement/prove/proved.json"))
        _separate(project, declaration, ref, the_plan.statement, state, cfg, controls, info,
                  foreign_axioms=subject.foreign_axioms, progress=progress)
        _protect(project, declaration, state, cfg, progress=progress)
    return state.record


def _open_variant(subject: Subject, lean: Lean, out: Path) -> tuple[str, str, str | None]:
    declaration = subject.declaration
    modules = (subject.challenge_module,) if subject.challenge_module is not None else declaration.challenge_modules
    theorem = declaration.theorem
    if len(modules) == 1 and subject.constant is not None:
        return modules[0], subject.constant, subject.spelling
    # Direct callers may not have classified or resolved their subject.
    for index, module in enumerate(modules):
        chosen = query_declarations(lean, out / f"challenge-{index}", module, [theorem])[theorem]
        if chosen is not None and "sorryAx" in chosen.axioms:
            return module, chosen.constant, chosen.spelling
    raise SubjectError(f"{theorem}: no open declaration in challenge modules {', '.join(modules)}")


def open_uses_mathlib(project: Project, lean: Lean) -> bool:
    """Use the umbrella only if the package and its compiled import are available."""
    return has_package(project, "mathlib") and compiled_import(project, lean, "Mathlib")


def compiled_import(project: Project, lean: Lean, module: str) -> bool:
    """Check the project's Lean search path without probing unrelated host installations."""
    relative = Path(*module.split(".")).with_suffix(".olean")
    inside = Path(project.inside)
    mounts = [(Path(mount), host) for mount, host in project.roots().items()]
    for entry in lean.base.split(":"):
        if not entry:
            continue
        artifact = Path(normpath(inside / entry / relative))
        for mount, host in mounts:
            if artifact.is_relative_to(mount):
                try:
                    mode = (host / artifact.relative_to(mount)).stat().st_mode
                except (FileNotFoundError, NotADirectoryError):
                    break
                if S_ISREG(mode):
                    return True
                break
    return False


def open_agent_outcome(verdict: refute.RefuteVerdict) -> report.OpenOutcome:
    """The refute outcome of an open statement that agent arms worked, from the verdict on it (`refute.classify`):
    `refuted`, `infra-error` when no session worked it, and otherwise `no-finding`."""
    return "refuted" if verdict == "refuted" else "infra-error" if verdict == "infra-error" else "no-finding"


def arms_worked(out: Path, arms: Sequence[report.AgentArm]) -> bool:
    """Whether the refute `arms` (recorded in `out`) worked their goals: some session ran to an end, and no goal is
    left with every arm's session on it ended as `infra-error`. A certificate counts whatever else happened."""
    attempts = [attempt for arm in arms for attempt in refute_attempts(out, arm)]
    goals = list(dict.fromkeys(target for arm in arms for target in arm.targets))
    verdicts = refute.verdicts(attempts, goals)
    if "refuted" in verdicts.values():
        return True
    return any(arm_summary(out, arm).worked() for arm in arms) and "infra-error" not in verdicts.values()


def open_proof(proving: Sequence[report.AgentArm], input_id: str) -> tuple[report.OpenProof | None, report.FileRef | None]:
    """The prove outcome of an open statement and its first certificate; (None, None) when no arm worked it."""
    certificates = [path for arm in proving for path in arm.certificates]
    if certificates:
        return "proved", report.FileRef(input=input_id, path=certificates[0])
    return ("no-finding" if proving else None), None


def unfinished_report(subject: Subject) -> report.OpenStatementReport:
    """The record of an open subject whose statement contains `sorry`: no step runs on it."""
    if subject.challenge_module is None:
        raise ValueError(f"{subject.declaration.theorem}: an unfinished statement needs its challenge module")
    return report.OpenStatementReport(subject=subject.declaration.theorem, challenge_modules=[subject.challenge_module],
                                      hypotheses=None, refute=None, certificate=None, search=None,
                                      constant=subject.constant, spelling=subject.spelling,
                                      not_run="unfinished-statement")


def run_open(project: Project, subject: Subject, cfg: AuditConfig, out: Path, controls: Controls,
             info: runinfo.RunInfo, *, mathlib: bool | None = None,
             progress: Progress = quiet) -> report.OpenStatementReport:
    """Check the challenge signature itself in a fresh subject directory; `progress` is told each step as it
    starts."""
    if out.resolve().is_relative_to(project.root.resolve()):
        raise ValueError(f"{out}: output must be outside the project")
    out.mkdir(parents=True, exist_ok=False)
    runinfo.write(out, info)
    steps = cfg.audit.steps
    declaration = subject.declaration
    theorem = declaration.theorem
    if subject.unfinished:
        return unfinished_report(subject)
    item = report.open_input(out)
    step1: report.StepReport | None = None
    outcome: report.OpenOutcome | None = None
    certificate: report.FileRef | None = None
    claim_search: report.ClaimSearch | None = None
    agents: list[report.AgentArm] = []
    proved: report.OpenProof | None = None
    proof: report.FileRef | None = None
    uses_mathlib = False
    module = subject.challenge_module or declaration.challenge_modules[0]
    constant = subject.constant or theorem
    spelling = subject.spelling
    if ((subject.challenge_module is None and len(declaration.challenge_modules) > 1)
            or "hypotheses" in steps or "statement" in steps):
        lean = Lean(project, out / "cache")
        module, constant, spelling = _open_variant(subject, lean, out)
        if "hypotheses" in steps:
            progress("hypotheses")
            run_dir = out / "hypotheses"
            run_dir.mkdir()
            binding = AuditBinding(upstream=project.label, solution_module=module, theorem=theorem,
                                   constant=constant if constant != theorem else None)
            (run_dir / report.BINDING_FILE).write_text(binding.model_dump_json(indent=2) + "\n")
            _run_hypotheses(lean, run_dir, binding, spelling, controls,
                            goal_agents(project, cfg, controls, out, "hypotheses", "obligations", agents.append)
                            if cfg.audit.search == "agent" else None)
            step1 = report.open_hypotheses(out, item.id, module, theorem, label=project.label)
        if "statement" in steps:
            progress("statement/refute")
            chosen = declaration.model_copy(update={"challenge_modules": (module,), "theorem": constant})
            uses_mathlib = open_uses_mathlib(project, lean) if mathlib is None else mathlib
            ts = statement_refute.open_target_set(project.label, chosen, mathlib=uses_mathlib, spelling=spelling,
                                                  toolchain=project.toolchain)
            [target] = ts.targets
            if cfg.audit.search == "agent":
                refuting: list[report.AgentArm] = []
                arms: refute.Prover = Arms(project, cfg, controls, OPEN_SEARCH.parent, "statement", refuting.append)
                attempts = arms.prove(ts, out)
                agents.extend(refuting)
                # An agent-mode subject has no statement search: a certificate is its first arm's, and silence
                # bounds nothing.
                outcome = open_agent_outcome(refute.verdicts(attempts, [target.id])[target.id])
                if outcome == "refuted":
                    first = next(attempt for attempt in attempts if attempt.outcome == "refuted")
                    assert first.certificate is not None
                    certificate = report.FileRef(input=item.id, path=first.certificate)
                else:
                    proving: list[report.AgentArm] = []
                    prove_unrefuted(project, ts, lean, out, OPEN_PROVE.parent, refuting, proving.append, cfg=cfg,
                                    controls=controls, step="statement")
                    agents.extend(proving)
                    proved, proof = open_proof(proving, item.id)
            else:
                run_dir = out / OPEN_SEARCH
                search = cfg.search
                budget = loop.Budget(seconds=controls.seconds, iterations=controls.iterations,
                                     stall_after=search.stall_after)
                step_info = info.model_copy(update={"config": loop.search_config(
                    ts, search.heartbeats, search.random_arm, search.strong_steps)})
                prover: refute.Prover = refute.Search(
                    lean, budget, jobs=controls.jobs, batch_size=search.batch, seed=controls.seed,
                    heartbeats=search.heartbeats, random_arm=search.random_arm, strong_steps=search.strong_steps,
                    stop_at_first=True, info=step_info)
                attempts = prover.prove(ts, run_dir)
                [bound] = loop.Bounds.model_validate_json((run_dir / loop.BOUNDS).read_text()).targets
                if bound.target != target.id or any(attempt.target != target.id for attempt in attempts):
                    raise ValueError(f"{run_dir}: search records do not match {target.id}")
                claim_search = report.ClaimSearch(input=item.id, target=bound.target, ended=bound.ended,
                                                  candidates=bound.candidates, checked_through=bound.checked_through,
                                                  complete=bound.complete, decided=bound.decided)
                verdict = refute.verdicts(attempts, [target.id])[target.id]
                if verdict == "refuted":
                    first = next(attempt for attempt in attempts if attempt.outcome == "refuted")
                    assert first.certificate is not None
                    certificate = report.FileRef(input=item.id, path=(OPEN_SEARCH / first.certificate).as_posix())
                    outcome = "refuted"
                else:
                    # A search that ran to an end bounds the statement; one cut off does not.
                    outcome = "nothing-found" if verdict == "clear" else "incomplete"
    result = report.OpenStatementReport(subject=theorem, challenge_modules=[module], hypotheses=step1,
                                        refute=outcome, certificate=certificate, search=claim_search,
                                        constant=constant, mathlib=uses_mathlib, spelling=spelling, agents=agents,
                                        foreign_axioms=subject.foreign_axioms, prove=proved, proof=proof)
    claims.write_records(out, result)
    return result
