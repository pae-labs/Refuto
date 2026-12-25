"""Plan and audit a planted recipe on a prebuilt Lake project.

The unit of work is one edit of the recipe, with its hand judgement as the
label. The audited definitions and separations produce one report row per
edit.
"""
from __future__ import annotations

import shutil
import subprocess
import tempfile
import traceback
from collections.abc import Callable, Sequence
from dataclasses import dataclass, replace
from functools import partial
from pathlib import Path
from typing import Literal, TypedDict

from pydantic import BaseModel, ConfigDict, TypeAdapter

from .. import manifest
from ..checks import dispatch, planted, planted_runs, statement_separate
from ..checks.dispatch import Step
from ..checks.subjects import classify, discover
from ..kernel import runinfo, targets
from ..kernel.lean import Lean
from ..kernel.project import Project, ProjectError, ProjectRecord, require_built, require_imports_built
from ..release import bindings
from ..release import edits as edit_rows
from ..release.edits import EditSelection
from ..release.published import Declaration
from ..search import loop
from ..search.seen import candidate_key
from . import plan as audit_plan, project as audit_project, replay as audit_replay, report
from .config import AuditConfig, ConfigError, PlantedTable, SearchTable
from .report import PlantedAuditInput, PlantedAuditRecord, PlantedNotRun
from .subject import Controls, agent_arm, arms_worked, prove_unrefuted, survivor_agents


class _Model(BaseModel):
    model_config = ConfigDict(extra="forbid", frozen=True)


class ListedEdit(_Model):
    id: str
    source: str
    label: report.EditLabel
    sed: str
    declaration: str | None
    guard: edit_rows.Guard | None


class ListedTarget(_Model):
    sample: str
    upstream: str
    reference: str
    control: str | None
    lean_options: list[str]
    binding: tuple[str, str, str]  # the sample's published declaration: upstream, solution module, theorem
    edits: list[ListedEdit]


class _Record:
    """planted.json, written again whenever a run is added."""

    def __init__(self, out: Path, dataset: Path, steps: Sequence[Step], guided: bool, which: EditSelection | None):
        self.out = out
        self.record = PlantedAuditRecord(dataset=str(dataset), tier="full", steps=list(steps), guided=guided,
                                         edits=which, inputs=[], not_run=[])

    def save(self) -> None:
        (self.out / report.PLANTED_AUDIT_FILE).write_text(self.record.model_dump_json(indent=2) + "\n")

    def add(self, kind: Literal["planted", "separation"], sample: str, path: Path) -> None:
        entry = PlantedAuditInput(kind=kind, sample=sample, path=path.relative_to(self.out).as_posix())
        self.record = self.record.model_copy(update={"inputs": [*self.record.inputs, entry]})
        self.save()

    def skip(self, sample: str, step: Step, reason: report.NotRunReason) -> None:
        note = PlantedNotRun(sample=sample, step=step, reason=reason)
        self.record = self.record.model_copy(update={"not_run": [*self.record.not_run, note]})
        self.save()

    def arm(self, edit: str, arm: report.AgentArm) -> None:
        arms = {**self.record.agents, edit: [*self.record.agents.get(edit, []), arm]}
        self.record = self.record.model_copy(update={"agents": arms})
        self.save()


_ASSIGNMENT = TypeAdapter(list[tuple[str, str]])


class _RunOptions(TypedDict):
    which: EditSelection
    selected: Sequence[edit_rows.Edit]
    jobs: int
    seed: int
    batch_size: int
    lean_options: Sequence[str]
    proof_jobs: int
    heartbeats: int
    random_arm: bool
    strong_steps: bool


class _ProjectPlan(_Model):
    config: AuditConfig
    edit_ids: tuple[str, ...]
    separation_imports: list[str]
    against: statement_separate.Against


@dataclass(frozen=True)
class PlantedPlan:
    project: Project
    config: AuditConfig
    recipe: edit_rows.Recipe
    rows: tuple[edit_rows.Edit, ...]
    reference: bindings.Reference
    oracle: bytes
    files: dict[Path, bytes]
    provenance: ProjectRecord
    declaration: Declaration
    replay: _ProjectPlan

    def listing(self) -> ListedTarget:
        """Describe the very edits the project run would execute, including controls."""
        cfg = self.config.planted
        assert cfg is not None
        return ListedTarget(
            sample=self.recipe.name, upstream=self.project.label, reference=str(self.reference.oracle),
            control=str(cfg.control) if cfg.control is not None else None, lean_options=list(cfg.lean_options),
            binding=self.reference.key(),
            edits=[ListedEdit(id=e.id, source=e.source, label=report.edit_label(e.source, e.judged),
                              sed=e.prog, declaration=e.declaration, guard=e.guard) for e in self.rows])


def plan(project: Project, cfg: AuditConfig) -> PlantedPlan:
    """Resolve and check the recipe, control, reference and build before touching OUT."""
    table = cfg.planted
    if table is None:
        raise ConfigError("the planted audit requires [planted]")
    if cfg.audit.guarded_edits:
        raise ConfigError("[audit].guarded_edits cannot be used with [planted]; use planted.selection instead")
    if cfg.audit.guard_planner:
        raise ConfigError("[audit].guard_planner is for a reference's statement readings, not a planted audit")
    if cfg.audit.tier != "full" or not {"definitions", "statement"}.intersection(cfg.audit.steps):
        raise ConfigError("[planted] requires the full tier and at least one of definitions or statement")
    path, oracle = table.sample.resolve(), table.reference.resolve()
    files: dict[Path, bytes] = {}
    with audit_plan.scratch(project) as tmp:
        work = Path(tmp)

        def snapshot(source: Path, relative: Path) -> Path:
            data = source.read_bytes()
            files[relative] = data
            dest = work / relative
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(data)
            return dest

        recipe_dir = _RECIPE
        try:
            saved = snapshot(path, recipe_dir / path.name)
            generated = Path("generated") / f"{path.stem}.toml"
            guarded = Path("generated/guarded") / generated.name
            if table.selection in ("all", "generated", "folded"):
                snapshot(path.parent / generated, recipe_dir / generated)
            if table.selection in ("guarded", "folded") and (path.parent / guarded).is_file():
                snapshot(path.parent / guarded, recipe_dir / guarded)
            spec = edit_rows.recipe(saved)
            rows = edit_rows.edits_of(spec, table.selection)
            edit_rows.validate_edit_ids(rows)
        except (OSError, ValueError, manifest.Bad) as exc:
            raise ConfigError(f"{path}: {exc}") from exc
        spec = spec.model_copy(update={"path": path})
        if table.control is not None:
            try:
                control = snapshot(table.control, _CONTROL)
                rows.extend(statement_separate.control_edits(control, spec.name))
                edit_rows.validate_edit_ids(rows)
            except (OSError, ValueError, manifest.Bad) as exc:
                raise ConfigError(f"{table.control}: {exc}") from exc
        for source in spec.chain:
            if not edit_rows.package_source(project, source).is_file():
                raise ConfigError(f"{path}: missing project source {source}")
        if any(row.prog for row in rows):
            source_data = edit_rows.package_source(project, spec.chain[0]).read_bytes()
            copy = work / "edit-preflight.lean"
            for row in rows:
                if row.prog:
                    copy.write_bytes(source_data)
                    try:
                        edit_rows.sed(row.prog, copy)
                    except subprocess.CalledProcessError as exc:
                        raise ConfigError(f"{path}: invalid sandboxed sed program for edit {row.id}") from exc
        try:
            data = oracle.read_bytes()
            ts = targets.oracle(oracle, text=data.decode(), upstream=project.label)
            if not ts.targets:
                raise ValueError("reference declares no agreement claims")
        except (OSError, ValueError, manifest.Bad) as exc:
            raise ConfigError(f"{oracle}: {exc}") from exc

        solution, theorem = spec.solution_module, spec.solution_declaration
        declarations = discover(project.root, project.label, cfg.subjects.comparator,
                                (f"{solution}:{theorem}",), ())
        matching = [d for d in declarations if (d.solution_module, d.theorem) == (solution, theorem)]
        declaration = next((d for d in matching if d.comparator_configs), matching[-1])
        solution_only = declaration.model_copy(update={"challenge_modules": ()})
        lean = Lean(project, work / "cache")
        # Comparator challenges are needed only when the separation rewrites its reference imports.
        require_built(lean, work / "builds", audit_plan.target_modules([solution_only]))
        baseline = audit_plan._capture(project, [solution], work)
        proof = edit_rows.ProofCheck(lean, project, solution, spec.chain, work, table.lean_options)
        mutated = [file.removesuffix(".lean").replace("/", ".") for file in spec.chain]
        if "definitions" in cfg.audit.steps and not (set(ts.imports) & set(mutated)):
            raise ConfigError(
                f"{oracle}: definitions step requires the reference to import a mutated chain module "
                f"({', '.join(mutated)}), got {ts.imports}")
        chain = [file.removesuffix(".lean").replace("/", ".") for file in (*proof.chain, *proof.files)]
        against: statement_separate.Against = "recompiled-modules"
        separation_imports = ts.imports
        if "statement" in cfg.audit.steps and not statement_separate.reads_mutant(ts.imports, chain, solution):
            against = "solution"
            try:
                separation_imports = statement_separate.against_solution(ts.imports, declaration.challenge_modules,
                                                                          solution)
            except ValueError as exc:
                raise ConfigError(f"{oracle}: {exc}") from exc
        imports = [module for module in dict.fromkeys([*chain, *ts.imports, *separation_imports]) if module != solution]
        if imports:
            require_imports_built(lean, work / "imports", imports)
        modules = [solution, *imports]
        before = audit_plan._capture(project, modules, work)
        audit_plan._same_build(baseline, before, [solution])
        selected = classify(lean, work / "proof", [solution_only])[0]
        if selected.kind != "proved":
            raise ConfigError(f"{path}: {solution}:{theorem} is not proved")
        ref = bindings.Reference(upstream=project.label, solution_module=solution, theorem=theorem, oracle=oracle)
        saved_refs = audit_plan.write_references(work, [ref], {oracle: data})
        files.update(audit_plan.dispatch_references(work, project, [declaration], saved_refs, planted=True))
        if separation_imports != ts.imports:
            ts.imports = separation_imports
            try:
                dispatch.read_shapes(ts, lean, work / "separation-shape", None, [theorem])
            except dispatch.ReferenceContentError as exc:
                raise ConfigError(f"{oracle}: reference does not elaborate with separation imports: {exc}") from exc
        after = audit_plan._capture(project, modules, work)
        audit_plan._same_build(before, after, modules)
    replay = _ProjectPlan(config=cfg, edit_ids=tuple(row.id for row in rows),
                          separation_imports=separation_imports, against=against)
    return PlantedPlan(project, cfg, spec, tuple(rows), ref, data, files, before, declaration, replay)


def _project_record(out: Path) -> audit_project.ProjectAuditRecord:
    return audit_project.ProjectAuditRecord.model_validate_json(
        audit_project._inside(out, audit_project.PROJECT_FILE).read_bytes())


def _planted_record(out: Path) -> PlantedAuditRecord:
    return PlantedAuditRecord.model_validate_json(audit_project._inside(out, report.PLANTED_AUDIT_FILE).read_bytes())


def exit_status(out: Path) -> int:
    """The planted command treats a changed build or a failed identity row as status 2, and a subject whose audit
    did not complete as 1; `audit.summary.summarize` gives `refuto result` the same codes."""
    out = out.resolve()
    state = _project_record(out)
    if state.changed or not _planted_record(out).identity_clean:
        return 2
    return int(any(subject.status != "audited" for subject in state.subjects))


def run_project(project: Project, cfg: AuditConfig, out: Path, controls: Controls, *, info: runinfo.RunInfo,
                prepared: PlantedPlan | None = None, config_bytes: bytes | None = None,
                on_planted_run_start: Callable[[Path], None] | None = None) -> report.Report:
    """Run one validated planted recipe on a prebuilt project.

    `on_planted_run_start` is called once with OUT, after its inputs and run-info.json are written and before any
    search. An exception it raises propagates and aborts the run before project.json is written."""
    out = audit_project.validate_out(project.root, out)
    planned = plan(project, cfg) if prepared is None else prepared
    if (project, cfg) != (planned.project, planned.config):
        raise ProjectError("the prepared planted plan does not match this project and config")
    table = cfg.planted
    assert table is not None
    search = cfg.search
    budget = loop.Budget(controls.seconds, controls.iterations, search.stall_after)
    recipe = planned.recipe
    sample = recipe.name
    ref = planned.reference
    steps = [s for s in report.STEPS if s in cfg.audit.steps]
    identity = report.PlantedBinding(
        sample=sample, recipe=str(recipe.path),
        binding=report.AuditBinding(upstream=ref.upstream, solution_module=ref.solution_module, theorem=ref.theorem),
        programs={row.id: (row.source, row.prog) for row in planned.rows})
    out.mkdir(parents=True, exist_ok=False)
    saved, = audit_plan.write_references(out, [ref], {ref.oracle: planned.oracle})
    oracle = out / saved.oracle
    for relative, source in planned.files.items():
        file = out / relative
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_bytes(source)
    state = audit_project.ProjectAuditRecord(
        config=audit_project.CONFIG_FILE if config_bytes is not None else report.PLANTED_PLAN_FILE,
        project=planned.provenance, label=project.label,
        subjects=[audit_project.SubjectEntry(number=1, theorem=ref.theorem, kind="proved", run=".", status="queued")])
    if config_bytes is not None:
        (out / audit_project.CONFIG_FILE).write_bytes(config_bytes)
    (out / report.PLANTED_PLAN_FILE).write_text(planned.replay.model_dump_json(indent=2) + "\n")
    runinfo.write(out, info)
    if on_planted_run_start is not None:
        on_planted_run_start(out)
    audit_project.write_record(out, state)
    audit = _Record(out, recipe.path, steps, table.guided, table.selection)
    audit.record = audit.record.model_copy(update={"bindings": [identity], "search": cfg.audit.search})
    for step in ("definitions", "statement"):
        if step not in steps:
            audit.skip(sample, step, "not-requested")
    audit.save()

    def changes() -> list[str]:
        with audit_plan.scratch(project) as tmp:
            return audit_project.build_changes(planned.provenance, project.label, Path(tmp)).changed

    changed = changes() if prepared is not None else []

    def execute() -> None:
        parameters: dict[str, runinfo.ParameterValue] = {
            **info.parameters, "sample": sample, "oracle": str(saved.oracle), "seed": controls.seed,
            "edits": table.selection, "lean_option": list(table.lean_options),
            "control": str(table.control) if table.control is not None else None}
        step_info = info.model_copy(update={"parameters": parameters})
        execution = _RunOptions(which=table.selection, selected=planned.rows, jobs=controls.jobs, seed=controls.seed,
                                batch_size=search.batch, lean_options=table.lean_options, proof_jobs=controls.proof_jobs,
                                heartbeats=search.heartbeats, random_arm=search.random_arm,
                                strong_steps=search.strong_steps)
        if "definitions" in steps:
            definitions = out / "definitions" / sample
            ts = targets.oracle(oracle, upstream=project.label)
            search_info = step_info.model_copy(update={"config": _search_config(ts, search)})
            runinfo.write(definitions, search_info)
            (definitions / planted_runs.PLANTED_BINDING_FILE).write_text(identity.model_dump_json(indent=2) + "\n")
            agents = (_edit_agents(project, ts, out, definitions, audit, cfg=cfg, controls=controls,
                                   solution_module=ref.solution_module) if cfg.audit.search == "agent" else None)
            clean = planted.run(recipe, project, oracle, definitions, budget, proof_survival=True,
                                guided=table.guided, info=search_info, agents=agents, **execution) == 0
            audit.record = audit.record.model_copy(update={"identity_clean": clean})
            audit.add("planted", sample, definitions)
        if "statement" in steps:
            separate = out / "statement" / "separate" / sample
            survivors = survivor_agents(project, cfg, controls) if cfg.audit.search == "agent" else None
            _, status = statement_separate.run(recipe, project, oracle, separate, budget,
                                               declaration=planned.declaration, info=step_info,
                                               oracle_record=saved.oracle, agents=survivors, **execution)
            audit.record = audit.record.model_copy(update={"identity_clean": status == 0 and audit.record.identity_clean})
            audit.add("separation", sample, separate / "separation.json")

    [entry] = state.subjects
    if not changed:
        try:
            execute()
        except Exception:
            changed = changes()
            failed = entry.model_copy(update={"status": "error"})
            audit_project.write_record(out, state.model_copy(update={"subjects": [failed], "changed": changed}))
            if not changed:
                raise
            (out / "planted-error.log").write_text(traceback.format_exc())
            state = state.model_copy(update={"subjects": [failed]})
        else:
            state = state.model_copy(update={"subjects": [entry.model_copy(update={"status": "audited"})]})
    audit_project.write_record(out, state.model_copy(update={"changed": changed or changes()}))
    result = report.build(out / audit_project.REFERENCES_FILE, out / audit_project.SHAPES_FILE,
                          planted=[out], bindings_only=[ref.key()])
    if any(item.kind == "planted" for item in audit.record.inputs):
        detections = {edit.edit: [(hit.target, Path(hit.certificate.path).stem)
                                 for search in edit.searches for hit in search.detections]
                      for edit in result.edits if edit.searches}
        audit.record = audit.record.model_copy(update={"definition_witnesses": detections})
        audit.save()
    (out / "report.json").write_text(result.model_dump_json(indent=2) + "\n")
    return result


def _edit_agents(project: Project, ts: targets.TargetSet, out: Path, definitions: Path, audit: _Record, *,
                 cfg: AuditConfig, controls: Controls, solution_module: str) -> planted.EditAgents:
    """Run each arm of `cfg`, in order, on the refute goals of one edit: the reference's claims on its search
    overlay. Then each arm tries to prove the claims none refuted, which does not change the edit's status. An arm
    never sees the edit's proof overlay and may not import the solution module."""
    def run(edit: str, overlay: Path) -> list[str] | None:
        step_dir = (definitions / "edits" / edit).relative_to(out)
        certified: list[str] = []
        refuting: list[report.AgentArm] = []
        for agent in cfg.agents:
            arm = agent_arm(project, ts, out, step_dir, "definitions", agent, controls=controls, overlay=overlay,
                            forbidden_modules=(solution_module,))
            audit.arm(edit, arm)
            certified.extend(arm.certified)
            refuting.append(arm)
        prove_unrefuted(project, ts, Lean(project, out / step_dir / "prove" / "cache"), out, step_dir, refuting,
                        partial(audit.arm, edit), cfg=cfg, controls=controls, overlay=overlay,
                        forbidden_modules=(solution_module,))
        return list(dict.fromkeys(certified)) if arms_worked(out, refuting) else None
    return run


def _search_config(ts: targets.TargetSet, settings: SearchTable) -> str:
    return loop.search_config(ts, settings.heartbeats, settings.random_arm, settings.strong_steps)


_RECIPE: Path = Path("recipe")  # the saved recipe and its generated edits, in OUT
_CONTROL: Path = Path("control.toml")


def _saved_edits(out: Path, table: PlantedTable) -> list[edit_rows.Edit]:
    """The edits the audit planned, read from the recipe and control saved in OUT."""
    spec = edit_rows.recipe(audit_project._inside(out, _RECIPE / table.sample.name))
    rows = edit_rows.edits_of(spec, table.selection)
    if table.control is not None:
        rows.extend(statement_separate.control_edits(audit_project._inside(out, _CONTROL), spec.name))
    edit_rows.validate_edit_ids(rows)
    return rows


class _EditNotRebuilt(ValueError):
    """An edit the audit compiled does not compile again."""


@dataclass
class _Overlays:
    """The edits of a planted audit compiled again from its saved recipe and the project's sources.

    The build output under `edits/<id>/overlay` is as anyone left it, and a changed `.olean` there could make a
    claim false, so a replay gives Lean these overlays instead. Each is compiled once, when first asked for."""

    project: Project
    lean: Lean
    recipe: edit_rows.Recipe
    edits: dict[str, edit_rows.Edit]
    options: Sequence[str]
    jobs: int
    work: Path
    proof: edit_rows.ProofCheck | None = None

    def _proof(self) -> edit_rows.ProofCheck:
        if self.proof is None:
            self.proof = edit_rows.ProofCheck(self.lean, self.project, self.recipe.solution_module, self.recipe.chain,
                                              self.work, self.options, self.jobs)
        return self.proof

    def empty(self) -> Path:
        """An overlay without modules."""
        overlay = self.work / "empty"
        overlay.mkdir(exist_ok=True)
        return overlay

    def definitions(self, id: str) -> Path:
        """The overlay the definitions step searched: the edited chain, without the published proof."""
        base = self.work / "edits" / id
        src, overlay = base / "src", base / "overlay"
        if base.is_dir():
            return overlay
        proof, edit = self._proof(), self.edits[id]
        overlay.mkdir(parents=True)
        for file in dict.fromkeys([*proof.chain, *proof.files]):
            destination = src / edit_rows.relative_file(file)
            destination.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(edit_rows.package_source(self.project, proof.source(file)), destination)
        if edit.prog:
            edit_rows.sed(edit.prog, src / proof.chain[0])
        proof.prepare(overlay)
        for file in proof.chain:
            if not proof.compile(src, file, overlay, base):
                raise _EditNotRebuilt(f"edit {id}: {file} no longer compiles")
        return overlay

    def separation(self, id: str) -> Path:
        """The overlay the separation searched: the edited chain and the published proof compiled over it."""
        base = self.work / "edits" / id
        overlay = base / "proof-overlay"
        if overlay.is_dir():
            return overlay
        shutil.copytree(self.definitions(id), overlay)
        proved = self._proof().check(self.edits[id], base / "src", overlay, base)
        if proved != "yes":
            raise _EditNotRebuilt(f"edit {id}: the published proof no longer compiles: {proved}")
        return overlay


def replay(out: Path, jobs: int) -> audit_replay.ReplayOutcome:
    """Refuse changed project builds, then replay the planted and separation witnesses."""
    return audit_replay.replay(out, jobs, witnesses=_replay_witnesses, search=_planted_record(out.resolve()).search)


def _replay_witnesses(out: Path, project: Project, lean: Lean, jobs: int,
                      state: audit_project.ProjectAuditRecord) -> list[audit_replay.ReplayFailure]:
    audit = _planted_record(out)
    if len(audit.bindings) != 1 or len(state.subjects) != 1:
        return [audit_replay.ReplayFailure(subject=None, step=None, reason=(
            f"a planted audit records one binding and one subject, not {len(audit.bindings)} and "
            f"{len(state.subjects)}"))]
    [origin], [entry] = audit.bindings, state.subjects
    binding = origin.binding
    sample = origin.sample
    failures: list[audit_replay.ReplayFailure] = []

    def fail(reason: str, step: str | None = None) -> list[audit_replay.ReplayFailure]:
        """The failures so far and this one, to return when a mismatch stops the replay."""
        return [*failures, audit_replay.ReplayFailure(subject=sample, step=step, reason=reason)]
    if (binding.upstream, binding.theorem, "audited") != (project.label, entry.theorem, entry.status):
        return fail(f"the binding {binding.upstream}:{binding.theorem} is not the {entry.status} subject "
                    f"{project.label}:{entry.theorem}")
    stored = _ProjectPlan.model_validate_json(audit_project._inside(out, report.PLANTED_PLAN_FILE).read_bytes())
    cfg = stored.config
    if (cfg.planted is None or (audit.edits, audit.guided) != (cfg.planted.selection, cfg.planted.guided)
            or audit.steps != [step for step in report.STEPS if step in cfg.audit.steps]
            or audit.search != cfg.audit.search):
        return fail(f"{report.PLANTED_AUDIT_FILE} records edits, guidance, steps or search mode other than the "
                    f"planned config")
    if audit.agents and (audit.search != "agent" or "definitions" not in audit.steps):
        return fail(f"{report.PLANTED_AUDIT_FILE} records agent arms outside an agent-mode definitions step")
    refs, _ = audit_project._inputs(out)
    ref = refs.get(binding.key())
    if ref is None or len(refs) != 1:
        return fail(f"{audit_project.REFERENCES_FILE} does not hold exactly the binding's reference")
    try:
        edits = _saved_edits(out, cfg.planted)
    except (OSError, ValueError, manifest.Bad) as exc:
        return fail(f"the saved recipe does not read: {exc}")
    if (tuple(e.id for e in edits) != stored.edit_ids
            or {e.id: (e.source, e.prog) for e in edits} != origin.programs):
        return fail("the saved recipe does not give the planned edits")
    recipe = edit_rows.recipe(out / _RECIPE / cfg.planted.sample.name)
    if (recipe.solution_module, recipe.solution_declaration) != (binding.solution_module, binding.theorem):
        return fail(f"the saved recipe is of {recipe.solution_module}:{recipe.solution_declaration}, not of "
                    f"{binding.solution_module}:{binding.theorem}")
    with tempfile.TemporaryDirectory(prefix="refuto-replay-overlays-", dir=out) as tmp:
        overlays = _Overlays(project=project, lean=lean, recipe=recipe, edits={e.id: e for e in edits},
                             options=cfg.planted.lean_options, jobs=jobs, work=Path(tmp))
        try:
            return _replay_inputs(out, project, lean, jobs, audit, stored, ref, overlays, failures)
        except _EditNotRebuilt as exc:
            return fail(str(exc))


def _replay_inputs(out: Path, project: Project, lean: Lean, jobs: int, audit: PlantedAuditRecord,
                   stored: _ProjectPlan, ref: bindings.Reference, overlays: _Overlays,
                   failures: list[audit_replay.ReplayFailure]) -> list[audit_replay.ReplayFailure]:
    """Replay the definitions and separation runs of a planted audit whose plan and binding match, adding to
    `failures`. Lean reads the edits from `overlays`, never from the run."""
    [origin] = audit.bindings
    binding, sample, cfg = origin.binding, origin.sample, stored.config

    def fail(reason: str, step: str | None = None) -> list[audit_replay.ReplayFailure]:
        """The failures so far and this one, to return when a mismatch stops the replay."""
        return [*failures, audit_replay.ReplayFailure(subject=sample, step=step, reason=reason)]
    paths = {
        "planted": Path("definitions") / origin.sample,
        "separation": Path("statement/separate") / origin.sample / "separation.json"}
    expected = (["planted"] if "definitions" in audit.steps else []) + (
        ["separation"] if "statement" in audit.steps else [])
    if [item.kind for item in audit.inputs] != expected:
        return fail(f"the recorded inputs {[item.kind for item in audit.inputs]} are not the expected {expected}")
    for item in audit.inputs:
        if item.sample != origin.sample or Path(item.path) != paths[item.kind]:
            return fail(f"the {item.kind} input {item.sample} at {item.path} is not {paths[item.kind]}")
        location = audit_project._inside(out, item.path)
        ts = targets.oracle(ref.oracle, upstream=project.label)
        if item.kind == "planted":
            step = "definitions"
            run_sample, oracle, _ = planted_runs.run_sample(location)
            if run_sample != origin.sample or audit_project._inside(out, oracle) != ref.oracle:
                return fail(f"the run is of sample {run_sample} with oracle {oracle}, not the binding's", step)
            rows = planted_runs.read_rows(location)
            if tuple(row.id for row in rows) != stored.edit_ids:
                return fail(f"the run's edits {[row.id for row in rows]} are not the planned "
                            f"{list(stored.edit_ids)}", step)
            if set(audit.definition_witnesses) != set(stored.edit_ids):
                return fail(f"{report.PLANTED_AUDIT_FILE} records witnesses for edits "
                            f"{sorted(audit.definition_witnesses)}, not the planned {sorted(stored.edit_ids)}", step)
            config = _search_config(ts, stored.config.search)
            searched = [row.id for row in rows if row.status in ("detected", "undetected", "search-incomplete")]
            if cfg.audit.search == "agent" and list(audit.agents) != searched:
                return fail(f"{report.PLANTED_AUDIT_FILE} records agent arms on the edits {list(audit.agents)}, "
                            f"not on the searchable {searched}", step)
            for row in rows:
                expected_witnesses = set(audit.definition_witnesses[row.id])
                if row.status not in ("detected", "undetected", "search-incomplete"):
                    unexpected = audit_project._inside(out, location / "edits" / row.id / "fuzz" / "summary.json")
                    if expected_witnesses:
                        failures.append(audit_replay.ReplayFailure(subject=sample, step=step, reason=(
                            f"edit {row.id}: {row.status}, but {report.PLANTED_AUDIT_FILE} records witnesses "
                            f"{sorted(expected_witnesses)}")))
                    if unexpected.exists():
                        failures.append(audit_replay.ReplayFailure(subject=sample, step=step, reason=(
                            f"edit {row.id}: {row.status}, but its search left a summary")))
                    continue
                base = location / "edits" / row.id
                if cfg.audit.search == "agent":
                    if expected_witnesses:
                        failures.append(audit_replay.ReplayFailure(subject=sample, step=step, reason=(
                            f"edit {row.id}: {report.PLANTED_AUDIT_FILE} records mechanical witnesses "
                            f"{sorted(expected_witnesses)} in an agent-mode audit")))
                    failures += _replay_edit_arms(out, audit.agents[row.id], cfg, Path(item.path), row, ts,
                                                  project, lean, binding.solution_module, sample,
                                                  overlays.definitions(row.id))
                    continue
                fuzz = audit_project._inside(out, base / "fuzz")
                if row.status == "search-incomplete":
                    log = audit_project._inside(out, fuzz / "summary.json")
                    if not log.is_file():
                        return fail(f"edit {row.id}: search-incomplete, but its search has no summary", step)
                    summary = loop.Summary.model_validate_json(log.read_bytes())
                    if summary.checked != summary.errors + summary.unelaborated:
                        return fail(f"edit {row.id}: search-incomplete, but its search checked "
                                    f"{summary.checked - summary.errors - summary.unelaborated} candidates "
                                    f"that elaborated", step)
                if not (fuzz / "findings.tsv").is_file() or not (fuzz / "recheck.tsv").is_file():
                    return fail(f"edit {row.id}: its search has no findings.tsv or recheck.tsv", step)
                try:
                    hits = loop.confirmed_findings(fuzz)
                except ValueError as exc:
                    return fail(f"edit {row.id}: {exc}", step)
                witnesses = {(hit[0], hit[1]) for hit in hits}
                claims = {target.removeprefix(f"{ts.name}/") for target, _ in witnesses}
                if witnesses != expected_witnesses:
                    return fail(f"edit {row.id}: witnesses {sorted(witnesses)} differ from "
                                f"{report.PLANTED_AUDIT_FILE} {sorted(expected_witnesses)}", step)
                if bool(witnesses) != (row.status == "detected"):
                    return fail(f"edit {row.id}: {row.status} with {len(witnesses)} witnesses", step)
                if claims != set(row.refuted()):
                    return fail(f"edit {row.id}: the witnesses refute {sorted(claims)}, but the row records "
                                f"{sorted(row.refuted())}", step)
                if not witnesses and not any((fuzz / "findings").glob("*.lean")):
                    overlay = overlays.empty()  # nothing is checked in Lean
                else:
                    overlay = overlays.definitions(row.id)
                failures += audit_replay.replay_failures(sample, step, audit_replay.recheck_search(
                    out, fuzz, lean, jobs, ts, config=config, overlay=overlay,
                    expected=witnesses), edit=row.id)
            continue
        step = "statement/separate"
        separated = statement_separate.SeparationReport.model_validate_json(location.read_bytes())
        if (separated.binding != binding.key() or separated.recipe_path != origin.recipe
                or separated.sample != origin.sample or separated.declaration != binding.theorem
                or separated.against != stored.against or audit_project._inside(out, separated.oracle) != ref.oracle):
            return fail("the separation report records a binding, recipe, sample, declaration, comparison or "
                        "oracle other than the planned one", step)
        # The separation stage stops after a failed identity row, otherwise the planned list is exhaustive. Under the
        # `target` gate a refuted target stops only its own search, and a target whose control is only incomplete
        # stops nothing (statement_separate.stops_edits).
        identity = separated.records[0]
        stopped = statement_separate.stops_edits(
            identity, statement_separate.identity_reproduced(location.parent, identity), separated.control_gate)
        planned = ("identity",) if stopped else stored.edit_ids
        if reasons := audit_replay.control_failures(separated, location.parent):
            return fail("; ".join(reasons), step)
        if tuple(row.id for row in separated.records) != planned:
            return fail(f"the separation records edits {[row.id for row in separated.records]}, not "
                        f"{list(planned)}", step)
        if any(row.sed != overlays.edits[row.id].prog for row in separated.records):
            return fail("the separation records edit programs other than the saved recipe's", step)
        ts.imports = stored.separation_imports
        records = separated.records
        if cfg.audit.search == "agent":
            with tempfile.TemporaryDirectory(prefix="refuto-replay-survivors-", dir=out) as work:
                worked_on = [record for record in records if record.status == "survivor" or (
                    record.status == "search-incomplete" and record.agents)]
                for record in worked_on:
                    failures += audit_replay._replay_survivor_arms(
                        out, location.parent, sample, Path(step), separated, record, ts, project, lean, cfg,
                        Path(work), rebuilt=overlays.separation(record.id))
            records = [record for record in records if record not in worked_on]
        elif any(record.agents for record in records):
            return fail("the separation records agent arms outside an agent-mode audit", step)
        failures += _replay_separation(out, location.parent, lean, jobs, ts, binding.theorem,
                                       stored.config.search, records, sample, step, overlays,
                                       statement_separate.gated_out(separated))
    return failures


def _replay_edit_arms(out: Path, arms: Sequence[report.AgentArm], cfg: AuditConfig, run: Path,
                      row: planted_runs.PlantedRow, ts: targets.TargetSet, project: Project, lean: Lean,
                      solution_module: str, sample: str, overlay: Path) -> list[audit_replay.ReplayFailure]:
    """Why the agent arms recorded on one searchable edit of the agent-mode definitions run `run` (relative to
    `out`) of `sample` do not replay.

    Every configured arm, in order, must have worked the edit and pass `audit_replay.check_arm` against
    `overlay`, the edit's definitions compiled again, and the forbidden solution module; the row is `detected`
    exactly when some arm certified a claim, records the claims they certified, and is `search-incomplete` when the arms did not work
    the goals (`arms_worked`). The prove arms must have worked the other claims (`audit_replay.replay_claim_proofs`)."""
    step_dir = run / "edits" / row.id

    def failure(reason: str, step: Path = step_dir) -> list[audit_replay.ReplayFailure]:
        return [audit_replay.ReplayFailure(subject=sample, step=step.as_posix(), reason=reason)]

    names = [agent.name for agent in cfg.agents]
    proving = [arm for arm in arms if arm.direction == "prove"]
    arms = [arm for arm in arms if arm.direction != "prove"]
    if [(arm.name, arm.step) for arm in arms] != [(name, "definitions") for name in names]:
        return failure(f"the agent arms {[(arm.name, arm.step) for arm in arms]} are not the configured "
                       f"definitions arms {names}")
    certified = {target for arm in arms for target in arm.certified}
    claims = {target.removeprefix(f"{ts.name}/") for target in certified}
    status = "detected" if certified else "undetected" if arms_worked(out, arms) else "search-incomplete"
    if row.status != status or claims != set(row.refuted()):
        return failure(f"edit {row.id}: {row.status} refuting {sorted(row.refuted())}, but the arms certified "
                       f"{sorted(certified)}")
    failures: list[audit_replay.ReplayFailure] = []
    recorded = audit_project._inside(out, step_dir / "overlay")
    with tempfile.TemporaryDirectory(prefix="refuto-replay-arms-", dir=out) as work:
        for agent, arm in zip(cfg.agents, arms, strict=True):
            reason = audit_replay.check_arm(
                out, out, step_dir, agent, arm, ts, project, Path(work),
                overlay=overlay, recorded_overlay=recorded, forbidden_modules=(solution_module,))
            if reason is not None:
                failures += failure(reason, step_dir / f"agent-{arm.name}")
        failures += audit_replay.replay_claim_proofs(
            out, out, sample, step_dir, arms, proving, ts, cfg, project, lean, Path(work),
            overlay=overlay, recorded_overlay=recorded, forbidden_modules=(solution_module,))
    return failures


def _replay_separation(out: Path, run: Path, lean: Lean, jobs: int, ts: targets.TargetSet, theorem: str,
                       settings: SearchTable, rows: list[statement_separate.EditRecord], sample: str, step: str,
                       overlays: _Overlays, gated_out: frozenset[str] = frozenset()) -> list[audit_replay.ReplayFailure]:
    """Why the mechanical searches of the separation rows `rows` do not replay. Every edit after the identity row
    searched the rebuilt targets, read at the edit compiled again (`overlays`), without the `gated_out` ones (statement_separate.gated_out)."""
    failures: list[audit_replay.ReplayFailure] = []

    def failure(edit: str, reason: str) -> audit_replay.ReplayFailure:
        return audit_replay.ReplayFailure(subject=sample, step=step, reason=f"edit {edit}: {reason}")

    def fail(edit: str, reason: str) -> list[audit_replay.ReplayFailure]:
        """The failures so far and this one, to return when a mismatch stops the replay."""
        return [*failures, failure(edit, reason)]

    for row in rows:
        if row.reused is not None:
            return fail(row.id, f"reuses the search of {row.reused}, which a planted audit does not")
        base = run / "edits" / row.id
        fuzz = audit_project._inside(out, base / "fuzz")
        if row.summary is None:
            if row.agents:
                failures.append(failure(row.id, f"records agent arms at an edit with status {row.status}"))
            if row.separations:
                failures.append(failure(row.id, "records separations without a search"))
            if (fuzz / "summary.json").exists():
                failures.append(failure(row.id, "records no search summary, but its search left one"))
            continue
        overlay = overlays.separation(row.id)
        selected = replace(ts, targets=ts.targets.copy(), blocks=ts.blocks.copy())
        try:
            with tempfile.TemporaryDirectory(prefix="refuto-replay-shape-", dir=out) as work:
                records, _ = dispatch.read_shapes(selected, lean, Path(work), overlay, [theorem])
        except dispatch.ReferenceContentError as exc:
            return fail(row.id, f"the edited reference does not give its shapes: {exc}")
        targets.add_readings(selected, dispatch.statement_of(records, selected, theorem))
        if row.id != "identity":
            statement_separate.without_targets(selected, gated_out)
        constants = {t.id: t.const for t in selected.targets}
        config = _search_config(selected, settings)
        if set(row.search_targets or []) != constants.keys() or not set(row.searched) <= constants.keys():
            return fail(row.id, f"the recorded search targets {sorted(row.search_targets or [])} and searched "
                                f"{sorted(row.searched)} are not the rebuilt {sorted(constants)}")
        if row.search_config != config:
            return fail(row.id, "the recorded search configuration differs from the rebuilt one")
        if row.summary != loop.Summary.model_validate_json(
                audit_project._inside(out, fuzz / "summary.json").read_bytes()):
            return fail(row.id, "the recorded search summary differs from the search's summary.json")
        witnesses = set()
        for hit in row.separations:
            if hit.key is None or hit.assignment is None or hit.by is not None:
                return fail(row.id, f"records the agent certificate {hit.certificate} beside a mechanical search")
            try:
                assignment = _ASSIGNMENT.validate_json(hit.assignment)
            except ValueError as exc:
                return fail(row.id, f"separation {hit.key} records a malformed assignment: {exc}")
            if hit.claim not in constants:
                return fail(row.id, f"separation {hit.key} refutes {hit.claim}, which is not a rebuilt target")
            if hit.certificate != f"edits/{row.id}/fuzz/findings/{hit.key}.lean":
                return fail(row.id, f"separation {hit.key} records the certificate {hit.certificate}")
            if (rebuilt := candidate_key(config, constants[hit.claim], assignment)) != hit.key:
                return fail(row.id, f"separation {hit.key} does not match its candidate, whose key is {rebuilt}")
            witnesses.add((hit.claim, hit.key))
        if len(witnesses) != len(row.separations):
            return fail(row.id, "records a separation twice")
        failures += audit_replay.replay_failures(sample, step, audit_replay.recheck_search(
            out, fuzz, lean, jobs, selected, config=config, overlay=overlay, expected=witnesses), edit=row.id)
    return failures
