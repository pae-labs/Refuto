"""Supervise an audit of a prebuilt Lake project that audit/plan.py planned; audit/replay.py replays it."""
from __future__ import annotations

import asyncio
import dataclasses
import functools
import hashlib
import json
import sys
import traceback
from collections.abc import Callable, Collection, Sequence
from pathlib import Path
from typing import Literal, TextIO

from pydantic import Field

from ..checks import dispatch, reference, statement_prove, statement_refute  # noqa: F401 (tests patch imports here)
from ..checks.subjects import Subject, SubjectError, SubjectKind
from ..kernel import runinfo
from ..kernel.project import (MANIFEST, ArtifactBuild, Project, ProjectError, ProjectRecord, changed, open_artifacts,
                              open_project, record)
from ..kernel.proof_view import BuildUnavailable, ProofView
from ..kernel.supplemental_build import SUPPLEMENT, link_view, register_run
from ..release import bindings
from ..release.published import Declaration
from . import campaign, report, subject
from .config import AuditConfig, ConfigError, EditsTable
from .plan import (REFERENCES_FILE, SHAPES_FILE, _SHAPES, AuditPlan, _key, _missing_input, _uses_binding_audit, plan,
                   scratch, write_references)
from .report import _Model
from .subject import Controls, ProofInputs

PROJECT_FILE: str = "project.json"
CONFIG_FILE: str = "config.toml"
_PLAN_FILE: str = "plan.json"
REQUEST_FILE: str = "request.json"
SUPPLEMENT_DIR: str = SUPPLEMENT  # the run's copy of its supplemental build (--compile-stale)
_OPEN_FILE: str = "open.json"
SHARED_GOALS_DIR: str = "shared-goals"  # the step 1 agent sessions the subjects share (agent_stage.SharedGoals)

# `cancelled`: the run was interrupted (Ctrl-C) before the subject finished; `queued` after the run has ended means
# the supervisor stopped before it reached the subject. Both leave the subject unchecked.
type SubjectStatus = Literal["queued", "audited", "error", "cancelled"]


class SubjectEntry(_Model):
    number: int
    theorem: str
    kind: SubjectKind
    run: str
    status: SubjectStatus


def _none_changed(modules: list[str]) -> bool:
    return not modules


class ProjectAuditRecord(_Model):
    config: str | None = CONFIG_FILE  # None: the run was planned from flags or Python (`request.json`), not TOML
    project: ProjectRecord
    subjects: list[SubjectEntry]
    label: str
    changed: list[str] = Field(default_factory=list, exclude_if=_none_changed)




class _WorkerPlan(_Model):
    config: AuditConfig  # external paths have been resolved; recipes now refer to OUT-relative snapshots
    subjects: list[Subject]
    declarations: tuple[Declaration, ...]
    controls: Controls
    info: runinfo.RunInfo
    mathlib: bool
    # Older plans always imported both modules. Replay must rebuild the same proof text.
    tactic_imports: tuple[str, ...] = statement_prove.TACTIC_IMPORTS


def validate_out(directory: Path, out: Path) -> Path:
    """Validate a fresh destination without creating anything (also for planted audits)."""
    root, resolved = directory.resolve(), out.resolve()
    if resolved.is_relative_to(root):
        raise ProjectError(f"{out}: output is inside the project {root}")
    if out.exists() or out.is_symlink() or resolved.exists():
        raise ProjectError(f"{out}: use a fresh output directory")
    return resolved



def write_record(out: Path, result: ProjectAuditRecord) -> None:
    """Only the supervisor publishes statuses; replace so workers can read a whole record."""
    path = out / PROJECT_FILE
    staging = path.with_suffix(".tmp")
    staging.write_text(result.model_dump_json(indent=2) + "\n")
    staging.replace(path)


def _reopen(provenance: ProjectRecord, label: str) -> Project:
    """The recorded build, opened again as it was planned: a Lake project, or an artifact build."""
    if provenance.import_dirs is None and provenance.supplement is None:
        return open_project(Path(provenance.path), label)
    if provenance.import_dirs is None:
        return open_project(Path(provenance.path), label, supplement=provenance.supplement)
    return open_artifacts([Path(path) for path in provenance.import_dirs], provenance.toolchain, label)


@dataclasses.dataclass(frozen=True)
class BuildCheck:
    """The recorded build reopened and remeasured (`build_changes`)."""

    project: Project | None  # None: the recorded build cannot be opened
    changed: list[str]  # the recorded modules whose closure it does not reproduce; every one when it is not comparable
    reason: str = ""  # why, naming the modules and inputs; empty when nothing changed

    def message(self) -> str:
        return f"the project build changed: {self.reason}"


def _named(modules: Sequence[str], shown: int = 5) -> str:
    names = sorted(modules)
    more = f" and {len(names) - shown} more" if len(names) > shown else ""
    return f"{', '.join(names[:shown])}{more}"


def _provenance_moved(before: ProjectRecord, after: ProjectRecord) -> str | None:
    """What differs between two records of a build apart from its closures: where it is, its Lean toolchain, its Lake
    manifest."""
    if after.path != before.path:
        return f"the build is at {after.path}, not at the recorded {before.path}"
    if after.toolchain != before.toolchain:
        return f"the toolchain is {after.toolchain}, not the recorded {before.toolchain}"
    if after.manifest_sha256 != before.manifest_sha256:
        return f"{Path(after.path) / MANIFEST} is not the recorded one"
    return None


def build_changes(before: ProjectRecord, label: str, cache: Path) -> BuildCheck:
    """Reopen and remeasure the recorded build instead of trusting the original runner or its cache. Its location and
    toolchain are compared first, so a build that moved is refused before any closure is measured; its manifest is
    read with the closures. If measuring them together fails, `_diagnose` names what could not be read. The build's
    Git state is not compared, so it is not measured again: an audit runs the sandboxed Git provenance once, when
    it is planned."""
    every = sorted(before.closures)
    try:
        project = _reopen(before, label)
    except ProjectError as error:
        return BuildCheck(None, every, f"the recorded build cannot be opened: {error}")
    # The build's location and toolchain need no measurement: a build that moved is refused before it.
    if str(project.root) != before.path or project.toolchain != before.toolchain:
        return BuildCheck(project, every, f"the build is {project.toolchain} at {project.root}, "
                                          f"not the recorded {before.toolchain} at {before.path}")
    try:
        after = record(project, list(before.closures), cache, git=False)
    except (FileNotFoundError, NotADirectoryError, BuildUnavailable) as error:
        if isinstance(error, OSError) and not _missing_input(project, error):
            raise
        return _diagnose(before, project, cache, error)
    if (moved := _provenance_moved(before, after)) is not None:
        return BuildCheck(project, every, moved)
    modules = changed(before, after)
    reason = f"the compiled import closure differs from the recorded one: {_named(modules)}" if modules else ""
    return BuildCheck(project, modules, reason)


def _diagnose(before: ProjectRecord, project: Project, cache: Path,
              error: FileNotFoundError | NotADirectoryError | BuildUnavailable) -> BuildCheck:
    """Measure the closures again, each on its own, after measuring them together failed with `error`: one more
    measurement of the project, not one per closure. A closure that cannot be read is named with its input; one
    that differs, as changed. If the second measurement reads every closure as recorded, the first failure was
    transient and the build is the recorded one."""
    every = sorted(before.closures)
    try:
        identities, unreadable = ProofView.measure_each(project, cache / "views", every)
    except (FileNotFoundError, NotADirectoryError, BuildUnavailable) as again:
        if isinstance(again, OSError) and not _missing_input(project, again):
            raise
        return BuildCheck(project, every, f"the build cannot be measured: {again}")
    by_reason: dict[str, list[str]] = {}
    if before.manifest_sha256 is not None:
        manifest = project.root / MANIFEST
        digest = hashlib.sha256(manifest.read_bytes()).hexdigest() if manifest.is_file() else None
        if digest != before.manifest_sha256:
            return BuildCheck(project, every, f"{manifest} is not the recorded one")
    for module, why in unreadable.items():
        by_reason.setdefault(f"cannot read the closure: {why}", []).append(module)
    differs = [module for module, identity in identities.items() if identity != before.closures[module]]
    if differs:
        by_reason["the compiled import closure differs from the recorded one"] = differs
    if not by_reason:
        return BuildCheck(project, [])
    modules = sorted(module for group in by_reason.values() for module in group)
    reason = "; ".join(f"{why}: {_named(group)}" for why, group in by_reason.items())
    return BuildCheck(project, modules, f"{reason} (measuring every closure together first failed: {error})")


def _inside(out: Path, path: Path | str) -> Path:
    result = (out / path).resolve()
    if not result.is_relative_to(out):
        raise ValueError(f"{path}: path is outside {out}")
    return result


def _snapshot(out: Path, planned: AuditPlan) -> None:
    if planned.config_bytes is not None:
        (out / CONFIG_FILE).write_bytes(planned.config_bytes)
    write_references(out, planned.references, planned.oracle_bytes)
    for relative, source in (*planned.recipe_files.items(), *planned.dispatch_files.items()):
        path = out / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(source)


type _References = dict[tuple[str, str, str], bindings.Reference]
type _Shapes = dict[Path, list[dispatch.ClaimRecord]]


def _inputs(out: Path) -> tuple[_References, _Shapes]:
    refs = bindings.References.model_validate_json(_inside(out, REFERENCES_FILE).read_bytes()).references
    shapes = _SHAPES.validate_json(_inside(out, SHAPES_FILE).read_bytes())
    return ({r.key(): r.model_copy(update={"oracle": _inside(out, r.oracle)}) for r in refs},
            {_inside(out, row.oracle): row.claims for row in shapes})


def _execute(project: Project, out: Path, entry: SubjectEntry, worker: _WorkerPlan,
             inputs: tuple[_References, _Shapes], progress: subject.Progress = subject.quiet) -> None:
    selected = worker.subjects[entry.number - 1]
    destination = _inside(out, entry.run)
    cfg = worker.config.model_copy(update={"edits": tuple(
        edit.model_copy(update={"sample": _inside(out, edit.sample)}) for edit in worker.config.edits)})
    refs, shapes = inputs
    # The subjects of this run share their step 1 agent sessions: one build, so one experiment per share key.
    controls = dataclasses.replace(worker.controls, shared=out / SHARED_GOALS_DIR)
    if not _uses_binding_audit(selected, refs):
        result = subject.run_open(project, selected, cfg, destination, controls, worker.info,
                                  mathlib=worker.mathlib, progress=progress)
        subject.write_checkpoint(destination / _OPEN_FILE, result)
    else:
        ref = refs.get(_key(selected.declaration))
        proof_inputs = ProofInputs(out / REFERENCES_FILE, out / SHAPES_FILE, worker.declarations, worker.tactic_imports)
        subject.run_proved(project, selected, ref, shapes[ref.oracle] if ref is not None else None,
                           cfg, destination, controls, worker.info, proof_inputs=proof_inputs,
                           progress=progress)


def run_subject(out: Path, number: int) -> int:
    """Run one numbered subject of the supervisor's persisted plan without updating its record."""
    out = out.resolve()
    state = ProjectAuditRecord.model_validate_json(_inside(out, PROJECT_FILE).read_bytes())
    if not 1 <= number <= len(state.subjects) or state.subjects[number - 1].number != number:
        raise SubjectError(f"{out}: no subject numbered {number}")
    entry = state.subjects[number - 1]
    worker = _WorkerPlan.model_validate_json(_inside(out, _PLAN_FILE).read_bytes())
    project = _reopen(state.project, state.label)
    if out.is_relative_to(project.root):
        raise ProjectError(f"{out}: output is inside the project {project.root}")
    _execute(project, out, entry, worker, _inputs(out),
             lambda step: print(f"{entry.theorem}: {step}", file=sys.stderr, flush=True))
    return 0


def derive_report(out: Path, entries: Sequence[SubjectEntry], subjects: Sequence[Subject]) -> report.Report:
    """The project report from the subject records under `out`; it reads records only and runs no Lean.

    A subject that did not finish (`error` or `cancelled`) and wrote no record is left out."""
    referenced = {r.key() for r in bindings.References.model_validate_json(
        _inside(out, REFERENCES_FILE).read_bytes()).references}
    audits: list[Path] = []
    opened: list[report.OpenStatementReport] = []
    open_inputs: list[report.Input] = []
    keys: set[tuple[str, str, str]] = set()
    for entry in entries:
        if entry.status == "queued":
            continue
        path = out / entry.run
        if _uses_binding_audit(subjects[entry.number - 1], referenced):
            if not (path / report.AUDIT_FILE).is_file() and entry.status != "audited":
                continue
            audits.append(path)
            keys.add(_key(subjects[entry.number - 1].declaration))
        else:
            if not (path / _OPEN_FILE).is_file() and entry.status != "audited":
                continue
            opened.append(report.OpenStatementReport.model_validate_json((path / _OPEN_FILE).read_bytes()))
            open_inputs.append(report.open_input(path))
    derived = report.build(out / REFERENCES_FILE, out / SHAPES_FILE, audits=audits, bindings_only=keys)
    return derived.model_copy(update={"open_statements": opened, "header": derived.header.model_copy(
        update={"inputs": [*derived.header.inputs, *open_inputs]})})


def _report(out: Path, entries: Sequence[SubjectEntry], subjects: Sequence[Subject]) -> None:
    result = derive_report(out, entries, subjects)
    (out / "report.json").write_text(result.model_dump_json(indent=2) + "\n")


def worker_cpus(workers: int) -> list[int]:
    """Validate project worker capacity and select CPUs for multiprocessing."""
    try:
        return campaign._cpus(workers, reserve=0) if workers != 1 else []
    except campaign.WorkerCapacityError as err:
        raise ProjectError(str(err)) from err


def _target(row: Subject, referenced: Collection[tuple[str, str, str]]) -> str:
    """The subject's target as the summary names it: `Module:Theorem`, with the challenge module of an open one."""
    declaration = row.declaration
    module = (declaration.solution_module if _uses_binding_audit(row, referenced)
              else row.challenge_module or declaration.challenge_modules[0])
    return f"{module}:{declaration.theorem}"


def run(directory: Path, config: Path | None, out: Path, controls: Controls, *, workers: int,
        info: runinfo.RunInfo, prepared: AuditPlan | None = None, request: str | None = None,
        progress: Callable[[str], None] | None = None) -> int:
    """Audit a fresh destination; a caller may reuse its already resolved preflight.

    `config` is the TOML to plan from when nothing is `prepared`. `request`, the JSON of a `refuto test` request, is
    kept in OUT/request.json. `progress` gets one line as each subject starts and ends and, with one worker, as each
    of its steps or directions starts; with several workers a subject's steps go to its log."""
    out = validate_out(directory, out)
    cpus = worker_cpus(workers)
    if prepared is None:
        if config is None:
            raise ConfigError("an audit needs a config or a prepared plan")
        planned = plan(directory, config)
    else:
        planned = prepared
    if directory.resolve() != planned.project.root:
        raise ProjectError(f"{directory}: does not match the prepared audit project {planned.project.root}")
    if isinstance(planned.project, ArtifactBuild):
        for path in planned.project.import_dirs[1:]:
            validate_out(path, out)
    script = campaign.refuto_script() if cpus else None
    entries = [SubjectEntry(number=n, theorem=row.declaration.theorem, kind=row.kind,
                            run=f"subjects/{n:04d}", status="queued") for n, row in enumerate(planned.subjects, 1)]
    state = ProjectAuditRecord(project=planned.provenance, label=planned.project.label, subjects=entries,
                               config=CONFIG_FILE if planned.config_bytes is not None else None)
    cfg = planned.config.model_copy(update={"edits": tuple(
        EditsTable(sample=Path("recipes") / f"{n:04d}" / edit.sample.name, selection=edit.selection,
                   lean_options=edit.lean_options) for n, edit in enumerate(planned.config.edits, 1))})
    worker = _WorkerPlan(config=cfg, subjects=planned.subjects, declarations=tuple(planned.declarations),
                         mathlib=planned.mathlib, controls=controls, info=info,
                         tactic_imports=tuple(m for m in statement_prove.TACTIC_IMPORTS
                                              if m in planned.provenance.closures))
    out.mkdir(parents=True, exist_ok=False)
    if planned.project.supplement is not None:
        # The run keeps its own copy of the modules Refuto compiled, so its replay does not depend on the store.
        supplement = link_view(planned.project.supplement, out / SUPPLEMENT_DIR)
        # `refuto cache prune` keeps the store entries and view of a run that still holds them.
        register_run(out, planned.project.supplement)
        planned = dataclasses.replace(planned, project=dataclasses.replace(planned.project, supplement=supplement),
                                      provenance=planned.provenance.model_copy(update={"supplement": supplement}))
        state = state.model_copy(update={"project": planned.provenance})
    _snapshot(out, planned)
    if request is not None:
        (out / REQUEST_FILE).write_text(request + "\n")
    (out / _PLAN_FILE).write_text(worker.model_dump_json(indent=2) + "\n")
    (out / "subjects").mkdir()
    runinfo.write(out, info)
    write_record(out, state)

    def check_changes() -> bool:
        with scratch(planned.project) as tmp:
            modules = build_changes(state.project, state.label, Path(tmp)).changed
        if modules:
            write_record(out, state.model_copy(update={"subjects": entries, "changed": modules}))
        return bool(modules)

    referenced = {ref.key() for ref in planned.references}
    labels = [f"[{n}/{len(entries)}] {_target(row, referenced)}" for n, row in enumerate(planned.subjects, 1)]

    def tell(entry: SubjectEntry, what: str) -> None:
        if progress is not None:
            progress(f"{labels[entry.number - 1]}: {what}")

    def finished(entry: SubjectEntry, code: int) -> bool:
        entries[entry.number - 1] = entry.model_copy(update={"status": "audited" if code == 0 else "error"})
        write_record(out, state.model_copy(update={"subjects": entries}))
        tell(entry, "done" if code == 0 else f"error, see {entry.run}.log")
        return code == 0

    def queued(log: TextIO, entry: SubjectEntry, destination: Path) -> None:
        log.write(entry.model_dump_json() + "\n")
        log.flush()

    async def one(log: TextIO, entry: SubjectEntry, destination: Path, cpu: int) -> bool:
        tell(entry, f"started on CPU {cpu}, steps in {entry.run}.log")
        with destination.with_suffix(".log").open("x") as output:
            proc = await asyncio.create_subprocess_exec(
                "taskset", "--cpu-list", str(cpu), str(script), "audit-subject", str(out), str(entry.number),
                stdout=output, stderr=asyncio.subprocess.STDOUT)
            try:
                code = await proc.wait()
            except asyncio.CancelledError:
                if proc.returncode is None:
                    proc.terminate()
                await proc.wait()
                raise
        ok = finished(entry, code)
        event = {**entries[entry.number - 1].model_dump(), "cpu": cpu, "exit_status": code}
        log.write(json.dumps(event) + "\n")
        log.flush()
        return ok

    if prepared is not None and check_changes():
        return 2
    try:
        if script is None:
            inputs = _inputs(out)
            for entry in entries:
                tell(entry, "started")
                try:
                    _execute(planned.project, out, entry, worker, inputs, functools.partial(tell, entry))
                except Exception:
                    (out / entry.run).with_suffix(".log").write_text(traceback.format_exc())
                    finished(entry, 1)
                else:
                    finished(entry, 0)
        else:
            asyncio.run(campaign._schedule(entries.copy(), out / "subjects", cpus[:len(entries)], one, queued=queued))
    except KeyboardInterrupt:
        # The workers have stopped; record which subjects did not finish, so `refuto result OUT` can tell.
        for n, entry in enumerate(entries):
            if entry.status == "queued":
                entries[n] = entry.model_copy(update={"status": "cancelled"})
        write_record(out, state.model_copy(update={"subjects": entries}))
        raise
    _report(out, entries, planned.subjects)
    if check_changes():
        return 2
    return int(any(entry.status == "error" for entry in entries))
