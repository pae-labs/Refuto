"""The Python interface of the tester: typed requests and results, no argv, no printing, no process exit.

`plan(request)` resolves a request to the audit it runs, without creating anything; `run(request)` runs it and
returns the same result as `result(out)`. `result(out)` reads any audit run directory, finished or interrupted, and
returns the public summary and the exit code `refuto test` gives for it (audit.summary); it runs no Lean. A request
resolves to the same `AuditConfig` a TOML audit uses, plus the selected targets, and runs through the same planner
and supervisor (audit.project).

This module sits above `audit` and imports none of `datasets`, `triage`, `baselines`, `sample_writer` or `cli`
(tests/test_layering.py).
"""
from __future__ import annotations

import time
from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path
from typing import Literal

from pydantic import BaseModel, ConfigDict, Field, ValidationError, model_validator

from .audit import plan as audit_plan, project, summary
from .audit.config import AuditConfig, ConfigError, EditsTable, PlantedConfigError, Tier
from .audit.report import STEPS
from .audit.summary import Budget, ExitCode, TestPlan, TestSummary
from .checks.dispatch import Step
from .checks.subjects import SubjectError, TargetError, name_parts, split_target
from .kernel import runinfo
from .kernel.project import LAKEFILES, ArtifactBuild, Project, ProjectError, StaleBuild, open_project, record
from .kernel import supplemental_build
from .kernel.supplemental_build import CompilePending, CompileStale
from .kernel.retain import Theory
from .kernel.runtime import PrerequisiteMissing, Runtime

__all__ = ["Cancelled", "DEFAULT_SECONDS", "ExitCode", "InputErrorKind", "TestInputError", "TestPlan", "TestRequest",
           "TestResult", "TestSummary", "plan", "result", "run", "validation_message"]

# not-a-run: the directory holds no audit run; invalid-run: its records do not validate; invalid-request: the
# request contradicts itself or its config; invalid-project: the project, its build, its targets or the inputs
# the request names do not resolve; missing-prerequisite: the sandbox, the toolchain or an agent CLI is missing.
type InputErrorKind = Literal["not-a-run", "invalid-run", "invalid-request", "invalid-project", "missing-prerequisite"]

# Seconds per search when the request sets none: an interactive test should not block for the day an audit allows.
DEFAULT_SECONDS: int = 1800


class TestInputError(ValueError):
    """Invalid input: the caller's to fix. `refuto` reports it with exit 2."""

    def __init__(self, kind: InputErrorKind, message: str, hint: str) -> None:
        super().__init__(message)
        self.kind: InputErrorKind = kind
        self.message: str = message
        self.hint: str = hint


def validation_message(error: ValidationError) -> str:
    """The sentences of a request's validation errors, without Pydantic's header and links: a validator's own
    message as it wrote it, a field's error after the field's name."""
    messages: list[str] = []
    for item in error.errors():
        cause = item.get("ctx", {}).get("error")
        if item["type"] == "value_error" and isinstance(cause, ValueError):
            text = str(cause)
        else:
            text = item["msg"]
        field = ".".join(str(part) for part in item["loc"])
        messages.append(f"{field}: {text}" if field else text)
    return "; ".join(messages)


class Cancelled(Exception):
    """The run was interrupted; `result(out)` summarizes what it recorded."""

    def __init__(self, out: Path) -> None:
        super().__init__(f"{out}: the run was cancelled; `refuto result {out}` summarizes what it recorded")
        self.out: Path = out


def _same_module(first: str, second: str) -> bool:
    """Whether two module spellings name one Lean name; a spelling that is no Lean name is only itself."""
    try:
        return name_parts(first) == name_parts(second)
    except SubjectError:
        return first == second


class TestRequest(BaseModel):
    """What to test and how far: the flags of `refuto test`, or the same fields from Python.

    `config` is an audit config loaded from TOML. A field set here and in the config is a conflict, not an override:
    there is no hidden precedence."""

    model_config = ConfigDict(extra="forbid", frozen=True)

    path: Path  # a Lake root, a `.lean` source file of one, or with `toolchain` the first compiled import directory
    targets: tuple[str, ...] = ()  # `Module:Theorem`, or `Theorem` when one module is known
    module: str | None = Field(default=None, min_length=1)  # test the targets of this module only
    # An artifact build: the elan toolchain `path` was compiled with, and the further import directories after it.
    toolchain: str | None = Field(default=None, min_length=1)
    import_dirs: tuple[Path, ...] = ()
    reference: Path | None = None  # a .lean reference file or a JSON binding manifest
    edits: tuple[Path, ...] = ()  # hand-written recipes. Use config.edits to select generated catalogs.
    guarded_edits: bool = False
    steps: tuple[Step, ...] | None = None  # None: run the applicable steps
    tier: Tier | None = None
    theory: Theory | None = None  # None: the config's, else `module`
    config: AuditConfig | None = None
    run_dir: Path | None = None
    max_total_time: int | None = Field(default=None, gt=0)  # seconds per search
    jobs: int = Field(default=1, ge=1)
    workers: int = Field(default=1, ge=1)
    seed: int = 0
    # Compile the modules Lake finds stale, once, into Refuto's store, instead of refusing the build; each module
    # within `compile_timeout` seconds (None: kernel.supplemental_build.DEFAULT_COMPILE_TIMEOUT).
    compile_stale: bool = False
    compile_timeout: int | None = Field(default=None, gt=0)

    @model_validator(mode="after")
    def _consistent(self) -> TestRequest:
        if self.import_dirs and self.toolchain is None:
            raise ValueError("import directories are for an artifact build, which needs a toolchain (--toolchain)")
        if self.compile_timeout is not None and not self.compile_stale:
            raise ValueError("a compile timeout is for --compile-stale")
        if self.compile_stale and self.toolchain is not None:
            raise ValueError("--compile-stale is for a Lake project: an artifact build is tested as supplied")
        if self.toolchain is not None and (self.reference is not None or self.edits or self.guarded_edits):
            raise ValueError("an artifact build has no sources: a reference and edits need a Lake project")
        if self.module is not None:
            other = [t for t in self.targets
                     if (module := split_target(t)[0]) is not None and not _same_module(module, self.module)]
            if other:
                raise ValueError(f"targets outside module {self.module}: {', '.join(other)}")
        if (self.edits or self.guarded_edits) and self.steps is not None and "statement" not in self.steps:
            raise ValueError("edits are for separation, a direction of the statement step, which --steps leaves out")
        if self.config is None:
            return self
        audit = self.config.audit.model_fields_set
        subjects = self.config.subjects.model_fields_set
        conflicts = [name for name, given, in_config in (
            ("steps", self.steps is not None, "steps" in audit),
            ("tier", self.tier is not None, "tier" in audit),
            ("theory", self.theory is not None, "theory" in audit),
            ("guarded_edits", self.guarded_edits, "guarded_edits" in audit),
            ("edits", bool(self.edits), bool(self.config.edits)),
            ("reference", self.reference is not None, "references" in subjects),
            ("targets", bool(self.targets), bool(subjects & {"declarations", "only"})),
        ) if given and in_config]
        if conflicts:
            raise ValueError(f"set both in the request and in its config: {', '.join(conflicts)}")
        return self


class TestResult(BaseModel):
    model_config = ConfigDict(extra="forbid", frozen=True)

    exit_code: ExitCode
    run_dir: Path
    summary: TestSummary


def result(out: Path) -> TestResult:
    """The summary of the audit run in `out` and the exit code `refuto test` gives for it; reads records only."""
    out = out.resolve()
    if not out.is_dir():
        raise TestInputError("not-a-run", f"{out}: no such directory", "give the run directory of an audit or test")
    try:
        plan, derived, runner = summary.read_run(out)
    except summary.RunRecordError as error:
        raise TestInputError("not-a-run", str(error), "give the run directory of an audit or test") from error
    except (ValueError, OSError) as error:  # a record that does not validate, or a file it names that is missing
        raise TestInputError("invalid-run", f"{out}: {error}",
                             "the run's records do not validate; it may be from another Refuto version") from error
    summarized = summary.summarize(plan, derived, runner)
    return TestResult(exit_code=summarized.exit_code, run_dir=out, summary=summarized)


@dataclass(frozen=True)
class _Resolved:
    """A request resolved against its project: the prepared audit and the controls of its run."""

    planned: audit_plan.AuditPlan
    runtime: Runtime
    budget: Budget


def _config(request: TestRequest) -> AuditConfig:
    """The audit config a request stands for: its config, or the defaults, with the request's fields set."""
    cfg = request.config if request.config is not None else AuditConfig()
    audit = cfg.audit.model_copy(update={
        **({"steps": tuple(step for step in STEPS if step in request.steps)} if request.steps is not None else {}),
        **({"tier": request.tier} if request.tier is not None else {}),
        **({"theory": request.theory} if request.theory is not None else {}),
        **({"guarded_edits": True} if request.guarded_edits else {})})
    subjects = (cfg.subjects.model_copy(update={"references": request.reference.absolute()})
                if request.reference is not None else cfg.subjects)
    edits = (tuple(EditsTable(sample=sample.absolute(), selection="hand") for sample in request.edits) if request.edits
             else cfg.edits)
    return cfg.model_copy(update={"audit": audit, "subjects": subjects, "edits": edits})


_FILE_HINT: str = "give a .lean file of a Lake project's own libraries, or the project root with --module"


def _lake_root(file: Path) -> Path:
    """The Lake project that owns a source file: its nearest enclosing directory with a lakefile."""
    for directory in file.parents:
        if any((directory / name).is_file() for name in LAKEFILES):
            return directory
    raise TestInputError("invalid-project", f"{file}: not inside a Lake project (no enclosing lakefile)", _FILE_HINT)


def _source_roots(root: Path, label: str | None) -> list[Path]:
    """Lake's source roots of the project at `root` (its LEAN_SRC_PATH without dependencies), as host paths."""
    from .kernel.lean import Lean

    built = open_project(root, label)
    with audit_plan.scratch(built) as tmp:
        work = Path(tmp)
        return [path.resolve() for path in Lean(built, work / "cache").source_roots(work / "roots")]


def source_module(file: Path, roots: list[Path]) -> str:
    """The module of a source file, from its path relative to the one source root that holds it; Lean's text is not
    read. A path part that is not an ASCII identifier would make a quoted module component (`«2d»`), and is refused."""
    modules = {".".join([*rel.parent.parts, rel.stem]): rel
               for root in roots if file.is_relative_to(root) and (rel := file.relative_to(root)).parts}
    if not modules:
        listed = ", ".join(str(root) for root in roots) or "none"
        raise TestInputError("invalid-project", f"{file}: outside every source root of its Lake project ({listed})",
                             _FILE_HINT)
    if len(modules) > 1:
        raise TestInputError("invalid-project", f"{file}: claimed by several source roots, as the modules "
                             f"{', '.join(sorted(modules))}", "give the project root with --module")
    [(module, rel)] = modules.items()
    if not all(part.isascii() and part.isidentifier() for part in [*rel.parent.parts, rel.stem]):
        raise TestInputError("invalid-project", f"{file}: its module name would need a quoted component",
                             "give the project root with --module")
    return module


def _file_root(request: TestRequest) -> Path:
    """The Lake root of a request whose path is a source file."""
    file = request.path.resolve()
    if request.toolchain is not None:
        raise TestInputError("invalid-request", f"{file}: a source file is not an artifact build",
                             "give a directory of compiled modules with --toolchain")
    if file.suffix != ".lean":
        raise TestInputError("invalid-project", f"{file}: not a .lean file", _FILE_HINT)
    return _lake_root(file)


def _with_module(request: TestRequest, root: Path, label: str | None) -> TestRequest:
    """A request for a project `.lean` file, as the request of its Lake root with `--module` its module."""
    file = request.path.resolve()
    try:
        module = source_module(file, _source_roots(root, label))
    except ProjectError as error:
        raise TestInputError("invalid-project", str(error), "build the project (`lake build`)") from error
    if request.module is not None and request.module != module:
        raise TestInputError("invalid-request", f"--module {request.module} is not the module of {file}, {module}",
                             "give the file or the module, not both")
    try:
        return TestRequest.model_validate({**{name: getattr(request, name) for name in TestRequest.model_fields},
                                           "path": root, "module": module})
    except ValidationError as error:
        raise TestInputError("invalid-request", f"{file} is module {module}: {validation_message(error)}",
                             "name targets of that module") from error


def _resolve(request: TestRequest, *, dry_run: bool) -> _Resolved:
    from .audit.preflight import preflight
    from .kernel.runtime import resolve

    source = request.path.is_file()
    directory = _file_root(request) if source else request.path
    if not directory.is_dir():
        raise TestInputError("invalid-project", f"{directory}: not a Lake project directory",
                             "give the root of a prebuilt Lake project or a .lean file of one, or with --toolchain a "
                             "directory of compiled modules")
    cfg = _config(request)
    # With a module, a bare theorem is that module's.
    targets = tuple(t if request.module is None or split_target(t)[0] is not None else f"{request.module}:{t}"
                    for t in request.targets)
    artifacts = (audit_plan.Artifacts(toolchain=request.toolchain, import_dirs=request.import_dirs)
                 if request.toolchain is not None else None)
    try:
        runtime = resolve()
        toolchain_file = directory / "lean-toolchain"
        toolchain = (request.toolchain if request.toolchain is not None
                     else toolchain_file.read_text().strip() if toolchain_file.is_file() else None)
        preflight(runtime, toolchain=toolchain, adapters=[] if dry_run else [agent.adapter for agent in cfg.agents])
    except PrerequisiteMissing as error:
        raise TestInputError("missing-prerequisite", str(error),
                             "install the missing prerequisite, or set REFUTO_STAGE0_RUNTIME=bwrap") from error
    if source:
        request = _with_module(request, directory, cfg.project.name)
        targets = tuple(t if split_target(t)[0] is not None else f"{request.module}:{t}" for t in request.targets)
    compile_stale = (CompileStale(dry_run=dry_run, **({"timeout": request.compile_timeout}
                                                      if request.compile_timeout is not None else {}))
                     if request.compile_stale else None)
    try:
        project.worker_cpus(request.workers)
        planned = audit_plan.prepare(directory.resolve(), cfg, config_bytes=None, selected=targets,
                                     module=request.module, artifacts=artifacts, compile_stale=compile_stale)
    except StaleBuild as error:
        raise TestInputError("invalid-project", str(error),
                             f"build them (`lake build {' '.join(error.modules)}`), or give --compile-stale to "
                             f"compile the stale modules once into Refuto's store") from error
    except TargetError as error:
        raise TestInputError("invalid-project", str(error), error.hint) from error
    except PlantedConfigError as error:
        raise TestInputError("invalid-request", str(error), error.hint) from error
    except (ProjectError, ConfigError, SubjectError) as error:
        raise TestInputError("invalid-project", str(error),
                             "build the project (`lake build`) and check the targets and inputs" if artifacts is None
                             else "check the toolchain, the import directories and the targets") from error
    budget = Budget(max_total_time=request.max_total_time or DEFAULT_SECONDS, jobs=request.jobs, seed=request.seed,
                    proof_jobs=1, iterations=None, agent_jobs=1)
    return _Resolved(planned, runtime, budget)


def plan(request: TestRequest) -> TestPlan:
    """What `run(request)` would test: the selected targets, steps, budgets and agent arms, and the reason for
    each direction left out. It checks the prerequisites (agent CLIs aside), the build and a given `run_dir` (fresh,
    outside the project), and creates nothing in the project or a run directory.

    With `compile_stale`, `build.compiled` lists the stale modules: those the store holds are laid out for the plan,
    and when some would be compiled the plan stops there, with no targets, since classifying a target reads them."""
    try:
        resolved = _resolve(request, dry_run=True)
    except CompilePending as pending:
        import tempfile

        if request.run_dir is not None:
            _fresh_run_dir(pending.project, request.run_dir)
        with tempfile.TemporaryDirectory(prefix="refuto-plan-") as tmp:
            provenance = record(pending.project, [], Path(tmp))
        planned = summary.pending_view(provenance, pending.project.label, pending.steps, _config(request))
    else:
        if request.run_dir is not None:
            _fresh_run_dir(resolved.planned.project, request.run_dir)
        planned = summary.plan_view(resolved.planned, resolved.budget)
    if not request.compile_stale or planned.build is None:
        return planned
    store = supplemental_build.Store(supplemental_build.store_root()).total()
    return planned.model_copy(update={"build": planned.build.model_copy(update={"store_bytes": store})})


def _fresh_run_dir(built: Project, out: Path) -> Path:
    """`out`, resolved, when it is a fresh directory outside the project and its import directories."""
    try:
        resolved = project.validate_out(built.root, out)
        if isinstance(built, ArtifactBuild):
            for path in built.import_dirs[1:]:
                project.validate_out(path, out)
    except ProjectError as error:
        raise TestInputError("invalid-request", str(error), "give a fresh --run-dir outside the project") from error
    return resolved


def default_run_dir(work: Path, label: str) -> Path:
    """`<work>/runs/<project>-<UTC timestamp>`: where a test without --run-dir writes its run."""
    return work / "runs" / f"{label}-{time.strftime('%Y%m%dT%H%M%SZ', time.gmtime())}"


def run(request: TestRequest, *, argv: list[str] | None = None,
        started: Callable[[Path], None] | None = None, progress: Callable[[str], None] | None = None) -> TestResult:
    """Run the test `request` describes and return its summary; `argv`, the command line, goes to run-info.json,
    `started` is told the run directory before the run begins, and `progress` gets one line each time a target
    starts or ends and, with one worker, each time a target's step or direction changes.

    Raises `TestInputError` before anything is created when the request does not resolve, and `Cancelled` when the
    run is interrupted; `result(out)` then summarizes what it recorded."""
    from .audit.subject import Controls

    resolved = _resolve(request, dry_run=False)
    planned, budget = resolved.planned, resolved.budget
    out = request.run_dir if request.run_dir is not None else default_run_dir(resolved.runtime.work,
                                                                               planned.project.label)
    out = _fresh_run_dir(planned.project, out)
    if started is not None:
        started(out)
    info = runinfo.new(argv if argv is not None else [], {
        "cmd": "test", "directory": str(planned.project.root), "run_dir": str(out),
        "max_total_time": budget.max_total_time, "jobs": budget.jobs, "workers": request.workers, "seed": budget.seed,
    }, "per step: see each search's run-info.json")
    controls = Controls(budget.max_total_time, budget.jobs, budget.seed, budget.proof_jobs, budget.iterations,
                        budget.agent_jobs)
    try:
        project.run(planned.project.root, None, out, controls, workers=request.workers, info=info, prepared=planned,
                    request=request.model_dump_json(indent=2), progress=progress)
    except KeyboardInterrupt as interrupt:
        raise Cancelled(out) from interrupt
    except (ProjectError, ConfigError, SubjectError) as error:
        raise TestInputError("invalid-project", str(error), "check the project build and the inputs") from error
    return result(out)
