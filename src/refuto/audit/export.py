"""Export a project audit's proof claims for replay without the project, then replay the export
(docs/pipeline-en.md, "Replaying an export offline").

`refuto replay OUT --export DIR` writes:

  DIR/run/          the run directory OUT, record for record, in its own layout
  DIR/build/        the compiled import closures `project.json` records, and the sources an edit recompiles, each at
                    its path in the project
  DIR/export.json   `ExportManifest`: the local prerequisites, Lake's search paths, each closure's files and size

`refuto replay DIR` runs the same replay as `refuto replay OUT` on `DIR/run`, with Lean run in `DIR/build` and the
local toolchain instead of the project: no lakefile, Lake or project checkout is read. The build is the audited one
only when every closure `project.json` records has the same identity there (`ExportedBuild.open`); otherwise the
replay is refused as for a changed build.
"""
from __future__ import annotations

import shutil
import sys
import tempfile
from collections import Counter
from collections.abc import Sequence
from dataclasses import dataclass
from importlib.metadata import version
from pathlib import Path
from typing import Final, Literal

from pydantic import BaseModel, ConfigDict

from ..kernel.lean import SUPPLEMENT_INSIDE, Lean, LeanInvocationError, elan_toolchain
from ..kernel.project import INSIDE, Project, ProjectError, elan_home
from ..kernel.proof_view import artifact_files, closure_identity, closures
from ..kernel.runtime import SandboxKind, resolve
from ..release import edits
from ..search.agent import stage as agent_stage
from .claims import DIRECTIONS, GoalDirection, ProofClaim, read_claims
from .project import (_PLAN_FILE, PROJECT_FILE, SUPPLEMENT_DIR, BuildCheck, ProjectAuditRecord, _inside, _WorkerPlan, _named,
                      build_changes)
from .replay import (RelocatedProject, ReplayBuild, ReplayFailure, ReplayOutcome, counts, edit_source, replay,
                     separation_run)
from .report import PLANTED_AUDIT_FILE

EXPORT_FILE: Final = "export.json"
RUN_DIR: Final = "run"
BUILD_DIR: Final = "build"
TOOLCHAIN_INSIDE: Final = Path("/toolchain")
# Directories a replay or rederive of OUT makes beside its records while it runs, and removes.
TRANSIENT_PREFIXES: tuple[str, ...] = ("provenance-", "rederive-")
VIEWS: Final = "views"  # an agent arm's proof-view snapshots (kernel.proof_view.ProofView), kept as a cache


class ExportError(ValueError):
    """The run cannot be exported, or the directory is not an export this Refuto can replay; the message says why."""


class _Model(BaseModel):
    model_config = ConfigDict(extra="forbid", frozen=True)


class ExportedClosure(_Model):
    """One compiled import closure `project.json` records, as the export carries it."""

    module: str
    identity: str  # as `project.json` records it
    files: dict[str, str]  # each module of the closure -> its compiled file inside the sandbox


class ExportSize(_Model):
    files: int
    bytes: int


class ExportManifest(_Model):
    """What an export holds and what a machine needs to replay it."""

    export_format: Literal[1] = 1
    refuto: str  # the Refuto version that wrote it; a replay needs the same
    toolchain: str  # the project's `lean-toolchain`; a replay needs it installed, byte for byte the same
    sandbox: SandboxKind  # the runtime the export was written with; a replay runs in its own
    label: str
    lean_path: str  # LEAN_PATH inside the sandbox, as Lake gave it for the project
    source_path: str  # LEAN_SRC_PATH, likewise
    closures: list[ExportedClosure]
    sources: list[str]  # project sources an edit recompiles, relative to the project
    claims: dict[GoalDirection, int]  # the proof claims of the run, by direction
    run: ExportSize
    build: ExportSize

    def summary(self) -> str:
        """The size and prerequisites, for a reader, before anything is copied."""
        total = self.run.bytes + self.build.bytes
        modules = len({name for closure in self.closures for name, path in closure.files.items()
                       if not Path(path).is_relative_to(TOOLCHAIN_INSIDE)})
        return (f"Export: {self.run.files + self.build.files} files, {_size(total)} (the run: {self.run.files} "
                f"files, {_size(self.run.bytes)}; the build: {modules} compiled modules and {len(self.sources)} "
                f"sources, {_size(self.build.bytes)}). Replaying it needs refuto {self.refuto}, the Lean toolchain "
                f"{self.toolchain} and the Stage 0 sandbox (bubblewrap).")


def _size(n: int) -> str:
    if n < 1000:
        return f"{n} B"
    scaled = float(n)
    for unit in ("KB", "MB", "GB"):
        scaled /= 1000
        if scaled < 1000 or unit == "GB":
            break
    return f"{scaled:.1f} {unit}"


@dataclass(frozen=True)
class ExportPlan:
    """An export, planned: the manifest and each file to copy, by its path in the export."""

    manifest: ExportManifest
    files: dict[Path, Path]  # path relative to DIR -> host file


def _in_arm(directory: Path, out: Path) -> bool:
    """Whether `directory` is in an agent arm's directory, the one that holds its `agent.json`."""
    return any((parent / agent_stage.AGENT_RUN).is_file()
               for parent in (directory, *directory.parents) if parent.is_relative_to(out))


def run_files(out: Path) -> dict[Path, Path]:
    """Every record of the run in `out`, by its path relative to `out`, without the scratch a replay leaves while it
    runs and without the proof-view snapshots in agent arms (`views/`: a copy of the toolchain and the compiled
    imports, which a replay builds again). A symbolic link is copied as the file it names, which must be in `out`."""
    out = out.resolve()
    found: dict[Path, Path] = {}
    for directory, children, names in out.walk():
        if directory == out:
            children[:] = [child for child in children if not child.startswith(TRANSIENT_PREFIXES)]
        if VIEWS in children and _in_arm(directory, out):
            children.remove(VIEWS)
        for child in children:
            if (directory / child).is_symlink():
                raise ExportError(f"{directory / child}: a symbolic link to a directory in the run is not exported")
        for name in names:
            path = directory / name
            if not path.resolve().is_relative_to(out):
                raise ExportError(f"{path}: links outside the run {out}")
            if path.resolve().is_file():
                found[path.relative_to(out)] = path
    return found


def _closure_files(project: Project, closure: ExportedClosure) -> dict[Path, Path]:
    """The project's compiled files of one closure, by their path relative to the project; the toolchain's are the
    local toolchain's, and the supplemental build's (`--compile-stale`) travel in the run's `supplement/`, so neither
    is exported here."""
    files: dict[Path, Path] = {}
    for module, raw in closure.files.items():
        path = Path(raw)
        if path.is_relative_to(TOOLCHAIN_INSIDE):
            continue
        if project.supplement is not None and path.is_relative_to(SUPPLEMENT_INSIDE):
            continue
        if not path.is_relative_to(INSIDE):
            raise ExportError(f"{closure.module}: {module} is compiled to {path}, outside the project and its "
                              f"toolchain; this export cannot carry it")
        relative = path.relative_to(INSIDE)
        for _, item in artifact_files(project.root / relative):
            if not item.resolve().is_relative_to(project.root.resolve()):
                raise ExportError(f"{closure.module}: {item} is outside the project")
            files[item.relative_to(project.root)] = item
    return files


def _edit_sources(build: ReplayBuild, found: Sequence[ProofClaim], work: Path) -> list[str]:
    """The project sources the claim checker recompiles for the separation witnesses in `found`, a search's or an
    agent arm's: each edit's chain (a recipe's, or a published-guarded run's screened module) and the modules between
    it and the solution, relative to the project."""
    sources: dict[str, None] = {}
    seen: set[tuple[object, ...]] = set()
    for claim in found:
        if claim.kind != "separation":
            continue
        try:
            run = separation_run(claim, build)
            source = edit_source(claim, build, run) if not isinstance(run, str) else run
        except (OSError, ValueError):
            continue  # the claim's records do not read: its check fails offline as it does here
        if isinstance(source, str):
            continue  # likewise
        if source.key in seen:
            continue
        seen.add(source.key)
        proof = source.proof(Path(tempfile.mkdtemp(dir=work)))
        for file in dict.fromkeys([*proof.chain, *proof.files]):
            edits.package_source(build.project, proof.source(file))
            sources[proof.source(file)] = None
    return list(sources)


def plan(out: Path, work: Path) -> ExportPlan:
    """Plan the export of the project audit in `out`, reading the project it recorded; nothing is copied yet.

    The project's build must be the audited one."""
    out = out.resolve()
    if (out / PLANTED_AUDIT_FILE).is_file():
        raise ExportError(f"{out} is a planted audit, which lists no proof claims to export")
    state = ProjectAuditRecord.model_validate_json(_inside(out, PROJECT_FILE).read_bytes())
    if state.changed:
        raise ExportError(f"{out}: the project build changed during the audit, so it has nothing to replay")
    worker = _WorkerPlan.model_validate_json(_inside(out, _PLAN_FILE).read_bytes())
    found, _ = read_claims(out)
    checked = build_changes(state.project, state.label, work / "provenance")
    project = checked.project
    if project is None or checked.changed:
        raise ExportError(f"{out}: the project build is no longer the audited one ({checked.reason}); "
                          f"it cannot be exported")
    if out.is_relative_to(project.root):
        raise ProjectError(f"{out}: output is inside the project {project.root}")
    lean = Lean(project, work / "lean")
    lean.source_roots(work / "layout")
    assert lean.source_path is not None
    exported: list[ExportedClosure] = []
    build: dict[Path, Path] = {}
    for module, files in closures(project, sorted(state.project.closures)).items():
        closure = ExportedClosure(module=module, identity=closure_identity(project, files), files=files)
        if closure.identity != state.project.closures[module]:
            raise ExportError(f"{module}: the compiled import closure changed since it was measured")
        exported.append(closure)
        build.update(_closure_files(project, closure))
    sources = _edit_sources(ReplayBuild(out=out, project=project, lean=lean, work=work, state=state, worker=worker),
                            found, work)
    build.update({Path(source): edits.package_source(project, source) for source in sources})
    records = run_files(out)
    by_direction = Counter(claim.direction for claim in found)
    manifest_ = ExportManifest(
        refuto=version("refuto"), toolchain=project.toolchain, sandbox=resolve().sandbox, label=state.label,
        lean_path=lean.base, source_path=lean.source_path, closures=exported, sources=sorted(sources),
        claims={direction: by_direction[direction] for direction in DIRECTIONS},
        run=ExportSize(files=len(records), bytes=sum(path.stat().st_size for path in records.values())),
        build=ExportSize(files=len(build), bytes=sum(path.stat().st_size for path in build.values())))
    return ExportPlan(manifest=manifest_, files={
        **{Path(RUN_DIR) / relative: path for relative, path in records.items()},
        **{Path(BUILD_DIR) / relative: path for relative, path in build.items()}})


def write(export: ExportPlan, dest: Path) -> Path:
    """Copy the planned files to the new directory `dest`, then its manifest; return `dest`. The export is put
    together beside `dest` and moved there whole, so a directory at `dest` is always a complete export."""
    if dest.exists():
        raise ExportError(f"{dest} exists; give a new directory")
    dest.parent.mkdir(parents=True, exist_ok=True)
    staging = Path(tempfile.mkdtemp(prefix=f".{dest.name}-", dir=dest.parent))
    try:
        for relative, source in export.files.items():
            target = staging / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, target)
            shutil.copymode(source, target)
        (staging / EXPORT_FILE).write_text(export.manifest.model_dump_json(indent=2) + "\n")
        staging.rename(dest)
    except BaseException:
        shutil.rmtree(staging, ignore_errors=True)
        raise
    return dest


def _check_destination(out: Path, project: Path, dest: Path) -> None:
    resolved = dest.resolve()
    for root, what in ((out.resolve(), "the run"), (project.resolve(), "the project")):
        if resolved.is_relative_to(root):
            raise ExportError(f"{dest} is inside {what} {root}; export elsewhere")


def export(out: Path, dest: Path, *, announce: bool = True) -> ExportManifest:
    """Export the project audit in `out` to the new directory `dest` (`plan`, then `write`); with `announce`, print
    its size and prerequisites on stderr before copying."""
    state = ProjectAuditRecord.model_validate_json(_inside(out.resolve(), PROJECT_FILE).read_bytes())
    _check_destination(out, Path(state.project.path), dest)
    if dest.exists():
        raise ExportError(f"{dest} exists; give a new directory")
    dest.parent.mkdir(parents=True, exist_ok=True)
    # Lean's scratch while planning goes beside the export, not to a small shared /tmp.
    with tempfile.TemporaryDirectory(prefix=f".{dest.name}-plan-", dir=dest.parent) as tmp:
        planned = plan(out, Path(tmp))
        if announce:
            print(planned.manifest.summary(), file=sys.stderr)
        write(planned, dest)
    return planned.manifest


def is_export(directory: Path) -> bool:
    return (directory / EXPORT_FILE).is_file()


def read_manifest(directory: Path) -> ExportManifest:
    """The manifest of the export in `directory`, refused if another Refuto version wrote it."""
    found = ExportManifest.model_validate_json((directory / EXPORT_FILE).read_bytes())
    here = version("refuto")
    if found.refuto != here:
        raise ExportError(f"{directory} was exported by refuto {found.refuto}; replay it with that version "
                          f"(this is refuto {here})")
    return found


@dataclass(frozen=True)
class ExportedBuild:
    """The build of an export (`replay.BuildSource`): its compiled closures in `DIR/build`, run with the local
    toolchain, with Lake's search paths as the export recorded them."""

    directory: Path
    manifest: ExportManifest
    elan: Path

    @property
    def root(self) -> Path:
        return self.directory.resolve() / BUILD_DIR

    def open(self, state: ProjectAuditRecord, cache: Path) -> BuildCheck:
        """The export's build as a project, and the closures `project.json` records whose identity it does not give:
        a missing or changed compiled file, another Lean executable or runtime library, or a closure the export
        does not carry. The project runs Lean with the search path the export recorded, so a proof view takes its
        import closure from it rather than from Lake, and it was audited at the path `project.json` records, which
        the agent arms' records name."""
        toolchain_dir = elan_toolchain(self.elan, self.manifest.toolchain).resolve()
        every = sorted(state.project.closures)
        if state.project.toolchain != self.manifest.toolchain:
            return BuildCheck(None, every, f"the export carries {self.manifest.toolchain}, "
                                           f"not the recorded {state.project.toolchain}")
        if not (toolchain_dir / "bin" / "lean").is_file():
            return BuildCheck(None, every, f"{self.manifest.toolchain} is not installed: no {toolchain_dir}/bin/lean")
        supplement = state.project.supplement
        if supplement is not None:
            # The run carries its supplemental build; Lean finds it at the same place inside the sandbox.
            run_supplement = self.directory.resolve() / RUN_DIR / SUPPLEMENT_DIR
            if not run_supplement.is_dir():
                return BuildCheck(None, every, f"the export carries no supplemental build: no {run_supplement}")
            supplement = supplement.model_copy(update={"dir": run_supplement})
        project = RelocatedProject(self.root, state.label, self.manifest.toolchain, toolchain_dir,
                                   supplement=supplement, audited=Path(state.project.path),
                                   search_path=self.manifest.lean_path)
        carried = {closure.module: closure for closure in self.manifest.closures}
        by_reason: dict[str, list[str]] = {}
        for module, recorded in state.project.closures.items():
            closure = carried.get(module)
            if closure is None:
                by_reason.setdefault("the export does not carry the closure", []).append(module)
                continue
            try:
                same = closure_identity(project, closure.files) == recorded
            except (FileNotFoundError, NotADirectoryError, LeanInvocationError) as exc:
                by_reason.setdefault(f"cannot read the closure: {exc}", []).append(module)
                continue
            if not same:
                by_reason.setdefault("the compiled import closure differs from the recorded one", []).append(module)
        changed = sorted(module for group in by_reason.values() for module in group)
        return BuildCheck(project, changed, "; ".join(f"{why}: {_named(group)}" for why, group in by_reason.items()))

    def lean(self, project: Project, cache: Path) -> Lean:
        return Lean(project, cache, lean_path=self.manifest.lean_path, source_path=self.manifest.source_path)


def replay_export(directory: Path, jobs: int) -> ReplayOutcome:
    """Replay the export in `directory` as `refuto replay OUT` replays the run, in the export's build. The claims it
    lists must be as many, by direction, as the export recorded."""
    directory = directory.resolve()
    found = read_manifest(directory)
    outcome = replay(directory / RUN_DIR, jobs, build=ExportedBuild(directory, found, elan_home()))
    if outcome.changed or outcome.claims is None:
        return outcome
    listed = {direction: row.expected for direction, row in counts(outcome.claims).items()}
    if listed != {direction: found.claims.get(direction, 0) for direction in DIRECTIONS}:
        return outcome.model_copy(update={"failures": (*outcome.failures, ReplayFailure(
            subject=None, step=None, reason=f"the export's records list {listed} proof claims by direction, but "
                                            f"{EXPORT_FILE} records {found.claims}"))})
    return outcome
