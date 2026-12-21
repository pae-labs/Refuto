"""Compile the stale modules a workspace test needs, once, into a content-keyed store, and lay out a run's
supplemental build (kernel/supplement.py; docs/pipeline-en.md, "Compiling stale modules").

`Supplementer.ensure` starts from the modules a run needs and asks Lake about each. A module Lake finds current is
taken from Lake's build. For a stale one, Lean resolves its imports from their sources, so an import without an
artifact is found too, and the walk goes on down each stale branch until it reaches current modules. Each stale
module is then compiled once, dependencies first, with `lean -o` and no C, and kept in the store at
`<work>/build/<key>/`. The key is a SHA-256 over the toolchain, the module's name and source, its options, the keys
of its compiled imports and the artifacts of every Lake module below its Lake imports (`module_key`): an entry is only ever found by recomputing the key from the current inputs,
never by module name. An entry is written to a temporary directory and renamed into place, under a lock per key, so a
concurrent run waits and reuses it, and an interrupted compile leaves nothing a later run reads.

The modules a run uses are laid out in one view directory, `<work>/build/views/<key>/`, also put in place whole: the
compiled modules, and a copy of each current Lake module of their packages that the run's closures hold (Lean
searches a package in one directory only). Each Lake file is copied once, to `<work>/build/lake/<sha256>`, and views
hard-link that copy, so views that hold the same Lake modules share their bytes. The run then links the view into its
own directory (audit/project.py).
"""
from __future__ import annotations

import dataclasses
import errno
import fcntl
import hashlib
import json
import os
import shutil
import tempfile
import time
from collections.abc import Iterator, Mapping, Sequence
from contextlib import contextmanager
from dataclasses import dataclass, field
from pathlib import Path
from typing import Literal

from pydantic import BaseModel, ConfigDict, Field

from .lean import Lean, LeanInvocationError, artifact_files, default_work, module_file
from .project import INSIDE, Project, ProjectError, _package_owner, module_options
from .proof_view import closures
from .supplement import (CompiledModule, LakeModule, Supplement, SupplementalModule, artifact_digests, closure_digest,
                         combined_digest, file_sha256, package_of)

# Seconds one module may take to compile: #208's shared dependency took 53 to 88 minutes to elaborate.
DEFAULT_COMPILE_TIMEOUT: int = 3 * 3600
KEY_FORMAT: str = "refuto-supplement.v1"
ENTRY_FILE: str = "entry.json"
LIB: str = "lib"
VIEWS: str = "views"
LAKE_COPIES: str = "lake"  # one read-only copy of each Lake file a view holds, named by its SHA-256
RUNS: str = "runs"  # one record per run that laid out a view (`Store.register`), read by `Store.prune`
SUPPLEMENT: str = "supplement"  # a run's own copy of its view (audit/project.py SUPPLEMENT_DIR)


def store_root() -> Path:
    """`<work>/build`: the store of compiled modules and their views."""
    return default_work() / "build"


class CompileStale(BaseModel):
    """The opt-in: compile the stale modules a test needs (`--compile-stale`), each within `timeout` seconds. A dry
    run resolves the work and looks the store up, and compiles nothing."""

    model_config = ConfigDict(frozen=True, extra="forbid")

    timeout: int = Field(default=DEFAULT_COMPILE_TIMEOUT, gt=0)
    dry_run: bool = False


class CompileStep(BaseModel):
    """One stale module: `hit` when the store holds it compiled from the same inputs, `miss` when it must be compiled.
    `bytes` is the size of its stored artifacts on a hit."""

    model_config = ConfigDict(frozen=True, extra="forbid")

    module: str
    store: Literal["hit", "miss"]
    bytes: int | None


class CompilePending(Exception):
    """A dry run found modules to compile; the targets are not classified until they are."""

    def __init__(self, project: Project, steps: Sequence[CompileStep], store: Path, store_bytes: int) -> None:
        missing = [step.module for step in steps if step.store == "miss"]
        super().__init__(f"{len(missing)} stale modules to compile: {', '.join(missing)}")
        self.project = project
        self.steps: tuple[CompileStep, ...] = tuple(steps)
        self.store = store
        self.store_bytes = store_bytes


class StoreError(RuntimeError):
    """A store entry does not hold what its record says."""


class StoreEntry(BaseModel):
    """`<key>/entry.json`: what the entry was compiled from, and its files' digests."""

    model_config = ConfigDict(frozen=True, extra="forbid")

    module: str
    key: str
    toolchain: str
    source: str
    source_sha256: str
    options: tuple[str, ...]
    imports: dict[str, str]
    closure: dict[str, str]
    artifacts: dict[str, str]
    seconds: float


@dataclass(frozen=True)
class _Inputs:
    """What a stale module is compiled from (`CompiledModule`), and the store key over it."""

    key: str
    source: str
    source_sha256: str
    options: tuple[str, ...]
    imports: dict[str, str]
    closure: dict[str, str]


def module_key(toolchain: str, lean_sha256: str, module: str, source_sha256: str, options: Sequence[str],
               imports: Mapping[str, str]) -> str:
    """The store key of a module compiled from these inputs: the toolchain and its Lean executable, the module name,
    its source, its options in order, and each import with its digest (`CompiledModule.imports`)."""
    data = [KEY_FORMAT, toolchain, lean_sha256, module, source_sha256, list(options), sorted(imports.items())]
    return hashlib.sha256(json.dumps(data).encode()).hexdigest()


def _place(source: Path, target: Path, *, link: bool) -> None:
    """Put a read-only `source` at `target`: a hard link when `link` and the file system allows, else a copy."""
    target.parent.mkdir(parents=True, exist_ok=True)
    if link:
        try:
            os.link(source, target)
            return
        except OSError as exc:
            if exc.errno not in (errno.EXDEV, errno.EPERM, errno.EMLINK):
                raise
    shutil.copyfile(source, target)
    target.chmod(0o444)


class RunLink(BaseModel):
    """`<store>/runs/<digest>.json`: a run that laid out a view of the store, the entries it holds and the view."""

    model_config = ConfigDict(frozen=True, extra="forbid")

    run: Path
    keys: tuple[str, ...]
    view: str | None  # the view's directory name under `views/`; None for a view outside the store


class PruneReport(BaseModel):
    """What `refuto cache prune` deleted, or with `dry_run` would delete."""

    model_config = ConfigDict(frozen=True, extra="forbid")

    store: Path
    dry_run: bool
    runs: list[Path]  # the recorded runs that still hold their supplemental build
    kept: list[str]  # the entries those runs reference
    removed: list[str]  # the entries no recorded run references
    removed_views: list[str]
    removed_lake_copies: int  # copies of Lake files that no view, entry or run links any more
    forgotten_runs: int  # records of runs whose directory or `supplement/` is gone
    bytes_before: int  # `Store.total` before pruning
    bytes_freed: int  # what the deleted files held on disk in the store


def _disk_bytes(roots: Sequence[Path], exclude: Sequence[Path] = ()) -> int:
    """Bytes of the files under `roots`, each inode once, leaving out the trees `exclude` names."""
    seen: set[tuple[int, int]] = set()
    total = 0
    for root in roots:
        if not root.is_dir():
            continue
        for path in root.rglob("*"):
            if any(path.is_relative_to(skipped) for skipped in exclude) or not path.is_file() or path.is_symlink():
                continue
            info = path.stat()
            if (info.st_dev, info.st_ino) not in seen:
                seen.add((info.st_dev, info.st_ino))
                total += info.st_size
    return total


@dataclass(frozen=True)
class Store:
    root: Path

    def olean(self, key: str, module: str) -> Path:
        return self.root / key / LIB / module_file(module, ".olean")

    def lookup(self, key: str, module: str) -> StoreEntry | None:
        """The entry compiled from the inputs `key` stands for, checked against its record; None if there is none."""
        record = self.root / key / ENTRY_FILE
        if not record.is_file():
            return None
        entry = StoreEntry.model_validate_json(record.read_bytes())
        if (entry.key, entry.module) != (key, module):
            raise StoreError(f"{record}: records {entry.module} under {entry.key}, not {module} under {key}")
        try:
            found = artifact_digests(self.olean(key, module))
        except FileNotFoundError as exc:
            raise StoreError(f"{self.root / key}: an artifact is missing: {exc}") from exc
        if found != entry.artifacts:
            raise StoreError(f"{self.root / key}: its artifacts are not those {ENTRY_FILE} records")
        return entry

    def size(self, key: str) -> int:
        return sum(path.stat().st_size for path in (self.root / key).rglob("*") if path.is_file())

    def total(self) -> int:
        """Bytes the store holds on disk, views included: a file that several hard links in the store name (an
        entry's artifact and its views') counts once."""
        return _disk_bytes([self.root])

    def register(self, run: Path, supplement: Supplement) -> None:
        """Record that the run `run` laid out `supplement`, a view of this store, so `prune` keeps its entries and
        view while the run's copy (`<run>/supplement/`) exists."""
        keys = tuple(sorted(entry.key for entry in supplement.compiled().values()))
        view = supplement.dir.name if supplement.dir.parent == self.root / VIEWS else None
        link = RunLink(run=run.resolve(), keys=keys, view=view)
        directory = self.root / RUNS
        directory.mkdir(parents=True, exist_ok=True)
        name = hashlib.sha256(str(link.run).encode()).hexdigest()
        with tempfile.NamedTemporaryFile("w", dir=directory, prefix=".tmp-run-", delete=False) as handle:
            handle.write(link.model_dump_json(indent=2) + "\n")
        Path(handle.name).replace(directory / f"{name}.json")

    def prune(self, *, dry_run: bool = False) -> PruneReport:
        """Delete the entries and views no recorded run references, with their logs and locks, and the records of
        runs that are gone. A run is referenced while its `supplement/` exists: it holds its own links to the
        compiled files, so pruning never changes what a run replays. With `dry_run`, delete nothing."""
        before = self.total()
        live: list[RunLink] = []
        gone: list[Path] = []
        if (self.root / RUNS).is_dir():
            for record in sorted((self.root / RUNS).glob("*.json")):
                link = RunLink.model_validate_json(record.read_bytes())
                if (link.run / SUPPLEMENT).is_dir():
                    live.append(link)
                else:
                    gone.append(record)
        kept_keys = {key for link in live for key in link.keys}
        kept_views = {link.view for link in live if link.view is not None}
        entries = sorted(path.name for path in self.root.iterdir() if (path / ENTRY_FILE).is_file()) \
            if self.root.is_dir() else []
        removed = [key for key in entries if key not in kept_keys]
        views = sorted(path for path in (self.root / VIEWS).iterdir() if path.is_dir() and
                       not path.name.startswith(".")) if (self.root / VIEWS).is_dir() else []
        dropped_views = [path for path in views if path.name not in kept_views]
        doomed = [*(self.root / key for key in removed), *(self.root / "logs" / key for key in removed),
                  *dropped_views]
        orphans = self._orphaned_lake_copies(doomed)
        freed = before - _disk_bytes([self.root], exclude=[*doomed, *orphans])
        if not dry_run:
            for key in removed:
                with self.lock(key):
                    shutil.rmtree(self.root / key)
                    shutil.rmtree(self.root / "logs" / key, ignore_errors=True)
                (self.root / f".{key}.lock").unlink(missing_ok=True)
            for path in dropped_views:
                shutil.rmtree(path)
            for path in orphans:
                path.unlink()
            for record in gone:
                record.unlink()
        return PruneReport(store=self.root, dry_run=dry_run, runs=[link.run for link in live],
                           kept=sorted(kept_keys.intersection(entries)), removed=removed,
                           removed_views=[path.name for path in dropped_views],
                           removed_lake_copies=len(orphans), forgotten_runs=len(gone),
                           bytes_before=before, bytes_freed=freed)

    def lake_copy(self, source: Path, digest: str) -> Path:
        """The store's copy of the Lake file `source`, whose SHA-256 must be `digest`: copied once, never linked, since a
        later `lake build` may rewrite Lake's file in place. ProjectError if the file changed before it was copied."""
        directory = self.root / LAKE_COPIES
        target = directory / digest
        if target.is_file():
            return target
        directory.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(prefix=".tmp-lake-", dir=directory) as tmp:
            staging = Path(tmp) / digest
            shutil.copyfile(source, staging)
            staging.chmod(0o444)
            if file_sha256(staging) != digest:
                raise ProjectError(f"{source}: Lake's artifact changed while it was copied")
            staging.replace(target)
        return target

    def _orphaned_lake_copies(self, doomed: Sequence[Path]) -> list[Path]:
        """The Lake copies that nothing outside `doomed` links: their only other names are under the doomed trees."""
        directory = self.root / LAKE_COPIES
        if not directory.is_dir():
            return []
        dropped: dict[tuple[int, int], int] = {}
        for root in doomed:
            if root.is_dir():
                for path in root.rglob("*"):
                    if path.is_file() and not path.is_symlink():
                        info = path.stat()
                        dropped[(info.st_dev, info.st_ino)] = dropped.get((info.st_dev, info.st_ino), 0) + 1
        orphans: list[Path] = []
        for path in sorted(directory.iterdir()):
            if path.is_file() and not path.name.startswith("."):
                info = path.stat()
                if info.st_nlink - dropped.get((info.st_dev, info.st_ino), 0) <= 1:
                    orphans.append(path)
        return orphans

    @contextmanager
    def lock(self, key: str) -> Iterator[None]:
        """Hold the key's lock: one process compiles a module at a time, and the next finds its entry."""
        self.root.mkdir(parents=True, exist_ok=True)
        with (self.root / f".{key}.lock").open("a") as handle:
            fcntl.flock(handle, fcntl.LOCK_EX)
            try:
                yield
            finally:
                fcntl.flock(handle, fcntl.LOCK_UN)

    def put(self, entry: StoreEntry, olean: Path) -> None:
        """Store the artifacts compiled to `olean` under the entry's key, whole or not at all."""
        target = self.root / entry.key
        self.root.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(prefix=".tmp-entry-", dir=self.root) as tmp:
            staging = Path(tmp) / "entry"
            for suffix, path in artifact_files(olean):
                _place(path, staging / LIB / module_file(entry.module, suffix), link=False)
            (staging / ENTRY_FILE).write_text(entry.model_dump_json(indent=2) + "\n")
            try:
                staging.rename(target)
            except OSError as exc:
                if exc.errno not in (errno.EEXIST, errno.ENOTEMPTY) or not target.is_dir():
                    raise
        if self.lookup(entry.key, entry.module) is None:
            raise StoreError(f"{target}: the entry was not stored")


def module_name(parts: Sequence[str]) -> str:
    """The module a source path names, its parts without `.lean`; a part that is not a plain identifier is quoted,
    which `module_file` and Lake read back as the same part."""
    def plain(part: str) -> bool:
        return (part[:1].isalpha() or part[:1] == "_") and all(c.isalnum() or c in "_'!?" for c in part)
    return ".".join(part if plain(part) else f"«{part}»" for part in parts)


@dataclass
class _Walk:
    stale: dict[str, list[str]] = field(default_factory=dict)  # stale module -> its project-local direct imports
    sources: dict[str, tuple[Path, Path]] = field(default_factory=dict)  # stale module -> (source root, path in it)
    current: list[str] = field(default_factory=list)  # Lake-current modules the stale and needed ones rest on
    # Per current module, the Lake modules of its compiled closure with their `combined_digest`s (`lake_closures`).
    closures: dict[str, dict[str, str]] = field(default_factory=dict)

    def order(self) -> list[str]:
        """The stale modules, each after the stale modules it imports."""
        done: dict[str, None] = {}

        def visit(module: str) -> None:
            if module in done:
                return
            for imported in self.stale[module]:
                if imported in self.stale:
                    visit(imported)
            done[module] = None
        for module in self.stale:
            visit(module)
        return list(done)


@dataclass
class Supplementer:
    """The supplemental build of one plan: `ensure` it holds what a set of modules needs, as often as the planner
    learns of more."""

    project: Project  # the Lake project, without a supplemental build
    work: Path  # scratch for Lean's logs
    options: CompileStale
    store: Store = field(default_factory=lambda: Store(store_root()))
    needed: dict[str, None] = field(default_factory=dict)
    outcomes: dict[str, tuple[Literal["hit", "miss"], float]] = field(default_factory=dict)  # key -> outcome

    def __post_init__(self) -> None:
        if self.project.supplement is not None:
            raise ValueError("a Supplementer starts from the Lake project without a supplemental build")
        self.lake = Lean(self.project, self.work / "cache")
        self._roots = self.lake.source_roots(self.work / "layout", include_packages=True)
        self._lean_sha256 = file_sha256(self.project.toolchain_dir / "bin" / "lean")

    def ensure(self, modules: Sequence[str]) -> Project:
        """The project with a supplemental build holding the stale modules that `modules`, and every module an
        earlier call was given, need; the project itself when Lake finds them all current. CompilePending on a dry
        run with modules to compile."""
        self.needed.update(dict.fromkeys(modules))
        walk = self._walk(list(self.needed))
        if not walk.stale:
            return self.project
        mirror = self._mirror(walk)
        resolved, steps = self._resolve(walk)
        if len(resolved) < len(walk.stale):
            if self.options.dry_run:
                raise CompilePending(self.project, steps, self.store.root, self.store.total())
            return self._compile(walk, mirror)
        return self._view(resolved, mirror, None)

    # --- the walk ---------------------------------------------------------------------------------------------

    def _source(self, module: str) -> tuple[Path, Path] | None:
        """The source root and the path in it that Lean finds `module`'s source at; None when no project root
        holds its package (a toolchain module)."""
        try:
            relative = module_file(module, ".lean")
        except ValueError as exc:
            raise ProjectError(f"invalid module name: {module!r}") from exc
        package = package_of(module)
        for root in self._roots:
            if (root / package).is_dir() or (root / f"{package}.lean").is_file():
                if not (root / relative).is_file():
                    raise ProjectError(f"{module}: no source {relative} in {root}")
                return root, relative
        return None

    def _imports(self, module: str, root: Path, relative: Path) -> list[str]:
        """The project-local modules `module` imports, resolved by Lean from their sources."""
        found: list[str] = []
        host_root = self.project.root
        for path in self.lake.release_imports(root, relative, self.work / "imports", include_packages=True):
            source = host_root / path
            # The deepest root first: the project root holds `.lake/packages/*`, whose modules are named from their own.
            for candidate in sorted(self._roots, key=lambda root: len(root.parts), reverse=True):
                if source.is_relative_to(candidate):
                    parts = source.relative_to(candidate).with_suffix("").parts
                    name = module_name(parts)
                    if self._source(name) == (candidate, source.relative_to(candidate)):
                        found.append(name)
                        break
            else:
                raise ProjectError(f"{module}: its import {path} is in no Lake source root")
        return found

    def _walk(self, needed: Sequence[str]) -> _Walk:
        walk = _Walk()
        known: set[str] = set()
        pending = list(needed)
        while pending:
            batch = [m for m in dict.fromkeys(pending) if m not in known and self._source(m) is not None]
            known.update(pending)
            pending = []
            if not batch:
                break
            if self.lake.lake_current(self.work / "lake", batch, log="lake-no-build.batch.log"):
                walk.current.extend(batch)
                continue
            for module in batch:
                if self.lake.lake_current(self.work / "lake", [module], log=f"lake-no-build.{module}.log"):
                    walk.current.append(module)
                    continue
                where = self._source(module)
                assert where is not None
                walk.sources[module] = where
                walk.stale[module] = self._imports(module, *where)
                pending.extend(walk.stale[module])
        return walk

    def _mirror(self, walk: _Walk) -> dict[str, LakeModule]:
        """Lake's current modules of the stale modules' packages in the closures the run reads, to copy beside them.
        Records each current module's Lake closure in `walk.closures`."""
        packages = {package_of(module) for module in walk.stale}
        found: dict[str, LakeModule] = {}
        inside = Path(INSIDE)
        for module, closure in (closures(self.project, walk.current) if walk.current else {}).items():
            lake: dict[str, str] = {}
            for name, raw in closure.items():
                path = Path(raw)
                if not path.is_relative_to(inside):
                    continue  # the toolchain's, which the key covers by the toolchain
                if name in walk.stale:
                    raise ProjectError(f"{name}: Lake finds a module that imports it current, but not {name} itself")
                relative = path.relative_to(inside)
                digests = artifact_digests(self.project.root / relative)
                lake[name] = combined_digest(digests)
                if name not in found and package_of(name) in packages:
                    found[name] = LakeModule(path=relative.as_posix(), artifacts=digests)
            walk.closures[module] = lake
        return found

    # --- keys and the store -------------------------------------------------------------------------------------

    def _key(self, module: str, walk: _Walk, keys: Mapping[str, str]) -> _Inputs | None:
        """The inputs and store key of a stale module; None while a stale import has no key yet. `keys` gives the
        stale modules resolved so far. A compiled import counts by its key, which covers its own imports, and a Lake
        import by its whole compiled closure, since an `.olean` holds only its own module's declarations."""
        root, relative = walk.sources[module]
        source = root / relative
        owner = _package_owner(self.project.root, source.resolve())
        options = module_options(owner, module)
        if options is None:
            raise ProjectError(f"{module}: Refuto cannot reproduce how Lake compiles it (plugins, dynamic libraries, "
                               f"extra Lean arguments, per-library options, or a Lake setup older than the "
                               f"lakefile); build it with `lake build {module}`")
        imports: dict[str, str] = {}
        lake: dict[str, str] = {}
        for imported in walk.stale[module]:
            if imported in walk.stale:
                if imported not in keys:
                    return None
                imports[imported] = keys[imported]
                continue
            below = walk.closures.get(imported)
            if below is None:
                raise ProjectError(f"{module}: Lake finds its import {imported} current but gives no closure for it")
            imports[imported] = closure_digest(below)
            lake.update(below)
        source_sha256 = file_sha256(source)
        key = module_key(self.project.toolchain, self._lean_sha256, module, source_sha256, options, imports)
        return _Inputs(key, source.relative_to(self.project.root).as_posix(), source_sha256, options, imports, lake)

    def _resolve(self, walk: _Walk) -> tuple[dict[str, StoreEntry], list[CompileStep]]:
        """The stale modules the store holds, in compile order, and a step for each."""
        keys: dict[str, str] = {}
        resolved: dict[str, StoreEntry] = {}
        steps: list[CompileStep] = []
        for module in walk.order():
            inputs = self._key(module, walk, keys)
            entry = None if inputs is None else self.store.lookup(inputs.key, module)
            if entry is None:
                steps.append(CompileStep(module=module, store="miss", bytes=None))
                continue
            resolved[module] = entry
            keys[module] = entry.key
            steps.append(CompileStep(module=module, store="hit", bytes=self.store.size(entry.key)))
        return resolved, steps

    def _compile(self, walk: _Walk, mirror: Mapping[str, LakeModule]) -> Project:
        """Compile the modules the store lacks, dependencies first, in a working copy of the view."""
        self.store.root.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(prefix=".tmp-view-", dir=self.store.root) as tmp:
            overlay = Path(tmp) / "view"
            overlay.mkdir()
            self._copy_mirror(mirror, overlay)
            keys: dict[str, str] = {}
            resolved: dict[str, StoreEntry] = {}
            for module in walk.order():
                inputs = self._key(module, walk, keys)
                assert inputs is not None  # every stale import comes earlier in the order
                with self.store.lock(inputs.key):
                    entry = self.store.lookup(inputs.key, module)
                    if entry is None:
                        entry = self._build(module, walk, overlay, inputs)
                        self.outcomes.setdefault(inputs.key, ("miss", entry.seconds))
                    else:
                        self._link_entry(entry, overlay)
                self.outcomes.setdefault(inputs.key, ("hit", 0.0))
                resolved[module] = entry
                keys[module] = entry.key
            return self._view(resolved, mirror, overlay)

    def _build(self, module: str, walk: _Walk, overlay: Path, inputs: _Inputs) -> StoreEntry:
        root, relative = walk.sources[module]
        key = inputs.key
        logs = self.store.root / "logs" / key
        start = time.monotonic()
        try:
            compiled = self.lake.compile(root, relative.as_posix(), overlay, logs, inputs.options,
                                         timeout=self.options.timeout)
        except LeanInvocationError as exc:
            if time.monotonic() - start < self.options.timeout:
                raise
            raise ProjectError(f"compiling {module} took longer than {self.options.timeout} s; see {logs}; give a "
                               f"larger --compile-timeout") from exc
        seconds = time.monotonic() - start
        if not compiled:
            raise ProjectError(f"{module} does not compile from its current source; see {logs}")
        olean = overlay / module_file(module, ".olean")
        entry = StoreEntry(module=module, key=key, toolchain=self.project.toolchain, source=inputs.source,
                           source_sha256=inputs.source_sha256, options=inputs.options, imports=inputs.imports,
                           closure=inputs.closure, artifacts=artifact_digests(olean), seconds=round(seconds, 3))
        self.store.put(entry, olean)
        return entry

    def _link_entry(self, entry: StoreEntry, view: Path) -> None:
        for suffix, path in artifact_files(self.store.olean(entry.key, entry.module)):
            _place(path, view / module_file(entry.module, suffix), link=True)

    def _copy_mirror(self, mirror: Mapping[str, LakeModule], view: Path) -> None:
        """Link the store's copy of each of Lake's files (`Store.lake_copy`) into the view."""
        for name, entry in mirror.items():
            for suffix, path in artifact_files(self.project.root / entry.path):
                digest = entry.artifacts.get(suffix)
                if digest is None:
                    raise ProjectError(f"{name}: Lake's artifact changed while it was copied")
                _place(self.store.lake_copy(path, digest), view / module_file(name, suffix), link=True)
            if artifact_digests(view / module_file(name, ".olean")) != entry.artifacts:
                raise ProjectError(f"{name}: Lake's artifact changed while it was copied")

    # --- the view -------------------------------------------------------------------------------------------

    def _view(self, resolved: Mapping[str, StoreEntry], mirror: Mapping[str, LakeModule],
              overlay: Path | None) -> Project:
        """Put the view of these modules in place (from `overlay`, or built anew), and the project that searches it."""
        modules: dict[str, SupplementalModule] = dict(mirror)
        for name, entry in resolved.items():
            store, seconds = self.outcomes.get(entry.key, ("hit", 0.0))
            modules[name] = CompiledModule(key=entry.key, source=entry.source, source_sha256=entry.source_sha256,
                                           options=entry.options, imports=entry.imports, closure=entry.closure,
                                           artifacts=entry.artifacts, store=store, seconds=seconds)
        identity = hashlib.sha256(json.dumps(sorted(
            (name, entry.origin, sorted(entry.artifacts.items())) for name, entry in modules.items())).encode()
                                  ).hexdigest()
        target = self.store.root / VIEWS / identity
        if not target.is_dir():
            target.parent.mkdir(parents=True, exist_ok=True)
            with tempfile.TemporaryDirectory(prefix=".tmp-view-", dir=self.store.root) as tmp:
                staging = overlay
                if staging is None:
                    staging = Path(tmp) / "view"
                    staging.mkdir()
                    self._copy_mirror(mirror, staging)
                    for entry in resolved.values():
                        self._link_entry(entry, staging)
                _check_view(staging, modules)
                try:
                    staging.rename(target)
                except OSError as exc:
                    if exc.errno not in (errno.EEXIST, errno.ENOTEMPTY) or not target.is_dir():
                        raise
        _check_view(target, modules)
        supplement = Supplement(dir=target, toolchain=self.project.toolchain, modules=modules)
        return dataclasses.replace(self.project, supplement=supplement)


def _check_view(view: Path, modules: Mapping[str, SupplementalModule]) -> None:
    """The view holds exactly these modules' artifacts, with their digests."""
    expected = {view / module_file(name, suffix) for name, entry in modules.items() for suffix in entry.artifacts}
    found = {path for path in view.rglob("*") if path.is_file() or path.is_symlink()}
    if found != expected:
        raise StoreError(f"{view}: holds {len(found)} files, not the {len(expected)} of its modules")
    for name, entry in modules.items():
        if artifact_digests(view / module_file(name, ".olean")) != entry.artifacts:
            raise StoreError(f"{view}: the artifacts of {name} are not those recorded")


def register_run(run: Path, supplement: Supplement) -> None:
    """Record in the store that `run` laid out `supplement` (`Store.register`)."""
    Store(store_root()).register(run, supplement)


def link_view(supplement: Supplement, destination: Path) -> Supplement:
    """Link (or copy) a supplemental build into `destination`, a new directory, so a run's replay does not depend on
    the store; the same build, at its new place."""
    destination.mkdir()
    for name, entry in supplement.modules.items():
        for suffix in entry.artifacts:
            relative = module_file(name, suffix)
            _place(supplement.dir / relative, destination / relative, link=True)
    _check_view(destination, supplement.modules)
    return supplement.model_copy(update={"dir": destination})
