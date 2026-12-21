"""A supplemental build: the stale modules of a workspace that Refuto compiled itself, and the records that say from
what (docs/pipeline-en.md, "Compiling stale modules").

A test of a Lake workspace takes each module from Lake's build when Lake finds it current. With `--compile-stale`,
each module Lake finds stale is compiled by `lean -o` (no C) and kept in a content-keyed store
(kernel/supplemental_build.py). The modules a run uses are laid out in one directory, mounted read-only at
`SUPPLEMENT_INSIDE` and searched before Lake's paths. Lean takes every module of a package (a module name's first
component) from the first search-path entry that holds the package's directory, so the directory also holds a copy
of each current Lake module of a package that has a compiled module (`LakeModule`).

`Supplement.lake_targets` is the freshness check of such a mixed build: a compiled module is current while its
source, the toolchain, its compiled imports and every Lake module below its Lake imports are those it was compiled
from, and a copied Lake module while
Lake finds it current and its artifact is the one copied. This module imports no other part of Refuto than kernel.lean.
"""
from __future__ import annotations

import hashlib
import json
from collections.abc import Callable, Iterable, Mapping
from functools import lru_cache
from pathlib import Path
from typing import Annotated, Literal

from pydantic import BaseModel, ConfigDict, Field

from .lean import SUPPLEMENT_INSIDE, artifact_files, module_file

__all__ = ["SUPPLEMENT_INSIDE", "CompiledModule", "LakeModule", "Supplement", "SupplementChanged"]

# hit: the store held the module compiled from the same inputs; miss: this run compiled it.
type StoreOutcome = Literal["hit", "miss"]


class SupplementChanged(ValueError):
    """A supplemental module no longer matches the inputs it was compiled from, or is missing from the build."""


class _Record(BaseModel):
    model_config = ConfigDict(frozen=True, extra="forbid")


class CompiledModule(_Record):
    """A module Refuto compiled from the workspace's current source, and the inputs its store key covers."""

    origin: Literal["compiled"] = "compiled"
    key: str  # the store key (`module_key`)
    source: str  # the source file, relative to the project root
    source_sha256: str
    options: tuple[str, ...]  # the `-D` options it was compiled with, as Lake's setup gives them
    # Each project-local direct import -> the store key of a compiled import, else the digest of the Lake import's
    # whole compiled closure (`closure_digest`): an `.olean` holds its own declarations, not its imports', so a
    # dependency deeper down can change while the direct import's bytes do not.
    imports: dict[str, str]
    # Every Lake module in the closures of its Lake imports -> the digest of its artifacts (`combined_digest`).
    closure: dict[str, str]
    artifacts: dict[str, str]  # file suffix (`.olean`, ...) -> SHA-256 of the file
    store: StoreOutcome
    seconds: float  # compile time on a miss; 0 on a hit


class LakeModule(_Record):
    """A module Lake finds current, copied beside the compiled modules of its package."""

    origin: Literal["lake"] = "lake"
    path: str  # Lake's `.olean`, relative to the project root
    artifacts: dict[str, str]


type SupplementalModule = Annotated[CompiledModule | LakeModule, Field(discriminator="origin")]


def package_of(module: str) -> str:
    """The package directory Lean looks a module up by: its name's first component, unquoted."""
    try:
        return module_file(module, "").parts[0]
    except ValueError as exc:
        raise SupplementChanged(f"invalid module name: {module!r}") from exc


def file_sha256(path: Path) -> str:
    """The file's SHA-256, computed again only when its identity, size or times have moved."""
    info = path.stat()
    return _sha256(path, (info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns, info.st_ctime_ns))


@lru_cache(maxsize=65536)
def _sha256(path: Path, stamp: tuple[int, int, int, int, int]) -> str:
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def artifact_digests(olean: Path) -> dict[str, str]:
    """Each file Lean reads for the module compiled to `olean`, by suffix, with its SHA-256; FileNotFoundError if the
    `.olean` is missing."""
    return {suffix: file_sha256(path) for suffix, path in artifact_files(olean)}


def combined_digest(artifacts: Mapping[str, str]) -> str:
    """One digest of a module's artifacts (`artifact_digests`)."""
    return hashlib.sha256(json.dumps(sorted(artifacts.items())).encode()).hexdigest()


def closure_digest(modules: Mapping[str, str]) -> str:
    """One digest of a compiled closure: each module with its `combined_digest`."""
    return hashlib.sha256(json.dumps(sorted(modules.items())).encode()).hexdigest()


class Supplement(_Record):
    """A supplemental build directory and what each module in it is."""

    dir: Path  # host directory, laid out as a Lean search-path entry
    toolchain: str
    modules: dict[str, SupplementalModule]

    def packages(self) -> frozenset[str]:
        """The packages Lean takes from this directory alone."""
        return frozenset(package_of(module) for module in self.modules)

    def own_packages(self) -> frozenset[str]:
        """The packages of the project's own modules, not of a dependency under `.lake/packages`."""
        def dependency(entry: SupplementalModule) -> bool:
            return Path(entry.source if isinstance(entry, CompiledModule) else entry.path).parts[:2] == (
                ".lake", "packages")
        return frozenset(package_of(module) for module, entry in self.modules.items() if not dependency(entry))

    def compiled(self) -> dict[str, CompiledModule]:
        return {name: entry for name, entry in self.modules.items() if isinstance(entry, CompiledModule)}

    def lake_targets(self, module: str, root: Path, toolchain: str,
                     lake_file: Callable[[str], Path | None]) -> list[str]:
        """The modules Lake must find current for `module` to be current in this mixed build; SupplementChanged if a
        supplemental module in its closure no longer matches its inputs.

        `root` is the project on the host and `lake_file` gives the `.olean` Lake's search path holds for a module, or
        None. A module outside the supplement is Lake's to check, unless its package is in the supplement, where Lean
        would not find it."""
        if toolchain != self.toolchain:
            raise SupplementChanged(f"the supplemental build was compiled with {self.toolchain}, not {toolchain}")
        if module not in self.modules:
            if package_of(module) in self.packages():
                raise SupplementChanged(f"{module} is not in the supplemental build of its package")
            return [module]
        return self.check([module], root, lake_file)

    def check(self, modules: Iterable[str], root: Path, lake_file: Callable[[str], Path | None]) -> list[str]:
        """Check the supplemental `modules` and the supplemental modules they import; the Lake targets to check."""
        targets: dict[str, None] = {}
        seen: set[str] = set()
        pending = list(modules)
        while pending:
            name = pending.pop()
            if name in seen:
                continue
            seen.add(name)
            entry = self.modules[name]
            if isinstance(entry, LakeModule):
                if _digests(root / entry.path) != entry.artifacts:
                    raise SupplementChanged(f"{name}: Lake's artifact changed since it was copied")
                targets[name] = None
                continue
            source = root / entry.source
            if not source.is_file() or file_sha256(source) != entry.source_sha256:
                raise SupplementChanged(f"{name}: its source {entry.source} changed since Refuto compiled it")
            for imported, digest in entry.imports.items():
                found = self.modules.get(imported)
                if isinstance(found, CompiledModule) and found.key != digest:
                    raise SupplementChanged(f"{name}: its import {imported} is not the one it was compiled with")
                if found is not None:
                    pending.append(imported)
                else:
                    targets[imported] = None
            # The Lake modules below its Lake imports, transitively, as they were when it was compiled.
            for lake_module, digest in entry.closure.items():
                copied = self.modules.get(lake_module)
                artifact = root / copied.path if isinstance(copied, LakeModule) else lake_file(lake_module)
                current = _digests(artifact) if artifact is not None else None
                if current is None or combined_digest(current) != digest:
                    raise SupplementChanged(f"{name}: {lake_module}, which it imports, changed since Refuto compiled it")
        return list(targets)


def _digests(olean: Path) -> dict[str, str] | None:
    try:
        return artifact_digests(olean)
    except FileNotFoundError:
        return None
