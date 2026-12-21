"""A prebuilt Lake project in any directory, run as a `Package` with its own toolchain.

The sandbox mounts the project read-only at /work/project and its elan
toolchain at /toolchain; Refuto never writes into the project. An artifact
build (`ArtifactBuild`) is the same with compiled import directories and no
Lake files: Lean runs with LEAN_PATH set to the directories, and Lake never. A Lake project may carry a
supplemental build (kernel/supplement.py): the modules Refuto compiled because Lake found them stale, mounted
read-only and searched before Lake's paths. `record` keeps its provenance and the identity of each module's
compiled import closure, so a build that changed during an audit is noticed by `changed`.
"""
from __future__ import annotations

import hashlib
import os
import tomllib
from collections.abc import Sequence
from dataclasses import dataclass, field
from pathlib import Path
from typing import Annotated, Literal

from pydantic import BaseModel, ConfigDict, Field, ValidationError, model_validator

from .lean import (LAKE_CACHE, SUPPLEMENT_INSIDE, Lean, elan_toolchain, module_file, run_metadata,
                   sandbox_environment)
from .proof_view import ProofView
from .resources import sandbox_command
from .supplement import Supplement

INSIDE: str = "/work/project"
IMPORTS_INSIDE: str = "/work/imports"  # an artifact build's import directories are mounted at /work/imports/<n>
LAKEFILES: tuple[str, ...] = ("lakefile.toml", "lakefile.lean")
MANIFEST: str = "lake-manifest.json"


class ProjectError(ValueError):
    """The directory is not an auditable prebuilt Lake project; the message says what to do."""


class StaleBuild(ProjectError):
    """Lake finds these modules missing or stale; `lake build` or `--compile-stale` makes them current."""

    def __init__(self, modules: Sequence[str]) -> None:
        super().__init__("build the project first: lake build " + " ".join(modules))
        self.modules: tuple[str, ...] = tuple(modules)


@dataclass(frozen=True)
class Project:
    """Implements `kernel.lean.Package` for a directory the user built."""

    root: Path
    label: str
    toolchain: str
    toolchain_dir: Path
    lake_cache: Path | None = None
    """The host directory of a Lake artifact cache, mounted read-only at `LAKE_CACHE`; None when the project
    needs no cache. A package that writes to Lake's cache cannot build in the sandbox without it."""
    supplement: Supplement | None = field(default=None, hash=False)
    """The modules Refuto compiled because Lake found them stale, mounted read-only at `SUPPLEMENT_INSIDE` and
    searched before Lake's paths; None when every module the run needs is Lake's."""

    @property
    def name(self) -> str:
        return self.label

    @property
    def host_dir(self) -> Path:
        return self.root

    @property
    def inside(self) -> str:
        return INSIDE

    @property
    def pin(self) -> None:
        return None

    @property
    def path_prefix(self) -> str:
        return "/toolchain/bin"

    @property
    def cache_key(self) -> str:
        return "project-" + hashlib.sha256(f"{self.root}\0{self.toolchain}".encode()).hexdigest()[:16]

    @property
    def lean_path(self) -> str | None:
        return None

    @property
    def has_sources(self) -> bool:
        """Whether Lake can resolve, check and rebuild the sources: false for an artifact build."""
        return True

    def roots(self) -> dict[str, Path]:
        roots = {INSIDE: self.root, "/toolchain": self.toolchain_dir}
        if self.lake_cache is not None:
            roots[LAKE_CACHE] = self.lake_cache
        if self.supplement is not None:
            roots[SUPPLEMENT_INSIDE] = self.supplement.dir
        return roots

    def protected(self) -> tuple[Path, ...]:
        paths = [self.root, self.toolchain_dir]
        if self.lake_cache is not None:
            paths.append(self.lake_cache)
        if self.supplement is not None:
            paths.append(self.supplement.dir)
        return tuple(paths)


@dataclass(frozen=True)
class ArtifactBuild(Project):
    """Implements `kernel.lean.Package` for compiled import directories without Lake files.

    Lean runs with the pinned toolchain and LEAN_PATH set to `import_dirs` in order (the first that holds a module
    wins); Lake is never invoked. `root` is the first directory. The build is tested as supplied: nothing checks it
    against any source, and nothing that reads or rebuilds sources runs on it."""

    import_dirs: tuple[Path, ...] = ()

    @property
    def host_dir(self) -> Path:
        return self.import_dirs[0]

    @property
    def inside(self) -> str:
        return f"{IMPORTS_INSIDE}/0"

    @property
    def cache_key(self) -> str:
        key = "\0".join([*(str(d) for d in self.import_dirs), self.toolchain])
        return "artifacts-" + hashlib.sha256(key.encode()).hexdigest()[:16]

    @property
    def lean_path(self) -> str:
        return ":".join(f"{IMPORTS_INSIDE}/{n}" for n in range(len(self.import_dirs)))

    @property
    def has_sources(self) -> bool:
        return False

    def roots(self) -> dict[str, Path]:
        return {**{f"{IMPORTS_INSIDE}/{n}": d for n, d in enumerate(self.import_dirs)},
                "/toolchain": self.toolchain_dir}

    def protected(self) -> tuple[Path, ...]:
        return (*self.import_dirs, self.toolchain_dir)


class _PathPackage(BaseModel):
    type: Literal["path"]
    name: str
    dir: str


class _GitPackage(BaseModel):
    type: Literal["git"]
    name: str
    sub_dir: str | None = Field(default=None, alias="subDir")


def _checkout(name: str) -> str:
    """The directory Lake checks a git package out into: its name without the «» escape."""
    return name[1:-1] if len(name) >= 2 and name.startswith("«") and name.endswith("»") else name


class _LakeManifest(BaseModel):
    """The part of `lake-manifest.json` that says where the dependencies are; other fields are ignored."""

    packages_dir: str | None = Field(default=None, alias="packagesDir")  # None: Lake's default, .lake/packages
    packages: list[Annotated[_PathPackage | _GitPackage, Field(discriminator="type")]] = []


def _manifest(root: Path) -> _LakeManifest:
    try:
        return _LakeManifest.model_validate_json((root / MANIFEST).read_bytes())
    except ValidationError as exc:
        raise ProjectError(f"{root / MANIFEST}: this manifest format is not supported: {exc}") from exc


def elan_home() -> Path:
    home = os.environ.get("ELAN_HOME")
    return Path(home) if home else Path.home() / ".elan"


def env_lake_cache() -> Path | None:
    """The host directory of the Lake artifact cache named by `REFUTO_LAKE_CACHE`, if it is set."""
    value = os.environ.get("REFUTO_LAKE_CACHE")
    return Path(value).resolve() if value else None


def _check_label(label: str) -> None:
    if label.splitlines() != [label] or "\t" in label or "\0" in label:
        raise ProjectError(f"invalid project label {label!r}: expected a nonempty single line without tabs")


def _installed(elan: Path, toolchain: str) -> Path:
    toolchain_dir = elan_toolchain(elan, toolchain).resolve()
    if not (toolchain_dir / "bin" / "lean").is_file():
        raise ProjectError(f"toolchain {toolchain} is not installed: run `elan toolchain install {toolchain}`")
    return toolchain_dir


def open_project(root: Path, label: str | None = None, *, elan: Path | None = None,
                 lake_cache: Path | None = None, supplement: Supplement | None = None) -> Project:
    """The Lake project at `root`; with `supplement`, its modules are searched before Lake's paths."""
    root = root.resolve()
    label = root.name if label is None else label
    _check_label(label)
    if not root.is_dir():
        raise ProjectError(f"{root} is not a directory")
    if not (root / "lean-toolchain").is_file():
        raise ProjectError(f"{root} has no lean-toolchain: give the root of a Lake project")
    if not any((root / name).is_file() for name in LAKEFILES):
        raise ProjectError(f"{root} has no lakefile ({' or '.join(LAKEFILES)}): give the root of a Lake project")
    if not (root / MANIFEST).is_file():
        raise ProjectError(f"{root} has no {MANIFEST}: build it first with `lake build`")
    toolchain = (root / "lean-toolchain").read_text().strip()
    toolchain_dir = _installed(elan or elan_home(), toolchain)
    manifest = _manifest(root)
    for package in manifest.packages:
        if isinstance(package, _PathPackage):
            rel = Path(package.dir)
        else:
            rel = Path(manifest.packages_dir or ".lake/packages") / _checkout(package.name) / (package.sub_dir or "")
        where = (root / rel).resolve()
        if not where.is_relative_to(root):
            raise ProjectError(f"dependency {package.name} is at {where}, outside {root}: "
                               f"the sandbox sees only {root}; vendor it inside the project")
        if not where.is_dir():
            raise ProjectError(f"dependency {package.name} is missing at {where}: build {root} first with `lake build`")
    cache = lake_cache if lake_cache is not None else env_lake_cache()
    if cache is not None and not cache.is_dir():
        raise ProjectError(f"lake cache {cache} is not a directory")
    if supplement is not None:
        if not supplement.dir.is_dir():
            raise ProjectError(f"the supplemental build {supplement.dir} is missing")
        if supplement.dir.resolve().is_relative_to(root):
            raise ProjectError(f"the supplemental build {supplement.dir} is inside the project {root}")
    return Project(root, label, toolchain, toolchain_dir, cache, supplement)


def open_artifacts(import_dirs: Sequence[Path], toolchain: str, label: str | None = None, *,
                   elan: Path | None = None) -> ArtifactBuild:
    """The compiled import directories `import_dirs`, searched in order, run with the elan toolchain `toolchain` (a
    `lean-toolchain` line); the label defaults to the first directory's name."""
    if not import_dirs:
        raise ProjectError("an artifact build needs an import directory")
    dirs = tuple(path.resolve() for path in import_dirs)
    label = dirs[0].name if label is None else label
    _check_label(label)
    for path in dirs:
        if not path.is_dir():
            raise ProjectError(f"{path} is not a directory")
    if len(set(dirs)) != len(dirs):
        raise ProjectError(f"an import directory is given twice: {', '.join(map(str, dirs))}")
    if not toolchain or toolchain.splitlines() != [toolchain]:
        raise ProjectError(f"invalid toolchain {toolchain!r}: expected one `lean-toolchain` line")
    return ArtifactBuild(dirs[0], label, toolchain, _installed(elan or elan_home(), toolchain), import_dirs=dirs)


def _absent(value: object) -> bool:
    return value is None


class ProjectRef(BaseModel):
    """What another process needs to open the same `Project`: the arguments of `open_project`, or for an artifact
    build those of `open_artifacts`. `import_dirs` and `toolchain` are absent for a Lake project, so its record reads
    as before."""

    model_config = ConfigDict(frozen=True, extra="forbid")

    root: Path  # the Lake root, or an artifact build's first import directory
    label: str
    elan: Path
    lake_cache: Path | None = None
    # An artifact build's import directories, in search order, and its toolchain pin; absent for a Lake project.
    import_dirs: tuple[Path, ...] | None = Field(default=None, exclude_if=_absent)
    toolchain: str | None = Field(default=None, exclude_if=_absent)
    # The run's supplemental build (--compile-stale), searched before Lake's; absent without one.
    supplement: Supplement | None = Field(default=None, exclude_if=_absent)

    @model_validator(mode="after")
    def _one_kind_of_build(self) -> ProjectRef:
        if (self.import_dirs is None) != (self.toolchain is None):
            raise ValueError("an artifact build is referenced by its import directories and its toolchain together")
        if self.import_dirs is not None and (self.lake_cache is not None or self.supplement is not None
                                             or self.import_dirs[:1] != (self.root,)):
            raise ValueError("an artifact build's root is its first import directory, and it has no Lake cache "
                             "or supplemental build")
        return self

    @classmethod
    def of(cls, project: Project, elan: Path) -> ProjectRef:
        """The reference that opens `project` again with the elan installation `elan`."""
        if isinstance(project, ArtifactBuild):
            return cls(root=project.root, label=project.label, elan=elan, import_dirs=project.import_dirs,
                       toolchain=project.toolchain)
        return cls(root=project.root, label=project.label, elan=elan, lake_cache=project.lake_cache,
                   supplement=project.supplement)

    def open(self) -> Project:
        if self.import_dirs is not None and self.toolchain is not None:
            return open_artifacts(self.import_dirs, self.toolchain, self.label, elan=self.elan)
        return open_project(self.root, self.label, elan=self.elan, lake_cache=self.lake_cache,
                            supplement=self.supplement)


def has_package(project: Project, name: str) -> bool:
    if not project.has_sources:
        return False  # an artifact build has no Lake manifest
    return any(package.name == name for package in _manifest(project.root).packages)


class ProjectRecord(BaseModel):
    """Where a project came from and the identity of each audited module's compiled import closure."""

    model_config = ConfigDict(frozen=True, extra="forbid")

    path: str
    git_commit: str | None
    git_dirty: bool | None
    toolchain: str
    # The Lake manifest's digest; absent for an artifact build, which has none.
    manifest_sha256: str | None = Field(default=None, exclude_if=_absent)
    closures: dict[str, str]  # module -> ProofView identity of its import closure
    # An artifact build's import directories, in search order; absent for a Lake project.
    import_dirs: list[str] | None = Field(default=None, exclude_if=_absent)
    # The modules Refuto compiled because Lake found them stale (`--compile-stale`); absent when there are none.
    supplement: Supplement | None = Field(default=None, exclude_if=_absent)


def require_compiled(build: ArtifactBuild, modules: Sequence[str]) -> None:
    """Refuse modules none of the import directories holds. The supplied artifacts are tested as they are: nothing
    checks that they are current, since there is no source to check them against."""
    missing = [module for module in modules if not _compiled(build, module)]
    if missing:
        raise ProjectError(f"no compiled {', '.join(missing)} in the import directories "
                           f"{', '.join(map(str, build.import_dirs))}: give the directory that holds "
                           f"{'it' if len(missing) == 1 else 'them'} with --import-dir")


def require_built(lean: Lean, job: Path, modules: Sequence[str]) -> None:
    stale = [module for module in modules if not lean.build_current(job, module)]
    if stale:
        raise StaleBuild(stale)


def _compiled(build: ArtifactBuild, module: str) -> bool:
    try:
        olean = module_file(module, ".olean")
    except ValueError as exc:
        raise ProjectError(f"invalid module name: {module!r}") from exc
    return any((directory / olean).is_file() for directory in build.import_dirs)


def project_imports(lean: Lean, job: Path, modules: Sequence[str]) -> dict[str, bool]:
    """Project-local imports and whether Lake's resolved build search path contains their artifacts."""
    sources = lean.source_roots(job, include_packages=True)
    inside = Path(lean.up.inside)
    root = lean.up.host_dir.resolve()
    mounts = [(Path(path), host) for path, host in lean.up.roots().items()]
    # Each search-path entry on the host, and whether it is the project's: its Lake build or its supplemental build.
    artifacts: list[tuple[Path, Path]] = []
    for entry in lean.base.split(":"):
        if not entry:
            continue
        path = inside / entry
        for mounted, host in mounts:
            if path.is_relative_to(mounted):
                artifacts.append((host / path.relative_to(mounted), mounted))
                break
    local: dict[str, bool] = {}
    for module in dict.fromkeys(modules):
        try:
            binary, source = module_file(module, ".olean"), module_file(module, ".lean")
        except ValueError as exc:
            raise ProjectError(f"invalid module name: {module!r}") from exc
        # Lean takes a module from the first entry that holds its package's directory, as `Lean.lake_artifact`.
        package = binary.parts[0].removesuffix(".olean")
        holder = next(((directory, mounted) for directory, mounted in artifacts
                      if (directory / package).is_dir() or (directory / f"{package}.olean").is_file()), None)
        artifact = (None if holder is None or not (holder[0] / binary).is_file()
                    else (holder[0] / binary, holder[1] in (inside, Path(SUPPLEMENT_INSIDE))))
        found = [(directory / source).resolve() for directory in sources if (directory / source).is_file()]
        if artifact is not None and holder is not None and holder[1] == Path(SUPPLEMENT_INSIDE):
            # Refuto compiled it from the source the supplemental build records, or copied it from Lake's build.
            if not found:
                raise ProjectError(f"{module}: its supplemental build artifact has no source in the project")
        elif artifact is not None and artifact[1]:
            binary_path = artifact[0].resolve()
            if not binary_path.is_relative_to(root):
                raise ProjectError(f"{module}: build artifact is outside the project")
            owner = _package_owner(root, binary_path)
            if not any(path.is_relative_to(root) and _package_owner(root, path) == owner for path in found):
                raise ProjectError(f"{module}: project build artifact {artifact[0]} has no source; rebuild the project")
        if not found:
            continue
        if any(not path.is_relative_to(root) for path in found):
            raise ProjectError(f"{module}: source is outside the project")
        local[module] = artifact is not None and artifact[1]
    return local


def _package_owner(root: Path, path: Path) -> Path:
    """The nearest Lake package containing this workspace source or artifact."""
    for parent in path.parents:
        if parent == root or any((parent / file).is_file() for file in LAKEFILES):
            return parent
    return root


def require_imports_built(lean: Lean, job: Path, modules: Sequence[str]) -> None:
    """Refuse references to project sources that would read a missing or stale Lean artifact."""
    local = project_imports(lean, job, modules)
    unbuilt = [module for module, built in local.items() if not built]
    if unbuilt:
        raise StaleBuild(unbuilt)
    require_built(lean, job, list(local))


class _LakeSetup(BaseModel):
    name: str
    options: dict[str, str | bool | int] = {}
    plugins: list[object] = []
    dynlibs: list[str] = []


def module_options(root: Path, module: str) -> tuple[str, ...] | None:
    """The `-D` options Lake compiles `module` of the package at `root` with, from Lake's compiled setup (never its
    artifact paths, which bypass an overlay), else the package-wide options of `lakefile.toml`; None when they cannot
    be reproduced outside Lake: plugins, dynamic libraries, extra Lean arguments or per-library options. A setup
    older than the lakefile may hold options the lakefile has since changed, so it is not read."""
    setup = root / ".lake" / "build" / "ir" / (module.replace(".", "/") + ".setup.json")
    config_time = max((path.stat().st_mtime_ns for name in LAKEFILES if (path := root / name).is_file()), default=0)
    if setup.is_file() and setup.stat().st_mtime_ns >= config_time:
        data = _LakeSetup.model_validate_json(setup.read_bytes())
        if data.name != module or data.plugins or data.dynlibs:
            return None
        options = data.options
    else:
        config = root / "lakefile.toml"
        if not config.is_file():
            return None
        doc = tomllib.loads(config.read_text())
        # With no setup metadata, only package-wide Lean options can be verified here: the package and the
        # libraries that hold the module must set nothing else. A library the module is not in does not count.
        declared = doc.get("lean_lib", [])
        libraries = [row for row in declared if _library_holds(row, module)]
        if declared and not libraries:
            return None
        rows = [doc, *libraries]
        if any(row.get(key) for row in rows for key in ("moreLeanArgs", "weakLeanArgs", "plugins", "dynlibs")):
            return None
        options = doc.get("leanOptions", {})
        if any(row.get("leanOptions") for row in libraries):
            return None
    return tuple(f"{key}={str(value).lower() if isinstance(value, bool) else value}" for key, value in options.items())


def _library_holds(library: dict[str, object], module: str) -> bool:
    """Whether a `[[lean_lib]]` of `lakefile.toml` holds `module`: one of its globs matches it (`X` the module X,
    `X.*` X and its submodules, `X.+` its submodules only), its roots by default, and its name when it has none."""
    name = library.get("name")
    roots = library.get("roots", [name] if isinstance(name, str) else [])
    globs = library.get("globs", roots)
    if not isinstance(globs, list):
        return False
    for glob in globs:
        if not isinstance(glob, str):
            continue
        if glob.endswith(".*") and (module == glob[:-2] or module.startswith(glob[:-1])):
            return True
        if glob.endswith(".+") and module.startswith(glob[:-1]):
            return True
        if module == glob:
            return True
    return False


def _git_dirs(marker: Path) -> tuple[Path, Path]:
    """Accept ordinary repositories and Git's registered linked-worktree layout."""
    if not marker.is_symlink():
        if marker.is_dir():
            return marker, marker
        if marker.is_file():
            prefix, sep, location = marker.read_text().rstrip("\n").partition(": ")
            if sep and prefix == "gitdir" and location:
                candidate = marker.parent / location
                git = candidate.resolve(strict=True)
                common = git.parent.parent
                if (git.parent.name == "worktrees" and git.is_dir()
                        and not (git / "commondir").is_symlink() and (git / "commondir").is_file()
                        and (git / "commondir").read_text().strip() == "../.."
                        and not (git / "gitdir").is_symlink() and (git / "gitdir").is_file()
                        and (git / (git / "gitdir").read_text().rstrip("\n")).resolve() == marker):
                    return git, common
    raise ProjectError(f"{marker}: unsupported Git metadata layout")


def _git_provenance(root: Path) -> tuple[str | None, bool | None]:
    for worktree in (root, *root.parents):
        marker = worktree / ".git"
        try:
            marker.lstat()
        except FileNotFoundError:
            continue
        break
    else:
        return None, None
    if root.is_relative_to(marker):
        return None, None
    git, common = _git_dirs(marker)
    checkout = Path("/checkout")
    cwd = checkout / root.relative_to(worktree)
    # Keep the private Git directory under its common directory: Git resolves
    # worktree-specific refs using their location under common/worktrees.
    git_inside = Path("/git") / git.relative_to(common)
    mounts = [f"ro:{root}:{cwd}", f"ro:{common}:/git"]
    # Git needs the ancestor ignore/attribute files, but no sibling checkout data.
    for parent in root.parents:
        if not parent.is_relative_to(worktree):
            break
        for name in (".gitignore", ".gitattributes"):
            source = parent / name
            if not source.is_symlink() and source.is_file():
                mounts.append(f"ro:{source}:{checkout / source.relative_to(worktree)}")
    command = [*sandbox_command(), "none", str(cwd), *mounts, "--", "env",
               "GIT_CONFIG_NOSYSTEM=1", "GIT_CONFIG_GLOBAL=/dev/null", "GIT_TERMINAL_PROMPT=0",
               # Inside the sandbox the owner and inode stat fields need not match the host's index, so a full
               # check would rehash every tracked file; compare size and mtime only.
               "GIT_ALLOW_PROTOCOL=", "GIT_COMMON_DIR=/git", "git", "-c", "core.fsmonitor=false",
               "-c", "core.checkStat=minimal",
               "--no-optional-locks", f"--git-dir={git_inside}", "--work-tree=/checkout"]
    env = sandbox_environment(use_selected_runtime=True)

    def run(*args: str, unborn: bool = False) -> str | None:
        result = run_metadata([*command, *args], env=env)
        if result.returncode == 0:
            return result.stdout.strip()
        if unborn and result.returncode == 1 and not (result.stdout or result.stderr):
            return None
        raise ProjectError(f"{root}: sandboxed Git {args[0]} failed (exit status {result.returncode}): "
                           f"{result.stderr.strip()}")

    head = run("rev-parse", "--verify", "--quiet", "HEAD", unborn=True)
    return head, bool(run("status", "--porcelain", "--untracked-files=normal", "--", "."))


def record(project: Project, modules: Sequence[str], cache: Path, *, git: bool = True) -> ProjectRecord:
    """The build's provenance and the closure identity of each of `modules`.

    With `git` false, the sandboxed Git provenance is not measured and the record's `git_commit` and `git_dirty` are
    None: a check that compares a build with its record (`audit.project.build_changes`) compares its location,
    toolchain, Lake manifest and closures, never its Git state, so it need not contend for the checkout's `.git`."""
    if isinstance(project, ArtifactBuild):
        # No version control and no Lake manifest: the build is its pin and its closures' content.
        return ProjectRecord(path=str(project.root), git_commit=None, git_dirty=None, toolchain=project.toolchain,
                             import_dirs=[str(path) for path in project.import_dirs],
                             closures=ProofView.measure_project(project, cache / "views", modules))
    commit, dirty = _git_provenance(project.root) if git else (None, None)
    return ProjectRecord(
        path=str(project.root),
        git_commit=commit,
        git_dirty=dirty,
        toolchain=project.toolchain,
        manifest_sha256=hashlib.sha256((project.root / MANIFEST).read_bytes()).hexdigest(),
        closures=ProofView.measure_project(project, cache / "views", modules),
        supplement=project.supplement,
    )


def changed(before: ProjectRecord, after: ProjectRecord) -> list[str]:
    """The modules whose closure identity differs, or that only one record has."""
    return sorted(m for m in before.closures.keys() | after.closures.keys()
                  if before.closures.get(m) != after.closures.get(m))
