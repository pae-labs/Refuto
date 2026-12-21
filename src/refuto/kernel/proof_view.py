"""The checker sees only the pinned toolchain and the host's import closure.

Like writer_sandbox.lean_view, resolve the closure before any proposal exists
in the sandbox. Unlike the writer view, restrict dependency packages too.
"""
from __future__ import annotations

import errno
import hashlib
import os
import posixpath
import shlex
import shutil
import signal
import stat
import subprocess
import tempfile
import time
from collections.abc import Callable, Sequence
from contextlib import suppress
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path

from pydantic import BaseModel, ConfigDict, Field

from .lean import (LAKE_OUT_OF_DATE, STARTED, LeanInvocationError, LeanResult, Package, artifact_files,
                   default_work, lake_current, module_file, package_environment, run_metadata, sandbox_environment)
from .resources import CLOSURE, resource, sandbox_command
from .supplement import SUPPLEMENT_INSIDE, Supplement, SupplementChanged

MAX_RESPONSE: int = 2 * 1024 * 1024
MAX_DIAGNOSTIC: int = 4000
MIB: int = 1024 * 1024
HOST_BINDS: tuple[Path, ...] = tuple(Path(p) for p in ("/usr", "/etc/alternatives", "/etc/ld.so.cache"))
RUNTIME_LIBS: tuple[str, ...] = ("libInit_shared.so", "libleanshared.so", "libleanshared_1.so")
LATER_RUNTIME_LIBS: tuple[str, ...] = ("libleanshared_2.so",)  # 4.17 and 4.22 have no such library
type Stamp = tuple[int, int, int, int, int]
type _Graph = dict[str, tuple[int, int, list[str]]]  # module -> (file size, mtime ns, direct imports)

GRAPH_INPUT_MOVED: int = 4
GRAPH_MOVED_MARKER: str = "refuto.closure moved: "


class BuildUnavailable(LeanInvocationError):
    """A project's compiled imports are missing, stale, or changed during capture."""


def _missing_import(output: str) -> bool:
    return ("unknown module prefix" in output or "is not a built module in the requested view:" in output
            or ("object file " in output and " does not exist" in output))


class ProofLimits(BaseModel):
    """Resource limits of one Lean check. The virtual memory cap counts the memory-mapped import closure too: it is
    `memory_mb`, or the view's bytes plus `working_mb` when that is more (`memory_cap_kib`)."""

    model_config = ConfigDict(strict=True, frozen=True, extra="forbid")

    seconds: int = Field(default=30, gt=0)
    memory_mb: int = Field(default=16384, ge=128)
    working_mb: int = Field(default=8192, ge=128)
    heartbeats: int = Field(default=200000, gt=0)
    depth: int = Field(default=800, gt=0)

    def memory_cap_kib(self, mapped_bytes: int) -> int:
        """The `ulimit -v` value (KiB) of a check whose view holds `mapped_bytes`. A view is fixed by its identity, so
        a replay of the same view gets the same cap."""
        mapped_mib = -(-mapped_bytes // MIB)
        return max(self.memory_mb, mapped_mib + self.working_mb) * 1024


def clean_detail(text: str) -> str:
    return "".join(c if c.isprintable() or c in "\n\t" else "�" for c in text[:MAX_DIAGNOSTIC])


def _toolchain(up: Package) -> Path:
    root = up.toolchain_dir
    if not (root / "bin/lean").is_file():
        raise LeanInvocationError(f"missing pinned Lean executable: {root / 'bin/lean'}")
    return root


def _protected_paths(*paths: Path) -> None:
    for path in (p.resolve() for p in paths):
        if any(path.is_relative_to(root) or root.is_relative_to(path) for root in HOST_BINDS):
            raise LeanInvocationError(f"protected proof path overlaps a system sandbox bind: {path}")


def _stamp(path: Path) -> Stamp:
    s = path.stat()
    if not stat.S_ISREG(s.st_mode):
        raise LeanInvocationError(f"not a regular compiled Lean input: {path}")
    return s.st_dev, s.st_ino, s.st_size, s.st_mtime_ns, s.st_ctime_ns


class _InputChanged(LeanInvocationError):
    """The input's filesystem identity changed while hashing."""


@lru_cache(maxsize=65536)
def _digest(path: Path, stamp: Stamp, stamp_of: Callable[[Path], Stamp] = _stamp) -> bytes:
    with path.open("rb") as f:
        result = hashlib.file_digest(f, "sha256").digest()
    if stamp_of(path) != stamp:
        raise _InputChanged(f"compiled Lean input changed while hashing: {path}")
    return result


def _mounts(toolchain: Path) -> list[str]:
    return [f"ro:{toolchain / directory}:/toolchain/{directory}" for directory in ("bin", "lib")]


def _view_roots(up: Package, toolchain: Path) -> dict[Path, Path]:
    """The package roots the proof view reads, plus the toolchain.

    A registry upstream's /work/home is its elan home: the view runs Lean from /toolchain instead."""
    roots = {Path(inside): host for inside, host in up.roots().items()
             if up.pin is None or inside != "/work/home"}
    roots[Path("/toolchain")] = toolchain
    return roots


def _closure(up: Package, toolchain: Path, imports: Sequence[str], overlay: Path | None,
             graph: _Graph | None = None) -> dict[str, str]:
    pinned = up.pin
    if pinned is not None:
        expected_commit, expected_toolchain = pinned
        current = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=up.host_dir,
                                          env=sandbox_environment(), text=True)
        if current.strip() != expected_commit or (up.host_dir / "lean-toolchain").read_text().strip() != expected_toolchain:
            raise LeanInvocationError(f"{up.name}: checkout or Lean toolchain does not match its Stage 0 pin")
    mounts = [*_mounts(toolchain), f"ro:{resource(CLOSURE)}:/closure.lean"]
    needs_lake = tuple(imports) != ("Lean",) or overlay is not None
    if needs_lake:
        mounts += [f"ro:{host}:{inside}" for inside, host in _view_roots(up, toolchain).items()
                   if inside != Path("/toolchain")]
    if overlay is not None:
        mounts.append(f"ro:{overlay}:/overlay")
    script = 'set -eu\nexport PATH="/toolchain/bin:$PATH"\nprintf "toolchain\\t"\nlean --version\n'
    fixed = up.lean_path  # a package with no Lake files names its LEAN_PATH; Lake is not run for it
    if needs_lake:
        script += (f'export LEAN_PATH={shlex.quote(fixed)}\n' if fixed is not None
                   else 'export LEAN_PATH="$(lake env printenv LEAN_PATH)"\n')
        if up.supplement is not None:
            script += f'export LEAN_PATH="{SUPPLEMENT_INSIDE}:$LEAN_PATH"\n'
    if overlay is not None:
        script += 'export LEAN_PATH="/overlay:$LEAN_PATH"\n'
    script += 'exec lean --run /closure.lean ' + ('all' if graph is None else 'graph') + ' "$@"\n'
    env = package_environment(up)
    got = run_metadata(
        [*sandbox_command(), "none", up.inside if needs_lake else "/toolchain", *mounts, "--", "bash", "-c", script, "_", *imports],
        env=env, stdin=subprocess.DEVNULL if pinned is None else None)
    if got.returncode != 0:
        detail = got.stdout + got.stderr
        moved = (graph is not None and got.returncode == GRAPH_INPUT_MOVED
                 and any(line.startswith(GRAPH_MOVED_MARKER) for line in got.stderr.splitlines()))
        unavailable_import = got.returncode == 1 and _missing_import(detail)
        error = (BuildUnavailable if pinned is None and got.stdout.startswith("toolchain\tLean (version ")
                 and (moved or unavailable_import) else LeanInvocationError)
        # Lean's error first: the rows of the graph read before it would push it past the diagnostic limit.
        raise error(f"cannot resolve pinned imports for {up.name}: {clean_detail(got.stderr + got.stdout)}")
    result: dict[str, str] = {}
    version, sep, rows = got.stdout.partition("\n")
    if pinned is not None:
        expected_version = pinned[1].rsplit(":v", 1)[-1]
        if not sep or not version.startswith(f"toolchain\tLean (version {expected_version},"):
            raise LeanInvocationError(f"installed Lean does not match the pinned version {expected_version}: {version!r}")
    for row in rows.splitlines():
        if graph is None:
            name, sep, path = row.partition("\t")
        else:
            name, sep, parts = row.partition("\t")
            try:
                path, size, mtime, *module_imports = parts.split("\t")
                graph[name] = int(size), int(mtime), module_imports
            except ValueError as exc:
                raise LeanInvocationError(f"invalid row in Lean import graph: {row!r}") from exc
        if not sep or not path.endswith(".olean") or name in result:
            raise LeanInvocationError(f"invalid row in pinned Lean import closure: {row!r}")
        # The Lake of 4.17 gives LEAN_PATH relative to the package, where this ran.
        result[name] = posixpath.normpath(posixpath.join(up.inside, path))
    if missing := set(imports).difference(result):
        raise LeanInvocationError(f"pinned Lean closure omitted {', '.join(sorted(missing))}")
    if fixed is not None:
        # Compiled artifacts are tested as supplied: with no sources there is no freshness to check.
        local: list[str] = []
    elif pinned is None:
        root = Path(up.inside)
        # Lake checks each target's transitive dependencies; don't rewalk them as separate targets.
        local = [f"+{name}:olean" for name in dict.fromkeys(imports) if Path(result[name]).is_relative_to(root)]
        if up.supplement is not None:
            local += [f"+{name}:olean" for name in _supplement_targets(up, up.supplement, result)]
    else:
        root = Path(up.inside) / ".lake/build/lib/lean"
        local = [f"+{name}:olean" for name, path in result.items() if Path(path).is_relative_to(root)]

    def no_build() -> bool:
        status = run_metadata(
            [*sandbox_command(), "none", up.inside, *mounts, "--", "env", "PATH=/toolchain/bin:/usr/bin:/bin",
             "/toolchain/bin/lake", "build", "--no-build", *local],
            env=env, stdin=subprocess.DEVNULL if pinned is None else None)
        if status.returncode != 0:
            error = BuildUnavailable if pinned is None and status.returncode == LAKE_OUT_OF_DATE else LeanInvocationError
            raise error(f"pinned release build artifacts are not current: {clean_detail(status.stderr + status.stdout)}")
        return True

    # Every session opens a view: on a large project, Lake's check of the whole closure takes minutes.
    if local:
        lake_current(up, local, no_build)
    return result


def _supplement_targets(up: Package, supplement: Supplement, closure: dict[str, str]) -> list[str]:
    """The Lake modules to check for the supplemental modules of `closure` (`Supplement.check`); BuildUnavailable if
    one no longer matches the inputs it was compiled from."""
    roots = [(Path(inside), host) for inside, host in up.roots().items()]

    def host(module: str) -> Path | None:
        if module not in closure:
            return None
        path = Path(closure[module])
        return next((directory / path.relative_to(inside) for inside, directory in roots
                     if path.is_relative_to(inside)), None)

    mine = [name for name, path in closure.items() if Path(path).is_relative_to(SUPPLEMENT_INSIDE)]
    try:
        unknown = [name for name in mine if name not in supplement.modules]
        if unknown:
            raise SupplementChanged(f"not compiled for this run: {', '.join(unknown)}")
        if up.toolchain != supplement.toolchain:
            raise SupplementChanged(f"compiled with {supplement.toolchain}, not {up.toolchain}")
        return supplement.check(mine, up.host_dir, host)
    except SupplementChanged as changed:
        raise BuildUnavailable(f"the supplemental build is not current: {changed}") from changed


def _artifact(module: str, suffix: str) -> Path:
    try:
        return Path("lib/lean") / module_file(module, suffix)
    except ValueError as exc:
        raise LeanInvocationError(f"unexpected module name in pinned closure: {module}") from exc


def _inputs(modules: dict[str, str], up: Package, toolchain: Path, overlay: Path | None) -> dict[Path, Path]:
    roots = _view_roots(up, toolchain)
    if overlay is not None:
        roots[Path("/overlay")] = overlay
    libraries = [*RUNTIME_LIBS, *(lib for lib in LATER_RUNTIME_LIBS if (toolchain / "lib/lean" / lib).exists())]
    result = {Path("bin/lean"): (toolchain / "bin/lean").resolve(),
              **{Path("lib/lean") / lib: (toolchain / "lib/lean" / lib).resolve() for lib in libraries}}
    if any(not item.is_relative_to(toolchain.resolve()) for item in result.values()):
        raise LeanInvocationError("Lean runtime executable or library is outside the pinned toolchain")
    for module, raw in modules.items():
        path = Path(raw)
        for inside, host in roots.items():
            if path.is_relative_to(inside):
                source = host / path.relative_to(inside)
                break
        else:
            raise LeanInvocationError(f"module {module} has unexpected build output: {path}")
        root = host.resolve()
        for suffix, item in artifact_files(source):
            resolved = item.resolve()
            if not resolved.is_relative_to(root):
                raise LeanInvocationError(f"module {module} has a build file outside a pinned input")
            result[_artifact(module, suffix)] = resolved
    return result


def closures(up: Package, modules: Sequence[str]) -> dict[str, dict[str, str]]:
    """Per module of the project `up`, the compiled modules of its import closure and of `Lean`'s, each at its path
    inside the sandbox: what `ProofView.measure_project` measures."""
    return _closures(up, _toolchain(up), modules)[0]


def closure_identity(up: Package, closure: dict[str, str]) -> str:
    """The identity `ProofView.measure_project` gives a closure (`closures`), read from the files of `up` and its
    toolchain now. It covers the Lean executable, its runtime libraries and every compiled file of the closure."""
    return _measure(up, _toolchain(up), closure, None)[0]


def _closures(up: Package, toolchain: Path, modules: Sequence[str]) -> tuple[dict[str, dict[str, str]], _Graph]:
    graph: _Graph = {}
    artifacts = _closure(up, toolchain, ("Lean", *modules), None, graph)
    result: dict[str, dict[str, str]] = {}
    for module in dict.fromkeys(modules):
        closure: dict[str, str] = {}
        pending = ["Lean", module]
        while pending:
            name = pending.pop()
            if name not in closure:
                closure[name] = artifacts[name]
                pending.extend(graph[name][2])
        result[module] = closure
    return result, graph


def _objects() -> Path:
    """Content-addressed copies of snapshot files, shared by every proof view of this host. Views hard-link them, so
    views whose closures share Mathlib store it once instead of once per view."""
    return default_work() / "proof-objects"


def _place(source: Path, out: Path, digest: bytes, mode: int, store: Path | None) -> None:
    """Put `source`, whose content has `digest`, at `out` with `mode`: a hard link to its object in `store`, which this
    copies first if absent, or a fresh copy without a store.

    An object, once published, is never replaced: a concurrent `link` to an inode that a rename has just unlinked
    fails with ENOENT. So a copy is published with `link`, which fails if another process published first."""
    if store is None:
        shutil.copyfile(source, out)
        out.chmod(mode)
        return
    obj = store / f"{digest.hex()}-{mode:o}"
    if not obj.is_file():
        fd, name = tempfile.mkstemp(dir=store, prefix=".tmp-")
        os.close(fd)
        tmp = Path(name)
        try:
            shutil.copyfile(source, tmp)
            tmp.chmod(mode)
            with suppress(FileExistsError):
                os.link(tmp, obj)
        finally:
            tmp.unlink()
    os.link(obj, out)


def _snapshot_stamp(path: Path) -> Stamp:
    """`_stamp` without the change time, which moves whenever another view links or unlinks a shared object."""
    dev, ino, size, mtime, _ = _stamp(path)
    return dev, ino, size, mtime, 0


def _check_snapshot(target: Path, entries: dict[Path, bytes]) -> None:
    found: set[Path] = set()
    for directory, children, files in target.walk():
        for child in children:
            if (directory / child).is_symlink():
                raise LeanInvocationError(f"symlink in proof snapshot: {directory / child}")
        for name in files:
            path = directory / name
            rel = path.relative_to(target)
            if (path.is_symlink() or rel not in entries
                    or _digest(path, _snapshot_stamp(path), _snapshot_stamp) != entries[rel]):
                raise LeanInvocationError(f"unexpected or changed artifact in proof snapshot: {path}")
            found.add(rel)
    if found != entries.keys():
        raise LeanInvocationError(f"incomplete proof snapshot: {target}")


def _measure(up: Package, toolchain: Path, modules: dict[str, str], overlay: Path | None,
             graph: _Graph | None = None, digests: dict[Path, tuple[Stamp, bytes]] | None = None,
             ) -> tuple[str, dict[Path, Path], dict[Path, Stamp], dict[Path, bytes]]:
    """The closure's identity, its files and their stamps and digests. `digests` keeps the digest of each source file
    with the stamp it was read at, so closures that share files hash each file once; a changed stamp hashes it again."""
    sources = _inputs(modules, up, toolchain, overlay)
    stamps = {name: _stamp(source) for name, source in sources.items()}
    if graph is not None:
        for module in modules:
            entry = _artifact(module, ".olean")
            _, _, size, mtime, _ = stamps[entry]
            expected_size, expected_mtime, _ = graph[module]
            if (size, mtime) != (expected_size, expected_mtime):
                raise BuildUnavailable(f"compiled Lean input changed after resolving its imports: {sources[entry]}")
    try:
        entries: dict[Path, bytes] = {}
        for name, source in sources.items():
            cached = None if digests is None else digests.get(source)
            if cached is not None and cached[0] == stamps[name]:
                entries[name] = cached[1]
                continue
            entries[name] = _digest(source, stamps[name])
            if digests is not None:
                digests[source] = (stamps[name], entries[name])
    except _InputChanged as exc:
        if up.pin is not None:
            raise LeanInvocationError(str(exc)) from None
        raise BuildUnavailable(str(exc)) from exc
    h = hashlib.sha256()
    for name in sorted(entries):
        h.update(name.as_posix().encode() + b"\0" + entries[name])
    return h.hexdigest(), sources, stamps, entries


def _mapped_bytes(stamps: dict[Path, Stamp]) -> int:
    """The bytes of a view's files. Lean maps the compiled closure into memory when it imports it, and not only the
    `.olean`s: from Lean 4.27 the `.olean.private` and `.olean.server` parts and the `.ir` files are read too."""
    return sum(stamp[2] for stamp in stamps.values())


@dataclass(frozen=True)
class ProofView:
    root: Path
    identity: str
    mapped_bytes: int = 0  # the bytes of the view's files, which Lean maps into memory when it imports them

    @staticmethod
    def measure_project(up: Package, cache: Path, modules: Sequence[str]) -> dict[str, str]:
        """Measure each project's proof-view identity without creating a snapshot."""
        if not modules:
            return {}
        _protected_paths(*up.protected(), cache)
        toolchain = _toolchain(up)
        found, graph = _closures(up, toolchain, modules)
        identities: dict[str, str] = {}
        measured: dict[Path, Stamp] = {}
        digests: dict[Path, tuple[Stamp, bytes]] = {}
        for module, closure in found.items():
            key, sources, stamps, _ = _measure(up, toolchain, closure, None, graph, digests)
            for entry, source in sources.items():
                if measured.setdefault(source, stamps[entry]) != stamps[entry]:
                    raise BuildUnavailable(f"compiled Lean input changed while measuring: {source}")
            identities[module] = key
        for source, stamp in measured.items():
            if _stamp(source) != stamp:
                raise BuildUnavailable(f"compiled Lean input changed while measuring: {source}")
        return identities

    @staticmethod
    def measure_each(up: Package, cache: Path, modules: Sequence[str]) -> tuple[dict[str, str], dict[str, str]]:
        """`measure_project` that goes on past a closure it cannot measure: the identity of each closure it measured,
        and for each other module why not (an input missing, or one that changed while measuring). It makes the same
        checks, so with no failures the identities are those `measure_project` gives. Resolving the import graph is
        shared by every closure: if that fails (Lake finds the build out of date, an import is not built), it raises
        as `measure_project` does. A missing file outside the package's inputs is not a closure failure: it raises."""
        if not modules:
            return {}, {}
        _protected_paths(*up.protected(), cache)
        toolchain = _toolchain(up)
        found, graph = _closures(up, toolchain, modules)
        identities: dict[str, str] = {}
        failures: dict[str, str] = {}
        measured: dict[Path, Stamp] = {}
        readers: dict[Path, list[str]] = {}
        digests: dict[Path, tuple[Stamp, bytes]] = {}
        inputs = [path.resolve() for path in up.protected()]
        for module, closure in found.items():
            try:
                key, sources, stamps, _ = _measure(up, toolchain, closure, None, graph, digests)
            except (FileNotFoundError, NotADirectoryError) as exc:
                if exc.filename is None or not any(Path(exc.filename).resolve().is_relative_to(path)
                                                   for path in inputs):
                    raise
                failures[module] = f"cannot read {exc.filename}: {exc.strerror}"
                continue
            except BuildUnavailable as exc:
                failures[module] = str(exc)
                continue
            for entry, source in sources.items():
                readers.setdefault(source, []).append(module)
                if measured.setdefault(source, stamps[entry]) != stamps[entry]:
                    failures.setdefault(module, f"compiled Lean input changed while measuring: {source}")
            if module not in failures:
                identities[module] = key
        for source, stamp in measured.items():
            try:
                moved = _stamp(source) != stamp
            except FileNotFoundError:
                moved = True
            if moved:
                for module in readers[source]:
                    identities.pop(module, None)
                    failures.setdefault(module, f"compiled Lean input changed while measuring: {source}")
        return identities, failures

    @classmethod
    def prepare(cls, up: Package, cache: Path, imports: Sequence[str], forbidden: Sequence[str],
                overlay: Path | None) -> ProofView:
        store = _objects()
        _protected_paths(*up.protected(), cache, store)
        if overlay is not None:
            _protected_paths(overlay)
        toolchain = _toolchain(up)
        modules = _closure(up, toolchain, imports, overlay)
        leaked = sorted(m for m in modules if any(m == p or m.startswith(f"{p}.") for p in forbidden))
        if leaked:
            raise LeanInvocationError(f"forbidden modules in the pinned proof view: {', '.join(leaked)}")
        key, sources, stamps, entries = _measure(up, toolchain, modules, overlay)
        target = cache.resolve() / key
        if target.is_symlink():
            raise LeanInvocationError(f"symlink at proof snapshot root: {target}")
        if not target.is_dir():
            target.parent.mkdir(parents=True, exist_ok=True)
            store.mkdir(parents=True, exist_ok=True)
            with tempfile.TemporaryDirectory(dir=target.parent) as tmp:
                staging = Path(tmp) / "snapshot"
                staging.mkdir()
                shared = store if store.stat().st_dev == staging.stat().st_dev else None
                for name, source in sources.items():
                    out = staging / name
                    out.parent.mkdir(parents=True, exist_ok=True)
                    _place(source, out, entries[name], 0o555 if name == Path("bin/lean") else 0o444, shared)
                    if _stamp(source) != stamps[name]:
                        error = BuildUnavailable if up.pin is None else LeanInvocationError
                        raise error(f"compiled Lean input changed while snapshotting: {source}")
                # A shared object predates this view: check that every file holds the content measured above.
                _check_snapshot(staging, entries)
                try:
                    staging.rename(target)
                except OSError as exc:
                    if exc.errno not in (errno.EEXIST, errno.ENOTEMPTY) or not target.is_dir():
                        raise
                    _check_snapshot(target, entries)
        else:
            _check_snapshot(target, entries)
        return cls(target, key, _mapped_bytes(stamps))

    def run(self, work: Path, source: str, limits: ProofLimits, *, data: tuple[str, str]) -> tuple[LeanResult, bytes | None]:
        """Each invocation sees its own read-only input and empty writable output, never another job."""
        _protected_paths(work)
        work.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(prefix="proof-", dir=work.resolve()) as tmp:
            root = Path(tmp)
            inp, out = root / "input", root / "out"
            inp.mkdir()
            out.mkdir()
            (inp / "Check.lean").write_text(source, encoding="utf-8")
            name, text = data
            (inp / name).write_text(text, encoding="utf-8")
            script = (
                f'set -eu\nulimit -v {limits.memory_cap_kib(self.mapped_bytes)}\nulimit -t {limits.seconds + 1}\n'
                f'ulimit -f {MAX_RESPONSE // 1024}\nprintf "%s\\n" "{STARTED}"\n'
                f'exec timeout -k 1 {limits.seconds} /toolchain/bin/lean -j 1 '
                f'-DmaxHeartbeats={limits.heartbeats} -DmaxRecDepth={limits.depth} /input/Check.lean'
            )
            cmd = [*sandbox_command(), "none", "/input", f"ro:{self.root}:/toolchain",
                   f"ro:{inp}:/input", f"rw:{out}:/out", "--", "env", "-i", "PATH=/usr/bin:/bin",
                   "HOME=/tmp", "LANG=C.UTF-8", "bash", "-c", script]
            start = time.monotonic()
            with (root / "output.log").open("wb") as log:
                with subprocess.Popen(cmd, env=sandbox_environment(), stdin=subprocess.DEVNULL, stdout=log, stderr=log,
                                      start_new_session=True) as proc:
                    try:
                        status = proc.wait(timeout=limits.seconds + 3)
                    except subprocess.TimeoutExpired:
                        with suppress(ProcessLookupError):
                            os.killpg(proc.pid, signal.SIGKILL)
                        proc.wait()
                        status = 124
            with (root / "output.log").open("rb") as log:
                line = log.readline(MAX_DIAGNOSTIC).decode(errors="replace").strip()
                detail = line + "\n" + log.read(MAX_DIAGNOSTIC).decode(errors="replace")
            if line != STARTED and status != 124:
                raise LeanInvocationError(f"proof sandbox did not start Lean ({status}): {clean_detail(detail)}")
            output = out / "response.json"
            # The worker may control its output directory. Do not follow a symlink or block on a FIFO.
            payload = None
            if output.exists() or output.is_symlink():
                fd = os.open(output, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
                with os.fdopen(fd, "rb") as f:
                    if not stat.S_ISREG(os.fstat(f.fileno()).st_mode):
                        raise LeanInvocationError("proof sandbox returned a non-file response")
                    payload = f.read(MAX_RESPONSE + 1)
            return LeanResult(clean_detail(detail), status, time.monotonic() - start), payload
