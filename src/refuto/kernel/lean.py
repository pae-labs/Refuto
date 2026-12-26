"""Run Lean inside the Stage 0 sandbox, offline, the way scripts/stage0.sh does.

The command sees the upstream workspaces and the Lean toolchains read-only, and
one job directory read-write at /job. LEAN_PATH is read once per upstream from
`lake env` and cached. An overlay directory, when given, is mounted at /overlay
and searched before the upstream's build: that is how an edited definition
module replaces the original one (see planted.py)."""
from __future__ import annotations

import hashlib
import json
import os
import shlex
import signal
import stat
import subprocess
import threading
import time
from collections.abc import Callable, Sequence
from contextlib import suppress
from dataclasses import dataclass
from pathlib import Path
from typing import TYPE_CHECKING, Literal, Protocol

from .. import manifest
from .compat import adapt, prelude
from .job_files import write_job_file
from .resources import CLOSURE, default_work, resource, sandbox_command

if TYPE_CHECKING:
    from .supplement import Supplement

LAKE_OUT_OF_DATE: int = 3  # exit status of `lake build --no-build` when a target would be rebuilt
LAKE_CACHE: str = "/lake-cache"  # where a Lake artifact cache is mounted inside the sandbox
SUPPLEMENT_INSIDE: str = "/work/supplement"  # where a supplemental build (kernel/supplement.py) is mounted
LAKE_CURRENT: str = "lake-current.v1"  # work subdirectory of `lake build --no-build` answers (`lake_current`)
# Seconds for a sandboxed metadata query (Lake's paths, the import closure, Git status). None of them can loop; on a
# large project (148k tracked files) and a loaded host they took over two minutes, so the limit only catches a hang.
METADATA_TIMEOUT: float = 600


def sandbox_environment(*, use_selected_runtime: bool = False) -> dict[str, str]:
    """Do not inherit credentials, proxies, LEAN_PATH, or shell startup hooks."""
    env = {"PATH": os.defpath, "LANG": "C.UTF-8", "REFUTO_STAGE0_NO_HOST_TLS": "1"}
    if use_selected_runtime:
        env.update((key, os.environ[key]) for key in ("REFUTO_STAGE0_RUNTIME", "REFUTO_STAGE0_IMAGE")
                   if key in os.environ)
    else:
        env["REFUTO_STAGE0_RUNTIME"] = "bwrap"
    return env


def package_environment(package: Package) -> dict[str, str]:
    """The sandbox environment: the default one, with the package's Lake cache named when it has one.

    Lake asks its cache for a module's artifacts before it trusts the module's trace. A project whose
    lakefile writes to the cache cannot build without it: the project is mounted read-only, so the
    cache must be mounted read-only too, and named where Lake looks for it."""
    env = sandbox_environment()
    if package.lake_cache is not None:
        env["LAKE_CACHE_DIR"] = LAKE_CACHE
    return env


def elan_toolchain(elan: Path, toolchain: str) -> Path:
    """The directory elan installs `toolchain` (a `lean-toolchain` line) into."""
    return elan / "toolchains" / toolchain.replace("/", "--").replace(":", "---")


def module_file(module: str, suffix: str) -> Path:
    """The relative path of a module's file. A quoted part (`Project.«2d»`) names its file without the quotes, and
    a dot inside it is part of the name."""
    parts: list[str] = [""]
    quoted = False
    for char in module:
        if char == "«" and not quoted and not parts[-1]:
            quoted = True
        elif char == "»" and quoted:
            quoted = False
        elif char == "." and not quoted:
            parts.append("")
        else:
            parts[-1] += char
    if quoted or any(not part or part in (".", "..") or "/" in part or "\\" in part for part in parts):
        raise ValueError(f"unexpected module name: {module!r}")
    return Path(*parts[:-1], parts[-1] + suffix)


SIDECARS: tuple[str, ...] = (".olean", ".olean.private", ".olean.server", ".ir.sig", ".ir")


def artifact_files(olean: Path) -> list[tuple[str, Path]]:
    """The files Lean reads for the module compiled to `olean`, each with its suffix: the `.olean` itself, present or
    not, and each sidecar beside it."""
    files: list[tuple[str, Path]] = []
    for suffix in SIDECARS:
        item = olean.with_name(olean.name.removesuffix(".olean") + suffix)
        if suffix == ".olean" or item.is_file():
            files.append((suffix, item))
    return files


class Package(Protocol):
    """A built Lake package the sandbox runs Lean in: a pinned registry upstream or a project."""

    @property
    def name(self) -> str: ...  # label in records, ProofJob.upstream, cache key
    @property
    def host_dir(self) -> Path: ...  # the Lake package root on the host
    @property
    def inside(self) -> str: ...  # the same root inside the sandbox (cwd of every run)
    @property
    def toolchain(self) -> str: ...  # content of lean-toolchain
    @property
    def toolchain_dir(self) -> Path: ...  # host directory holding bin/lean
    @property
    def pin(self) -> tuple[str, str] | None: ...  # (commit, toolchain) of upstreams.toml; None for a project
    @property
    def path_prefix(self) -> str: ...  # put first on PATH in the sandbox; "" uses elan under /work/home
    @property
    def lake_cache(self) -> Path | None: ...  # host directory of a Lake artifact cache; None when the sandbox needs none
    @property
    def cache_key(self) -> str: ...  # LEAN_PATH cache file suffix
    @property
    def lean_path(self) -> str | None: ...  # LEAN_PATH inside the sandbox when the package fixes it; None: ask Lake
    @property
    def supplement(self) -> Supplement | None: ...  # modules Refuto compiled, searched before Lake's (kernel/supplement.py)
    def roots(self) -> dict[str, Path]: ...  # sandbox path -> host path, mounted read-only
    def protected(self) -> tuple[Path, ...]: ...  # host paths a proof scratch directory must not overlap


@dataclass(frozen=True)
class Upstream:
    name: str
    work: Path
    workspace: str
    lean_dir: str
    _pin: tuple[str, str] | None = None

    @property
    def host_dir(self) -> Path:
        d = self.work / "upstream" / self.workspace
        return d if self.lean_dir == "." else d / self.lean_dir

    @property
    def inside(self) -> str:
        d = f"/work/upstream/{self.workspace}"
        return d if self.lean_dir == "." else f"{d}/{self.lean_dir}"

    @property
    def toolchain(self) -> str:
        return self.pin[1]

    @property
    def toolchain_dir(self) -> Path:
        return elan_toolchain(self.work / "home/.elan", self.toolchain)

    @property
    def pin(self) -> tuple[str, str]:
        if self._pin is not None:
            return self._pin
        entry = manifest.upstreams()[self.name]
        return entry["commit"], entry["toolchain"]

    @property
    def path_prefix(self) -> str:
        return ""

    @property
    def lake_cache(self) -> Path | None:
        return None

    @property
    def cache_key(self) -> str:
        return self.name

    @property
    def lean_path(self) -> None:
        return None

    @property
    def supplement(self) -> None:
        return None

    def roots(self) -> dict[str, Path]:
        return {"/work/upstream": self.work / "upstream", "/work/home": self.work / "home"}

    def protected(self) -> tuple[Path, ...]:
        return (self.work,)


def load_upstream(name: str, work: Path | None = None, *, repo_root: Path | None = None) -> Upstream:
    pinned = manifest.upstreams() if repo_root is None else manifest.upstreams(repo_root)
    if name not in pinned:
        raise manifest.Bad(f"unknown upstream `{name}`")
    entry = pinned[name]
    return Upstream(name, work or default_work(), entry["workspace"], entry["lean_dir"],
                    (entry["commit"], entry["toolchain"]))


@dataclass
class LeanResult:
    output: str
    returncode: int
    seconds: float


class LeanInvocationError(RuntimeError):
    """Lean was not run to an outcome.

    Sandbox and launcher failures are not candidate or edit outcomes. A probe
    that exits before reaching its end marker is not an outcome either.
    """


class SandboxTimeout(Exception):
    """A sandboxed metadata command (`run_metadata`) outlived `METADATA_TIMEOUT` on every try.

    An infrastructure failure on a loaded host, not a property of the project: an agent session that meets it ends
    as `infra-error` (search/agent/session.py), and anywhere else it stops the command with this message."""


# Seconds to wait before each further try of a sandboxed metadata command that timed out: one more try.
METADATA_BACKOFF: tuple[float, ...] = (30.0,)


def run_metadata(command: Sequence[str], *, env: dict[str, str], stdin: int | None = subprocess.DEVNULL,
                 cwd: Path | None = None) -> subprocess.CompletedProcess[str]:
    """Run a sandboxed metadata query (Git status, Lake's paths, the import closure) to its exit, within
    `METADATA_TIMEOUT` seconds a try. A try that times out is run again after each pause of `METADATA_BACKOFF`;
    when the last one times out too, SandboxTimeout names the command and the time spent."""
    start = time.monotonic()
    for pause in (*METADATA_BACKOFF, None):
        try:
            return subprocess.run(list(command), env=env, stdin=stdin, cwd=cwd, capture_output=True, text=True,
                                  timeout=METADATA_TIMEOUT, check=False)
        except subprocess.TimeoutExpired:
            if pause is None:
                break
            time.sleep(pause)
    tries = len(METADATA_BACKOFF) + 1
    raise SandboxTimeout(f"a sandboxed metadata command timed out {tries} times ({METADATA_TIMEOUT:g} s each, "
                         f"{time.monotonic() - start:.0f} s in all): {shlex.join(command)}")


STARTED: str = "refuto.sandbox started"  # Printed inside the sandbox, before Lean.
Ending = Literal["exited", "stopped"]


def ending(res: LeanResult, log: Path) -> Ending:
    """Distinguish Lean's own exit statuses from timeouts, signals, and launch failures."""
    if res.returncode in (0, 1):
        return "exited"
    if res.returncode == 124 or res.returncode > 128:
        return "stopped"
    raise LeanInvocationError(f"Lean was not run (exit status {res.returncode}); see {log}")


def reached(res: LeanResult, marker: str, log: Path) -> bool:
    """Check that Lean completed the command that prints the end marker.

    Match at the start of a line. Include the trailing newline in `marker`
    to require a complete line, or a tab to require the start of a record.

    A stopped run returns False. An ordinary exit without the marker, such as
    when an import failed, is not an outcome of the commands in the file.
    """
    if ending(res, log) == "stopped":
        return False
    if not res.output.startswith(marker) and "\n" + marker not in res.output:
        raise LeanInvocationError(
            f"Lean exited with status {res.returncode} before the end of its file; see {log}")
    return True


def _tree_stamp(roots: Sequence[Path]) -> str | None:
    """A digest of the path, type, inode, size, modification and change time of every file under `roots`, through
    symbolic links and without `.git` directories; of a directory, only its path and entries, since its own times move
    with any scratch file. None if a file disappears while the tree is read."""
    h = hashlib.sha256()
    visited: set[tuple[int, int]] = set()
    pending: list[bytes] = [os.fsencode(root) for root in reversed(roots)]
    while pending:
        directory = pending.pop()
        try:
            info = os.stat(directory)
            if (info.st_dev, info.st_ino) in visited:
                continue
            visited.add((info.st_dev, info.st_ino))
            with os.scandir(directory) as listing:
                entries = sorted(listing, key=lambda entry: entry.name)
        except FileNotFoundError:
            return None
        except PermissionError:  # The sandbox runs as the same user: Lake cannot list it either.
            h.update(directory + b"\0unreadable\n")
            continue
        below: list[bytes] = []
        for entry in entries:
            if entry.name == b".git":
                continue
            link = entry.is_symlink()
            try:
                if link:
                    h.update(entry.path + b"\0-> " + os.readlink(entry.path) + b"\n")
                info = entry.stat()
            except FileNotFoundError:
                if not link:
                    return None
                h.update(entry.path + b"\0dangling\n")  # Lake cannot read through it either.
                continue
            if stat.S_ISDIR(info.st_mode):
                h.update(entry.path + b"\0directory\n")
                below.append(entry.path)
            else:
                h.update(b"%s\0%o %d %d %d %d %d\n" % (entry.path, info.st_mode, info.st_dev, info.st_ino, info.st_size,
                                                       info.st_mtime_ns, info.st_ctime_ns))
        pending.extend(reversed(below))
    return h.hexdigest()


def _lake_inputs(up: Package) -> list[Path]:
    """Every directory whose files `lake build --no-build` may read: the checkout, the toolchain, and the Lake cache,
    which Lake asks before it trusts a trace."""
    checkout = up.work / "upstream" / up.workspace if isinstance(up, Upstream) else up.host_dir
    roots = [checkout, up.toolchain_dir / "bin", up.toolchain_dir / "lib"]
    if up.lake_cache is not None:
        roots.append(up.lake_cache)
    return roots


def lake_current(up: Package, targets: Sequence[str], check: Callable[[], bool], log: Path | None = None) -> bool:
    """`check`, which runs `lake build --no-build` on `targets`, or the positive answer it gave for the same files.

    A positive answer is kept under `LAKE_CURRENT` in the work directory, keyed by the targets and the stamp of every
    file in `_lake_inputs`, when no stamp moved while Lake ran. A rebuild or edit moves a stamp, so the next check runs
    Lake again. A negative answer is not kept. With a cached answer, `log` says so."""
    roots = _lake_inputs(up)

    def key() -> str | None:
        stamp = _tree_stamp(roots)
        if stamp is None:
            return None
        data = json.dumps([LAKE_CURRENT, up.name, up.inside, up.toolchain, [str(root) for root in roots],
                           sorted(set(targets)), stamp])
        return hashlib.sha256(data.encode()).hexdigest()

    records = default_work() / LAKE_CURRENT
    before = key()
    if before is not None and (records / before).is_file():
        if log is not None:
            log.write_text(f"refuto: Lake found these targets current with the same files; record {before}\n")
        return True
    if not check():
        return False
    if before is not None and key() == before:
        records.mkdir(parents=True, exist_ok=True)
        (records / before).touch()
    return True


class Lean:
    def __init__(self, up: Package, cache: Path, cancel: threading.Event | None = None, *,
                 lean_path: str | None = None, source_path: str | None = None):
        """`lean_path` and `source_path`, when given, are the package's LEAN_PATH and LEAN_SRC_PATH inside the
        sandbox, which Lake is then not asked for: a package exported without its lakefile (audit/export.py)."""
        self.up = up
        self.cache = cache
        self.cancel = cancel
        self.source_path: str | None = source_path
        cache.mkdir(parents=True, exist_ok=True)
        cached = cache / f"lean_path.{up.cache_key}"
        if lean_path is None and up.lean_path is not None:
            # A package with no Lake files (kernel.project.ArtifactBuild): its compiled directories, and no sources.
            lean_path, self.source_path = up.lean_path, ""
        if lean_path is not None:
            self.base = self.lake_base = lean_path
            return
        if not cached.exists():
            log = f"{cached.name}.log"
            res = self._timed(cache, [], "lake env printenv LEAN_PATH", log, stdout_only=True)
            path = res.output.strip()
            if res.returncode != 0 or not path:
                raise LeanInvocationError(
                    f"cannot read LEAN_PATH for {up.name} (exit status {res.returncode}); see {cache / log}")
            cached.write_text(path + "\n")
        # Lake's search path; a supplemental build is searched before it.
        self.lake_base = cached.read_text().strip()
        self.base = self.lake_base if up.supplement is None else f"{SUPPLEMENT_INSIDE}:{self.lake_base}"

    def script(self, script: str) -> str:
        """The script as the sandbox runs it: the toolchain first on PATH, and the Lake cache named."""
        if self.up.path_prefix:
            script = f"export PATH={shlex.quote(self.up.path_prefix)}:$PATH; {script}"
        if self.up.lake_cache is not None:
            script = f"export LAKE_CACHE_DIR={shlex.quote(LAKE_CACHE)}; {script}"
        return script

    def _timed(self, job: Path, mounts: list[str], script: str, log: str, *,
               stdout_only: bool = False, timeout: float | None = None) -> LeanResult:
        start = time.monotonic()
        cancel = getattr(self, "cancel", None)
        log_path = job / log
        roots = self.up.roots()
        binds = [f"ro:{host}:{inside}" for inside, host in roots.items()]
        if "/work/home" not in roots:
            home = self.cache / "home"
            home.mkdir(exist_ok=True)
            binds.append(f"rw:{home}:/work/home")
        script = self.script(script)
        cmd = [*sandbox_command(), "none", self.up.inside, *binds,
               f"rw:{job}:/job", *mounts, "--", "bash", "-c", f"echo {shlex.quote(STARTED)}; {script}"]
        isolated = not isinstance(self.up, Upstream) and self.up.pin is None
        try:
            # A process killed at its timeout can stop in the middle of a character: such bytes are
            # replaced, and every marker the callers read is ASCII.
            child = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
                                     encoding="utf-8", errors="replace", start_new_session=timeout is not None or cancel is not None,
                                     stdin=subprocess.DEVNULL if isolated else None,
                                     env=sandbox_environment(use_selected_runtime=True) if isolated else None)
        except OSError as exc:
            write_job_file(log_path, f"{exc}\n")
            raise LeanInvocationError(f"could not launch the sandbox: {exc}; see {log_path}") from exc
        timed_out = False
        cancelled = False
        with child:
            try:
                while True:
                    if cancel is not None and cancel.is_set():
                        cancelled = True
                        with suppress(ProcessLookupError):
                            os.killpg(child.pid, signal.SIGKILL)
                        stdout, stderr = child.communicate()
                        break
                    remaining = max(0.0, start + timeout - time.monotonic()) if timeout is not None else None
                    wait = remaining if cancel is None else min(0.2, remaining) if remaining is not None else 0.2
                    try:
                        stdout, stderr = child.communicate(timeout=wait)
                        break
                    except subprocess.TimeoutExpired:
                        if cancel is not None and (remaining is None or remaining > 0.2):
                            continue
                        timed_out = True
                        with suppress(ProcessLookupError):
                            os.killpg(child.pid, signal.SIGKILL)
                        stdout, stderr = child.communicate()
                        break
            except KeyboardInterrupt:
                # A child in its own session missed the interrupt: stop it, so nothing it writes outlives the run.
                with suppress(ProcessLookupError):
                    os.killpg(child.pid, signal.SIGKILL)
                raise
        write_job_file(log_path, stdout + stderr)  # the command could write to `job`
        first, _, rest = stdout.partition("\n")
        elapsed = time.monotonic() - start
        if cancelled:
            raise LeanInvocationError(f"Lean run cancelled; see {log_path}")
        if timed_out:
            return LeanResult(stdout + stderr, 124, elapsed)
        if first != STARTED:
            raise LeanInvocationError(
                f"the sandbox did not start its command (exit status {child.returncode}); see {log_path}")
        return LeanResult(rest if stdout_only else rest + stderr, child.returncode, elapsed)

    def run(self, job: Path, text: str, overlay: Path | None = None, timeout: float = 900) -> LeanResult:
        job.mkdir(parents=True, exist_ok=True)
        write_job_file(job / "Batch.lean", adapt(text, self.up.toolchain))
        mounts = [f"ro:{overlay}:/overlay"] if overlay else []
        path = ("/overlay:" if overlay else "") + self.base
        # Lean exits after 100 errors by default, and every candidate that is not refuted logs
        # at least one: a batch would end before its axiom reports. 0 lifts the limit.
        # A toolchain without the option has no limit; `weak.` lets it pass.
        option = "weak.maxErrors" if prelude(self.up.toolchain) else "maxErrors"
        script = f"LEAN_PATH={shlex.quote(path)} timeout {timeout} lean -D{option}=0 /job/Batch.lean"
        return self._timed(job, mounts, script, "lean.log", timeout=timeout)

    def compile(self, src: Path, rel: str, overlay: Path, log_dir: Path,
                options: Sequence[str] = (), timeout: int = 3600) -> bool:
        """Compile src/rel to overlay/<rel>.olean, with overlay before the upstream build.

        Return True on success or False if Lean reported errors. A stopped compile
        says nothing about the module, so raise instead.
        """
        log_dir.mkdir(parents=True, exist_ok=True)
        olean = rel[: -len(".lean")] + ".olean"
        (overlay / olean).parent.mkdir(parents=True, exist_ok=True)
        flags = " ".join(f"-D{shlex.quote(o)}" for o in options)
        script = (f"LEAN_PATH={shlex.quote('/overlay:' + self.base)} timeout {timeout} "
                  f"lean {flags} --root=/src -o /overlay/{shlex.quote(olean)} /src/{shlex.quote(rel)}")
        log = "build." + rel.replace("/", ".") + ".log"
        res = self._timed(log_dir, [f"rw:{overlay}:/overlay", f"ro:{src}:/src"], script, log, timeout=timeout)
        if ending(res, log_dir / log) == "stopped":
            raise LeanInvocationError(
                f"compiling {rel} was stopped (exit status {res.returncode}); see {log_dir / log}")
        return res.returncode == 0

    def build_current(self, job: Path, module: str, timeout: float = 600) -> bool:
        """Whether the build output of `module` is current for the checkout, building nothing.

        `lake build --no-build` recomputes the input trace of every module in the
        closure (source text, imports, options, toolchain) and compares it with
        the trace the build recorded. It exits 0 if nothing would be rebuilt and
        `LAKE_OUT_OF_DATE` otherwise; any other status is not an answer.

        With a supplemental build, a module Refuto compiled is current while its
        inputs are those it was compiled from, and Lake is asked about the Lake
        modules they rest on (`Supplement.lake_targets`).
        """
        log = f"lake-no-build.{module}.log"
        supplement = self.up.supplement
        if supplement is None:
            return self.lake_current(job, [module], timeout, log=log)
        from .supplement import SupplementChanged

        try:
            targets = supplement.lake_targets(module, self.up.host_dir, self.up.toolchain, self.lake_artifact)
        except SupplementChanged as changed:
            job.mkdir(parents=True, exist_ok=True)
            (job / log).write_text(f"refuto: {changed}\n")
            return False
        return not targets or self.lake_current(job, targets, timeout, log=log)

    def lake_current(self, job: Path, modules: Sequence[str], timeout: float = 600, *, log: str) -> bool:
        """Whether Lake finds every one of `modules` current, in one `lake build --no-build` (`build_current`)."""
        job.mkdir(parents=True, exist_ok=True)
        targets = [f"+{module}:olean" for module in modules]

        def check() -> bool:
            res = self._timed(job, [], f"lake build --no-build {shlex.join(targets)}", log, timeout=timeout)
            if res.returncode not in (0, LAKE_OUT_OF_DATE):
                raise LeanInvocationError(f"`lake build --no-build` gave exit status {res.returncode}; see {job / log}")
            return res.returncode == 0

        return lake_current(self.up, targets, check, job / log)

    def lake_artifact(self, module: str) -> Path | None:
        """The host `.olean` Lean finds for `module` on Lake's search path, or None. Lean takes a module from the first
        entry that holds its package's directory (the name's first component), even if that entry lacks the module."""
        return self._find(module, self.lake_base)

    def artifact(self, module: str) -> Path | None:
        """The host `.olean` Lean finds for `module` on the whole search path, a supplemental build first, or None."""
        return self._find(module, self.base)

    def _find(self, module: str, search_path: str) -> Path | None:
        olean = module_file(module, ".olean")
        package = olean.parts[0].removesuffix(".olean")
        inside = Path(self.up.inside)
        mounts = [(Path(path), host) for path, host in self.up.roots().items()]
        for entry in search_path.split(":"):
            if not entry:
                continue
            path = Path(os.path.normpath(inside / entry))
            directory = next((host / path.relative_to(mounted) for mounted, host in mounts
                              if path.is_relative_to(mounted)), None)
            if directory is None:
                continue
            if (directory / package).is_dir() or (directory / f"{package}.olean").is_file():
                return directory / olean if (directory / olean).is_file() else None
        return None

    def use_pinned_release_sources(self) -> None:
        """Exclude cached artifacts from the release itself, not its Lake dependencies."""
        release_lib = Path(self.up.inside) / ".lake" / "build" / "lib" / "lean"
        self.base = ":".join(entry for entry in self.base.split(":") if Path(entry) != release_lib)

    def source_roots(self, job: Path, *, include_packages: bool = False) -> list[Path]:
        """Lake's project-local search roots, mapped from the sandbox to host paths."""
        self._read_source_path(job)
        assert self.source_path is not None
        inside = Path(self.up.inside)
        roots = [inside / entry for entry in self.source_path.split(":") if entry]
        return list(dict.fromkeys(self.up.host_dir / path.relative_to(inside) for path in roots
                                  if path.is_relative_to(inside)
                                  and (include_packages or ".lake" not in path.relative_to(inside).parts)))

    def _read_source_path(self, log_dir: Path) -> None:
        if self.source_path is None:
            log_dir.mkdir(parents=True, exist_ok=True)
            result = self._timed(log_dir, [], "lake env printenv LEAN_SRC_PATH", "source-path.log",
                                 stdout_only=True, timeout=METADATA_TIMEOUT)
            if result.returncode != 0 or not result.output.strip():
                raise LeanInvocationError(f"cannot read LEAN_SRC_PATH; see {log_dir / 'source-path.log'}")
            self.source_path = result.output.strip()

    def release_imports(self, src: Path, rel: Path, log_dir: Path, *, include_packages: bool = False) -> list[Path]:
        """Resolve immediate release-local imports from a committed source header, relative to the package root;
        with `include_packages`, also those of the packages under `.lake`. Lean resolves them on LEAN_SRC_PATH, so
        an import needs a source, not an artifact."""
        log_dir.mkdir(parents=True, exist_ok=True)
        self._read_source_path(log_dir)
        assert self.source_path is not None
        script = f"LEAN_SRC_PATH={shlex.quote(self.source_path)} lean --src-deps {shlex.quote(f'/src/{rel}')}"
        log = f"imports.{'.'.join(rel.parts)}.log"
        result = self._timed(log_dir, [f"ro:{src}:/src"], script, log, timeout=METADATA_TIMEOUT)
        if result.returncode:
            raise LeanInvocationError(f"cannot resolve Lean imports; see {log_dir / log}")
        root = Path(self.up.inside)
        return list(dict.fromkeys(path.relative_to(root) for line in result.output.splitlines()
                                  if (path := Path(os.path.normpath(line))).suffix == ".lean"
                                  and path.is_relative_to(root)
                                  and (include_packages or path.relative_to(root).parts[0] != ".lake")))

    def closure(self, job: Path, module: str) -> list[str]:
        """The modules of the upstream package that `module` needs, itself included."""
        job.mkdir(parents=True, exist_ok=True)
        lib = f"{self.up.inside}/.lake/build/lib/lean"
        script = f"LEAN_PATH={shlex.quote(self.base)} lean --run /closure.lean {lib} {shlex.quote(module)}"
        res = self._timed(job, [f"ro:{resource(CLOSURE)}:/closure.lean"], script, f"closure.{module}.log")
        if res.returncode != 0:
            raise RuntimeError(f"Closure.lean failed for {module} (see {job})")
        return [line.split("\t", 1)[0] for line in res.output.splitlines() if "\t" in line]

    def driver(self, job: Path, helper: Path, timeout: float, *, overlay: Path | None = None,
               writable: bool = False, src: Path | None = None) -> LeanResult:
        """`lean --run` a driver of kernel/retain.py in the sandbox, on `/job`: the helper mounted at
        `/driver.lean`, `src` read-only at `/src`, and `overlay` at `/overlay` before the build (written to only
        when `writable`), as `compile` mounts them."""
        job.mkdir(parents=True, exist_ok=True)
        mounts = [f"ro:{helper}:/driver.lean"]
        if overlay is not None:
            mounts.append(f"{'rw' if writable else 'ro'}:{overlay}:/overlay")
        if src is not None:
            mounts.append(f"ro:{src}:/src")
        path = ("/overlay:" if overlay is not None else "") + self.base
        script = f"LEAN_PATH={shlex.quote(path)} timeout {timeout} lean --run /driver.lean /job"
        return self._timed(job, mounts, script, "driver.log", timeout=timeout)


class LocalLean:
    """Run a Lean executable directly, without the sandbox or an upstream.

    For files that import only what that executable ships (`Init`, `Lean`,
    `Std`), or what a local Lake package provides, such as the hacking checks
    on a standalone development. It meets loop.Runner, so the same parsers read
    its output.
    """

    def __init__(self, executable: Path, lake_dir: Path | None = None):
        """With `lake_dir`, read LEAN_PATH from `lake env` there (the `lake` next
        to the executable), so the file can import that package and its
        dependencies, Mathlib for instance."""
        self.executable = executable.resolve()
        self.env: dict[str, str] | None = None
        if lake_dir is not None:
            lake = self.executable.with_name("lake")
            proc = subprocess.run([str(lake), "env", "printenv", "LEAN_PATH"], cwd=lake_dir,
                                  capture_output=True, text=True)
            if proc.returncode != 0 or not proc.stdout.strip():
                raise LeanInvocationError(f"cannot read LEAN_PATH in {lake_dir}: {proc.stderr.strip()}")
            self.env = {**os.environ, "LEAN_PATH": proc.stdout.strip()}

    def run(self, job: Path, text: str, overlay: Path | None = None, timeout: float = 900) -> LeanResult:
        if overlay is not None:
            raise ValueError("a local Lean has no overlay")
        job.mkdir(parents=True, exist_ok=True)
        write_job_file(job / "Batch.lean", text)
        start = time.monotonic()
        try:
            proc = subprocess.run([str(self.executable), "-DmaxErrors=0", "Batch.lean"], cwd=job,
                                  capture_output=True, text=True, timeout=timeout, env=self.env)
        except subprocess.TimeoutExpired as exc:
            out = (exc.stdout or b"").decode() if isinstance(exc.stdout, bytes) else (exc.stdout or "")
            write_job_file(job / "lean.log", out)
            return LeanResult(out, 124, time.monotonic() - start)
        write_job_file(job / "lean.log", proc.stdout + proc.stderr)
        return LeanResult(proc.stdout + proc.stderr, proc.returncode, time.monotonic() - start)
