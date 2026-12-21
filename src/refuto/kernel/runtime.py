"""The local runtime of a Lean job, resolved once, and the check that it works before any work is scheduled.

A run needs a sandbox, the Lean toolchain its project names and a work
directory. Project Lean jobs use the sandbox that REFUTO_STAGE0_RUNTIME selects
(Docker by default, with the image REFUTO_STAGE0_IMAGE); proof checks and agent
sessions always use bubblewrap. `check` runs the packaged sandbox script the
way real jobs do, in each runtime the run will use, so a missing prerequisite
is one `PrerequisiteMissing` that names it instead of a failure deep inside a
worker. Refuto never falls back to running Lean on the host.
"""
from __future__ import annotations

import os
import shutil
import subprocess
from pathlib import Path
from typing import Final, Literal, get_args

from pydantic import BaseModel, ConfigDict

from .lean import STARTED, elan_toolchain
from .project import elan_home, env_lake_cache
from .resources import default_work, sandbox_command

SandboxKind = Literal["docker", "bwrap"]
Prerequisite = Literal["sandbox-runtime", "bubblewrap", "docker", "docker-image", "lean-toolchain",
                       "work-directory", "agent-cli"]
DEFAULT_RUNTIME: Final[SandboxKind] = "docker"  # as the sandbox script defaults
DEFAULT_IMAGE: Final = "refuto-stage0:base"
PREFLIGHT_TIMEOUT: Final = 120.0  # seconds for one sandboxed `lean --version`, a Docker start included
_DETAIL: Final = 600  # characters of a failed command's output kept in the message


class PrerequisiteMissing(RuntimeError):
    """A local prerequisite of the run is missing or does not work; `prerequisite` names it."""

    def __init__(self, prerequisite: Prerequisite, detail: str) -> None:
        super().__init__(f"missing prerequisite {prerequisite}: {detail}")
        self.prerequisite: Prerequisite = prerequisite
        self.detail = detail


class Runtime(BaseModel):
    """Where and how Lean jobs run on this host, read from the environment once."""

    model_config = ConfigDict(frozen=True, extra="forbid")

    sandbox: SandboxKind  # REFUTO_STAGE0_RUNTIME: project Lean jobs and metadata queries
    image: str | None  # REFUTO_STAGE0_IMAGE, when `sandbox` is docker
    work: Path  # REFUTO_STAGE0_WORK, else $XDG_CACHE_HOME/refuto, else ~/.cache/refuto
    elan: Path  # ELAN_HOME, else ~/.elan: where a project's toolchain is installed
    lake_cache: Path | None  # REFUTO_LAKE_CACHE

    def toolchain_dir(self, toolchain: str) -> Path:
        """The host directory of a `lean-toolchain` line's toolchain."""
        return elan_toolchain(self.elan, toolchain)

    def environment(self, kind: SandboxKind) -> dict[str, str]:
        """The environment the sandbox script runs in for `kind`: nothing else of this process's environment."""
        env = {"PATH": os.defpath, "LANG": "C.UTF-8", "REFUTO_STAGE0_NO_HOST_TLS": "1", "REFUTO_STAGE0_RUNTIME": kind}
        if kind == "docker" and self.image is not None:
            env["REFUTO_STAGE0_IMAGE"] = self.image
        return env


def resolve() -> Runtime:
    """The runtime this process's environment selects."""
    selected = os.environ.get("REFUTO_STAGE0_RUNTIME", "") or DEFAULT_RUNTIME
    kinds: tuple[SandboxKind, ...] = get_args(SandboxKind)
    sandbox = next((kind for kind in kinds if kind == selected), None)
    if sandbox is None:
        raise PrerequisiteMissing("sandbox-runtime",
                                  f"REFUTO_STAGE0_RUNTIME={selected!r} is not one of {', '.join(kinds)}")
    image = (os.environ.get("REFUTO_STAGE0_IMAGE", "") or DEFAULT_IMAGE) if sandbox == "docker" else None
    return Runtime(sandbox=sandbox, image=image, work=default_work(), elan=elan_home(), lake_cache=env_lake_cache())


def _tail(text: str) -> str:
    text = text.strip()
    return text if len(text) <= _DETAIL else "…" + text[-_DETAIL:]


def probe_sandbox(runtime: Runtime, kind: SandboxKind, toolchain_dir: Path | None, *, lake: bool = False) -> str:
    """Start a real job and return its version output. Artifact-only audits do not need Lake."""
    env = runtime.environment(kind)
    tool: Prerequisite = "bubblewrap" if kind == "bwrap" else "docker"
    executable = "bwrap" if kind == "bwrap" else "docker"
    if shutil.which(executable, path=env["PATH"]) is None:
        raise PrerequisiteMissing(tool, f"no `{executable}` on {env['PATH']}, where the sandbox script looks for it")
    if kind == "docker" and runtime.image is not None:
        found = subprocess.run(["docker", "image", "inspect", "--format", "{{.Id}}", runtime.image], env=env,
                               stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=PREFLIGHT_TIMEOUT,
                               check=False)
        if found.returncode != 0:
            raise PrerequisiteMissing("docker-image", f"Docker has no image {runtime.image}: build it with "
                                      f"scripts/stage0-container.sh build, name another with REFUTO_STAGE0_IMAGE, "
                                      f"or set REFUTO_STAGE0_RUNTIME=bwrap ({_tail(found.stderr)})")
    mounts = [f"ro:{toolchain_dir}:/toolchain"] if toolchain_dir is not None else []
    probe = f"echo {STARTED}"
    if toolchain_dir is not None:
        if lake:
            probe += "; /toolchain/bin/lean --version && exec /toolchain/bin/lake --version"
        else:
            probe += "; exec /toolchain/bin/lean --version"
    got = subprocess.run([*sandbox_command(), "none", "/", *mounts, "--", "bash", "-c", probe], env=env,
                         stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=PREFLIGHT_TIMEOUT,
                         check=False)
    first, _, rest = got.stdout.partition("\n")
    if first != STARTED:
        raise PrerequisiteMissing(tool, f"the {kind} sandbox did not start a command (exit status {got.returncode}): "
                                  f"{_tail(got.stderr + got.stdout)}")
    if toolchain_dir is not None and (got.returncode != 0 or not rest.startswith("Lean (version ")):
        program = "lake" if lake and rest.startswith("Lean (version ") else "lean"
        raise PrerequisiteMissing("lean-toolchain", f"{toolchain_dir}/bin/{program} did not run in the {kind} sandbox "
                                  f"(exit status {got.returncode}): {_tail(got.stderr + rest)}")
    if got.returncode != 0:
        raise PrerequisiteMissing(tool, f"the {kind} sandbox exited with status {got.returncode}: "
                                  f"{_tail(got.stderr + rest)}")
    return rest.strip()


def check(runtime: Runtime, toolchain: str | None = None) -> None:
    """Check the work directory, the toolchain and each sandbox the run will use, before anything is scheduled.

    `toolchain` is a project's `lean-toolchain` line; with it, each sandbox runs that toolchain's `lean --version`
    from /toolchain, as project jobs do. Docker, when selected, is checked as well as bubblewrap, which proof
    checks always use."""
    try:
        runtime.work.mkdir(parents=True, exist_ok=True)
    except OSError as err:
        raise PrerequisiteMissing("work-directory", f"cannot create {runtime.work}: {err}; set REFUTO_STAGE0_WORK") \
            from err
    toolchain_dir = None
    if toolchain is not None:
        toolchain_dir = runtime.toolchain_dir(toolchain)
        if not (toolchain_dir / "bin" / "lean").is_file():
            raise PrerequisiteMissing("lean-toolchain", f"{toolchain} is not installed in {runtime.elan}: "
                                      f"run `elan toolchain install {toolchain}`")
    kinds: list[SandboxKind] = ["bwrap"] if runtime.sandbox == "bwrap" else [runtime.sandbox, "bwrap"]
    for kind in kinds:
        probe_sandbox(runtime, kind, toolchain_dir)
