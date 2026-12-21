"""Retained theories (docs/pipeline-en.md, "Which theorems must an edit keep?"): the Lean drivers that select and check the theorems an edit must keep.

Two `lean --run` drivers, each with one Pydantic model for its input and one for its output:

- `Retain.lean` compiles one edited file with Lean's own frontend and writes its `.olean` even when some
  declarations failed. It reports the status of the file, one record per error and the status and axioms of
  each requested member.
- `Interface.lean` reads the original build and lists the `interface` theory of one target: the target and
  the theorems of the release its proof reaches, with the boundary where the walk stopped.

A driver reads `<job>/query-input.json` and writes `<job>/query-output.json`, the file convention of the
`LeanQuery` contract; Lean's own messages go to the log. A run executes them in the project sandbox
(`ProjectDriver`, through `Lean.driver`); `SandboxDriver` runs them on any toolchain for the feasibility tests.

`RetainCompiler` is the compiler `statement_separate` gives `edits.ProofCheck` under the `main` and `interface`
theories: it writes each edited module with `Retain.lean` and keeps it when every error is in an original theorem
of the recompiled modules. Which theorems must still hold is then 03's exact comparison of the selected members.
"""
from __future__ import annotations

import shlex
import subprocess
import time
from collections.abc import Sequence
from dataclasses import dataclass, field
from pathlib import Path
from typing import Literal, Protocol

from pydantic import BaseModel, ConfigDict

from refuto.kernel.lean import Lean, LeanInvocationError, LeanResult
from refuto.kernel.resources import sandbox_command

RETAIN: Path = Path(__file__).with_name("Retain.lean")
INTERFACE: Path = Path(__file__).with_name("Interface.lean")
INPUT: str = "query-input.json"
OUTPUT: str = "query-output.json"

FileStatus = Literal["compiled", "recovered", "stopped"]
MemberStatus = Literal["present", "missing"]
# The original theorems an edit must keep (docs/pipeline-en.md, "Which theorems must an edit keep?"):
#   main       the target alone
#   interface  the target and the theorems of the release its original proof reaches
#   module     every non-internal theorem of the recompiled modules, and the target (the default)
type Theory = Literal["main", "interface", "module"]
# How the driver's build of one edited file ended. `rejected`: the file has an error outside an original theorem
# (an edited definition, a header, a command); `timeout`: the driver ran out of time. `stopped` and `timeout` leave
# the build incomplete, which is not a rejected edit.
type BuildStatus = Literal["compiled", "recovered", "rejected", "stopped", "timeout"]
INCOMPLETE: frozenset[BuildStatus] = frozenset({"stopped", "timeout"})
COMPILE_TIMEOUT: int = 3600  # seconds per edited file, as `Lean.compile`
STANDARD_AXIOMS: frozenset[str] = frozenset({"propext", "Classical.choice", "Quot.sound"})


class _Record(BaseModel):
    model_config = ConfigDict(extra="forbid", frozen=True)


class RetainInput(_Record):
    file: str  # the `.lean` file, as Lean sees it
    module: str  # its module name
    olean: str | None  # where to write the `.olean`; None writes nothing
    members: list[str]  # declarations to report on
    options: list[str] = []  # `name=value`, as `lean -D` takes them
    # Lake's setup file for the module (`lean --setup`). Its `importArts` choose the `.olean` each import reads:
    # for an edited build they must name the edited modules, never the original ones.
    setup: str | None = None


class DeclError(_Record):
    line: int
    column: int
    message: str
    declarations: list[str]  # declarations of this module whose range contains the position


class MemberReport(_Record):
    name: str
    status: MemberStatus
    kind: str | None  # theorem, definition, axiom, ...; None when missing
    axioms: list[str]  # transitive axioms; empty when missing


class RetainReport(_Record):
    status: FileStatus
    errors: list[DeclError]
    members: list[MemberReport]
    olean: str | None


class InterfaceInput(_Record):
    target: str
    module: str  # the module that declares the target
    release: list[str]  # the modules of the release; the walk stops at every other module


class Located(_Record):
    name: str
    module: str


class InterfaceReport(_Record):
    target: str
    members: list[Located]  # the target and the theorems its proof reaches in the release
    boundary: list[Located]  # constants outside the release that release constants use
    unavailable: list[Located]  # release constants whose value the build does not carry


@dataclass(frozen=True)
class LeanDriver[In: BaseModel, Out: BaseModel]:
    """A `lean --run` helper with its input and output models."""
    helper: Path
    input: type[In]
    output: type[Out]


RETAIN_DRIVER: LeanDriver[RetainInput, RetainReport] = LeanDriver(RETAIN, RetainInput, RetainReport)
INTERFACE_DRIVER: LeanDriver[InterfaceInput, InterfaceReport] = LeanDriver(INTERFACE, InterfaceInput, InterfaceReport)


class DriverRunner(Protocol):
    def run_driver(self, job: Path, helper: Path, timeout: float) -> LeanResult: ...


@dataclass(frozen=True)
class SandboxDriver:
    """Runs a driver in the Stage 0 sandbox. Every host path is mounted at the same path inside, so the
    paths in an input mean the same on both sides; the toolchain is mounted at /toolchain."""
    toolchain: Path  # host directory holding bin/lean
    lean_path: tuple[Path, ...]  # build directories searched for imported `.olean` files, first wins
    readable: tuple[Path, ...] = ()  # further host directories Lean reads (the sources)
    writable: tuple[Path, ...] = ()  # host directories Lean writes (where the `.olean` files go)

    def run_driver(self, job: Path, helper: Path, timeout: float) -> LeanResult:
        mounts = [f"ro:{self.toolchain}:/toolchain", f"ro:{helper.parent}:{helper.parent}",
                  *(f"ro:{path}:{path}" for path in dict.fromkeys((*self.lean_path, *self.readable))
                    if path not in self.writable),
                  *(f"rw:{path}:{path}" for path in (job, *self.writable))]
        lean_path = ":".join(str(path) for path in self.lean_path)
        script = (f"export PATH=/toolchain/bin:$PATH LEAN_PATH={shlex.quote(lean_path)}; "
                  f"timeout {timeout} lean --run {shlex.quote(str(helper))} {shlex.quote(str(job))}")
        start = time.monotonic()
        got = subprocess.run([*sandbox_command(), "none", str(job), *mounts, "--", "bash", "-c", script],
                             capture_output=True, text=True, check=False)
        return LeanResult(got.stdout + got.stderr, got.returncode, time.monotonic() - start)


@dataclass(frozen=True)
class ProjectDriver:
    """Runs a driver in the project sandbox (`Lean.driver`), with `overlay` before the build and the edited
    sources `src`; paths in an input are as the sandbox sees them (`/src`, `/overlay`)."""
    lean: Lean
    overlay: Path | None = None
    src: Path | None = None
    writable: bool = False  # the driver writes its `.olean` into the overlay

    def run_driver(self, job: Path, helper: Path, timeout: float) -> LeanResult:
        return self.lean.driver(job, helper, timeout, overlay=self.overlay, writable=self.writable, src=self.src)


class DriverTimedOut(LeanInvocationError):
    """The driver ran out of time: an incomplete build, which a caller records rather than skips."""


def run_driver[In: BaseModel, Out: BaseModel](driver: LeanDriver[In, Out], value: In, runner: DriverRunner,
                                              job: Path, timeout: float = 900) -> Out:
    """Run `driver` on `value` in `job` and validate the one document it writes.

    A driver that exits non-zero or writes no document was not run to an outcome: that raises, it is
    never read as a `stopped` file or a missing member. One that ran out of time raises `DriverTimedOut`."""
    job.mkdir(parents=True, exist_ok=True)
    (job / INPUT).write_text(value.model_dump_json())
    out = job / OUTPUT
    out.unlink(missing_ok=True)
    result = runner.run_driver(job, driver.helper, timeout)
    (job / "lean.log").write_text(result.output)
    if result.returncode == 124:
        raise DriverTimedOut(f"{driver.helper.name} ran out of time ({timeout}s); see {job / 'lean.log'}")
    if result.returncode != 0 or not out.is_file():
        raise LeanInvocationError(
            f"{driver.helper.name} exited with status {result.returncode}; see {job / 'lean.log'}")
    return driver.output.model_validate_json(out.read_text())


def selection(theory: Theory, target: str, interface: InterfaceReport | None = None) -> list[str]:
    """The original members an edit must keep under `main` or `interface`, read from the original build.

    `module` is selected by 03 from the recompiled modules, not here. An `interface` whose walk met an
    unavailable value is unsupported for this target; that raises rather than falling back to `main`."""
    if theory == "main":
        return [target]
    if theory == "module":
        raise ValueError("the module theory is selected from the recompiled modules")
    if interface is None or interface.target != target:
        raise ValueError(f"interface needs the walk of {target}")
    if interface.unavailable:
        names = ", ".join(item.name for item in interface.unavailable)
        raise ValueError(f"interface is unsupported for {target}: no value for {names}")
    return [member.name for member in interface.members]


def unkept(members: Sequence[str], report: RetainReport) -> list[str]:
    """The selected members the edited build does not keep: missing, or with an axiom beyond the
    standard three (`sorryAx` from a failed proof, or a new axiom). The comparison of each kept type with
    the original is 03's; this checks presence and axioms only."""
    found = {member.name: member for member in report.members}
    return [name for name in members
            if (member := found.get(name)) is None or member.status == "missing"
            or not STANDARD_AXIOMS.issuperset(member.axioms)]


class FileBuild(_Record):
    """How `Retain.lean` built one edited file of one edit."""
    file: str  # relative to the source root, as `edits.ProofCheck` names it
    status: BuildStatus
    errors: list[DeclError]  # empty for a file that timed out
    job: str  # the driver's job directory, relative to the edit's directory


def build_status(report: RetainReport, theorems: frozenset[str]) -> BuildStatus:
    """`compiled` and `stopped` as the driver says. A `recovered` file is kept only when every error lies in a
    declaration and every declaration it lies in is one of `theorems`, the original theorems (private ones
    included) of the recompiled modules: an unrelated failed proof. Any other error (an edited definition, a
    header, a command) is `rejected`."""
    if report.status != "recovered":
        return report.status
    if all(error.declarations and theorems.issuperset(error.declarations) for error in report.errors):
        return "recovered"
    return "rejected"


@dataclass
class RetainCompiler:
    """An `edits.Compiler` that builds each edited file with `Retain.lean` in the project sandbox.

    The `.olean` goes into the overlay, which holds every module of the package, so a module the driver did not write
    is never read from the original build. `builds` records each file's `FileBuild`, by the edit's directory.

    Like `Lean.compile` under `module`, it passes no Lake setup file: a setup file's `importArts` would name the
    original build's artifacts and bypass the overlay, and both builds get the same `-D` options."""
    lean: Lean
    theorems: frozenset[str]  # the original theorems of the recompiled modules, private ones included
    timeout: int = COMPILE_TIMEOUT
    builds: dict[Path, list[FileBuild]] = field(default_factory=dict)

    def __call__(self, src: Path, rel: str, overlay: Path, log_dir: Path, options: Sequence[str] = ()) -> bool:
        module = rel.removesuffix(".lean")
        (overlay / f"{module}.olean").parent.mkdir(parents=True, exist_ok=True)
        job = log_dir / "retain" / module.replace("/", ".")
        value = RetainInput(file=f"/src/{rel}", module=module.replace("/", "."), olean=f"/overlay/{module}.olean",
                            members=[], options=list(options))
        runner = ProjectDriver(self.lean, overlay=overlay, src=src, writable=True)
        where = job.relative_to(log_dir).as_posix()
        try:
            report = run_driver(RETAIN_DRIVER, value, runner, job, self.timeout)
        except DriverTimedOut:
            build = FileBuild(file=rel, status="timeout", errors=[], job=where)
        else:
            build = FileBuild(file=rel, status=build_status(report, self.theorems), errors=report.errors, job=where)
        self.builds.setdefault(log_dir, []).append(build)
        return build.status in ("compiled", "recovered")

    def incomplete(self, log_dir: Path) -> FileBuild | None:
        """The first file of the edit in `log_dir` whose build reached no outcome."""
        return next((b for b in self.builds.get(log_dir, []) if b.status in INCOMPLETE), None)
