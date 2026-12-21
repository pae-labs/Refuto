"""Feasibility fixtures for retained theories: the `Retain.lean` driver and the `Interface.lean` walk.

The Lean tests run on the fixture's toolchain and, with REFUTO_OLD_ELAN set to an elan home that has them, on
the Goldbach pin (4.36.0) and the oldest toolchain project mode supports (4.17.0)."""
import os
import shutil
import subprocess
from pathlib import Path

import pytest
from pydantic import ValidationError

from conftest import FIXTURES, STAGE0_ELAN
from refuto.kernel.lean import LeanInvocationError, LeanResult, elan_toolchain
from refuto.kernel.resources import sandbox_command
from refuto.kernel.retain import (INTERFACE_DRIVER, RETAIN_DRIVER, InterfaceInput, InterfaceReport, Located,
                                  MemberReport, RetainCompiler, RetainInput, RetainReport, SandboxDriver,
                                  STANDARD_AXIOMS, build_status, run_driver, selection, unkept)

PROJECT: Path = FIXTURES / "retain"
EDITS: Path = FIXTURES / "retain-edits"
RELEASE: list[str] = ["RetainFixture.Lib", "RetainFixture.Use"]
TOOLCHAINS: tuple[str | None, ...] = (None, "v4.36.0", "v4.17.0")
LIB: str = "RetainFixture/Lib"


def ns(name: str) -> str:
    return f"RetainFixture.{name}"


class Built:
    """The original release built by Lake, and the toolchain that built it."""

    def __init__(self, root: Path, toolchain: Path):
        self.root, self.toolchain = root, toolchain
        lib = root / ".lake" / "build" / "lib"
        self.lib = lib / "lean" if (lib / "lean").is_dir() else lib  # older Lake writes to lib/

    def driver(self, *lean_path: Path, writable: tuple[Path, ...] = ()) -> SandboxDriver:
        return SandboxDriver(self.toolchain, lean_path, readable=(self.root, EDITS), writable=writable)

    def lean(self, cwd: Path, lean_path: Path, *args: str) -> subprocess.CompletedProcess[str]:
        """Plain `lean` of this toolchain, in the sandbox."""
        script = f"export PATH=/toolchain/bin:$PATH LEAN_PATH={lean_path}; lean {' '.join(args)}"
        mounts = [f"ro:{self.toolchain}:/toolchain", f"ro:{self.root}:{self.root}", f"ro:{EDITS}:{EDITS}",
                  f"rw:{cwd}:{cwd}"]
        if not lean_path.is_relative_to(cwd):
            mounts.append(f"ro:{lean_path}:{lean_path}")
        return subprocess.run([*sandbox_command(), "none", str(cwd), *mounts, "--", "bash", "-c", script],
                              capture_output=True, text=True, check=False)


@pytest.fixture(scope="module", params=TOOLCHAINS, ids=lambda version: version or "fixture")
def built(request: pytest.FixtureRequest, tmp_path_factory: pytest.TempPathFactory) -> Built:
    version: str | None = request.param
    name = (PROJECT / "lean-toolchain").read_text().strip()
    elan = STAGE0_ELAN
    if version is not None:
        elan, name = Path(os.environ.get("REFUTO_OLD_ELAN", "")), f"leanprover/lean4:{version}"
        if not os.environ.get("REFUTO_OLD_ELAN") or not elan_toolchain(elan, name).is_dir():
            pytest.skip(f"set REFUTO_OLD_ELAN to an elan home with {name}")
    root = tmp_path_factory.mktemp("retain") / "project"
    shutil.copytree(PROJECT, root)
    (root / "lean-toolchain").write_text(f"{name}\n")
    toolchain = elan_toolchain(elan, name)
    got = subprocess.run([*sandbox_command(), "none", "/work/project", f"rw:{root}:/work/project", f"ro:{toolchain}:/toolchain",
                          "--", "bash", "-c", f"export PATH=/toolchain/bin:$PATH; lake build {' '.join(RELEASE)}"],
                         capture_output=True, text=True, check=False)
    assert got.returncode == 0, got.stdout + got.stderr
    return Built(root, toolchain)


def retain(built: Built, job: Path, source: Path, module: str, members: list[str], *lean_path: Path,
           olean: Path | None = None, setup: Path | None = None) -> RetainReport:
    writable = () if olean is None else (olean.parents[1],)
    for path in lean_path:
        path.mkdir(parents=True, exist_ok=True)
    value = RetainInput(file=str(source), module=module, olean=None if olean is None else str(olean),
                        members=members, setup=None if setup is None else str(setup))
    return run_driver(RETAIN_DRIVER, value, built.driver(*lean_path, writable=writable), job)


def interface(built: Built, job: Path, target: str, module: str) -> InterfaceReport:
    value = InterfaceInput(target=target, module=module, release=RELEASE)
    return run_driver(INTERFACE_DRIVER, value, built.driver(built.lib), job)


def members(report: RetainReport) -> dict[str, MemberReport]:
    return {member.name: member for member in report.members}


@pytest.mark.lean
def test_an_unrelated_broken_proof_still_writes_the_edited_module_in_a_fresh_directory(
        built: Built, tmp_path: Path) -> None:
    fresh = tmp_path / "fresh"  # holds no original artifact: only what the driver writes
    lib = fresh / f"{LIB}.olean"
    lib.parent.mkdir(parents=True)
    names = [ns("target"), ns("unrelated"), ns("h_spec"), ns("L")]
    report = retain(built, tmp_path / "lib", EDITS / "Broken.lean", ns("Lib"), names, fresh, olean=lib)
    assert report.status == "recovered" and lib.is_file()
    assert {ns("unrelated"), ns("h_spec")} <= {name for error in report.errors for name in error.declarations}
    found = members(report)
    assert found[ns("target")].status == "present" and STANDARD_AXIOMS.issuperset(found[ns("target")].axioms)
    assert "sorryAx" in found[ns("unrelated")].axioms
    assert found[ns("h_spec")].status == "missing"  # its statement no longer elaborates
    assert unkept([ns("target")], report) == []
    assert unkept(names, report) == [ns("unrelated"), ns("h_spec")]

    # The second module rebuilds against the driver's `.olean`, the only one on its path.
    use = fresh / "RetainFixture" / "Use.olean"
    report = retain(built, tmp_path / "use", built.root / "RetainFixture" / "Use.lean", ns("Use"),
                    [ns("dependent"), ns("viaL")], fresh, olean=use)
    assert report.status == "compiled" and use.is_file()
    found = members(report)
    assert "sorryAx" in found[ns("dependent")].axioms  # it uses the broken proof
    assert found[ns("viaL")].status == "present" and "sorryAx" not in found[ns("viaL")].axioms

    # Plain Lean reads the written module and sees the edited definition: `f 0 = 2` holds there only.
    probe = tmp_path / "probe"
    probe.mkdir()
    assert built.lean(probe, fresh, str(EDITS / "Probe.lean")).returncode == 0
    assert built.lean(probe, built.lib, str(EDITS / "Probe.lean")).returncode != 0


@pytest.mark.lean
def test_the_olean_of_an_error_free_file_is_the_one_lean_o_writes(built: Built, tmp_path: Path) -> None:
    out = tmp_path / "out"
    driven = out / f"{LIB}.olean"
    driven.parent.mkdir(parents=True)
    report = retain(built, tmp_path / "job", built.root / f"{LIB}.lean", ns("Lib"), [ns("target")], tmp_path / "none",
                    olean=driven)
    assert report.status == "compiled" and report.errors == []
    plain = tmp_path / "plain"
    plain.mkdir()
    (tmp_path / "none").mkdir(exist_ok=True)
    got = built.lean(plain, tmp_path / "none", "-R", str(built.root), "-o", str(plain / "Lib.olean"),
                     str(built.root / f"{LIB}.lean"))
    assert got.returncode == 0, got.stdout + got.stderr
    assert driven.read_bytes() == (plain / "Lib.olean").read_bytes()
    lake = (built.lib / f"{LIB}.olean").read_bytes()
    setup = built.root / ".lake" / "build" / "ir" / f"{LIB}.setup.json"
    if not setup.is_file():  # older Lake passes no setup file
        assert driven.read_bytes() == lake
        return
    # Lake's setup file names the package, which `lean -o` alone does not know. With the same file
    # the driver writes Lake's `.olean`.
    assert driven.read_bytes() != lake
    report = retain(built, tmp_path / "setup", built.root / f"{LIB}.lean", ns("Lib"), [ns("target")], tmp_path / "none",
                    olean=driven, setup=setup)
    assert report.status == "compiled" and driven.read_bytes() == lake


@pytest.mark.lean
def test_interface_keeps_a_lemma_the_new_proof_drops_and_main_does_not(built: Built, tmp_path: Path) -> None:
    walked = interface(built, tmp_path / "walk", ns("target"), ns("Lib"))
    assert walked.members == [Located(name=ns("L"), module=ns("Lib")), Located(name=ns("target"), module=ns("Lib"))]
    assert walked.unavailable == [] and walked.boundary
    assert all(item.module not in RELEASE for item in walked.boundary)
    across = interface(built, tmp_path / "across", ns("dependent"), ns("Use"))
    assert [item.name for item in across.members] == [ns(name) for name in ("L", "dependent", "target", "unrelated")]

    # The edit stops using L and removes it: interface rejects the edit, main judges only the target.
    report = retain(built, tmp_path / "edit", EDITS / "WithoutL.lean", ns("Lib"),
                    selection("interface", ns("target"), walked), tmp_path / "none")
    assert report.status == "compiled"
    assert unkept(selection("interface", ns("target"), walked), report) == [ns("L")]
    assert unkept(selection("main", ns("target")), report) == []


@pytest.mark.lean
def test_a_file_whose_import_is_missing_is_stopped_and_writes_nothing(built: Built, tmp_path: Path) -> None:
    out = tmp_path / "out"
    olean = out / f"{LIB}.olean"
    olean.parent.mkdir(parents=True)
    # `Use` imports `Lib`, which is not on the (empty) path.
    report = retain(built, tmp_path / "job", built.root / "RetainFixture" / "Use.lean", ns("Use"),
                    [ns("dependent")], tmp_path / "none", olean=olean)
    assert report.status == "stopped" and report.errors and not olean.exists()


class _Exits:
    def __init__(self, code: int, document: str | None):
        self.code, self.document = code, document

    def run_driver(self, job: Path, helper: Path, timeout: float) -> LeanResult:
        if self.document is not None:
            (job / "query-output.json").write_text(self.document)
        return LeanResult("", self.code, 0.0)


def test_a_driver_that_fails_or_writes_a_malformed_document_raises(tmp_path: Path) -> None:
    value = InterfaceInput(target="T", module="M", release=["M"])
    with pytest.raises(LeanInvocationError):
        run_driver(INTERFACE_DRIVER, value, _Exits(1, None), tmp_path / "a")
    with pytest.raises(LeanInvocationError):
        run_driver(INTERFACE_DRIVER, value, _Exits(0, None), tmp_path / "b")
    with pytest.raises(ValidationError):
        run_driver(INTERFACE_DRIVER, value, _Exits(0, '{"target": "T"}'), tmp_path / "c")
    good = '{"target": "T", "members": [{"name": "T", "module": "M"}], "boundary": [], "unavailable": []}'
    assert run_driver(INTERFACE_DRIVER, value, _Exits(0, good), tmp_path / "d").members[0].name == "T"


def test_selection_never_falls_back_to_main() -> None:
    walked = InterfaceReport(target="T", members=[Located(name="T", module="M"), Located(name="L", module="M")],
                             boundary=[], unavailable=[])
    assert selection("main", "T") == ["T"]
    assert selection("interface", "T", walked) == ["T", "L"]
    hidden = walked.model_copy(update={"unavailable": [Located(name="D", module="M")]})
    with pytest.raises(ValueError) as raised:
        selection("interface", "T", hidden)
    assert "unsupported" in str(raised.value)
    with pytest.raises(ValueError):
        selection("interface", "T")
    with pytest.raises(ValueError):
        selection("module", "T")


def test_unkept_counts_missing_members_and_axioms_beyond_the_standard_three() -> None:
    report = RetainReport(status="recovered", errors=[], olean=None, members=[
        MemberReport(name="a", status="present", kind="theorem", axioms=["propext", "Quot.sound"]),
        MemberReport(name="b", status="present", kind="theorem", axioms=["sorryAx"]),
        MemberReport(name="c", status="missing", kind=None, axioms=[]),
        MemberReport(name="d", status="present", kind="theorem", axioms=["extra"])])
    assert unkept(["a", "b", "c", "d", "e"], report) == ["b", "c", "d", "e"]


# --- the run's compiler (#235) ---------------------------------------------------------------------------------


def _report(status: str, *declarations: list[str]) -> RetainReport:
    return RetainReport.model_validate({"status": status, "members": [], "olean": None, "errors": [
        {"line": 1, "column": 0, "message": "error", "declarations": names} for names in declarations]})


def test_a_recovered_file_is_kept_only_when_every_error_is_in_an_original_theorem() -> None:
    theorems = frozenset({"M.t", "M.u"})
    assert build_status(_report("compiled"), theorems) == "compiled"
    assert build_status(_report("recovered", ["M.t"], ["M.u", "M.t"]), theorems) == "recovered"
    # An error in a definition, or outside any declaration, rejects the edit.
    assert build_status(_report("recovered", ["M.t"], ["M.f"]), theorems) == "rejected"
    assert build_status(_report("recovered", []), theorems) == "rejected"
    assert build_status(_report("stopped", []), theorems) == "stopped"


class _Driven:
    """A `Lean` whose `driver` answers with `code` and writes `document`; it records each call."""

    def __init__(self, code: int, document: str | None):
        self.code, self.document = code, document
        self.calls: list[tuple[Path, Path, dict[str, object]]] = []

    def driver(self, job: Path, helper: Path, timeout: float, **mounts: object) -> LeanResult:
        self.calls.append((job, helper, mounts))
        if self.document is not None:
            (job / "query-output.json").write_text(self.document)
        return LeanResult("", self.code, 0.0)


def test_the_compiler_runs_retain_in_the_project_sandbox_and_records_each_file(tmp_path: Path) -> None:
    src, overlay, edit = tmp_path / "src", tmp_path / "overlay", tmp_path / "edits" / "e"
    lean = _Driven(0, _report("recovered", ["M.unrelated"]).model_dump_json())
    compiler = RetainCompiler(lean, frozenset({"M.unrelated"}))  # type: ignore[arg-type]
    assert compiler(src, "Pkg/M.lean", overlay, edit, ("maxHeartbeats=1",))
    [(job, helper, mounts)] = lean.calls
    assert helper == RETAIN_DRIVER.helper and mounts == {"overlay": overlay, "writable": True, "src": src}
    sent = RetainInput.model_validate_json((job / "query-input.json").read_text())
    assert (sent.file, sent.module, sent.olean, sent.options) == (
        "/src/Pkg/M.lean", "Pkg.M", "/overlay/Pkg/M.olean", ["maxHeartbeats=1"])
    assert (overlay / "Pkg").is_dir()
    [build] = compiler.builds[edit]
    assert (build.file, build.status, build.job) == ("Pkg/M.lean", "recovered", "retain/Pkg.M")
    assert compiler.incomplete(edit) is None


def test_a_build_that_runs_out_of_time_is_incomplete_not_rejected(tmp_path: Path) -> None:
    compiler = RetainCompiler(_Driven(124, None), frozenset())  # type: ignore[arg-type]
    edit = tmp_path / "e"
    assert not compiler(tmp_path / "src", "M.lean", tmp_path / "overlay", edit)
    incomplete = compiler.incomplete(edit)
    assert incomplete is not None and incomplete.status == "timeout"
    # Any other failure of the driver is no outcome: it raises.
    with pytest.raises(LeanInvocationError):
        RetainCompiler(_Driven(1, None), frozenset())(  # type: ignore[arg-type]
            tmp_path / "src", "M.lean", tmp_path / "overlay", tmp_path / "f")
