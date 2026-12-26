"""Lean fixtures and test prerequisites for the project CLI and Python API."""
import os
import shutil
import subprocess
from pathlib import Path

import pytest

from refuto.checks import frozen_readings, published_guards, statement_separate
from refuto.kernel import targets
from refuto.kernel.lean import Lean, elan_toolchain
from refuto.kernel.resources import sandbox_command
from refuto.kernel.project import Project, open_project
from refuto.release import bindings, published
from refuto.search import loop

FIXTURES: Path = Path(__file__).resolve().parent / "fixtures"
STAGE0_ELAN: Path = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan")).resolve()

EXPECTED_SKIPS: tuple[str, ...] = (
    "set REFUTO_FUZZ_LEAN=1 to run the Lean tests",
    "set REFUTO_LEAN=<lean executable> to run the local Lean tests",
    "set REFUTO_MATHLIB=",
    "set REFUTO_OLD_ELAN to an elan home",
    "requires installed Lean toolchain and bwrap",
    "requires bubblewrap",
    "the upstream checkouts are not prepared",
    "uv is not installed",
)
_unexpected_skips: list[str] = []


def mathlib_project() -> Project:
    """A caller-supplied, already built Lake project that provides Mathlib."""
    root = os.environ.get("REFUTO_MATHLIB")
    if not root:
        pytest.skip("set REFUTO_MATHLIB=<Lake package with Mathlib>")
    return open_project(Path(root).resolve(), elan=STAGE0_ELAN)


def fixture_project(tmp_path: Path) -> Project:
    return open_project(built_fixture(tmp_path), elan=STAGE0_ELAN)


def lake_build(root: Path, *modules: str, elan: Path = STAGE0_ELAN,
               base: tuple[str, ...] = ("Fixture.Challenge", "Fixture.Solution"),
               inside: str = "/work/project") -> None:
    """Build the fixture project at `root`, and any extra `modules`, in the sandbox: `root` is the only writable mount.

    `base` are the modules every build of the project needs; `()` builds the lakefile's default targets. `inside`
    is where `root` is mounted: a pinned upstream is built where its runs mount it."""
    toolchain = elan_toolchain(elan, (root / "lean-toolchain").read_text().strip())
    targets = " ".join((*base, *modules))
    got = subprocess.run(
        [*sandbox_command(), "none", inside, f"rw:{root}:{inside}", f"ro:{toolchain}:/toolchain", "--",
         "bash", "-c", f"export PATH=/toolchain/bin:$PATH; lake build {targets}"],
        capture_output=True, text=True, check=False)
    assert got.returncode == 0, got.stdout + got.stderr


def built_fixture(tmp_path: Path) -> Path:
    """A built copy of `fixtures/project`, a Lake project on Lean core only."""
    root = tmp_path / "project"
    shutil.copytree(FIXTURES / "project", root)
    lake_build(root)
    return root


MINIMAL: Path = Path(__file__).resolve().parents[1] / "src/refuto/examples/minimal"


def built_minimal(tmp_path: Path, *, with_tactic_modules: bool = False) -> Path:
    """A copy of `src/refuto/examples/minimal` with its Lake project `minimal/` built: the project, its reference
    (`Reference.lean`, `references.json`) and its edit recipe (`edits/minimal.toml`), outside the checkout."""
    root = tmp_path / "minimal-fixture"
    shutil.copytree(MINIMAL, root)
    project = root / "minimal"
    if with_tactic_modules:
        # Tests of additional compiled dependencies need two libraries outside Minimal.
        with (project / "lakefile.toml").open("a") as lakefile:
            lakefile.write('\n[[lean_lib]]\nname = "Mathlib"\n\n[[lean_lib]]\nname = "Aesop"\n')
        (project / "Mathlib/Tactic").mkdir(parents=True, exist_ok=True)
        (project / "Mathlib/Tactic/Tauto.lean").touch()
        (project / "Aesop.lean").touch()
        lake_build(project, "Mathlib.Tactic.Tauto", "Aesop", base=("Minimal",))
    else:
        lake_build(project, base=())
    return root


def recheck_published(ref: bindings.Reference, release: published.Declaration, up: Project, out: Path, edit: str
                      ) -> list[tuple[str, str, str]]:
    """Check the certificates of one edit of the published-guarded separation run in `out`, against the frozen
    readings the edit reaches."""
    screening = published_guards.Screening.model_validate_json((out / published_guards.SCREENING_FILE).read_bytes())
    separation = statement_separate.SeparationReport.model_validate_json((out / "separation.json").read_bytes())
    [attempt] = [attempt for attempt in screening.attempts if attempt.id == edit]
    lean = Lean(up, out / "replay-cache")
    base = targets.oracle(ref.oracle, upstream=up.label)
    bindings.select_claims(base, ref.claims)
    if separation.against == "solution":
        base.imports = statement_separate.against_solution(base.imports, release.challenge_modules, ref.solution_module)
    frozen = frozen_readings.verified(base, ref.theorem, lean, out / "frozen", out / "replay-frozen" / edit)
    goals = frozen.select(attempt.readings)
    statement_separate.without_targets(goals, statement_separate.gated_out(separation))
    run = out / "edits" / edit
    return loop.recheck(run / "fuzz", lean, run / "overlay", 4, target_set=goals)


def pytest_configure(config: pytest.Config) -> None:
    config.addinivalue_line("markers", "lean: runs Lean in the Stage 0 sandbox (set REFUTO_FUZZ_LEAN=1)")
    config.addinivalue_line("markers", "local_lean: runs a Lean 4.34.1 executable directly (set REFUTO_LEAN=<path>)")


def pytest_collection_modifyitems(config: pytest.Config, items: list[pytest.Item]) -> None:
    sandbox = os.environ.get("REFUTO_FUZZ_LEAN") == "1"
    local = bool(os.environ.get("REFUTO_LEAN"))
    skip = pytest.mark.skip(reason="set REFUTO_FUZZ_LEAN=1 to run the Lean tests")
    skip_local = pytest.mark.skip(reason="set REFUTO_LEAN=<lean executable> to run the local Lean tests")
    for item in items:
        if "lean" in item.keywords and not sandbox:
            item.add_marker(skip)
        if "local_lean" in item.keywords and not local:
            item.add_marker(skip_local)


def pytest_runtest_logreport(report: pytest.TestReport) -> None:
    if report.skipped and isinstance(report.longrepr, tuple):
        reason = report.longrepr[2].removeprefix("Skipped: ")
        if not reason.startswith(EXPECTED_SKIPS):
            _unexpected_skips.append(f"{report.nodeid}: {reason}")


def pytest_terminal_summary(terminalreporter: pytest.TerminalReporter) -> None:
    if _unexpected_skips:
        terminalreporter.section("unexpected skips (add the reason to conftest.EXPECTED_SKIPS if it is intended)")
        for line in _unexpected_skips:
            terminalreporter.line(line)


def pytest_sessionfinish(session: pytest.Session, exitstatus: int) -> None:
    if _unexpected_skips and exitstatus == pytest.ExitCode.OK:
        session.exitstatus = pytest.ExitCode.TESTS_FAILED
