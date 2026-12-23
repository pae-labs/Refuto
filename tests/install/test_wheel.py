"""The wheel runs Refuto without the checkout.

Build the wheel, install it into a fresh virtual environment outside the
repository, and run the installed command with no checkout on PYTHONPATH and a
clean environment. The Lean tests audit and replay a Git-backed project through
it, with an explicit work directory and with the XDG default, and check that the
project is unchanged. The `refuto test` and replay checks of the installed wheel
live here too, not in separate smoke scripts.
"""
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tarfile
import tomllib
from collections.abc import Mapping
from email.parser import BytesParser
from pathlib import Path
from zipfile import ZipFile

import pytest

from conftest import MINIMAL, STAGE0_ELAN, built_fixture, built_minimal, lake_build

REPO: Path = Path(__file__).resolve().parents[2]
SYSTEM_PATH: str = "/usr/bin:/bin"  # git, taskset, bwrap; no agent CLI
DATASET_PROBE: str = """\
import sys
from refuto.cli import main
try:
    main(sys.argv[1:])
except SystemExit:
    pass
print(sorted(m for m in sys.modules if m == "refuto.datasets" or m.startswith("refuto.datasets.")))
"""


def _uv() -> str:
    uv = shutil.which("uv")
    if uv is None:
        pytest.skip("uv is not installed")
    return uv


def _quiet_env() -> dict[str, str]:
    """This process's environment without the checkout's virtual environment."""
    return {key: value for key, value in os.environ.items() if key not in ("VIRTUAL_ENV", "PYTHONPATH")}


@pytest.fixture(scope="module")
def distribution(tmp_path_factory: pytest.TempPathFactory) -> Path:
    """CI supplies the exact files to publish. Local tests build a fresh pair."""
    if "REFUTO_TEST_DIST" in os.environ:
        return Path(os.environ["REFUTO_TEST_DIST"]).resolve()
    dist = tmp_path_factory.mktemp("dist")
    subprocess.run([_uv(), "build", "--out-dir", str(dist), str(REPO)],
                   cwd=dist, env=_quiet_env(), check=True, capture_output=True)
    return dist


@pytest.fixture(scope="module")
def installed(tmp_path_factory: pytest.TempPathFactory, distribution: Path) -> Path:
    """The `bin` directory of a fresh environment with the candidate wheel installed."""
    uv = _uv()
    root = tmp_path_factory.mktemp("install")
    assert not root.resolve().is_relative_to(REPO)
    quiet = _quiet_env()
    [wheel] = distribution.glob("refuto-*.whl")
    subprocess.run([uv, "venv", "--python", sys.executable, str(root / "venv")],
                   cwd=root, env=quiet, check=True, capture_output=True)
    subprocess.run([uv, "pip", "install", "--python", str(root / "venv" / "bin" / "python"), str(wheel)],
                   cwd=root, env=quiet, check=True, capture_output=True)
    return root / "venv" / "bin"


def _env(bin_dir: Path, home: Path, **extra: str) -> dict[str, str]:
    """A clean environment: the installed command first on PATH, a fresh HOME, no PYTHONPATH."""
    home.mkdir(exist_ok=True)
    return {"PATH": f"{bin_dir}:{SYSTEM_PATH}", "HOME": str(home), "LANG": "C.UTF-8", **extra}


def _run(argv: list[str | Path], env: Mapping[str, str], cwd: Path) -> subprocess.CompletedProcess[str]:
    return subprocess.run([str(arg) for arg in argv], env=dict(env), cwd=cwd, capture_output=True, text=True,
                          check=False, timeout=1800)


def _tree(root: Path) -> dict[str, tuple[int, str]]:
    """Every file and link under `root`, with its mode and content digest."""
    found: dict[str, tuple[int, str]] = {}
    for path in sorted(root.rglob("*")):
        info = path.lstat()
        if path.is_symlink():
            found[str(path.relative_to(root))] = (info.st_mode, os.readlink(path))
        elif path.is_file():
            found[str(path.relative_to(root))] = (info.st_mode, hashlib.sha256(path.read_bytes()).hexdigest())
    return found


def test_distribution_contains_the_documented_inputs(distribution: Path) -> None:
    [source] = distribution.glob("refuto-*.tar.gz")
    [wheel] = distribution.glob("refuto-*.whl")
    with tarfile.open(source) as archive:
        paths = {Path(name).relative_to(source.name.removesuffix(".tar.gz")).as_posix()
                 for name in archive.getnames()}
        assert {"docs/theory.md", "docs/pipeline.md", "uv.lock", ".python-version", "CONTRIBUTING.md",
                "scripts/check-toolchain.sh", "scripts/stage0-container.sh", "scripts/stage0.Dockerfile",
                "src/refuto/examples/minimal/references.json", "tests/install/test_wheel.py"} <= paths
        assert not any(".lake" in Path(name).parts for name in paths)
    with ZipFile(wheel) as package:
        [metadata] = [name for name in package.namelist() if name.endswith(".dist-info/METADATA")]
        description = BytesParser().parsebytes(package.read(metadata))
        assert "Repository, https://github.com/pae-labs/Refuto.git" in description.get_all("Project-URL", [])
        readme = description.get_payload(decode=True).decode()
        assert "pip install refuto" in readme and "refuto example " in readme
        assert "](docs/" not in readme and "](tests/" not in readme
        assert not any(".lake" in Path(name).parts for name in package.namelist())


def test_example_copies_the_installed_project_once(installed: Path, tmp_path: Path) -> None:
    env = _env(installed, tmp_path / "home")
    dest = tmp_path / "my example"
    command = [installed / "refuto", "example", dest]
    got = _run(command, env, tmp_path)
    assert got.returncode == 0 and got.stdout.strip() == str(dest), got.stderr
    # A source archive and a wheel can assign different file modes to identical sources.
    expected = {name: digest for name, (_, digest) in _tree(MINIMAL).items() if ".lake" not in Path(name).parts}
    assert {name: digest for name, (_, digest) in _tree(dest).items()} == expected
    (dest / "Reference.lean").write_text("-- local changes\n")
    again = _run(command, env, tmp_path)
    assert again.returncode == 2 and "already exists" in again.stderr
    assert (dest / "Reference.lean").read_text() == "-- local changes\n"


def test_the_installed_package_and_its_lean_helpers_come_from_the_wheel(installed: Path, tmp_path: Path) -> None:
    env = _env(installed, tmp_path / "home")
    got = _run([installed / "refuto", "--help"], env, tmp_path)
    assert got.returncode == 0, got.stderr
    assert "audit" in got.stdout
    probe = ("import refuto\nfrom refuto.kernel.resources import resource\n"
             "print(refuto.__file__)\nprint(resource('stage0-sandbox.sh'))\nprint(resource('Closure.lean'))\n")
    got = _run([installed / "python", "-c", probe], env, tmp_path)
    assert got.returncode == 0, got.stderr
    venv = installed.parent
    for line in got.stdout.splitlines():
        assert Path(line).is_relative_to(venv) and Path(line).is_file() and not Path(line).is_relative_to(REPO)


def test_the_installed_wheel_carries_the_agent_skill(installed: Path, tmp_path: Path) -> None:
    env = _env(installed, tmp_path / "home")
    located = _run([installed / "refuto", "skill", "--path"], env, tmp_path)
    assert located.returncode == 0, located.stderr
    path = Path(located.stdout.strip())
    assert path.is_relative_to(installed.parent) and not path.is_relative_to(REPO)
    printed = _run([installed / "refuto", "skill"], env, tmp_path)
    assert printed.returncode == 0, printed.stderr
    assert printed.stdout == path.read_text(encoding="utf-8") == (
        REPO / "src" / "refuto" / "skills" / "refuto-test" / "SKILL.md").read_text(encoding="utf-8")


def test_the_installed_command_loads_no_dataset_driver(installed: Path, tmp_path: Path) -> None:
    got = _run([installed / "python", "-c", DATASET_PROBE, "--help"], _env(installed, tmp_path / "home"), tmp_path)
    assert got.returncode == 0, got.stderr
    assert got.stdout.splitlines()[-1] == "[]"


def test_a_missing_toolchain_fails_before_the_run_directory(installed: Path, tmp_path: Path) -> None:
    project = tmp_path / "project"
    project.mkdir()
    (project / "lean-toolchain").write_text("leanprover/lean4:v4.0.0\n")
    (tmp_path / "audit.toml").write_text("")
    env = _env(installed, tmp_path / "home", ELAN_HOME=str(tmp_path / "elan"), REFUTO_STAGE0_RUNTIME="bwrap")
    got = _run([installed / "refuto", "audit", project, "--config", tmp_path / "audit.toml",
                "--run-dir", tmp_path / "out"], env, tmp_path)
    assert got.returncode == 2
    assert "missing prerequisite lean-toolchain" in " ".join(got.stderr.replace("│", " ").split())
    assert not (tmp_path / "out").exists()


def test_a_missing_docker_image_fails_before_the_run_directory(installed: Path, tmp_path: Path) -> None:
    project = tmp_path / "project"
    project.mkdir()
    (tmp_path / "audit.toml").write_text("")
    env = _env(installed, tmp_path / "home", REFUTO_STAGE0_RUNTIME="docker",
               REFUTO_STAGE0_IMAGE="refuto-test-missing:none", REFUTO_STAGE0_WORK=str(tmp_path / "work"))
    got = _run([installed / "refuto", "audit", project, "--config", tmp_path / "audit.toml",
                "--run-dir", tmp_path / "out"], env, tmp_path)
    assert got.returncode == 2
    message = " ".join(got.stderr.replace("│", " ").split())
    # Without Docker the prerequisite is `docker`; with it, the image.
    assert "missing prerequisite docker" in message and not (tmp_path / "out").exists()


def _git_project(tmp_path: Path) -> Path:
    project = built_fixture(tmp_path)
    # A commit starts background maintenance, whose lock file could vanish while `_tree` reads the project.
    git = ["git", "-C", str(project), "-c", "user.name=refuto", "-c", "user.email=refuto@example.invalid",
           "-c", "maintenance.auto=false"]
    (project / ".gitignore").write_text(".lake/\n")
    for args in (["init", "-q"], ["add", "-A"], ["commit", "-q", "-m", "fixture"]):
        subprocess.run([*git, *args], check=True, capture_output=True)
    return project


@pytest.mark.lean
@pytest.mark.parametrize("where", ["explicit", "xdg"])
def test_the_installed_wheel_audits_and_replays_a_git_project(installed: Path, tmp_path: Path, where: str) -> None:
    project = _git_project(tmp_path)
    before = _tree(project)
    home = tmp_path / "home"
    if where == "explicit":
        work, selection = tmp_path / "work", {"REFUTO_STAGE0_WORK": str(tmp_path / "work")}
    else:
        work, selection = tmp_path / "xdg" / "refuto", {"XDG_CACHE_HOME": str(tmp_path / "xdg")}
    env = _env(installed, home, ELAN_HOME=str(STAGE0_ELAN), REFUTO_STAGE0_RUNTIME="bwrap", **selection)
    config = tmp_path / "audit.toml"
    config.write_text('[subjects]\ncomparator = ["comparator.json"]\n[audit]\ntier = "fast"\n')
    out = tmp_path / "out"

    planned = _run([installed / "refuto", "audit", project, "--config", config, "--run-dir", out, "--dry-run"],
                   env, tmp_path)
    assert planned.returncode == 0, planned.stderr
    selected = json.loads(planned.stdout)["runtime"]
    assert (selected["sandbox"], selected["work"], selected["toolchain"]) == (
        "bwrap", str(work), (project / "lean-toolchain").read_text().strip())

    got = _run([installed / "refuto", "audit", project, "--config", config, "--run-dir", out], env, tmp_path)
    assert got.returncode == 1, got.stdout + got.stderr
    assert got.stdout.strip() == str(out / "report.json")
    result = _run([installed / "refuto", "result", out, "--json"], env, tmp_path)
    assert result.returncode == got.returncode == json.loads(result.stdout)["exit_code"]
    report = json.loads((out / "report.json").read_text())
    [opened] = report["open_statements"]
    assert (opened["subject"], opened["refute"]) == ("Fixture.false_claim", "refuted")
    assert opened["certificate"] is not None
    version = tomllib.loads((REPO / "pyproject.toml").read_text())["project"]["version"]
    assert json.loads((out / "run-info.json").read_text())["refuto_commit"] == f"refuto {version}"
    project_record = json.loads((out / "project.json").read_text())
    assert project_record["project"]["git_commit"] is not None and project_record["project"]["git_dirty"] is False

    replayed = _run([installed / "refuto", "replay", out], env, tmp_path)
    assert replayed.returncode == 0, replayed.stdout + replayed.stderr
    assert _tree(project) == before
    assert work.is_dir() and any(work.iterdir())
    assert not (home / ".cache").exists()


@pytest.mark.lean
@pytest.mark.parametrize("guarded", [False, True], ids=["recipe", "guarded"])
def test_the_installed_wheel_tests_the_minimal_fixture(installed: Path, tmp_path: Path, guarded: bool) -> None:
    """Both a standalone recipe and automatic edits work on a Lean core project."""
    env = _env(installed, tmp_path / "home", ELAN_HOME=str(STAGE0_ELAN), REFUTO_STAGE0_RUNTIME="bwrap",
               REFUTO_STAGE0_WORK=str(tmp_path / "work"))
    fixture = tmp_path / "example"
    copied = _run([installed / "refuto", "example", fixture], env, tmp_path)
    assert copied.returncode == 0, copied.stderr
    checked = _run([installed / "refuto", "check-toolchain", "minimal"], env, fixture)
    assert checked.returncode == 0, checked.stdout + checked.stderr
    lake_build(fixture / "minimal", base=())
    before = _tree(fixture / "minimal")
    out = tmp_path / "out"
    edits = ["--guarded-edits"] if guarded else ["--edits", "edits/minimal.toml"]
    argv: list[str | Path] = ["test", "minimal", "--reference", "references.json", *edits, "-t", "60s",
                              "--jobs", "4", "--run-dir", out, "--json"]
    # The console script's own process runs every subject (one worker); the probe runs it and lists the
    # dataset modules it loaded.
    got = _run([installed / "python", "-c", DATASET_PROBE, *argv], env, fixture)
    assert got.stdout.splitlines()[-1] == "[]", got.stdout + got.stderr
    summary = json.loads("\n".join(got.stdout.splitlines()[:-1]))
    assert summary["exit_code"] == 1, got.stderr
    rows = {(r["target"].split(":")[1], r["step"], r["direction"], r["kind"], r["subject"]) for r in summary["rows"]}
    assert {("Minimal.bounded", "hypotheses", "obligations", "finding", "Minimal.bounded"),
            ("Minimal.bounded", "definitions", "refute", "finding", "Reference/three_not_even"),
            ("Minimal.main", "statement", "prove", "proved", "Reference/main_weak"),
            ("Minimal.main", "statement", "separate", "finding", "Reference/main_contract")} <= rows
    source = "guarded" if guarded else "hand"
    separated = [e for e in summary["edits"] if e["source"] == source and e["separations"] == ["survivor"]]
    assert separated and all(e["edit"] != "identity" for e in separated)

    result = _run([installed / "refuto", "result", out, "--json"], env, tmp_path)
    assert result.returncode == 1 and json.loads(result.stdout) == summary
    replayed = _run([installed / "refuto", "replay", out], env, tmp_path)
    # A published-guarded witness is counted as unsupported; every other claimed proof checks.
    assert replayed.returncode == 0, replayed.stdout + replayed.stderr
    assert "0 failed" in replayed.stderr and "unsupported" in replayed.stderr
    if not guarded:
        assert "0 failed, 0 unsupported" in replayed.stderr.splitlines()[0]
    assert _tree(fixture / "minimal") == before


@pytest.mark.lean
def test_a_test_with_agent_arms_and_no_agent_cli_is_an_input_error(installed: Path, tmp_path: Path) -> None:
    fixture = built_minimal(tmp_path)
    config = tmp_path / "agents.toml"
    config.write_text('[audit]\nsearch = "agent"\n[[agents]]\nname = "codex"\nadapter = "codex"\n')
    env = _env(installed, tmp_path / "home", ELAN_HOME=str(STAGE0_ELAN), REFUTO_STAGE0_RUNTIME="bwrap",
               REFUTO_STAGE0_WORK=str(tmp_path / "work"))
    got = _run([installed / "refuto", "test", "minimal", "--config", config, "--run-dir", tmp_path / "out", "--json"],
               env, fixture)
    assert got.returncode == 2, got.stdout + got.stderr
    error = json.loads(got.stdout)["error"]
    assert error["kind"] == "missing-prerequisite" and "agent-cli" in error["message"]
    assert not (tmp_path / "out").exists()


@pytest.mark.lean
def test_a_missing_agent_cli_fails_before_the_run_directory(installed: Path, tmp_path: Path) -> None:
    project = built_fixture(tmp_path)
    config = tmp_path / "audit.toml"
    config.write_text('[subjects]\ncomparator = ["comparator.json"]\n[audit]\nsteps = ["statement"]\n'
                      'search = "agent"\n[[agents]]\nname = "codex"\nadapter = "codex"\n')
    env = _env(installed, tmp_path / "home", ELAN_HOME=str(STAGE0_ELAN), REFUTO_STAGE0_RUNTIME="bwrap",
               REFUTO_STAGE0_WORK=str(tmp_path / "work"))
    got = _run([installed / "refuto", "audit", project, "--config", config, "--run-dir", tmp_path / "out"],
               env, tmp_path)
    assert got.returncode == 2, got.stdout + got.stderr
    assert "missing prerequisite agent-cli" in " ".join(got.stderr.replace("│", " ").split())
    assert not (tmp_path / "out").exists()
