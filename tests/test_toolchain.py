"""The checkout diagnostic uses the same toolchain location and sandboxes as Refuto."""
import os
import shutil
import subprocess
from pathlib import Path

import pytest
from typer.testing import CliRunner

from refuto import cli
from refuto.kernel import runtime
from refuto.cli import toolchain as check_toolchain

PIN: str = "leanprover/lean4:v4.34.1"
VERSIONS: str = "Lean (version 4.34.1, Linux)\nLake version 5 (Lean version 4.34.1)"
LAUNCHER: Path = Path(__file__).resolve().parents[1] / "scripts/check-toolchain.sh"


@pytest.fixture
def project(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> Path:
    root = tmp_path / "lake project"
    root.mkdir()
    (root / "lakefile.lean").touch()
    (root / "lean-toolchain").write_text(f"{PIN}\n")
    monkeypatch.setenv("REFUTO_STAGE0_RUNTIME", "bwrap")
    monkeypatch.setenv("REFUTO_STAGE0_WORK", str(tmp_path / "work"))
    monkeypatch.delenv("REFUTO_LAKE_CACHE", raising=False)
    monkeypatch.setenv("ELAN_HOME", str(tmp_path / "elan"))
    tools = runtime.resolve().toolchain_dir(PIN) / "bin"
    tools.mkdir(parents=True)
    for name in ("lean", "lake"):
        (tools / name).touch()
    return root


def test_pinned_toolchain_and_docker_both_use_real_probe_commands(
    project: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("REFUTO_STAGE0_RUNTIME", "docker")
    monkeypatch.setenv("REFUTO_STAGE0_IMAGE", "custom:fixture")
    seen: list[str] = []
    original = shutil.which

    def which(command: str, *, path: str | None = None) -> str | None:
        if command in ("docker", "bwrap"):
            return f"/usr/bin/{command}"
        return original(command, path=path)

    def run(cmd: list[str], **kwargs: object) -> subprocess.CompletedProcess[str]:
        if cmd[0] == "sed":
            return subprocess.CompletedProcess(cmd, 0, "y", "")
        if cmd[0] == "docker":
            assert cmd[1:3] == ["image", "inspect"] and cmd[-1] == "custom:fixture"
            return subprocess.CompletedProcess(cmd, 0, "image-id", "")
        env = kwargs["env"]
        assert isinstance(env, dict)
        kind = env["REFUTO_STAGE0_RUNTIME"]
        seen.append(kind)
        assert cmd[:2] == runtime.sandbox_command() and cmd[2] == "none"
        assert cmd[4] == f"ro:{runtime.resolve().toolchain_dir(PIN)}:/toolchain"
        assert "/toolchain/bin/lean --version" in cmd[-1] and "/toolchain/bin/lake --version" in cmd[-1]
        return subprocess.CompletedProcess(cmd, 0, f"{runtime.STARTED}\n{VERSIONS}\n", "")

    monkeypatch.setattr(shutil, "which", which)
    monkeypatch.setattr(subprocess, "run", run)
    got = CliRunner().invoke(cli._app, ["check-toolchain", str(project)])
    assert got.exit_code == 0, got.output
    assert seen == ["bwrap", "docker"]
    assert "custom:fixture" in got.output and "Lean 4.34.1" in got.output
    assert not (project / ".lake").exists()


def test_missing_toolchain_does_not_mask_sandbox_or_work_errors(
    project: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("ELAN_HOME", str(project / "missing"))
    monkeypatch.setenv("REFUTO_STAGE0_WORK", str(project / "lakefile.lean"))

    def denied(settings: runtime.Runtime, kind: runtime.SandboxKind, directory: Path | None, *, lake: bool) -> str:
        assert kind == "bwrap" and directory is None
        raise runtime.PrerequisiteMissing("bubblewrap", "permission denied")

    monkeypatch.setattr(runtime, "probe_sandbox", denied)
    got = CliRunner().invoke(cli._app, ["check-toolchain", str(project)])
    assert got.exit_code == 1
    assert f"elan toolchain install {PIN}" in got.output
    assert "permission denied" in got.output and "REFUTO_STAGE0_WORK" in got.output
    assert "checks passed" not in got.output


@pytest.mark.parametrize("output", [
    VERSIONS.replace("4.34.1", "4.34.0"),
    VERSIONS.replace("Lean version 4.34.1", "Lean version 4.33.0"),
    VERSIONS.splitlines()[0],
])
def test_mismatched_versions_fail(project: Path, monkeypatch: pytest.MonkeyPatch, output: str) -> None:
    monkeypatch.setattr(runtime, "probe_sandbox", lambda *args, **kwargs: output)
    got = CliRunner().invoke(cli._app, ["check-toolchain", str(project)])
    assert got.exit_code == 1 and "[FAIL]" in got.output, got.output


def test_named_toolchains_and_optional_agent(project: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    assert "Lean 4.34.1" in check_toolchain._versions(VERSIONS, "local-lean")
    monkeypatch.setattr(runtime, "probe_sandbox", lambda *args, **kwargs: VERSIONS)
    monkeypatch.setenv("PATH", "/nonexistent")
    runner = CliRunner()
    assert runner.invoke(cli._app, ["check-toolchain", str(project)]).exit_code == 0
    got = runner.invoke(cli._app, ["check-toolchain", str(project), "--agent", "codex"])
    assert got.exit_code == 1 and "codex is not installed" in got.output
    assert runner.invoke(cli._app, ["check-toolchain", "--agent", "unknown"]).exit_code == 2


def test_launcher_from_outside_checkout(tmp_path: Path) -> None:
    if not shutil.which("uv"):
        pytest.skip("uv is not installed")
    env = {**os.environ, "REFUTO_STAGE0_RUNTIME": "invalid", "UV_OFFLINE": "1"}
    got = subprocess.run([LAUNCHER], cwd=tmp_path, capture_output=True, text=True, env=env, timeout=60)
    assert got.returncode == 1 and "REFUTO_STAGE0_RUNTIME" in got.stdout, got.stdout + got.stderr
    assert not (tmp_path / ".venv").exists()
