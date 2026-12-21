"""The packaged resources, the work directory, and the preflight that names a missing prerequisite."""
import os
import subprocess
from pathlib import Path

import pytest
from typer.testing import CliRunner

from conftest import FIXTURES, STAGE0_ELAN
from refuto import cli
from refuto.audit import preflight as preflight_module
from refuto.kernel import runtime as runtime_module
from refuto.kernel.lean import elan_toolchain
from refuto.kernel.resources import CLOSURE, SANDBOX_SCRIPT, default_work, resource, sandbox_command
from refuto.kernel.runtime import PrerequisiteMissing, Runtime, check, resolve
from refuto.search.agent import binaries

FIXTURE_TOOLCHAIN: str = (FIXTURES / "project" / "lean-toolchain").read_text().strip()


def _runtime(tmp_path: Path, **changes: object) -> Runtime:
    base = Runtime(sandbox="bwrap", image=None, work=tmp_path / "work", elan=tmp_path / "elan", lake_cache=None)
    return base.model_copy(update=changes)


# --- resources and the work directory ---

def test_the_sandbox_and_closure_helper_ship_in_the_kernel_package() -> None:
    kernel = Path(runtime_module.__file__).parent
    assert resource(SANDBOX_SCRIPT) == kernel / SANDBOX_SCRIPT and resource(CLOSURE) == kernel / CLOSURE
    assert sandbox_command() == ["bash", str(kernel / SANDBOX_SCRIPT)]


def test_the_repository_wrapper_runs_the_packaged_script() -> None:
    wrapper = Path(__file__).resolve().parents[2] / "scripts" / "stage0-sandbox.sh"
    got = subprocess.run([str(wrapper)], capture_output=True, text=True, check=False)
    assert got.returncode == 2 and "Refuto Stage 0: run one command in the isolated environment." in got.stderr


@pytest.mark.parametrize(("environ", "expected"), [
    ({"REFUTO_STAGE0_WORK": "/w", "XDG_CACHE_HOME": "/x", "HOME": "/h"}, "/w"),
    ({"REFUTO_STAGE0_WORK": "", "XDG_CACHE_HOME": "/x", "HOME": "/h"}, "/x/refuto"),
    ({"XDG_CACHE_HOME": "relative", "HOME": "/h"}, "/h/.cache/refuto"),
    ({"HOME": "/h"}, "/h/.cache/refuto"),
])
def test_the_work_directory_is_the_variable_then_the_xdg_cache(environ: dict[str, str], expected: str) -> None:
    assert default_work(environ) == Path(expected)


def test_the_work_directory_never_depends_on_where_the_package_is(monkeypatch: pytest.MonkeyPatch,
                                                                    tmp_path: Path) -> None:
    monkeypatch.delenv("REFUTO_STAGE0_WORK", raising=False)
    monkeypatch.setenv("XDG_CACHE_HOME", str(tmp_path))
    assert resolve().work == tmp_path / "refuto"


# --- resolving the runtime ---

def test_the_runtime_is_read_from_the_environment(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> None:
    monkeypatch.setenv("REFUTO_STAGE0_WORK", str(tmp_path / "w"))
    monkeypatch.setenv("ELAN_HOME", str(tmp_path / "elan"))
    monkeypatch.delenv("REFUTO_LAKE_CACHE", raising=False)
    monkeypatch.delenv("REFUTO_STAGE0_RUNTIME", raising=False)
    monkeypatch.delenv("REFUTO_STAGE0_IMAGE", raising=False)
    assert resolve() == Runtime(sandbox="docker", image="refuto-stage0:base", work=tmp_path / "w",
                                elan=tmp_path / "elan", lake_cache=None)
    monkeypatch.setenv("REFUTO_STAGE0_RUNTIME", "bwrap")
    monkeypatch.setenv("REFUTO_STAGE0_IMAGE", "ignored:bwrap")
    assert (resolve().sandbox, resolve().image) == ("bwrap", None)


def test_an_unknown_runtime_is_a_missing_prerequisite(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setenv("REFUTO_STAGE0_RUNTIME", "podman")
    with pytest.raises(PrerequisiteMissing, match="REFUTO_STAGE0_RUNTIME='podman'") as err:
        resolve()
    assert err.value.prerequisite == "sandbox-runtime"


def test_the_sandbox_environment_matches_the_jobs(tmp_path: Path) -> None:
    docker = _runtime(tmp_path, sandbox="docker", image="img:tag")
    assert docker.environment("docker") == {"PATH": os.defpath, "LANG": "C.UTF-8", "REFUTO_STAGE0_NO_HOST_TLS": "1",
                                            "REFUTO_STAGE0_RUNTIME": "docker", "REFUTO_STAGE0_IMAGE": "img:tag"}
    assert docker.environment("bwrap")["REFUTO_STAGE0_RUNTIME"] == "bwrap"
    assert "REFUTO_STAGE0_IMAGE" not in docker.environment("bwrap")


# --- the preflight ---

def test_a_missing_toolchain_is_named_before_any_sandbox_runs(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(runtime_module.subprocess, "run", lambda *a, **kw: pytest.fail("ran a command"))
    with pytest.raises(PrerequisiteMissing, match="elan toolchain install leanprover/lean4:v4.0.0") as err:
        check(_runtime(tmp_path), "leanprover/lean4:v4.0.0")
    assert err.value.prerequisite == "lean-toolchain"


def test_missing_bubblewrap_is_named(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(runtime_module.shutil, "which", lambda name, path=None: None)
    with pytest.raises(PrerequisiteMissing) as err:
        check(_runtime(tmp_path))
    assert err.value.prerequisite == "bubblewrap" and "bwrap" in str(err.value)


def test_docker_is_checked_as_well_as_bubblewrap(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """Proof checks always use bubblewrap, so selecting Docker adds a check; a missing image is named."""
    seen: list[list[str]] = []

    def run(cmd: list[str], **kw: object) -> subprocess.CompletedProcess[str]:
        seen.append(cmd)
        return subprocess.CompletedProcess(cmd, 1, "", "Error: No such image: img:missing")

    monkeypatch.setattr(runtime_module.shutil, "which", lambda name, path=None: f"/usr/bin/{name}")
    monkeypatch.setattr(runtime_module.subprocess, "run", run)
    with pytest.raises(PrerequisiteMissing, match="no image img:missing") as err:
        check(_runtime(tmp_path, sandbox="docker", image="img:missing"))
    assert err.value.prerequisite == "docker-image"
    assert seen == [["docker", "image", "inspect", "--format", "{{.Id}}", "img:missing"]]


def test_a_sandbox_that_does_not_start_is_named(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    def run(cmd: list[str], **kw: object) -> subprocess.CompletedProcess[str]:
        assert cmd[:2] == sandbox_command() and kw["env"] == _runtime(tmp_path).environment("bwrap")
        return subprocess.CompletedProcess(cmd, 1, "", "bwrap: setting up uid map: Permission denied")

    monkeypatch.setattr(runtime_module.shutil, "which", lambda name, path=None: f"/usr/bin/{name}")
    monkeypatch.setattr(runtime_module.subprocess, "run", run)
    with pytest.raises(PrerequisiteMissing, match="uid map") as err:
        check(_runtime(tmp_path))
    assert err.value.prerequisite == "bubblewrap"


def test_an_unwritable_work_directory_is_named(tmp_path: Path) -> None:
    (tmp_path / "file").touch()
    with pytest.raises(PrerequisiteMissing) as err:
        check(_runtime(tmp_path, work=tmp_path / "file" / "work"))
    assert err.value.prerequisite == "work-directory"


def test_a_missing_agent_cli_is_named(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(preflight_module, "check", lambda runtime, toolchain: None)
    stored: list[tuple[str, Path | None]] = []

    def stored_cli(adapter: str, work: Path | None = None) -> None:
        stored.append((adapter, work))
        raise binaries.CliError("codex is not installed; codex needs version 0.172.0")

    monkeypatch.setattr(binaries, "stored_cli", stored_cli)
    with pytest.raises(PrerequisiteMissing, match="codex is not installed") as err:
        preflight_module.preflight(_runtime(tmp_path), toolchain=None, adapters=["codex", "codex"])
    assert err.value.prerequisite == "agent-cli" and stored == [("codex", tmp_path / "work")]


def test_audit_exits_2_naming_the_prerequisite_before_the_run_directory(tmp_path: Path,
                                                                        monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setenv("ELAN_HOME", str(tmp_path / "elan"))
    project = tmp_path / "project"
    project.mkdir()
    (project / "lean-toolchain").write_text("leanprover/lean4:v4.0.0\n")
    (tmp_path / "audit.toml").write_text("")
    result = CliRunner().invoke(cli._app, ["audit", str(project), "--config", str(tmp_path / "audit.toml"),
                                           "--run-dir", str(tmp_path / "out")])
    assert result.exit_code == 2
    assert "missing prerequisite lean-toolchain" in " ".join(result.output.replace("│", " ").split())
    assert not (tmp_path / "out").exists()


@pytest.mark.lean
def test_the_preflight_runs_the_toolchain_in_the_sandbox(tmp_path: Path) -> None:
    runtime = _runtime(tmp_path, elan=STAGE0_ELAN)
    assert elan_toolchain(STAGE0_ELAN, FIXTURE_TOOLCHAIN).is_dir()
    check(runtime, FIXTURE_TOOLCHAIN)
    assert runtime.work.is_dir()
