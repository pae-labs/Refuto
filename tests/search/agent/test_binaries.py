"""The workspace keeps the pinned CLI; what is on PATH later does not matter."""
from pathlib import Path

import pytest

from refuto.search.agent import binaries
from refuto.search.agent.binaries import CliError, stored_cli


@pytest.fixture
def installed(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> Path:
    """An empty workspace, and a directory that is all of PATH."""
    binaries._load.cache_clear()
    directory = tmp_path / "bin"
    directory.mkdir()
    monkeypatch.setenv("REFUTO_STAGE0_WORK", str(tmp_path / "work"))
    monkeypatch.setenv("PATH", str(directory))
    return directory


def _install(directory: Path, name: str, version: str) -> None:
    (directory / name).write_text(f"#!/bin/sh\necho '{version}'\n")
    (directory / name).chmod(0o755)


def test_an_upgrade_does_not_change_the_cli_a_session_runs(installed: Path, tmp_path: Path) -> None:
    _install(installed, "claude", f"{binaries.PIN['claude-code']} (Claude Code)")
    first = stored_cli("claude-code")
    assert first.executable.is_relative_to(tmp_path / "work") and first.companion is None
    _install(installed, "claude", "99.0.0 (Claude Code)")
    binaries._load.cache_clear()  # a later process
    assert stored_cli("claude-code") == first
    (installed / "claude").unlink()
    binaries._load.cache_clear()
    assert stored_cli("claude-code") == first


def test_codex_is_stored_with_its_companion(installed: Path) -> None:
    _install(installed, "codex", f"codex-cli {binaries.PIN['codex']}")
    with pytest.raises(CliError, match="must include codex-code-mode-host"):
        stored_cli("codex")
    _install(installed, "codex-code-mode-host", "host")
    cli = stored_cli("codex")
    assert cli.companion is not None and cli.companion.read_text() == (installed / "codex-code-mode-host").read_text()


def test_another_version_is_refused_and_not_stored(installed: Path, tmp_path: Path) -> None:
    with pytest.raises(CliError, match="claude is not installed"):
        stored_cli("claude-code")
    _install(installed, "claude", "99.0.0 (Claude Code)")
    with pytest.raises(CliError, match="unsupported CLI version"):
        stored_cli("claude-code")
    assert not (tmp_path / "work").exists()


def test_a_changed_copy_is_refused(installed: Path) -> None:
    _install(installed, "claude", f"{binaries.PIN['claude-code']} (Claude Code)")
    executable = stored_cli("claude-code").executable
    executable.chmod(0o755)
    executable.write_text(executable.read_text() + "# changed\n")
    binaries._load.cache_clear()
    with pytest.raises(CliError, match="claude changed since it was stored"):
        stored_cli("claude-code")


def test_a_copy_another_process_stored_first_is_kept(installed: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    _install(installed, "claude", f"{binaries.PIN['claude-code']} (Claude Code)")
    first = stored_cli("claude-code")
    binaries._store("claude-code", first.executable.parent)  # the loser of the race
    binaries._load.cache_clear()
    assert stored_cli("claude-code") == first
    assert [p.name for p in first.executable.parent.parent.iterdir()] == [first.executable.parent.name]


def test_omp_slash_version_format_is_pinned_and_stored(installed: Path) -> None:
    _install(installed, "omp", f"omp/{binaries.PIN['omp']}")
    cli = stored_cli("omp")
    assert cli.version == f"omp/{binaries.PIN['omp']}" and cli.companion is None
    binaries._load.cache_clear()
    assert stored_cli("omp") == cli


def test_diagnostic_checks_the_pin_without_copying_the_cli(installed: Path, tmp_path: Path) -> None:
    work = tmp_path / "work"
    _install(installed, "codex", f"codex-cli {binaries.PIN['codex']}")
    with pytest.raises(CliError, match="must include codex-code-mode-host"):
        binaries.check_cli("codex", work)
    _install(installed, "codex-code-mode-host", "host")
    version = binaries.check_cli("codex", work)
    assert binaries.PIN["codex"] in version and not work.exists()
    stored_cli("codex")
    _install(installed, "codex", "codex-cli 99.0.0")
    assert binaries.check_cli("codex", work) == version
