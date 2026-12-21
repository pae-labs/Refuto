"""Project commands are usable without installing the research CLI or its drivers."""
from pathlib import Path

import pytest
from typer.main import get_command
from typer.testing import CliRunner

from refuto import cli
from refuto.audit import project, report


def test_only_project_commands_and_the_worker_are_registered() -> None:
    root = get_command(cli.create_app())
    assert set(root.commands) == {
        "example", "check-toolchain", "test", "result", "replay", "rederive", "skill", "cache", "audit", "report",
        "audit-subject",
    }
    assert root.commands["audit-subject"].hidden


@pytest.mark.parametrize("command", ["audit", "replay"])
def test_planted_inputs_need_the_research_cli_before_preflight(tmp_path: Path, command: str) -> None:
    directory = tmp_path / "project"
    directory.mkdir()
    config = tmp_path / "audit.toml"
    config.write_text("[planted]\nsample='sample'\nreference='ref'\n")
    (directory / project.PROJECT_FILE).touch()
    (directory / report.PLANTED_AUDIT_FILE).touch()
    out = tmp_path / "out"
    args = ["--config", str(config), "--run-dir", str(out)] if command == "audit" else []
    result = CliRunner().invoke(cli._app, [command, str(directory), *args])
    assert result.exit_code == 2 and "research extension" in result.output
    assert not out.exists()
