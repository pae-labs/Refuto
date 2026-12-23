"""Project commands are usable without installing the research CLI or its drivers."""

from typer.main import get_command

from refuto import cli


def test_only_project_commands_and_the_worker_are_registered() -> None:
    root = get_command(cli.create_app())
    assert set(root.commands) == {
        "example", "check-toolchain", "test", "result", "replay", "rederive", "skill", "cache", "audit", "report",
        "audit-subject",
    }
    assert root.commands["audit-subject"].hidden
