"""Test the mathematical claims of a Lean project.

Use `test` for a built project or `audit` for a TOML configuration.
Read a run with `result` and check the evidence with `replay`.
Use REFUTO_STAGE0_RUNTIME=bwrap to run without Docker.
"""
from __future__ import annotations

import json
import sys

import typer
from typer import _click
from typer.main import get_command

from ..data_paths import MissingDataRoot
from . import audit, cache, common, result, skill, test, toolchain

TEST_PANEL: str = "Test a project"
AUDIT_PANEL: str = "Audit with a config"


def create_app(campaigns: common.Campaigns | None = None, *,
               on_planted_run_start: common.OnPlantedRunStart | None = None) -> typer.Typer:
    """Build an independent command tree. Workers always need audit-subject.

    A downstream application passes `campaigns` to add its target sets, and `on_planted_run_start` to add its own
    record to each planted audit's run directory before the search starts. An exception from that hook aborts the audit
    before project.json is written."""
    app = typer.Typer(
        help=__doc__,
        add_completion=False,
        no_args_is_help=False,
        context_settings={"help_option_names": ["-h", "--help"]},
        pretty_exceptions_enable=False,
    )
    if campaigns is not None or on_planted_run_start is not None:
        @app.callback()
        def configure(ctx: typer.Context) -> None:
            if campaigns is not None:
                ctx.meta[common.CAMPAIGNS] = campaigns
            if on_planted_run_start is not None:
                ctx.meta[common.ON_PLANTED_RUN_START] = on_planted_run_start

    app.command("example", rich_help_panel=TEST_PANEL)(toolchain.example)
    app.command("check-toolchain", rich_help_panel=TEST_PANEL)(toolchain.check)
    app.command("test", rich_help_panel=TEST_PANEL)(test.test)
    app.command("result", rich_help_panel=TEST_PANEL)(result.result)
    app.command("replay", rich_help_panel=TEST_PANEL)(audit.replay)
    app.command("rederive", rich_help_panel=TEST_PANEL)(audit.rederive)
    app.command("skill", rich_help_panel=TEST_PANEL)(skill.skill)
    app.add_typer(cache.app, name="cache", rich_help_panel=TEST_PANEL)
    app.command("audit", rich_help_panel=AUDIT_PANEL)(audit.audit)
    app.command("report", rich_help_panel=AUDIT_PANEL)(audit.report)
    app.command("audit-subject", hidden=True)(audit.audit_subject)
    return app


_app: typer.Typer = create_app()

# The commands whose `--json` promises one JSON document on stdout, also for a usage error.
_JSON_COMMANDS: frozenset[str] = frozenset({"test", "result"})


def invoke(app: typer.Typer, argv: list[str] | None = None, *, prog_name: str = "refuto") -> int:
    if argv is None:
        argv = sys.argv[1:]
    try:
        command = get_command(app)
        with command.make_context(prog_name, argv.copy(), obj=argv) as ctx:
            status: int = command.invoke(ctx)
    except MissingDataRoot as err:
        print(f"Error: {err}", file=sys.stderr)
        raise SystemExit(2) from err
    except typer.Exit as err:
        raise SystemExit(err.exit_code) from err
    except _click.exceptions.UsageError as err:
        if argv[:1] and argv[0] in _JSON_COMMANDS and "--json" in argv:
            print(json.dumps({"error": {"kind": "invalid-request", "message": err.format_message(),
                                        "hint": f"see `{prog_name} {argv[0]} --help`"}}))
        else:
            err.show()
        raise SystemExit(err.exit_code) from err
    except _click.ClickException as err:
        err.show()
        raise SystemExit(err.exit_code) from err
    return status


def main(argv: list[str] | None = None) -> int:
    return invoke(_app, argv)
