"""What the command groups share: option types, run directories, run records and budgets."""
from __future__ import annotations

import time
from collections.abc import Callable
from pathlib import Path
from typing import TYPE_CHECKING, Annotated, Protocol

import typer
from typer import _click
from typer._click.core import augment_usage_errors
from typer.core import TyperCommand, TyperOption

from ..kernel import runinfo, targets
from ..kernel.lean import default_work
from ..release import edits
from ..search import loop

if TYPE_CHECKING:
    from ..audit.config import AuditConfig
    from ..audit.replay import ReplayOutcome
    from ..audit.subject import Controls
    from ..kernel.project import Project

_DURATION_UNITS: dict[str, int] = {"s": 1, "m": 60, "h": 3600, "d": 86400, "w": 604800}
CAMPAIGNS: str = "refuto.campaigns"
type RunPlanted = Callable[[Path, Controls, runinfo.RunInfo, bytes], int]


class Campaigns(Protocol):
    """The three operations shared commands delegate to the research CLI."""

    def target_set(self, spec: str) -> targets.TargetSet: ...

    def plan_planted(self, project: Project, cfg: AuditConfig,
                     preview: dict[str, object] | None) -> RunPlanted: ...

    def replay_planted(self, out: Path, jobs: int) -> ReplayOutcome: ...


def campaigns(ctx: typer.Context) -> Campaigns:
    if CAMPAIGNS not in ctx.meta:
        ctx.fail("this input requires a research extension")
    return ctx.meta[CAMPAIGNS]


def new_run_dir(name: str, label: str | None, seed: int) -> Path:
    """A fresh run directory, created here: two runs that would share one fail instead."""
    stamp = time.strftime("%Y%m%dT%H%M%SZ", time.gmtime())
    run_dir = default_work() / "fuzz-runs" / f"{stamp}-{name}-s{seed}{'-' + label if label else ''}"
    run_dir.mkdir(parents=True, exist_ok=False)
    return run_dir


code_identity = runinfo.code_identity


def run_info(argv: list[str], parameters: dict[str, runinfo.ParameterValue], config: str) -> runinfo.RunInfo:
    """Record the command line as given and as parsed, and the code that runs it."""
    return runinfo.new(argv, parameters, config)


def duration_seconds(text: str) -> int:
    digits, unit = text[:-1], text[-1:]
    if unit in _DURATION_UNITS and digits.isascii() and digits.isdecimal():
        value = int(digits)
        if value > 0:
            return value * _DURATION_UNITS[unit]
    raise typer.BadParameter("expected a positive duration such as 30s, 15m, 6h, 2d or 1w")


Iterations = Annotated[int | None, typer.Option("--iterations", "-i")]
StallAfter = Annotated[int, typer.Option("--stall-after", "-s", help="Consecutive duplicates per target (0 disables).")]
Batch = Annotated[int, typer.Option(min=1)]
Jobs = Annotated[int, typer.Option(min=1)]
EditSelection = edits.EditSelection


def budget(
    ctx: typer.Context, seconds: int | None, iterations: int | None, stall_after: int, *,
    default_seconds: int,
) -> loop.Budget:
    if seconds is None and iterations is None:
        seconds = default_seconds
    try:
        return loop.Budget(seconds, iterations, stall_after)
    except ValueError as err:
        ctx.fail(str(err))


def _is_option_value(arg: str) -> bool:
    # Match argparse's value boundaries for a bare "-", spaces, and negative prefixes.
    return (arg == "-" or not arg.startswith("-") or " " in arg
            or arg[1:].removeprefix(".")[:1].isdecimal())


class LegacyOptionsCommand(TyperCommand):
    def parse_args(self, ctx: _click.Context, args: list[str]) -> list[str]:
        options = {
            spelling: option
            for option in self.get_params(ctx)
            if isinstance(option, TyperOption)
            for spelling in option.opts
        }
        help_names = self.get_help_option_names(ctx)
        normalized: list[str] = []
        scalars: dict[TyperOption, str] = {}
        targets_at: slice | None = None
        i = 0
        while i < len(args):
            start = i
            arg = args[i]
            i += 1
            if arg == "--":
                normalized.extend(args[start:])
                break
            if arg in help_names:
                normalized.append(arg)
                # Help is eager, but earlier option values were still validated.
                for previous_option, value in scalars.items():
                    with augment_usage_errors(ctx, previous_option):
                        previous_option.process_value(ctx, value)
                break

            name, equals, value = arg.partition("=")
            option = options.get(name)
            attached = bool(equals)
            if option is None and not arg.startswith("--") and len(arg) > 2:
                # A short value option also accepts a glued operand such as -s0.
                name = arg[:2]
                option = options.get(name)
                if option is not None and not option.is_flag:
                    value, attached = arg[2:], True
            if option is None or option.is_flag:
                normalized.append(arg)
                continue

            if name == "--targets":
                # Click supports repeated single-value options, not --targets ID ... .
                target_start = i
                if not attached:
                    while i < len(args) and _is_option_value(args[i]):
                        i += 1
                    if i == target_start:
                        ctx.fail("--targets needs at least one ID")
                group = [arg] if attached else [f"--targets={id_}" for id_ in args[target_start:i]]
                if targets_at is not None:
                    del normalized[targets_at]
                targets_at = slice(len(normalized), len(normalized) + len(group))
                normalized.extend(group)
                continue

            if not attached:
                # An omitted value must not consume the next flag, especially --targets.
                if i == len(args) or not _is_option_value(args[i]):
                    ctx.fail(f"Option {name!r} requires an argument.")
                value = args[i]
                i += 1
            if not option.multiple:
                if option in scalars:
                    # Typer normally converts only the last occurrence.
                    with augment_usage_errors(ctx, option):
                        option.process_value(ctx, scalars[option])
                scalars[option] = value
            if equals and len(name) == 2:
                long_name = next(spelling for spelling in option.opts if spelling.startswith("--"))
                normalized.append(f"{long_name}={value}")
            else:
                normalized.extend(args[start:i])

        with augment_usage_errors(ctx):
            remaining = super().parse_args(ctx, normalized)
        if targets_at is not None and not ctx.params.get("selected"):
            ctx.fail("Could not parse --targets; use --targets ID ...")
        return remaining
