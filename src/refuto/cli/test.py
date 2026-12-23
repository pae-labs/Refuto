"""`refuto test PATH`: run the three steps on a prebuilt Lake project from flags, and exit with the test's code.

A test is an audit run (refuto.api.run): the same planner, supervisor and run directory, so `refuto result`,
`report`, `replay` and `rederive` read it. Exit codes as `refuto result`: 0 the planned work ran without a blocking
result, 1 a blocking result with a certificate, 2 invalid input, a changed build or a worker failure, 3 incomplete.
"""
from __future__ import annotations

import json
import sys
from pathlib import Path
from typing import Annotated

import typer
from pydantic import TypeAdapter, ValidationError

from ..api import Cancelled, TestInputError, TestPlan, TestRequest, validation_message
from ..audit.config import ConfigError, Tier, load
from ..checks.dispatch import Step
from ..kernel.retain import Theory
from .common import duration_seconds
from .result import _table

_INPUT_ERROR: int = 2
_STEPS: TypeAdapter[tuple[Step, ...]] = TypeAdapter(tuple[Step, ...])


def _error(error: TestInputError, as_json: bool) -> int:
    if as_json:
        print(json.dumps({"error": {"kind": error.kind, "message": error.message, "hint": error.hint}}))
    else:
        print(f"{error.message}\nhint: {error.hint}", file=sys.stderr)
    return _INPUT_ERROR


def _plan_table(plan: TestPlan) -> str:
    lines: list[str] = []
    if plan.build is not None:
        lines.append(f"project: {plan.build.path} ({plan.build.toolchain})")
        for compiled in plan.build.compiled or ():
            lines.append(f"compile: {compiled.module} ("
                         + {"hit": "in the store", "miss": "compiled", "pending": "to compile"}[compiled.store] + ")")
        if any(compiled.store == "pending" for compiled in plan.build.compiled or ()):
            lines.append("targets: classified once the stale modules are compiled")
    lines.append(f"steps: {', '.join(plan.steps) or 'none'}; tier {plan.tier}; search {plan.search}"
                 + (f" ({', '.join(plan.agents)})" if plan.agents else "") + f"; theory {plan.theory}")
    if plan.budget is not None:
        lines.append(f"budget: {plan.budget.max_total_time}s per search, {plan.budget.jobs} jobs, "
                     f"seed {plan.budget.seed}")
    for target in plan.targets:
        lines.append(f"{target.target} ({target.kind}, {target.record})")
        lines.append(f"  steps: {', '.join(target.steps) or 'none'}")
        lines += [f"  not run: {e.step}{'/' + e.direction if e.direction else ''} ({e.reason})"
                  for e in target.excluded]
    return "\n".join(lines)


def test(
    ctx: typer.Context,
    path: Annotated[Path, typer.Argument(
        metavar="PATH", help="The root of a prebuilt Lake project, a .lean file of one (its module, as with --module), "
                             "or with --toolchain a directory of compiled modules (.olean files, no Lake files).")],
    targets: Annotated[list[str] | None, typer.Option(
        "--target", metavar="MODULE:THEOREM",
        help="Test this theorem only; repeatable. A bare THEOREM names a comparator entry, or with --module a theorem "
             "of that module.")] = None,
    module: Annotated[str | None, typer.Option(
        metavar="MODULE", help="Test the targets of this module only.")] = None,
    toolchain: Annotated[str | None, typer.Option(
        metavar="PIN", help="Test PATH as an artifact build compiled with this elan toolchain (a lean-toolchain line); "
                            "Lake is not run. Steps 2 and 3 need sources and are left out.")] = None,
    import_dirs: Annotated[list[Path] | None, typer.Option(
        "--import-dir", exists=True, file_okay=False, metavar="DIR",
        help="With --toolchain, a further directory of compiled modules, searched after PATH; repeatable.")] = None,
    reference: Annotated[Path | None, typer.Option(
        exists=True, dir_okay=False,
        help="The reference: a .lean file bound to the one selected target, or a JSON binding manifest.")] = None,
    edits: Annotated[list[Path] | None, typer.Option(
        "--edits", exists=True, dir_okay=False, metavar="SAMPLE.toml",
        help="Run the hand-written edits in this recipe. Repeat for more recipes. Use --config for generated edits.")] = None,
    guarded_edits: Annotated[bool, typer.Option(
        "--guarded-edits", help="Also search the published guarded edits.")] = False,
    steps: Annotated[str | None, typer.Option(
        metavar="STEP,...", help="Steps to run: hypotheses, definitions, statement (default: all that apply).")] = None,
    tier: Annotated[Tier | None, typer.Option(help="fast stops after a step 1 contradiction (default: full).")] = None,
    theory: Annotated[Theory | None, typer.Option(
        help="The original theorems a separation's edit must keep: main (the target), interface (the target and the "
             "theorems its proof reaches) or module (every theorem of the recompiled modules; the default).")] = None,
    config: Annotated[Path | None, typer.Option(
        exists=True, dir_okay=False, metavar="AUDIT.toml",
        help="An audit config: [\\[agents]], \\[search] and [\\[edits]] options. A field set both here and by a flag is "
             "an error.")] = None,
    run_dir: Annotated[Path | None, typer.Option(
        help="Fresh directory for the run, outside PATH (default: <work>/runs/<project>-<time>).")] = None,
    max_total_time: Annotated[int | None, typer.Option(
        "--max-total-time", "-t", parser=duration_seconds, metavar="DURATION",
        help="Time per search (default: 30m). The mechanical hypotheses check of a target is one search.")] = None,
    jobs: Annotated[int, typer.Option(min=1)] = 1,
    workers: Annotated[int, typer.Option(min=1, help="Subjects at once.")] = 1,
    seed: Annotated[int, typer.Option()] = 0,
    compile_stale: Annotated[bool, typer.Option(
        "--compile-stale",
        help="Compile the modules Lake finds missing or stale with `lean -o` (no C), each once, into Refuto's "
             "content-keyed store under <work>/build, and reuse them in later runs; without it a stale build is "
             "refused. The project is not written to.")] = False,
    compile_timeout: Annotated[int | None, typer.Option(
        "--compile-timeout", parser=duration_seconds, metavar="DURATION",
        help="With --compile-stale, the time one module may take to compile (default: 3h), apart from the search "
             "budget.")] = None,
    dry_run: Annotated[bool, typer.Option(
        "--dry-run", help="Print the plan (targets, steps, budgets, what is left out and why); create nothing.")] = False,
    as_json: Annotated[bool, typer.Option(
        "--json", help="Print one JSON document: the plan with --dry-run, else the summary.")] = False,
) -> int:
    """Test a prebuilt Lake project: run the three steps and exit with the test's code.

    Exit 0: the planned work ran without a blocking result. 1: a blocking result with a certificate. 2: invalid
    input, a changed build or a worker failure. 3: incomplete: nothing could run, planned work got no verdict, or
    the run was interrupted. Progress goes to stderr; stdout gets the summary.
    """
    from .. import api

    try:
        selected_steps = _STEPS.validate_python(steps.split(",")) if steps is not None else None
    except ValidationError as err:
        raise typer.BadParameter("expected a comma-separated list of hypotheses, definitions, statement",
                                 param_hint="--steps") from err
    try:
        cfg = load(config.absolute()) if config is not None else None
        request = TestRequest(path=path, targets=tuple(targets or ()), module=module, toolchain=toolchain,
                              import_dirs=tuple(import_dirs or ()), reference=reference,
                              edits=tuple(edits or ()), guarded_edits=guarded_edits, steps=selected_steps, tier=tier,
                              theory=theory, config=cfg, run_dir=run_dir, max_total_time=max_total_time, jobs=jobs,
                              workers=workers, seed=seed, compile_stale=compile_stale,
                              compile_timeout=compile_timeout)
    except ConfigError as err:
        return _error(TestInputError("invalid-request", str(err), "fix the config"), as_json)
    except ValidationError as err:
        return _error(TestInputError("invalid-request", validation_message(err), "fix the flags or the config"),
                      as_json)
    try:
        if dry_run:
            planned = api.plan(request)
            print(planned.model_dump_json(indent=2) if as_json else _plan_table(planned))
            return 0
        outcome = api.run(request, argv=ctx.obj if isinstance(ctx.obj, list) else None,
                          started=lambda out: print(f"run: {out}", file=sys.stderr, flush=True),
                          progress=lambda line: print(line, file=sys.stderr, flush=True))
    except TestInputError as err:
        return _error(err, as_json)
    except Cancelled as cancelled:
        print(str(cancelled), file=sys.stderr)
        outcome = api.result(cancelled.out)
    print(outcome.summary.model_dump_json(indent=2) if as_json else _table(outcome.summary))
    return outcome.exit_code
