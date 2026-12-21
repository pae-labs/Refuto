"""Replay helpers and individual check commands available to downstream CLIs."""
from __future__ import annotations

import sys
from pathlib import Path
from typing import Annotated

import typer

from ..kernel import targets
from ..kernel.lean import Lean, LocalLean, load_upstream
from ..search import loop
from . import common
from .common import Batch, EditSelection, Iterations, Jobs, StallAfter, duration_seconds

def _runner(ctx: typer.Context, run_dir: Path, lean: Path | None, lake_dir: Path | None,
            upstream: str | None) -> loop.Runner:
    if (lean is None) == (upstream is None):
        ctx.fail("give exactly one of --lean and --upstream")
    if lake_dir is not None and lean is None:
        ctx.fail("--lake-dir needs --lean")
    return (LocalLean(lean, lake_dir) if lean is not None
            else Lean(load_upstream(upstream or ""), run_dir.resolve() / "cache"))


def hacking(
    ctx: typer.Context,
    source: Annotated[Path, typer.Argument(exists=True, dir_okay=False, metavar="FILE",
                                           help="Lean file: its imports, then the development or nothing.")],
    theorem: Annotated[list[str], typer.Option(help="Theorem to check. Repeat to check several.")],
    run_dir: Annotated[Path, typer.Option(help="Fresh directory for plans, logs and certificates.")],
    lean: Annotated[Path | None, typer.Option(exists=True, dir_okay=False,
                                              help="Run this Lean executable directly, outside the sandbox.")] = None,
    lake_dir: Annotated[Path | None, typer.Option(exists=True, file_okay=False,
                                                  help="With --lean: a Lake package whose LEAN_PATH to use.")] = None,
    upstream: Annotated[str | None, typer.Option(help="Run in the Stage 0 sandbox of this pinned upstream.")] = None,
    trust: Annotated[list[str] | None, typer.Option(metavar="ROOT",
                                                    help="Another module root to treat as a library.")] = None,
    heartbeats: Annotated[int, typer.Option(min=1, help="Budget of one tactic step.")] = 50000,
    timeout: Annotated[int, typer.Option(min=1, help="Seconds per Lean file.")] = 900,
    per_file: Annotated[int, typer.Option(min=1, help="Theorems whose obligations share one Lean file.")] = 8,
    jobs: Jobs = 1,
) -> int:
    """Look for hacking without the manuscript: vacuous hypotheses, trivial predicates, restated conclusions."""
    from ..checks import hypotheses

    runner = _runner(ctx, run_dir, lean, lake_dir, upstream)
    imports, body = hypotheses.split_source(source.read_text())
    summary = hypotheses.run(runner, run_dir.resolve(), imports, body, theorem,
                             trusted=(*hypotheses.TRUSTED_ROOTS, *(trust or [])), heartbeats=heartbeats,
                             timeout=timeout, per_file=per_file, jobs=jobs)
    print(summary.model_dump_json(indent=2))
    print(run_dir)
    for name in summary.unread:
        print(f"warning: {name}: step 1 stopped at a library definition and checked 0 obligations", file=sys.stderr)
    return 0


def hacking_replay(
    ctx: typer.Context,
    run_dir: Annotated[Path, typer.Argument(exists=True, file_okay=False, metavar="RUN_DIR",
                                            help="A finished `refuto hacking` run.")],
    lean: Annotated[Path | None, typer.Option(exists=True, dir_okay=False,
                                              help="Run this Lean executable directly, outside the sandbox.")] = None,
    lake_dir: Annotated[Path | None, typer.Option(exists=True, file_okay=False,
                                                  help="With --lean: a Lake package whose LEAN_PATH to use.")] = None,
    upstream: Annotated[str | None, typer.Option(help="Run in the Stage 0 sandbox of this pinned upstream.")] = None,
    timeout: Annotated[int, typer.Option(min=1, help="Seconds per certificate.")] = 900,
) -> int:
    """Replay every certificate of a hacking run as a standalone Lean file; exit 1 unless all check."""
    from ..checks import hypotheses

    runner = _runner(ctx, run_dir, lean, lake_dir, upstream)
    rows = hypotheses.replay(runner, run_dir.resolve(), timeout=timeout)
    for row in rows:
        print(row.model_dump_json())
    return int(any(row.status != "refuted" for row in rows))


def research(
    ctx: typer.Context,
    oracle: Annotated[Path, typer.Argument(exists=True, dir_okay=False)],
    solution: Annotated[str, typer.Option()],
    theorem: Annotated[str, typer.Option()],
    run_dir: Annotated[Path, typer.Option(help="Fresh directory for logs and certificates.")],
    max_total_time: Annotated[int | None, typer.Option(
        "--max-total-time", "-t", parser=duration_seconds, metavar="DURATION",
    )] = None,
    batch: Batch = 8,
    seed: Annotated[int, typer.Option()] = 0,
    claim: Annotated[list[str] | None, typer.Option(help="Agreement theorem to check. Repeat to select several.")] = None,
    readings: Annotated[bool, typer.Option(
        "--readings", help="Also search the reading R of each claim `(type_of% @THEOREM) ↔ R`.",
    )] = False,
) -> None:
    """Search an independent reference against an unmodified published proof target."""
    from ..checks import research
    from ..release import bindings

    ts = targets.oracle(oracle)
    bindings.select_claims(ts, tuple(claim) if claim is not None else None)
    destination = run_dir.resolve()
    budget = common.budget(ctx, max_total_time, None, loop.DEFAULT_STALL_AFTER, default_seconds=86400)
    info = common.run_info(ctx.obj, {
        "cmd": "research", "oracle": str(oracle), "solution": solution, "theorem": theorem,
        "max_total_time": budget.seconds, "batch": batch, "jobs": 1, "seed": seed,
        "claims": claim, "readings": readings,
    }, loop.search_config(ts, loop.DEFAULT_HEARTBEATS))
    summary = research.run_reference(ts, solution, theorem, destination, budget,
                                     batch_size=batch, seed=seed, info=info, readings=readings)
    print(summary.model_dump_json(indent=2))
    print(destination)


def research_shapes(
    references: Annotated[Path, typer.Argument(exists=True, dir_okay=False)],
    run_dir: Annotated[Path, typer.Option(help="Fresh directory for the Lean passes and shapes.json.")],
    jobs: Jobs = 8,
    subset: Annotated[bool, typer.Option(help="Allow a manifest with fewer than all published targets.")] = False,
) -> None:
    """Classify every claim a reference manifest names by the signature Lean reports."""
    from ..checks import dispatch

    result = dispatch.run(references.resolve(), run_dir.resolve(), jobs, subset)
    print(result.counts.model_dump_json(indent=2))
    print(run_dir.resolve() / "shapes.json")


def prove_readings(
    references: Annotated[Path, typer.Argument(exists=True, dir_okay=False)],
    shapes: Annotated[Path, typer.Option(exists=True, dir_okay=False,
                                         help="The claims.json of a research-shapes pass over REFERENCES.")],
    run_dir: Annotated[Path, typer.Option(help="Fresh directory for the attempts and proved.json.")],
    jobs: Jobs = 8,
    subset: Annotated[bool, typer.Option(help="Allow a manifest with fewer than all published targets.")] = False,
    oracle: Annotated[list[str] | None, typer.Option(
        "--oracle", help="Only the reference file the manifest names so. Repeatable.")] = None,
) -> None:
    """Try to prove the reading of every statement claim (whole or conjunct) from the published proof."""
    from ..checks import statement_prove

    result = statement_prove.run(references.resolve(), shapes.resolve(), run_dir.resolve(), jobs, subset=subset,
                                 only=tuple(oracle or ()))
    print(result.model_dump_json(indent=2, exclude={"records"}))
    print(run_dir.resolve() / "proved.json")


def separation(
    ctx: typer.Context,
    sample: str,
    oracle: Annotated[Path, typer.Argument(exists=True, dir_okay=False)],
    run_dir: Annotated[Path, typer.Option(help="Fresh directory for the edits and separation.json.")],
    edits: Annotated[EditSelection, typer.Option(help="Use 'none' to run only the identity row.")] = "all",
    control: Annotated[Path | None, typer.Option(
        exists=True, dir_okay=False, help="A TOML file of control edits to run after the sample's own.")] = None,
    max_total_time: Annotated[int | None, typer.Option(
        "--max-total-time", "-t", parser=duration_seconds, metavar="DURATION",
        help="Search time per surviving edit, e.g. 15m.",
    )] = None,
    iterations: Iterations = None,
    stall_after: StallAfter = loop.DEFAULT_STALL_AFTER,
    batch: Batch = 40,
    jobs: Jobs = 8,
    seed: Annotated[int, typer.Option()] = 0,
    lean_option: Annotated[list[str] | None, typer.Option(metavar="NAME=VALUE")] = None,
) -> int:
    """Search the edits the upstream proof survives for objects that separate it from the reading."""
    from ..checks import statement_separate
    from ..release.edits import recipe_named

    budget = common.budget(ctx, max_total_time, iterations, stall_after, default_seconds=900)
    destination = run_dir.resolve()
    lean_options = lean_option or []
    info = common.run_info(ctx.obj, {
        "cmd": "separation", "sample": sample, "oracle": str(oracle), "edits": edits,
        "control": str(control) if control is not None else None, "max_total_time": budget.seconds,
        "iterations": iterations, "stall_after": stall_after, "batch": batch, "jobs": jobs, "seed": seed,
        "lean_option": lean_options, "run_dir": str(destination),
    }, loop.search_config(targets.oracle(oracle), loop.DEFAULT_HEARTBEATS))
    recipe = recipe_named(sample)
    report, status = statement_separate.run(recipe, load_upstream(recipe.upstream), oracle.resolve(), destination,
                                            budget, which=edits,
                                            control=control.resolve() if control is not None else None,
                                            batch_size=batch, jobs=jobs, seed=seed, lean_options=lean_options,
                                            info=info)
    print(report.model_dump_json(indent=2, exclude={"records"}))
    print(destination / "separation.json")
    if status:
        print("identity row did not survive cleanly: the reading is refuted at the release's own definitions, "
              "or the overlay is broken; do not read the other rows", file=sys.stderr)
    return status


def protection(
    spec: Annotated[Path, typer.Argument(exists=True, dir_okay=False, metavar="SPEC",
                                         help="A protection spec (TOML): interface, reference, queries, scopes, "
                                              "supplied evidence.")],
    run_dir: Annotated[Path, typer.Option(help="Fresh directory for the inputs, Lean files and protection.json.")],
    timeout: Annotated[int, typer.Option(min=1, help="Seconds per Lean file.")] = 1800,
    proposals: Annotated[Path | None, typer.Option(
        exists=True, dir_okay=False,
        help="Proposed rules (proposals.json of `protection-propose`), checked like supplied ones.")] = None,
) -> int:
    """Certify, per scope and query, that the interface protects the reference or that a supplied or generated
    candidate separates it; anything else is unknown. Exit 1 when both are accepted for one judgment, 2 for unusable input."""
    from ..checks import statement_protect

    try:
        record = statement_protect.run(spec.resolve(), run_dir.resolve(), timeout=timeout,
                                       proposals=proposals.resolve() if proposals is not None else None)
    except statement_protect.ProtectionError as err:
        print(f"refuto protection: {err}", file=sys.stderr)
        return 2
    except statement_protect.IntegrityError as err:
        print(f"refuto protection: integrity failure: {err}", file=sys.stderr)
        return 1
    for judgment in record.judgments:
        print(judgment.model_dump_json())
    for agreement in record.agreements:
        print(agreement.model_dump_json())
    for family in record.families:
        print(family.model_dump_json())
    print(run_dir.resolve() / statement_protect.RECORD)
    return 0


def protection_propose(
    run: Annotated[Path, typer.Argument(exists=True, file_okay=False, metavar="RUN_DIR",
                                        help="A finished `refuto protection` run.")],
    config: Annotated[Path, typer.Option(exists=True, dir_okay=False, help="TOML agent configuration ([agent]).")],
    out: Annotated[Path, typer.Option(help="Fresh directory for the agent sessions and proposals.json.")],
    jobs: Annotated[int, typer.Option(min=1, help="Agent sessions at once.")] = 1,
) -> int:
    """Ask an agent arm for rules on the queries the run left unknown. The proposals count for nothing until
    `refuto protection SPEC --proposals OUT/proposals.json` checks them; exit 2 for unusable input."""
    import json
    import tomllib

    from pydantic import ValidationError

    from ..checks import protection_propose, statement_protect
    from ..search.agent.adapters import AgentConfig

    try:
        with config.open("rb") as f:
            raw = tomllib.load(f)
        settings = AgentConfig.model_validate_json(json.dumps(raw.get("agent")))
        if not statement_protect.is_run(run.resolve()):
            raise statement_protect.ProtectionError(f"{run}: not a protection run")
        path = protection_propose.propose(run.resolve(), settings, out.resolve(), jobs=jobs)
    except (OSError, tomllib.TOMLDecodeError, ValidationError, statement_protect.ProtectionError) as err:
        print(f"refuto protection-propose: {err}", file=sys.stderr)
        return 2
    print(path)
    return 0


def protection_replay(run_dir: Path, timeout: int | None) -> int:
    """Replay a protection run from its copied inputs; exit 1 on any mismatch with the record."""
    from ..checks import statement_protect

    try:
        result = statement_protect.replay(run_dir.resolve(), timeout=timeout if timeout is not None else 1800)
    except statement_protect.ProtectionError as err:
        print(f"{run_dir}: {err}", file=sys.stderr)
        return 1
    except statement_protect.IntegrityError as err:
        print(f"{run_dir}: integrity failure: {err}", file=sys.stderr)
        return 1
    for judgment in result.judgments:
        print(judgment.model_dump_json())
    for mismatch in result.mismatches:
        print(f"{run_dir}: {mismatch}", file=sys.stderr)
    print(result.replay_dir)
    return int(bool(result.mismatches))
