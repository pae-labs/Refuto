"""Plan project audits, report results and replay certificates.

Downstream applications can also register the low-level search commands.
"""
from __future__ import annotations

import json
import sys
from hashlib import sha256
from pathlib import Path
from typing import TYPE_CHECKING, Annotated

import typer

from ..checks.subjects import SubjectError
from ..kernel.lean import Lean, load_upstream
from ..kernel.project import ProjectError, open_project
from ..kernel.retain import Theory
from ..search import loop
from . import common
from .common import Batch, Iterations, Jobs, StallAfter, duration_seconds

if TYPE_CHECKING:
    from ..audit.replay import ReplayOutcome


def _audit_directory(ctx: typer.Context, value: Path) -> Path:
    if not value.is_dir():
        hint = " (ProofNet: `refuto fuzz proofnet`)" if common.CAMPAIGNS in ctx.meta else ""
        ctx.fail(f"{value} is not a Lean project directory; use `refuto audit DIR --config TOML` "
                 f"with one prebuilt Lake project{hint}")
    return value


def audit(
    ctx: typer.Context,
    directory: Annotated[Path, typer.Argument(
        metavar="DIR", help="A prebuilt Lake project.", callback=_audit_directory, is_eager=True)],
    config: Annotated[Path, typer.Option(exists=True, dir_okay=False, help="The audit config (TOML).")],
    run_dir: Annotated[Path, typer.Option(help="Fresh directory for the run, outside DIR.")],
    max_total_time: Annotated[int | None, typer.Option(
        "--max-total-time", "-t", parser=duration_seconds, metavar="DURATION",
        help="Time per search (default: 24h; 15m with \\[planted], where each edit of each step is one search). "
             "The mechanical hypotheses check of a target is one search.")] = None,
    jobs: Annotated[int, typer.Option(min=1)] = 1,
    workers: Annotated[int, typer.Option(min=1, help="Subjects at once.")] = 1,
    seed: Annotated[int, typer.Option()] = 0,
    proof_jobs: Annotated[int, typer.Option(min=1)] = 1,
    iterations: Annotated[int | None, typer.Option(
        "--iterations", "-i", min=1, help="Draws per planted edit (requires \\[planted]).")] = None,
    agent_jobs: Annotated[int, typer.Option(min=1, help="Agent sessions at once ([\\[agents]]).")] = 1,
    reuse_sessions: Annotated[Path | None, typer.Option(
        exists=True, file_okay=False, resolve_path=True, metavar="RUN",
        help="An earlier, possibly interrupted run of this audit: copy its finished agent sessions where nothing "
             "they depend on changed.")] = None,
    theory: Annotated[Theory | None, typer.Option(
        help="The original theorems a separation's edit must keep: main, interface or module (default: \\[audit].theory, "
             "else module). Setting it here and in the config is an error.")] = None,
    compile_stale: Annotated[bool, typer.Option(
        "--compile-stale",
        help="Compile the modules Lake finds missing or stale, each once, into Refuto's content-keyed store under "
             "<work>/build, and reuse them in later runs; without it a stale build is refused.")] = False,
    compile_timeout: Annotated[int | None, typer.Option(
        "--compile-timeout", parser=duration_seconds, metavar="DURATION",
        help="With --compile-stale, the time one module may take to compile (default: 3h).")] = None,
    dry_run: Annotated[bool, typer.Option("--dry-run", help="Print the resolved plan without creating OUT.")] = False,
) -> int:
    """Audit a prebuilt Lake project. Print the report path and return the verdict of `refuto result`.

    Exit 0 for no blocking findings, 1 for a blocking finding, 2 for an input, build or worker error,
    and 3 for incomplete work. A successful dry run exits 0.

    With \\[planted], exit 0 when the audit completes, whether or not edits were detected or their searches got a
    verdict, and 2 for an input error, a changed build or an identity check that is not clean.
    """
    from ..api import TestInputError, result
    from ..audit import plan as audit_plan, planted_project, project as project_audit
    from ..audit.config import ConfigError, load, with_theory
    from ..audit.preflight import preflight
    from ..audit.report import STEPS
    from ..audit.subject import Controls
    from ..kernel.runtime import PrerequisiteMissing, resolve
    from ..kernel.supplemental_build import CompilePending, CompileStale
    from ..search.agent.stage import EarlierRun

    config = config.absolute()
    directory = directory.resolve()
    try:
        out = project_audit.validate_out(directory, run_dir)
        try:
            config_bytes = config.read_bytes()
        except OSError as err:
            raise ConfigError(f"{config}: {err}") from err
        cfg = load(config, source=config_bytes)
        cfg = with_theory(cfg, theory)
        planted = cfg.planted is not None
        if not planted and iterations is not None:
            ctx.fail("--iterations requires [planted]")
        if planted and workers != 1:
            ctx.fail("--workers does not apply to a planted audit")
        if compile_timeout is not None and not compile_stale:
            ctx.fail("--compile-timeout requires --compile-stale")
        if planted and compile_stale:
            ctx.fail("--compile-stale does not apply to a planted audit")

        if reuse_sessions is not None and cfg.audit.search != "agent":
            ctx.fail("--reuse-sessions requires [audit].search = \"agent\"")
        if reuse_sessions is not None and not (reuse_sessions / "run-info.json").is_file():
            ctx.fail(f"{reuse_sessions} is not an audit run: it has no run-info.json")

        # Find a missing sandbox, toolchain or agent CLI before any Lean query; sessions start hours apart.
        runtime = resolve()
        toolchain_file = directory / "lean-toolchain"
        toolchain = toolchain_file.read_text().strip() if toolchain_file.is_file() else None
        preflight(runtime, toolchain=toolchain, adapters=[] if dry_run else [agent.adapter for agent in cfg.agents])
        selected: dict[str, object] = {"runtime": {**runtime.model_dump(mode="json"), "toolchain": toolchain}}

        seconds = max_total_time if max_total_time is not None else (900 if planted else 86400)
        steps = [step for step in STEPS if step in cfg.audit.steps]
        if planted:
            package = open_project(directory, cfg.project.name)
            planted_plan = planted_project.plan(package, cfg)
            if dry_run:
                listing = planted_plan.listing()
                listed: dict[str, object] = {
                    "subjects": [{"theorem": listing.binding[2], "kind": "proved",
                                  "steps": [step for step in steps if step != "hypotheses"]}],
                    **listing.model_dump(mode="json"), **selected}
                if cfg.agents:
                    listed["agents"] = [agent.model_dump(mode="json") for agent in cfg.agents]
                print(json.dumps(listed, indent=2))
                return 0
        else:
            if dry_run:
                project_audit.worker_cpus(workers)
            stale = (CompileStale(dry_run=dry_run, **({"timeout": compile_timeout} if compile_timeout is not None else {}))
                     if compile_stale else None)
            try:
                project_plan = audit_plan.plan(directory, config, source=config_bytes, theory=theory,
                                               compile_stale=stale)
            except CompilePending as pending:
                print(json.dumps({"compile": [step.model_dump(mode="json") for step in pending.steps],
                                  "store": str(pending.store), "store_bytes": pending.store_bytes, **selected},
                                 indent=2))
                return 0
            if dry_run:
                from ..audit.summary import Budget, plan_view

                referenced = {ref.key() for ref in project_plan.references}
                budget = Budget(max_total_time=seconds, jobs=jobs, seed=seed, proof_jobs=proof_jobs,
                                iterations=iterations, agent_jobs=agent_jobs)
                # The TestPlan fields, as `refuto test --dry-run --json` prints them, and the keys audit always had:
                # `subjects`, `runtime` and, with arms, `agents` as their full settings.
                resolved: dict[str, object] = {**plan_view(project_plan, budget).model_dump(mode="json"), "subjects": [
                    {"theorem": row.declaration.theorem, "kind": row.kind,
                     "steps": [s for s in steps if not row.unfinished and (
                         s == "hypotheses" or (s == "statement" and row.kind == "open")
                         or (row.declaration.upstream, row.declaration.solution_module,
                             row.declaration.theorem) in referenced)],
                     **({"not_run": "unfinished-statement"} if row.unfinished else {}),
                     **({"foreign_axioms": list(row.foreign_axioms)} if row.foreign_axioms else {})}
                    for row in project_plan.subjects], **selected}
                if cfg.agents:
                    resolved["agents"] = [agent.model_dump(mode="json") for agent in cfg.agents]
                print(json.dumps(resolved, indent=2))
                return 0

        reuse = EarlierRun(out, reuse_sessions) if reuse_sessions is not None else None
        controls = Controls(seconds, jobs, seed, proof_jobs, iterations, agent_jobs, reuse)
        info = common.run_info(ctx.obj, {
            "cmd": "audit", "directory": str(directory), "config": str(config),
            "config_sha256": sha256(config_bytes).hexdigest(), "run_dir": str(out), "max_total_time": seconds,
            "jobs": jobs, "workers": workers, "seed": seed, "proof_jobs": proof_jobs, "iterations": iterations,
            "agent_jobs": agent_jobs,
            **({"reuse_sessions": str(reuse_sessions)} if reuse_sessions is not None else {}),
            **({"theory": theory} if theory is not None else {}),
            **({"compile_stale": True, "compile_timeout": compile_timeout} if compile_stale else {}),
        }, "per step: see each search's run-info.json")
        if planted:
            planted_report = planted_project.run_project(package, cfg, out, controls, info=info, prepared=planted_plan,
                                                         config_bytes=config_bytes,
                                                         on_planted_run_start=common.on_planted_run_start(ctx))
            print(planted_report.counts.model_dump_json(indent=2))
            status = planted_project.exit_status(out)
        else:
            try:
                status = project_audit.run(directory, config, out, controls, workers=workers, info=info,
                                           prepared=project_plan)
            except KeyboardInterrupt:
                if not (out / project_audit.PROJECT_FILE).is_file():
                    raise
                print(f"{out}: audit interrupted", file=sys.stderr)
                status = None
    except (ProjectError, ConfigError, SubjectError, PrerequisiteMissing) as err:
        ctx.fail(str(err))
    report_path = out / "report.json"
    if status in (1, 2):
        record = project_audit.ProjectAuditRecord.model_validate_json((out / project_audit.PROJECT_FILE).read_bytes())
        if status == 1:
            for entry in record.subjects:
                if entry.status == "audited":
                    continue
                log = (out / entry.run).with_suffix(".log")
                detail = f" (see {log})" if log.is_file() else ""
                print(f"{entry.theorem}: audit did not complete ({entry.status}){detail}", file=sys.stderr)
            if report_path.is_file():
                print(f"{report_path}: partial report", file=sys.stderr)
        elif record.changed:
            print(f"{out}: project build changed: {', '.join(record.changed)}", file=sys.stderr)
        elif planted:
            print(f"{out}: planted identity check failed", file=sys.stderr)
    if report_path.is_file():
        print(report_path)
    if planted:
        assert status is not None
        return status
    try:
        return result(out).exit_code
    except TestInputError as err:
        ctx.fail(str(err))


def audit_subject(
    out: Annotated[Path, typer.Argument(metavar="OUT", exists=True, file_okay=False)],
    number: Annotated[int, typer.Argument(metavar="N", min=1)],
) -> int:
    """Run one numbered subject from an audit's persisted plan."""
    from ..audit import project

    return project.run_subject(out, number)


def fuzz(
    ctx: typer.Context,
    spec: Annotated[str, typer.Argument(metavar="TARGET_SET")],
    max_total_time: Annotated[int | None, typer.Option(
        "--max-total-time", "-t", parser=duration_seconds, metavar="DURATION",
        help="Search time, e.g. 15m or 6h.",
    )] = None,
    iterations: Iterations = None,
    stall_after: StallAfter = loop.DEFAULT_STALL_AFTER,
    batch: Batch = 40,
    jobs: Jobs = 8,
    seed: Annotated[int, typer.Option()] = 0,
    heartbeats: Annotated[int, typer.Option(min=1, help="Budget of one tactic step.")] = loop.DEFAULT_HEARTBEATS,
    all_findings: Annotated[bool, typer.Option(
        "--all-findings", help="Keep searching a target after finding a proof of its refutation.")] = False,
    selected: Annotated[list[str] | None, typer.Option("--targets", metavar="ID ...")] = None,
    label: Annotated[str | None, typer.Option()] = None,
    run_dir: Annotated[Path | None, typer.Option(help="A fresh directory (default: a new one).")] = None,
    random_arm: Annotated[bool, typer.Option(
        "--random-arm/--no-random-arm",
        help="Draw one candidate in four at random above the enumeration's frontier.")] = True,
    strong_steps: Annotated[bool, typer.Option(
        "--strong-steps", help="End the close chain with grind (and aesop with Mathlib), each at a fifth of a step's budget.")] = False,
) -> int:
    """Search for refutations of the target claims."""
    budget = common.budget(ctx, max_total_time, iterations, stall_after, default_seconds=3600)
    ts = common.campaigns(ctx).target_set(spec)
    if selected:
        wanted = set(selected)
        ts.targets = [target for target in ts.targets if target.id in wanted]
        missing = wanted - {target.id for target in ts.targets}
        if missing:
            ctx.fail(f"unknown target ids: {' '.join(sorted(missing))}")
        selected = sorted(wanted)

    info = common.run_info(ctx.obj, {
        "cmd": "fuzz", "target_set": spec, "max_total_time": budget.seconds,
        "iterations": iterations, "stall_after": stall_after, "batch": batch, "jobs": jobs,
        "seed": seed, "heartbeats": heartbeats, "all_findings": all_findings, "targets": selected,
        "label": label, "run_dir": str(run_dir) if run_dir is not None else None, "random_arm": random_arm,
        "strong_steps": strong_steps,
    }, loop.search_config(ts, heartbeats, random_arm, strong_steps))
    destination = run_dir or common.new_run_dir(ts.name, label, seed)
    try:
        summary = loop.run(ts, destination, budget, batch_size=batch, jobs=jobs,
                           heartbeats=heartbeats, seed=seed, stop_at_first=not all_findings, info=info,
                           random_arm=random_arm, strong_steps=strong_steps)
    except loop.RunDirectoryInUse as err:
        ctx.fail(str(err))
    print(json.dumps(summary.model_dump(), indent=2))
    print(destination)
    return 0


def recheck(
    ctx: typer.Context,
    run_dir: Path,
    spec: Annotated[str, typer.Argument(metavar="TARGET_SET")],
    overlay: Annotated[Path | None, typer.Option()] = None,
    jobs: Jobs = 8,
) -> int:
    """Replay certificates from an earlier run against the claims of its TARGET_SET."""
    ts = common.campaigns(ctx).target_set(spec)
    rows = loop.recheck(run_dir, Lean(load_upstream(ts.upstream), run_dir / "cache"), overlay, jobs, target_set=ts,
                        same_version=loop.same_version(run_dir, ts))
    bad = [row for row in rows if row[1] != "refuted"]
    print(f"{len(rows)} certificates, {len(bad)} not confirmed")
    if partial := {key: check for key, check in loop.assignment_checks(run_dir).items() if check != "rebuilt"}:
        print(f"{len(partial)} confirmed refutations were not fully compared with their recorded assignments; "
              f"see {run_dir / loop.ASSIGNMENTS}")
    try:
        loop.confirmed_findings(run_dir)
    except ValueError as err:
        print(err, file=sys.stderr)
        return 1
    return 1 if bad else 0


def research_campaign(
    ctx: typer.Context,
    references: Annotated[Path, typer.Argument(exists=True, dir_okay=False)],
    run_dir: Annotated[Path, typer.Option(help="Fresh directory for the campaign.")],
    max_total_time: Annotated[int | None, typer.Option(
        "--max-total-time", "-t", parser=duration_seconds, metavar="DURATION",
    )] = None,
    workers: Annotated[int | None, typer.Option(min=1)] = None,
    subset: Annotated[bool, typer.Option(help="Allow a pilot with fewer than all published targets.")] = False,
    readings: Annotated[bool, typer.Option(
        "--readings", help="Also search the reading of each statement claim (whole or conjunct).",
    )] = False,
) -> int:
    """Search the pinned releases, with one CPU per declaration and ten free physical cores."""
    import asyncio

    from ..audit import campaign

    return asyncio.run(campaign.run(references.resolve(), run_dir.resolve(), max_total_time or 86400,
                                    workers, subset, readings=readings, command=ctx.find_root().info_name or "refuto"))


def reading_outcomes(
    out: Annotated[Path, typer.Option(help="Write the per-claim records here as JSON.")],
    proofs: Annotated[list[Path] | None, typer.Option(
        "--proved", exists=True, dir_okay=False, help="A proved.json of prove-readings. Repeatable.")] = None,
    separations: Annotated[list[Path] | None, typer.Option(
        "--separation", exists=True, dir_okay=False, help="A separation.json. Repeatable.")] = None,
    refutations: Annotated[list[Path] | None, typer.Option(
        "--research", exists=True, file_okay=False, help="A research run directory. Repeatable.")] = None,
    reviews: Annotated[list[Path] | None, typer.Option(
        "--review", exists=True, dir_okay=False,
        help="A review.json of readings reviewed by hand; its reading-proved entries prove the reading. "
             "Repeatable.")] = None,
    protections: Annotated[list[Path] | None, typer.Option(
        "--protection", exists=True, dir_okay=False,
        help="A protection.json from a protection run whose spec names its reference claim. Repeatable.")] = None,
) -> None:
    """Combine proofs, separations, refutations and protection runs into one outcome record per reference claim."""
    from ..audit import outcomes

    result = outcomes.combine(proofs or [], separations or [], refutations or [], reviews or [], protections or [])
    out.write_text(result.model_dump_json(indent=2) + "\n")
    print(result.model_dump_json(indent=2, exclude={"records"}))


def research_coverage(
    campaign_dir: Annotated[Path, typer.Argument(exists=True, file_okay=False)],
    out: Annotated[Path | None, typer.Option(help="Write the per-binding records here as JSON.")] = None,
) -> None:
    """Count the bindings of a campaign directory that were searched and those that were single checks."""
    from ..audit import coverage

    result = coverage.report(campaign_dir.resolve())
    if out is not None:
        out.write_text(result.model_dump_json(indent=2) + "\n")
    print(result.model_dump_json(indent=2, exclude={"records"}))


def report(
    references: Annotated[Path, typer.Argument(exists=True, dir_okay=False, help="The binding manifest.")],
    shapes: Annotated[Path, typer.Option(exists=True, dir_okay=False,
                                         help="The claims.json of a research-shapes pass over REFERENCES.")],
    out: Annotated[Path, typer.Option(help="Write the report here as JSON.")],
    hypotheses_runs: Annotated[list[Path] | None, typer.Option(
        "--hypotheses", exists=True,
        help="A hacking run directory, a directory whose subdirectories are hacking runs, "
             "or a tar archive of either. Repeatable.")] = None,
    research: Annotated[list[Path] | None, typer.Option(
        "--research", exists=True, file_okay=False, help="A research run directory. Repeatable.")] = None,
    campaigns: Annotated[list[Path] | None, typer.Option(
        "--campaign", exists=True, file_okay=False, help="A research-campaign directory. Repeatable.")] = None,
    proofs: Annotated[list[Path] | None, typer.Option(
        "--proved", exists=True, dir_okay=False, help="A proved.json of prove-readings. Repeatable.")] = None,
    separations: Annotated[list[Path] | None, typer.Option(
        "--separation", exists=True, dir_okay=False, help="A separation.json. Repeatable.")] = None,
    triage: Annotated[list[Path] | None, typer.Option(
        "--triage", exists=True, dir_okay=False, help="A triage.json of second-reading compare. Repeatable.")] = None,
    audits: Annotated[list[Path] | None, typer.Option(
        "--audit", exists=True, file_okay=False,
        help="A proved subject directory (OUT/subjects/NNNN) or an archived binding or published audit. "
             "Use OUT/report.json for a complete project report. Repeatable.")] = None,
    planted: Annotated[list[Path] | None, typer.Option(
        "--planted", exists=True, file_okay=False,
        help="A planted run or a planted audit: one record per edit. Repeatable.")] = None,
    reviews: Annotated[list[Path] | None, typer.Option(
        "--review", exists=True, dir_okay=False,
        help="A review.json of readings reviewed by hand; its reading-proved entries prove the reading. "
             "Repeatable.")] = None,
    protections: Annotated[list[Path] | None, typer.Option(
        "--protection", exists=True, dir_okay=False,
        help="A protection.json from a protection run whose spec names its claim and binding. Repeatable.")] = None,
) -> None:
    """Derive one record per binding from existing runs: each step's state, findings and coverage."""
    from ..audit import report as derive

    result = derive.build(references, shapes, hypotheses_runs=hypotheses_runs or [], research=research or [],
                          campaigns=campaigns or [], proofs=proofs or [], separations=separations or [],
                          triage=triage or [], audits=audits or [], planted=planted or [],
                          reviews=reviews or [], protections=protections or [])
    out.write_text(result.model_dump_json(indent=2) + "\n")
    print(result.counts.model_dump_json(indent=2))


def _preflight_replay(run_dir: Path) -> None:
    """Find a missing sandbox or toolchain before a project audit's Lean jobs run again; raise
    `PrerequisiteMissing`. A record that does not read is the replay's to report."""
    from pydantic import ValidationError

    from ..audit import project as project_audit
    from ..audit.preflight import preflight
    from ..kernel.runtime import resolve

    try:
        record = project_audit.ProjectAuditRecord.model_validate_json(
            (run_dir / project_audit.PROJECT_FILE).read_bytes())
    except (OSError, ValidationError):
        toolchain = None
    else:
        toolchain = record.project.toolchain
    preflight(resolve(), toolchain=toolchain)


def replay(
    ctx: typer.Context,
    run_dir: Annotated[Path, typer.Argument(exists=True, file_okay=False, metavar="RUN_DIR",
                                            help="A project audit, search run, hacking run, review of readings, or protection run.")],
    spec: Annotated[str | None, typer.Argument(
        metavar="TARGET_SET", help="Search runs from an extension: the target set or reference file.")] = None,
    overlay: Annotated[Path | None, typer.Option(help="Search runs: an overlay directory.")] = None,
    jobs: Annotated[int | None, typer.Option(min=1, help="Project or search runs: certificates at once (default 8).")] = None,
    at: Annotated[Path | None, typer.Option(
        exists=True, file_okay=False,
        help="Agent-mode project audits: replay each arm certificate against this other build of the project, such "
             "as the commit that fixed an error, and print one JSON row per certificate.")] = None,
    lean: Annotated[Path | None, typer.Option(
        exists=True, dir_okay=False, help="Hacking runs: run this Lean executable directly.")] = None,
    lake_dir: Annotated[Path | None, typer.Option(
        exists=True, file_okay=False, help="Hacking runs, with --lean: a Lake package whose LEAN_PATH to use.")] = None,
    upstream: Annotated[str | None, typer.Option(help="Hacking runs: the Stage 0 sandbox of this pinned upstream.")] = None,
    timeout: Annotated[int | None, typer.Option(
        min=1, help="Hacking, review and protection runs: seconds per certificate or Lean file (default 900, 1800 "
                    "and 1800).")] = None,
    export: Annotated[Path | None, typer.Option(
        "--export", metavar="DIR",
        help="Project audits: copy what replay reads into the new directory DIR instead, so that `refuto replay DIR` "
             "checks the same proofs without the project, RUN_DIR or a Lake cache.")] = None,
) -> int:
    """Replay a run's certificates; for a project audit, every proof it claims.

    A project audit's claims are read off its step records: step 1 proofs, refutations, proofs of claims and
    readings, and separation witnesses, each checked against its rebuilt goal in a fresh Lean process. Replay prints
    expected, checked, failed and unsupported counts by direction. A missing or invalid cited proof fails. Replay
    does not finish interrupted work. Exit 1 for replay failures or 2 for a changed project build.

    A protection run is checked again from its copied inputs in a fresh Lean process: the goals,
    each obligation's status and the verdicts must be the recorded ones; exit 1 otherwise.

    With --at, an agent-mode project audit's arm certificates are replayed against another build instead: a row
    `refuted` or `proved` means the same proof term checks there, so it does not depend on what changed; `rejected`
    is no verdict; `unavailable` means the goal could not be stated there at all.

    With --export DIR, a mechanical project audit is exported instead: its records, the compiled imports project.json
    records and the sources its edits recompile. The size and the prerequisites (this Refuto version, the Lean
    toolchain, the sandbox) are printed first. `refuto replay DIR` then replays it as RUN_DIR replays.
    """
    from ..audit import export as audit_export
    from ..audit import planted_project, project
    from ..audit import replay as audit_replay
    from ..audit.report import PLANTED_AUDIT_FILE, run_kind
    from ..checks import statement_protect
    from .steps import hacking_replay, protection_replay

    if statement_protect.is_run(run_dir):
        kind = "protection"
    elif audit_export.is_export(run_dir):
        kind = "export"
    elif (run_dir / project.PROJECT_FILE).is_file():
        kind = "project"
    else:
        try:
            kind = run_kind(run_dir)
        except ValueError as err:
            raise typer.BadParameter(str(err), param_hint="RUN_DIR") from err
    given = {"TARGET_SET": spec, "--overlay": overlay, "--jobs": jobs, "--at": at, "--lean": lean,
             "--lake-dir": lake_dir, "--upstream": upstream, "--timeout": timeout, "--export": export}
    applies: dict[str, tuple[str, ...]] = {
        "export": ("--jobs",),
        "project": ("--jobs", "--at", "--export"),
        "search": ("TARGET_SET", "--overlay", "--jobs"),
        "hypotheses": ("--lean", "--lake-dir", "--upstream", "--timeout"),
        "review": ("--timeout",),
        "protection": ("--timeout",),
    }
    wrong = [name for name, value in given.items() if value is not None and name not in applies[kind]]
    if wrong:
        ctx.fail(f"{run_dir} is a {kind} run; {', '.join(wrong)} does not apply to it")
    if kind == "protection":
        return protection_replay(run_dir, timeout)
    if kind == "project" and export is not None and at is not None:
        ctx.fail("--export and --at do not apply together")
    if kind == "project" and export is not None:
        try:
            audit_export.export(run_dir, export)
        except (audit_export.ExportError, ProjectError) as err:
            ctx.fail(str(err))
        print(export.resolve())
        return 0
    if kind == "export":
        from ..audit.preflight import preflight
        from ..kernel.runtime import PrerequisiteMissing, resolve

        try:
            toolchain = audit_export.read_manifest(run_dir).toolchain
            preflight(resolve(), toolchain=toolchain)
            outcome = audit_export.replay_export(run_dir, jobs if jobs is not None else 8)
        except (audit_export.ExportError, PrerequisiteMissing, ProjectError) as err:
            ctx.fail(str(err))
        return _print_replay(run_dir, outcome)
    if kind == "project":
        from ..kernel.runtime import PrerequisiteMissing

        planted = (run_dir / PLANTED_AUDIT_FILE).is_file()
        replay_project = planted_project.replay if planted else audit_replay.replay
        try:
            _preflight_replay(run_dir)
        except PrerequisiteMissing as err:
            ctx.fail(str(err))
        if at is not None:
            from ..audit import transfer

            if planted:
                ctx.fail(f"{run_dir} is a planted audit; --at does not apply to it")
            try:
                rows = transfer.transfer(run_dir, at, jobs if jobs is not None else 8)
            except ProjectError as err:
                ctx.fail(str(err))
            for row in rows:
                print(row.model_dump_json())
            return 0
        try:
            outcome = replay_project(run_dir, jobs if jobs is not None else 8)
        except ProjectError as err:
            ctx.fail(str(err))
        return _print_replay(run_dir, outcome)
    if kind == "search":
        if spec is None:
            ctx.fail(f"{run_dir} is a search run; give its TARGET_SET")
        return recheck(ctx, run_dir, spec, overlay, jobs if jobs is not None else 8)
    if kind == "review":
        return review_replay(run_dir, timeout)
    return hacking_replay(ctx, run_dir, lean, lake_dir, upstream, timeout if timeout is not None else 900)


def _print_replay(run_dir: Path, outcome: ReplayOutcome) -> int:
    """Print what a project replay found on stderr; return its exit status."""
    if outcome.changed:
        how = f": {outcome.build}" if outcome.build else ""
        print(f"{run_dir}: project build changed{how}; cannot replay", file=sys.stderr)
        if outcome.failures:
            print("The build changed during the replay, so these failures are void:", file=sys.stderr)
    for failure in outcome.failures:
        print(f"{run_dir}: {failure.line()}", file=sys.stderr)
    if not outcome.changed and outcome.claims is None:
        # A replay that listed no claims (a planted audit) has the record replay's scope alone.
        print("Replayed: every certificate the agent arms left (refutations, proofs and step 1), and the "
              "fixed-chain checks of step 1." if outcome.search == "agent" else
              "Replayed: the search certificates. Not replayed: the certificates of step 1 and of proved readings.",
              file=sys.stderr)
    elif not outcome.changed and outcome.claims is not None:
        from ..audit.replay import claim_lines

        for line in claim_lines(outcome.claims):
            print(line, file=sys.stderr)
    return outcome.status


def rederive(
    run_dir: Annotated[Path, typer.Argument(exists=True, file_okay=False, metavar="RUN_DIR",
                                            help="A project audit (`refuto audit` or `refuto test`) that ran step 1.")],
    jobs: Annotated[int, typer.Option(min=1, help="Subjects rederived at once.")] = 4,
) -> int:
    """Rewrite an audit's step 1 records as the current rules derive them from what it recorded.

    No session runs and no obligation is checked again: Lean plans each subject again; an agent-mode audit keeps its
    arms' proofs and runs the fixed-chain checks again, a mechanical one keeps each obligation's recorded check. A
    subject is left as it was, with the reason, when the rules derive a goal the run never tried or the result would
    change which later steps ran; audit it again. The records replaced are kept in each subject's
    hypotheses/rederive/before/, and the audit's report.json in report.before-rederive.json. Prints one JSON row per
    subject; exit 1 if a subject was left as it was. Run `refuto replay RUN_DIR` afterwards to check the proofs.
    """
    from ..audit import replay as audit_replay
    from ..kernel.runtime import PrerequisiteMissing

    try:
        _preflight_replay(run_dir)
        rows = audit_replay.rederive(run_dir, jobs)
    except (ProjectError, PrerequisiteMissing) as err:
        print(f"{run_dir}: {err}", file=sys.stderr)
        return 1
    for row in rows:
        print(row.model_dump_json())
    return int(any(row.outcome == "left" for row in rows))


def review_replay(run_dir: Path, timeout: int | None) -> int:
    """Check every certificate of a review of readings in its upstream's Stage 0 sandbox."""
    import tempfile

    from ..checks import statement_prove, statement_review
    from ..release import published

    inventory = published.inventory()
    modules = {(d.upstream, d.solution_module, d.theorem): d.challenge_modules for d in inventory.declarations}
    with tempfile.TemporaryDirectory(prefix="refuto-review-cache-") as cache:
        runners: dict[str, Lean] = {}

        def runner_for(name: str) -> Lean:
            if name not in runners:
                runners[name] = Lean(load_upstream(name), Path(cache))
            return runners[name]

        rows = statement_review.replay(run_dir.resolve() / "review.json", runner_for, modules.__getitem__,
                                       lambda upstream: statement_prove.solutions_of(inventory.declarations,
                                                                                     upstream),
                                       timeout if timeout is not None else statement_review.TIMEOUT)
    for row in rows:
        print(row.model_dump_json())
    return int(any(row.status != "checked" for row in rows))
