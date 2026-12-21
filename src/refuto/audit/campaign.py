"""Schedule independent cases on disjoint physical cores.

Research campaign workers start `refuto research` per published binding;
project audits use the same scheduler for their own workers.
"""
from __future__ import annotations

import asyncio
import os
import sys
from collections import defaultdict
from collections.abc import Awaitable, Callable, Sequence
from datetime import UTC, datetime
from itertools import zip_longest
from pathlib import Path
from typing import Literal, TextIO

from pydantic import BaseModel

from ..release import published
from ..release.bindings import Reference, References, read_references
from ..search.loop import Summary, confirmed_findings


# `audited`: an audit worker exited cleanly; its own audit.json and report.json say what it found.
type State = Literal["queued", "running", "certified", "exhausted", "stalled", "budget", "partial", "error", "audited"]


class Event(BaseModel):
    reference: Reference
    run: Path
    time: datetime
    state: State
    cpu: int | None = None
    exit_status: int | None = None
    summary: Summary | None = None
    detail: str | None = None


class WorkerCapacityError(ValueError):
    """The requested workers do not fit on the available physical cores."""


def _cpus(workers: int | None, reserve: int = 10) -> list[int]:
    """Use one SMT sibling per core, spreading workers over sockets."""
    sockets: dict[str, dict[str, int]] = defaultdict(dict)
    for cpu in sorted(os.sched_getaffinity(0)):
        topology = Path(f"/sys/devices/system/cpu/cpu{cpu}/topology")
        package = (topology / "physical_package_id").read_text().strip()
        core = (topology / "core_id").read_text().strip()
        sockets[package].setdefault(core, cpu)
    cpus = [cpu for row in zip_longest(*(cores.values() for cores in sockets.values()))
            for cpu in row if cpu is not None]
    cap = len(cpus) - reserve
    if cap < 1:
        raise WorkerCapacityError(f"found {len(cpus)} physical cores; cannot run and leave {reserve} unallocated")
    if workers is not None and not 1 <= workers <= cap:
        raise WorkerCapacityError(f"workers must be between 1 and {cap} to leave {reserve} cores unallocated")
    return cpus[:cap if workers is None else workers]


def available_cpus(workers: int | None) -> list[int]:
    """Keep the research campaign's ten-core reserve."""
    return _cpus(workers)


def emit(log: TextIO, reference: Reference, run: Path, state: State, *, cpu: int | None = None,
         exit_status: int | None = None, summary: Summary | None = None, detail: str | None = None) -> None:
    event = Event(reference=reference, run=run, state=state, time=datetime.now(UTC), cpu=cpu,
                  exit_status=exit_status, summary=summary, detail=detail)
    log.write(event.model_dump_json() + "\n")
    log.flush()


class ConsoleScriptMissing(RuntimeError):
    """The running interpreter's environment has no `refuto` console script."""


def refuto_script(command: str = "refuto") -> Path:
    """The console script next to the running interpreter, in the supervisor's own environment.

    Workers run it rather than `python -m`, and never one found through PATH,
    which could belong to another checkout."""
    script = Path(sys.executable).with_name(command)
    if not script.is_file():
        raise ConsoleScriptMissing(
            f"no {command} console script at {script}: install the package into this environment "
            f"(uv sync) and start the campaign with its {command} command")
    return script


async def run_one(log: TextIO, reference: Reference, run: Path, cpu: int, seconds: int,
                  readings: bool = False, *, refuto: Path) -> bool:
    emit(log, reference, run, "running", cpu=cpu)
    claim_args = [f"--claim={claim}" for claim in reference.claims or ()]
    if readings:
        claim_args.append("--readings")
    with run.with_suffix(".log").open("x") as output:
        proc = await asyncio.create_subprocess_exec(
            "taskset", "--cpu-list", str(cpu), str(refuto),
            "research", str(reference.oracle), "--solution", reference.solution_module,
            "--theorem", reference.theorem, "--run-dir", str(run), "-t", f"{seconds}s",
            *claim_args,
            stdout=output, stderr=asyncio.subprocess.STDOUT,
            env={**os.environ, "REFUTO_STAGE0_RUNTIME": "bwrap"},
        )
        try:
            code = await proc.wait()
        except asyncio.CancelledError:
            if proc.returncode is None:
                proc.terminate()
            await proc.wait()
            raise
    if code:
        emit(log, reference, run, "error", cpu=cpu, exit_status=code)
        return False
    search = run / "search"
    try:
        summary = Summary.model_validate_json((search / "summary.json").read_text())
        if summary.found:
            hits = confirmed_findings(search)
            if (summary.found != 1 or len(hits) != 1
                    or not (search / "findings" / f"{hits[0][1]}.lean").is_file()):
                raise ValueError(f"{search}: expected exactly one replayed certificate and its proof file")
    except (FileNotFoundError, ValueError) as error:
        emit(log, reference, run, "error", cpu=cpu, exit_status=code, detail=str(error))
        return False
    state = end_state(summary)
    emit(log, reference, run, state, cpu=cpu, exit_status=code, summary=summary)
    return state not in ("error", "partial")


def end_state(summary: Summary) -> State:
    """The final state of a search that wrote `summary`."""
    if summary.found:
        return "certified"
    if summary.errors and summary.checked == summary.errors:
        return "error"
    if summary.errors:
        return "partial"
    if summary.with_signature and summary.exhausted == summary.with_signature:
        return "exhausted"  # every candidate of every target was checked
    if summary.stalled == summary.targets:
        return "stalled"
    return "budget"


async def _schedule[T](cases: Sequence[T], out: Path, cpus: list[int],
                       one: Callable[[TextIO, T, Path, int], Awaitable[bool]], *,
                       queued: Callable[[TextIO, T, Path], None]) -> int:
    """Run each case once, assigning one CPU per worker; log to progress.jsonl."""
    with (out / "progress.jsonl").open("x") as log:
        queue = iter((case, out / f"{number:04d}") for number, case in enumerate(cases, 1))
        for number, case in enumerate(cases, 1):
            queued(log, case, out / f"{number:04d}")

        async def worker(cpu: int) -> bool:
            ok = True
            for reference, destination in queue:
                ok = await one(log, reference, destination, cpu) and ok
            return ok

        async with asyncio.TaskGroup() as group:
            results = [group.create_task(worker(cpu)) for cpu in cpus]
    return int(not all(result.result() for result in results))


def _queued(log: TextIO, reference: Reference, destination: Path) -> None:
    emit(log, reference, destination, "queued")


def _start(out: Path, workers: int | None, count: int, inventory: published.Inventory) -> list[int]:
    cpus = available_cpus(workers)[:count]
    # Keep the dispatcher and inherited affinity off the SMT siblings we reserve.
    os.sched_setaffinity(0, cpus)
    out.mkdir(parents=True, exist_ok=False)
    (out / "inventory.json").write_text(inventory.model_dump_json(indent=2) + "\n")
    return cpus


async def run(path: Path, out: Path, seconds: int, workers: int | None, subset: bool, *,
              readings: bool = False, command: str = "refuto") -> int:
    refuto = refuto_script(command)
    inventory = published.inventory()
    cases, sources = read_references(path, inventory, subset)
    cpus = _start(out, workers, len(cases), inventory)
    archived: dict[Path, Path] = {}
    for number, (oracle, text) in enumerate(sources.items(), 1):
        snapshot = out / "oracles" / f"{number:04d}" / oracle.name
        snapshot.parent.mkdir(parents=True)
        snapshot.write_bytes(text)
        archived[oracle] = snapshot
    cases = [reference.model_copy(update={"oracle": archived[reference.oracle]}) for reference in cases]
    (out / "references.json").write_text(References(references=cases).model_dump_json(indent=2) + "\n")

    def one(log: TextIO, reference: Reference, destination: Path, cpu: int) -> Awaitable[bool]:
        return run_one(log, reference, destination, cpu, seconds, readings, refuto=refuto)

    return await _schedule(cases, out, cpus, one, queued=_queued)
