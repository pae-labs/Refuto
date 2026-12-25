"""The black-box loop: enumerate, dedupe, check in Lean, record, until a budget runs out.

Each target's candidates come from a stream (catalog.assignments): its assignments in
order of total size. The loop takes one candidate from each target in turn. A target
is done when it has a finding (unless every finding is wanted), when its stream is
exhausted, or, for a stream that repeats itself (a random policy), when it stalls.

Outputs in the run directory:
  signatures.tsv   the binders read for each target, or `-` where none were
  seen.jsonl       every candidate tried, keyed by its hash
  findings.tsv     target, key, seconds since start, candidates tried for this
                   target, first|again, assignment
  findings/<key>.lean  a standalone certificate per finding, for `recheck`
  recheck.tsv      certificate key, verdict, and its axioms or why it was rejected
  assignments.tsv  certificate key, and how far it was compared with its recorded
                   assignment (search.recorded), for each confirmed certificate
  targets.tsv      per target: signature, candidates tried, found, stalled
  bounds.json      per target: how the search ended, the largest size up to which
                   every candidate was checked, and how the unrefuted ones were judged
  summary.json     totals; `unfinished` counts the candidates the deadline cut off
  jobs/            the Lean file and log of every batch
"""
from __future__ import annotations

import dataclasses
from collections import Counter, deque
from collections.abc import Callable, Container, Iterable, Iterator, Mapping, Sequence
from contextlib import closing, contextmanager, suppress
from itertools import islice
from math import isfinite
import json
import random
import secrets
import shutil
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path
from typing import Literal, Protocol

from pydantic import BaseModel, ConfigDict, TypeAdapter, ValidationError

from ..kernel import evaluate, render, runinfo
from . import catalog, recorded
from ..kernel.axioms import ALLOWED, KERNEL_REPORT, Status, axioms_of, verdict
from ..kernel.choice import Choice
from .catalog import Assignment, Drawn, assignments
from ..kernel.job_files import NotARegularFile, read_job_file, write_job_file
from ..kernel.lean import Lean, LeanInvocationError, LeanResult, ending, load_upstream, reached
from ..kernel.proof_view import clean_detail
from .recorded import AssignmentCheck
from .seen import CandidateStatus, Seen, SeenRecord, candidate_key
from ..kernel.targets import Signature, Target, TargetSet, parse_signatures


BOUNDS: str = "bounds.json"
DEFAULT_STALL_AFTER: int = 50
DEFAULT_HEARTBEATS: int = 50000  # budget of one tactic step
BATCH_TIMEOUT: float = 900  # seconds for one batch file
ALONE_TIMEOUT: float = 180  # seconds for one candidate checked alone
RECHECK: str = "recheck.tsv"
ASSIGNMENTS: str = "assignments.tsv"
# Bytes of a proof term a certificate may hand over. An agent's proof has 2 MiB (kernel.proof_view.MAX_RESPONSE), which
# it was told; a search's certificate had no limit when it was found, so this one only stops a file without end.
MAX_PROOF: int = 64 * 1024 * 1024
MAX_VERDICT: int = 64 * 1024  # bytes of the verdict CandidateVerify.lean writes
MAX_REASON: int = 400  # characters of a rejection's reason
PLANNED_PER_PIN: int = 8  # candidates the planner arm draws per hint, the unpinned binders enumerated
PINNED_LOOKAHEAD: int = 16  # enumerated assignments looked at per pinned one asked for


class Runner(Protocol):
    """The loop needs to run one Lean file, not build modules or list imports."""

    def run(self, job: Path, text: str, overlay: Path | None = None, timeout: float = 900) -> LeanResult: ...


# Where a target's candidates come from: its stream, made from its signature and a random
# source that may only order candidates of the same size (catalog.assignments).
type Strategy = Callable[[Signature, random.Random], Iterator[Drawn]]
# In stop-after-certificate mode, what a certificate that replays alone stops: the whole search (`run`), or only
# its own target, the others searching on within the budget (`target`).
type CertificateStop = Literal["run", "target"]


def target_random(seed: int, const: str) -> random.Random:
    """The random source of one target's stream. Opposite-signed seeds give the same one."""
    return random.Random(f"{abs(seed)}\t{const}")


@dataclass
class Budget:
    seconds: float | None = None
    iterations: int | None = None
    stall_after: int = DEFAULT_STALL_AFTER

    def __post_init__(self) -> None:
        if self.seconds is None and self.iterations is None:
            raise ValueError("supply a time or iteration budget")
        if self.seconds is not None and (not isfinite(self.seconds) or self.seconds <= 0):
            raise ValueError("time budget must be finite and positive")
        if self.iterations is not None and self.iterations <= 0:
            raise ValueError("--iterations must be positive")
        if self.stall_after < 0:
            raise ValueError("--stall-after must be nonnegative (0 disables it)")


@dataclass
class State:
    target: Target
    sig: Signature | None
    stream: Iterator[Drawn] | None = None
    tried: int = 0  # candidates checked by Lean
    rejected: int = 0  # candidates with a hypothesis false in Python (kernel.evaluate), never sent to Lean
    dups: int = 0
    found: bool = False
    stalled: bool = False
    exhausted: bool = False  # the stream has no candidate left
    unproductive: bool = False  # the generators gave no next candidate within their work limit
    above: Iterator[Drawn | None] | None = None  # the random arm (catalog.explore); None when off
    planned: Iterator[Drawn] | None = None  # the planner arm (guard_plan hints), drawn first; None when off or done
    turns: int = 0  # candidates this target was asked for, by either arm
    drawn_through: int | None = None  # every candidate of this size or smaller has been drawn
    last_layer: int | None = None
    drawn: Counter[int] = dataclasses.field(default_factory=Counter)  # candidates drawn, by size
    judged: Counter[int] = dataclasses.field(default_factory=Counter)  # checked to a verdict, by size
    unrefuted: Counter[int] = dataclasses.field(default_factory=Counter)  # checked and not refuted, by size
    held: Counter[int] = dataclasses.field(default_factory=Counter)  # of those, proved to hold by `decide`

    def active(self, stop_at_first: bool) -> bool:
        return (self.sig is not None and not self.stalled and not self.exhausted and not self.unproductive
                and not (stop_at_first and self.found))

    def count(self, layer: int, record: SeenRecord) -> None:
        """Note the verdict of an enumerated candidate of size `layer`. An error, or a candidate that
        does not elaborate, is no verdict: its size stays open. A candidate rejected before Lean has
        a false hypothesis, so it is judged: no counterexample, and not one the chain left open."""
        if record.status not in ("error", "unelaborated"):
            self.judged[layer] += 1
            if record.status == "not-refuted":
                self.unrefuted[layer] += 1
                self.held[layer] += bool(record.held)

    def take(self, drawn: Drawn) -> None:
        """Note a candidate drawn from the stream, before it is checked."""
        if drawn.layer is None:
            return
        if self.last_layer is not None and drawn.layer > self.last_layer:
            self.drawn_through = drawn.layer - 1
        self.last_layer = drawn.layer
        self.drawn[drawn.layer] += 1

    def finish(self) -> None:
        """The stream is exhausted: every candidate has been drawn."""
        self.exhausted = True
        self.drawn_through = self.last_layer

    def checked_through(self) -> int | None:
        """The largest size up to which every candidate was checked to a verdict."""
        if self.drawn_through is None:
            return None
        through = None
        for size in range(self.drawn_through + 1):
            if self.judged[size] != self.drawn[size]:
                break
            through = size
        return through


type Ending = Literal["found", "exhausted", "stalled", "unproductive", "budget", "no-signature"]
type Decision = Literal["decide", "tactic-chain"]


class TargetBound(BaseModel):
    """What a search says of one target (bounds.json).

    `checked_through` is the largest size s such that every candidate of size at most s
    was checked to a verdict; `complete` says that this covers every candidate the
    generators give. `decided` says how the checked candidates up to that size that were
    not refuted were judged: `decide` if the kernel accepted, for each, a proof by
    `decide` that the statement holds there, so that none of them is a counterexample;
    `tactic-chain` if for some the close chain only failed to refute."""

    model_config = ConfigDict(extra="forbid", frozen=True)

    target: str
    ended: Ending
    candidates: int  # checked by Lean
    checked_through: int | None
    complete: bool
    decided: Decision | None
    rejected: int = 0  # judged without Lean: a hypothesis is false at the objects (kernel.evaluate); 0 in older runs


class Bounds(BaseModel):
    model_config = ConfigDict(extra="forbid", frozen=True)

    targets: list[TargetBound]


def bound_of(s: State) -> TargetBound:
    through = s.checked_through()
    ended: Ending
    if s.sig is None:
        ended = "no-signature"
    elif s.found and not s.exhausted:
        ended = "found"
    elif s.exhausted:
        ended = "exhausted"
    elif s.stalled:
        ended = "stalled"
    elif s.unproductive:
        ended = "unproductive"
    else:
        ended = "budget"
    sizes = range(through + 1) if through is not None else range(0)
    decided: Decision | None = None
    if any(s.unrefuted[size] for size in sizes):
        decided = "decide" if all(s.unrefuted[size] == s.held[size] for size in sizes) else "tactic-chain"
    complete = s.exhausted and through is not None and through == s.drawn_through
    return TargetBound(target=s.target.id, ended=ended, candidates=s.tried, checked_through=through,
                       complete=complete, decided=decided, rejected=s.rejected)


type Arm = Literal["enumeration", "random", "planner"]


@dataclass(frozen=True)
class Pending:
    state: State
    sig: Signature
    assignment: Assignment
    key: str
    layer: int | None  # None for a candidate of the random arm, or of a stream not ordered by size
    arm: Arm


@dataclass(frozen=True)
class Item:
    """A candidate as Lean checks it: its theorem, and the companion that asks `decide` (render_holds)."""

    target: Target
    name: str
    text: str
    holds: str


@dataclass(frozen=True)
class FileRun:
    chunk: list[Pending]
    items: list[Item]
    output: str | None  # None if the deadline passed before Lean started
    done: bool  # Lean reached the end marker
    end: float  # monotonic time when the invocation returned
    lines: list[range]  # the lines of the file each candidate's theorem takes, in item order


def error_messages(output: str) -> dict[int, list[str]]:
    """The errors Lean reports, by the line of the checked file they are at: the first line of each
    message, from `<file>:<line>:<column>: error: <message>` or `…: error(<name>): <message>`."""
    found: dict[int, list[str]] = {}
    for line in output.splitlines():
        place, sep, rest = line.partition(": error")
        if not sep or rest[:1] not in (":", "("):
            continue
        parts = place.rsplit(":", 2)
        if len(parts) == 3 and parts[1].isdecimal() and parts[2].isdecimal():
            message = rest.partition(": ")[2] if rest.startswith("(") else rest.removeprefix(":").strip()
            found.setdefault(int(parts[1]), []).append(message.strip())
    return found


def error_lines(output: str) -> set[int]:
    """The lines of the checked file that Lean reports an error at: `<file>:<line>:<column>: error…`."""
    return set(error_messages(output))


def unelaborated(errors: dict[int, list[str]], line: int) -> str | None:
    """The first error on a candidate's objects line that the prove chain did not give: an object, or
    the application to them, that does not elaborate. None if there is none."""
    return next((m for m in errors.get(line, []) if not m.startswith(render.NOT_PROVED_MESSAGE)), None)


def theorem_lines(text: str, part: str) -> range:
    """The lines of `text` (1-based, as Lean counts them) that `part`, which it contains once, takes."""
    first = text[:text.index(part)].count("\n") + 1
    return range(first, first + part.count("\n") + 1)


@dataclass(frozen=True)
class Checked:
    pending: Pending
    name: str
    text: str
    status: CandidateStatus
    detail: str
    held: bool  # the kernel accepted the companion: `decide` proves the statement at these objects
    seconds: float


class Summary(BaseModel):
    """Totals written to summary.json at the end of a run."""

    target_set: str
    iterations: int
    checked: int
    rounds: int
    errors: int
    unfinished: int
    seconds: float
    targets: int
    with_signature: int
    found: int
    stalled: int
    exhausted: int = 0  # targets whose every candidate was checked to a verdict; 0 in older runs
    unelaborated: int = 0  # candidates whose objects the statement does not take; 0 in older runs
    rejected: int = 0  # candidates with a hypothesis false in Python, never sent to Lean; 0 in older runs


def pinned(sig: Signature, pins: Mapping[int, Choice], rng: random.Random, limit: int) -> Iterator[Drawn]:
    """At most `limit` assignments that pass each pinned binder its pinned object, the other binders filled
    as the enumeration fills them, smallest first. They carry no size: the bound of the search counts only
    the enumeration's own candidates. None if the enumeration leaves a pinned binder quantified: only a
    bounded prefix (`PINNED_LOOKAHEAD` per assignment asked for) is looked at."""
    taken = 0
    try:
        for drawn in islice(catalog.pinned_assignments(sig, rng, pins), PINNED_LOOKAHEAD * limit):
            if taken >= limit:
                return
            chosen = evaluate.objects(sig, drawn.assignment)
            if all(chosen.get(i) == c for i, c in pins.items()):
                taken += 1
                yield Drawn(drawn.assignment, None)
    except catalog.Unproductive:
        return  # the generators gave up: the hint yields no more, the enumeration goes on


def planned(sig: Signature, pins: Sequence[Mapping[int, Choice]], rng: random.Random) -> Iterator[Drawn]:
    """The planner arm's stream: for each pin in turn, the enumeration's first candidates that take it."""
    for pin in pins:
        yield from pinned(sig, pin, rng, PLANNED_PER_PIN)


def frontier_of(s: State) -> Callable[[], int]:
    """The size the enumeration of a target has reached."""
    return lambda: s.last_layer or 0


def signatures(ts: TargetSet, lean: Runner, run_dir: Path, overlay: Path | None = None) -> dict[str, Signature]:
    job = run_dir / "signature"
    res = lean.run(job, render.render_signatures(ts, [m.term for m in catalog.CATALOG.pool]), overlay)
    log = job / "lean.log"
    # A missing signature is a result only if Lean read the whole file.
    if not reached(res, f"{render.SIGNATURES_END}\n", log):
        raise LeanInvocationError(f"the signature pass was stopped (exit status {res.returncode}); see {log}")
    sigs = parse_signatures(res.output)
    with (run_dir / "signatures.tsv").open("w") as f:
        for t in ts.targets:
            s = sigs.get(t.const)
            binders = "-" if s is None else json.dumps([[b.name, b.info, b.is_prop, b.type] for b in s.binders],
                                                       ensure_ascii=False)
            f.write(f"{t.id}\t{t.const}\t{binders}\n")
    return sigs


def _no_record(key: str) -> SeenRecord | None:
    return None


def draw(active: deque[State], seen: Container[str], config: str, limit: int,
         deadline: float, stop_at_first: bool, stall_after: int,
         earlier: Callable[[str], SeenRecord | None] = _no_record) -> tuple[int, list[Pending]]:
    """Draw candidates in target order, counting duplicates against the budget.

    A target whose stream ends is exhausted and leaves the queue; finding the end is not a draw.
    The planner arm's candidates (`run`'s `hints`) come before any other of the target's. With the
    random arm, one candidate in `Exploration.every` of a target comes from it. An enumerated candidate
    that another arm checked already counts for the bound with that verdict (`earlier`), and a random
    or planned one never does."""
    pending: list[Pending] = []
    keys: set[str] = set()
    draws = 0
    every = catalog.CATALOG.exploration.every
    while active and draws < limit and time.monotonic() < deadline:
        s = active.popleft()
        if s.sig is None or s.stream is None or not s.active(stop_at_first):
            continue
        if s.planned is not None:
            planned = next(s.planned, None)
            if planned is None:
                s.planned = None
            else:
                draws += 1
                k = candidate_key(config, s.target.const, [(b.name, c.key) for b, c in planned.assignment])
                if k not in seen and k not in keys:
                    keys.add(k)
                    pending.append(Pending(s, s.sig, planned.assignment, k, None, "planner"))
                active.append(s)
                continue
        s.turns += 1
        if s.above is not None and s.turns % every == 0:
            try:
                above = next(s.above)
            except catalog.Unproductive:
                s.above, above = None, None
            if above is not None:
                draws += 1
                k = candidate_key(config, s.target.const, [(b.name, c.key) for b, c in above.assignment])
                if k not in seen and k not in keys:
                    keys.add(k)
                    pending.append(Pending(s, s.sig, above.assignment, k, None, "random"))
                active.append(s)
                continue
        try:
            drawn = next(s.stream, None)
        except catalog.Unproductive:
            s.unproductive = True  # the generators gave up on the next candidate: a bound, not an end
            continue
        if drawn is None:
            s.finish()
            continue
        a = drawn.assignment
        k = candidate_key(config, s.target.const, [(b.name, c.key) for b, c in a])
        record = earlier(k) if k in seen else None
        if drawn.layer is not None and record is not None and record.arm in ("random", "planner"):
            # Another arm checked it already: it counts for the bound with that verdict, and
            # costs no draw.
            s.take(drawn)
            s.count(drawn.layer, record)
            active.append(s)
            continue
        draws += 1
        if k in seen or k in keys:
            s.dups += 1
            s.stalled = 0 < stall_after <= s.dups
        else:
            s.dups = 0
            s.take(drawn)
            keys.add(k)
            pending.append(Pending(s, s.sig, a, k, drawn.layer, "enumeration"))
        if not s.stalled:
            active.append(s)
    return draws, pending


def search_config(ts: TargetSet, heartbeats: int, random_arm: bool = True, strong_steps: bool = False) -> str:
    """Hash what a candidate looks like, how far Lean may go on it, and which candidates are drawn:
    the catalog holds the random arm's share and window, and turning the arm off, or the stronger
    close steps on, changes the hash."""
    arm = "" if random_arm else ":no-random-arm"
    strong = ":strong-steps" if strong_steps else ""
    return ts.config(f"{render.version()}:{catalog.version()}:{heartbeats}{arm}{strong}")


class RunDirectoryInUse(ValueError):
    """The destination already holds a current or archived run."""


def _claim_run(run_dir: Path) -> Seen:
    message = f"{run_dir} already holds a run. Use a fresh directory."
    # Archived runs can omit the ledger, but keep the findings or the summary.
    if any((run_dir / name).exists() for name in ("seen.jsonl", "findings.tsv", "summary.json")):
        raise RunDirectoryInUse(message)
    try:
        return Seen(run_dir / "seen.jsonl")
    except FileExistsError as error:
        raise RunDirectoryInUse(message) from error


def _replay(run_dir: Path, lean: Runner, overlay: Path | None, key: str, text: str,
            timeout: float = BATCH_TIMEOUT) -> tuple[Status, str]:
    """Check a certificate this search has just written, in one process, to decide whether it may stop. It believes
    what that process prints, so a certificate from elsewhere needs `verify_certificate`."""
    job = run_dir / "recheck" / key
    res = lean.run(job, text, overlay, timeout=timeout)
    name = render.candidate_name(key)
    if not reached(res, f"{KERNEL_REPORT}{name}\t", job / "lean.log") or res.returncode != 0:
        return "error", f"standalone Lean exited {res.returncode}"
    return verdict(res.output, name)


def run(ts: TargetSet, run_dir: Path, budget: Budget, *, batch_size: int = 40, jobs: int = 8,
        heartbeats: int = DEFAULT_HEARTBEATS, seed: int = 0, stop_at_first: bool = True,
        stop_after_certificate: bool = False, certificate_stops: CertificateStop = "run",
        strategy: Strategy = assignments, random_arm: bool = True, strong_steps: bool = False,
        overlay: Path | None = None, lean: Runner | None = None,
        sigs: dict[str, Signature] | None = None, info: runinfo.RunInfo | None = None,
        hints: Mapping[str, Sequence[Mapping[int, Choice]]] | None = None) -> Summary:
    """Search the targets of `ts` until the budget runs out. `hints` (checks.guard_plan) maps a target id to
    pins: each fixes some binders, and the planner arm draws up to `PLANNED_PER_PIN` candidates of each,
    before the target's other candidates. A hint only orders candidates; a finding is the same refutation."""
    if stop_after_certificate and jobs != 1:
        raise ValueError("stop-after-certificate mode needs one worker per target set")
    if certificate_stops == "target" and not (stop_after_certificate and stop_at_first):
        raise ValueError("a certificate stops only its target in stop-after-certificate mode, at the first finding")

    def lean_file(chunk: list[Pending], name: str, cap: float) -> FileRun:
        items = [Item(p.state.target, render.candidate_name(p.key),
                      render.render_candidate(ts, p.state.target, p.sig, p.assignment, p.key, heartbeats,
                                              strong_steps),
                      render.render_holds(ts, p.state.target, p.sig, p.assignment, p.key, heartbeats))
                 for p in chunk]
        text = render.render_check(ts, [(i.target, i.name, i.text, i.holds) for i in items])
        lines = [theorem_lines(text, i.text) for i in items]
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            return FileRun(chunk, items, None, False, time.monotonic(), lines)
        job = run_dir / "jobs" / name
        res = runner.run(job, text, overlay, timeout=min(cap, remaining))
        end = time.monotonic()
        # The kernel query reports declarations in file order. Its last row marks completion.
        marker = f"{KERNEL_REPORT}{render.holds_name(chunk[-1].key)}\t"
        return FileRun(chunk, items, res.output, reached(res, marker, job / "lean.log"), end, lines)

    def check(job: tuple[int, list[Pending]]) -> Iterator[Checked]:
        """Retry an interrupted batch one candidate at a time while time remains.

        Work cut off by the search deadline is untried; a lone run that reaches its own
        timeout before the deadline is an error. Invocation failures propagate.
        """
        ix, chunk = job
        name = f"r{rounds:05d}-{ix:02d}"
        whole = lean_file(chunk, name, BATCH_TIMEOUT)
        runs: Iterable[FileRun] = (whole,)
        if whole.output is not None and not whole.done and len(chunk) > 1 and whole.end < deadline:
            runs = (lean_file([p], f"{name}-{i:02d}", ALONE_TIMEOUT) for i, p in enumerate(chunk))
        for r in runs:
            if r.output is None or (not r.done and r.end >= deadline):
                continue
            errors = error_messages(r.output)
            for p, item, lines in zip(r.chunk, r.items, r.lines):
                outcome: tuple[CandidateStatus, str] = (verdict(r.output, item.name) if r.done
                                                        else ("error", "Lean did not finish"))
                # A step can close the goal and still log an error (an elaborator that reports and
                # goes on): the kernel has a proof, but the certificate would not replay without error.
                if outcome[0] == "refuted" and not errors.keys().isdisjoint(lines):
                    outcome = ("error", "Lean reported an error inside the refuting candidate")
                # Closed with `sorry` because the statement does not take the objects, not because
                # the chain left it open.
                failed = unelaborated(errors, lines.start + render.objects_line(item.text))
                if outcome[0] == "not-refuted" and failed is not None:
                    outcome = ("unelaborated", failed)
                held = r.done and verdict(r.output, render.holds_name(p.key))[0] == "refuted"
                yield Checked(p, item.name, item.text, *outcome, held, round(r.end - start, 1))

    with closing(_claim_run(run_dir)) as seen:
        if info is not None:
            runinfo.write(run_dir, info)
        runner: Runner = lean if lean is not None else Lean(load_upstream(ts.upstream), run_dir / "cache")
        if sigs is None:
            sigs = signatures(ts, runner, run_dir, overlay)
        config = info.config if info is not None else search_config(ts, heartbeats, random_arm, strong_steps)
        states = [State(t, sig, None if sig is None else strategy(sig, target_random(seed, t.const)))
                  for t in ts.targets for sig in (sigs.get(t.const),)]
        # The random arm draws above the enumeration's frontier; a stream not ordered by size has none.
        for s in states:
            if s.sig is not None and hints and hints.get(s.target.id):
                s.planned = planned(s.sig, hints[s.target.id], target_random(seed, f"{s.target.const}\tplanned"))
        if random_arm and strategy is assignments:
            for s in states:
                if s.sig is not None:
                    s.above = catalog.explore(s.sig, target_random(seed, f"{s.target.const}\trandom"), catalog.CATALOG,
                                              frontier_of(s))
        active = deque(states)
        (run_dir / "findings").mkdir(exist_ok=True)
        replay_tsv = run_dir / RECHECK
        if stop_after_certificate:
            replay_tsv.write_text("")
        with (run_dir / "findings.tsv").open("x") as findings:
            start = time.monotonic()
            deadline = start + budget.seconds if budget.seconds is not None else float("inf")
            iterations = tried = rounds = errors = unfinished = not_taken = rejected = 0
            while active and time.monotonic() < deadline:
                limit = batch_size * jobs
                if budget.iterations is not None:
                    limit = min(limit, budget.iterations - iterations)
                if limit <= 0:
                    break
                draws, drawn = draw(active, seen, config, limit, deadline, stop_at_first, budget.stall_after,
                                    seen.records.get)
                iterations += draws
                pending: list[Pending] = []
                for p in drawn:
                    false = evaluate.false_hypothesis(p.sig, evaluate.objects(p.sig, p.assignment),
                                                      catalog.CATALOG.cardinality)
                    if false is None:
                        pending.append(p)
                        continue
                    # A hypothesis is false at these objects: no counterexample, judged without Lean.
                    record = SeenRecord(key=p.key, target=p.state.target.id,
                                        assignment=[(b.name, choice.key) for b, choice in p.assignment],
                                        status="rejected", detail=f"{false}: false at these objects",
                                        round=rounds, seconds=round(time.monotonic() - start, 1), arm=p.arm)
                    p.state.rejected += 1
                    rejected += 1
                    if p.layer is not None:
                        p.state.count(p.layer, record)
                    seen.add(record)
                if not pending:
                    continue
                results: Iterable[Checked]
                if stop_after_certificate:
                    results = check((0, pending))
                else:
                    chunks = [pending[i:i + batch_size] for i in range(0, len(pending), batch_size)]
                    with ThreadPoolExecutor(jobs) as pool:
                        results = [c for batch in pool.map(lambda job: list(check(job)), enumerate(chunks)) for c in batch]
                recorded = 0
                certified = False
                for c in results:
                    p = c.pending
                    s = p.state
                    if s.found and certificate_stops == "target":
                        continue  # the target was certified earlier in this batch: its later candidates are unfinished
                    status, detail = c.status, c.detail
                    certificate = None
                    seconds = c.seconds
                    if status == "refuted" and stop_after_certificate:
                        remaining = deadline - time.monotonic()
                        if remaining <= 0:
                            continue
                        certificate = render.render_batch(ts, [(s.target, c.name, c.text)])
                        replay_status, replay_detail = _replay(
                            run_dir, runner, overlay, p.key, certificate, min(ALONE_TIMEOUT, remaining),
                        )
                        seconds = round(time.monotonic() - start, 1)
                        if time.monotonic() >= deadline:
                            continue
                        if replay_status == "refuted":
                            with replay_tsv.open("a") as ledger:
                                ledger.write(f"{p.key}\t{replay_status}\t{replay_detail}\n")
                            certified = certificate_stops == "run"
                        else:
                            status, detail = "error", f"standalone replay: {replay_detail}"
                    errors += status == "error"
                    not_taken += status == "unelaborated"
                    tried += 1
                    recorded += 1
                    s.tried += 1
                    record = SeenRecord(key=p.key, target=s.target.id,
                                        assignment=[(b.name, choice.key) for b, choice in p.assignment],
                                        status=status, detail=detail, round=rounds, seconds=seconds,
                                        held=c.held, arm=p.arm)
                    if p.layer is not None:
                        s.count(p.layer, record)
                    seen.add(record)
                    if status == "refuted":
                        if certificate is None:
                            certificate = render.render_batch(ts, [(s.target, c.name, c.text)])
                        first = not s.found
                        s.found = True
                        (run_dir / "findings" / f"{record.key}.lean").write_text(certificate)
                        findings.write("\t".join([s.target.id, record.key, str(record.seconds), str(s.tried),
                                                  "first" if first else "again",
                                                  json.dumps(record.assignment, ensure_ascii=False)]) + "\n")
                        findings.flush()
                    if certified:
                        break
                unfinished += len(pending) - recorded
                rounds += 1
                if certified:
                    break

    with (run_dir / "targets.tsv").open("w") as f:
        f.write("id\tconst\tsignature\ttried\tfound\tstalled\n")
        for s in states:
            f.write(f"{s.target.id}\t{s.target.const}\t{'yes' if s.sig else 'no'}\t{s.tried}\t"
                    f"{'yes' if s.found else 'no'}\t{'yes' if s.stalled else 'no'}\n")
    for s in states:
        # A stream whose last candidate was drawn just before the loop stopped is exhausted too.
        if s.stream is not None and s.active(stop_at_first):
            try:
                if next(s.stream, None) is None:
                    s.finish()
            except catalog.Unproductive:
                s.unproductive = True
    bounds = Bounds(targets=[bound_of(s) for s in states])
    (run_dir / BOUNDS).write_text(bounds.model_dump_json(indent=2) + "\n")
    summary = Summary(target_set=ts.name, iterations=iterations, checked=tried, rounds=rounds, errors=errors,
                      unfinished=unfinished, seconds=round(time.monotonic() - start, 1), targets=len(states),
                      with_signature=sum(s.sig is not None for s in states),
                      found=sum(s.found for s in states), stalled=sum(s.stalled for s in states),
                      exhausted=sum(b.complete for b in bounds.targets), unelaborated=not_taken,
                      rejected=rejected)
    (run_dir / "summary.json").write_text(json.dumps(summary.model_dump(), indent=2) + "\n")
    return summary


@dataclass(frozen=True)
class CertificateCheck:
    """What a fresh check of one certificate found. `detail` is one line: the axioms, or why it was rejected."""

    status: Status
    detail: str
    axioms: list[str] | None = None
    assignment: AssignmentCheck | None = None  # of a refuted certificate


class _Verdict(BaseModel):
    """What CandidateVerify.lean writes about the proof term."""

    model_config = ConfigDict(extra="forbid", frozen=True, strict=True)

    nonce: str
    status: Literal["accepted", "rejected"]
    detail: str
    axioms: list[str]


@contextmanager
def _fresh_jobs() -> Iterator[Path]:
    """A new directory for the jobs of one check, away from the run directory, whose content may be anyone's. It is
    kept when Lean was not run to an outcome, since the error names a log in it."""
    root = Path(tempfile.mkdtemp(prefix="refuto-recheck-"))
    try:
        yield root
    except LeanInvocationError:
        raise
    except BaseException:
        shutil.rmtree(root, ignore_errors=True)
        raise
    # A certificate can leave a directory nobody may enter; that is no reason to fail the check.
    shutil.rmtree(root, ignore_errors=True)


def _reason(text: str) -> str:
    """Text from a sandbox as part of one line of a ledger."""
    return " ".join(clean_detail(text).split())[:MAX_REASON]


def _first_error(output: str) -> str:
    """The first error Lean reported, or else its first line of output."""
    errors = error_messages(output)
    message = errors[min(errors)][0] if errors else next((line for line in output.splitlines() if line.strip()), "")
    return _reason(message) or "no output"


def _stopped(work: str, res: LeanResult, timeout: float) -> CertificateCheck:
    why = f"timed out after {timeout:g} s" if res.returncode == 124 else "was killed"
    return CertificateCheck("error", f"{work} {why} (exit {res.returncode})")


def _extract(job: Path, lean: Runner, overlay: Path | None, text: str, name: str,
             timeout: float) -> bytes | CertificateCheck:
    """Run the certificate's code and take the proof term it leaves, as untrusted bytes, or why there is none."""
    work = "certificate proof extraction"
    res = lean.run(job, text, overlay, timeout=timeout)
    if ending(res, job / "lean.log") == "stopped":
        return _stopped(work, res, timeout)
    if res.returncode != 0:
        axioms = axioms_of(res.output, name)
        if axioms is not None and "sorryAx" in axioms:
            return CertificateCheck("not-refuted", "closed with sorry", axioms)
        if bad := [a for a in axioms or () if a not in ALLOWED]:
            return CertificateCheck("error", _reason("disallowed axioms: " + " ".join(bad)), axioms)
        return CertificateCheck("error", f"{work} failed (exit {res.returncode}): {_first_error(res.output)}", axioms)
    try:
        proof = read_job_file(job / "proof.json", MAX_PROOF)
    except NotARegularFile as exc:
        return CertificateCheck("error", f"{work} failed: {exc}")
    if proof is None:
        return CertificateCheck("error", f"{work} failed: it left no proof term")
    if len(proof) > MAX_PROOF:
        return CertificateCheck("error", f"{work} failed: the proof term is larger than {MAX_PROOF} bytes")
    return proof


def _verify(job: Path, lean: Runner, overlay: Path | None, ts: TargetSet, target: Target, name: str, proof: bytes,
            timeout: float) -> CertificateCheck:
    """Check the proof term in a clean Lean process against the rebuilt negation of `target`. Lean's exit status, its
    axiom and kernel reports and the verdict file of this invocation must agree."""
    work = "certificate verification"
    nonce = secrets.token_hex(16)
    job.mkdir()
    write_job_file(job / "proof.json", proof)
    res = lean.run(job, render.render_candidate_verify(ts, target, name, nonce), overlay, timeout=timeout)
    log = job / "lean.log"
    if ending(res, log) == "stopped":
        return _stopped(work, res, timeout)
    reached(res, f"{KERNEL_REPORT}{name}\t", log)
    try:
        data = read_job_file(job / "verified.json", MAX_VERDICT)
        written = _Verdict.model_validate_json(data) if data is not None else None
    except (NotARegularFile, ValidationError):
        return CertificateCheck("error", f"{work} failed: it left no readable verdict")
    if written is not None and written.nonce != nonce:
        return CertificateCheck("error", f"{work} failed: the verdict is not of this invocation")
    if written is not None and written.status == "rejected":
        return CertificateCheck("error", f"{work} failed: {_reason(written.detail)}")
    if res.returncode != 0 or written is None:
        return CertificateCheck("error", f"{work} failed (exit {res.returncode}): {_first_error(res.output)}")
    status, detail = verdict(res.output, name)
    axioms = axioms_of(res.output, name)
    if status == "refuted" and sorted(axioms or ()) != sorted(written.axioms):
        return CertificateCheck("error", f"{work} failed: Lean's axiom report differs from the verdict")
    return CertificateCheck(status, _reason(detail), axioms)


def verify_certificate(lean: Runner, overlay: Path | None, ts: TargetSet, target: Target, key: str, certificate: str, *,
                       signature: Signature | None, assignment: Sequence[tuple[str, str]], same_version: bool = True,
                       timeout: float = BATCH_TIMEOUT) -> CertificateCheck:
    """Check that `certificate` refutes `target` at the recorded `assignment`, trusting nothing the certificate says.

    1. Its frame must be the one rendered for `target`.
    2. Its code runs once in a sandbox to give its proof term.
    3. A second Lean process, which runs none of its code, checks that term in the kernel against the negation of
       `target` rebuilt from `ts`.
    4. Its candidate must be the one of `assignment` (search.recorded), with `signature` read again by Lean. A search
       of another version (`same_version` false) rendered candidates this one cannot, so there a difference is noted
       (`other-version`) and only the refutation is checked.

    The blocks of `ts`, the project and `overlay` state the goal and are trusted; a caller that replays a run from
    elsewhere rebuilds the overlay. Raises LeanInvocationError if Lean did not run to an outcome."""
    name = render.candidate_name(key)
    try:
        text = render.candidate_text(ts, target, name, certificate)
        extraction = render.render_candidate_extract(ts, target, name, certificate)
    except ValueError as exc:
        return CertificateCheck("error", _reason(str(exc)))
    if signature is None:
        return CertificateCheck("error", f"Lean gives no signature of {target.id}")
    with _fresh_jobs() as jobs:
        proof = _extract(jobs / "extract", lean, overlay, extraction, name, timeout)
        if isinstance(proof, CertificateCheck):
            return proof
        checked = _verify(jobs / "verify", lean, overlay, ts, target, name, proof, timeout)
    if checked.status != "refuted":
        return checked  # why Lean rejects it says more than that its text differs
    matched = recorded.check(ts, target, signature, assignment, key, text)
    if matched is None and same_version:
        return CertificateCheck("error", "the certificate is not the candidate of its recorded assignment")
    return dataclasses.replace(checked, assignment=matched or "other-version")


_ASSIGNMENT: TypeAdapter[list[tuple[str, str]]] = TypeAdapter(list[tuple[str, str]])


def same_version(run_dir: Path, ts: TargetSet) -> bool:
    """Whether this version, with the settings the run recorded, gives the configuration it recorded: it then renders
    the run's candidates as the run did. True for a run that recorded none, so that its certificates must match."""
    if not (run_dir / "run-info.json").is_file():
        return True
    info = runinfo.load(run_dir)
    heartbeats = info.parameters.get("heartbeats")
    return isinstance(heartbeats, int) and info.config == search_config(
        ts, heartbeats, info.parameters.get("random_arm") is not False, info.parameters.get("strong_steps") is True)


def recheck(run_dir: Path, lean: Runner, overlay: Path | None = None, jobs: int = 8, *, target_set: TargetSet,
            sigs: Mapping[str, Signature] | None = None, same_version: bool = True) -> list[tuple[str, str, str]]:
    """Check every certificate alone, away from the batch it was found in, `jobs` at a time (`verify_certificate`).

    The claims come from `target_set`, never from the certificates, and their signatures from `sigs` or else from a
    new signature pass. `findings.tsv` says which claim and assignment each certificate is for; where the run recorded
    its configuration, the certificate's key must be theirs."""
    certificates = sorted((run_dir / "findings").glob("*.lean"))
    by_id = {t.id: t for t in target_set.targets}
    findings: dict[str, tuple[str, str]] | None = None  # target and assignment by key
    if (run_dir / "findings.tsv").is_file():
        with suppress(ValueError):  # malformed: every certificate is an error below
            findings = {row[1]: (row[0], row[5]) for row in recorded_findings(run_dir)}
    config = runinfo.load(run_dir).config if (run_dir / "run-info.json").is_file() else None
    if sigs is None and certificates and findings:
        with _fresh_jobs() as work:
            sigs = signatures(target_set, lean, work, overlay)

    def replay(cert: Path) -> CertificateCheck:
        key = cert.stem
        if findings is None:
            return CertificateCheck("error", "malformed or missing findings.tsv")
        if key not in findings:
            return CertificateCheck("error", f"certificate {key} is not recorded in findings.tsv")
        target_id, text = findings[key]
        target = by_id.get(target_id)
        if target is None:
            return CertificateCheck("error", _reason(f"certificate {key} names unknown target {target_id}"))
        try:
            assignment = _ASSIGNMENT.validate_json(text)
        except ValidationError:
            return CertificateCheck("error", f"certificate {key} records a malformed assignment")
        if config is not None and candidate_key(config, target.const, assignment) != key:
            return CertificateCheck("error", f"certificate {key} does not match its recorded candidate")
        return verify_certificate(lean, overlay, target_set, target, key, cert.read_text(),
                                  signature=(sigs or {}).get(target.const), assignment=assignment,
                                  same_version=same_version)

    with ThreadPoolExecutor(jobs) as pool:
        checks = list(zip([cert.stem for cert in certificates], pool.map(replay, certificates), strict=True))
    rows: list[tuple[str, str, str]] = [(key, check.status, check.detail) for key, check in checks]
    write_job_file(run_dir / RECHECK, "".join("\t".join(row) + "\n" for row in rows))
    write_job_file(run_dir / ASSIGNMENTS, "".join(f"{key}\t{check.assignment}\n" for key, check in checks
                                                 if check.assignment is not None))
    return rows


def assignment_checks(run_dir: Path) -> dict[str, AssignmentCheck]:
    """How far the last `recheck` compared each confirmed certificate with its recorded assignment, by key."""
    path = run_dir / ASSIGNMENTS
    if not path.is_file():
        return {}
    adapter: TypeAdapter[AssignmentCheck] = TypeAdapter(AssignmentCheck)
    rows = [line.split("\t", 1) for line in path.read_text().splitlines()]
    return {key: adapter.validate_python(check) for key, check in rows}


def recorded_findings(run_dir: Path) -> list[list[str]]:
    """The rows of `findings.tsv`: target, key, seconds, batch, arm and assignment."""
    rows = [line.split("\t", 5) for line in (run_dir / "findings.tsv").read_text().splitlines()]
    if any(len(row) != 6 for row in rows) or len({row[1] for row in rows}) != len(rows):
        raise ValueError(f"{run_dir}: malformed or repeated findings.tsv row")
    return rows


def confirmed_findings(run_dir: Path) -> list[list[str]]:
    """Reject incomplete or failed replays before returning the corresponding batch metadata."""
    hits = [line.split("\t", 5) for line in (run_dir / "findings.tsv").read_text().splitlines()]
    replay = [line.split("\t", 2) for line in (run_dir / RECHECK).read_text().splitlines()]
    if any(len(row) != 6 for row in hits) or any(len(row) != 3 for row in replay):
        raise ValueError(f"{run_dir}: malformed certificate ledger")
    keys = {row[1] for row in hits}
    if (len(keys) != len(hits) or len(replay) != len(keys)
            or {key for key, _, _ in replay} != keys
            or any(status != "refuted" for _, status, _ in replay)):
        raise ValueError(f"{run_dir}: certificate replay failed or keys do not match")
    return hits
