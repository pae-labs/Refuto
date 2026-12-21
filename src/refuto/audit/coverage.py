"""What a research campaign searched, read from its run directory alone.

A binding whose claims are all closed gives the search one candidate per claim:
it is a check, not a search. This report tells the two apart from what each
numbered run recorded, so it also works on a campaign that is still running or
that an earlier commit started. Per target, from `search/seen.jsonl`:

  search        some candidate passed a catalog object for a variable
  single-check  candidates were checked, and none passed an object
  no-signature  Lean reported no signature for the target
  unchecked     no candidate was recorded yet

A binding is `search` if one of its targets is, `single-checks` if every
target with a signature was checked and none is, and `incomplete` otherwise
(queued, running, or stopped by an error before every target was checked).

Per target, `complete` says whether every candidate the generators give was
checked to a verdict, and `checked_through` up to which size every one was
(`search/bounds.json`, loop.TargetBound). A run older than that file says
neither; there a single check is complete when its one candidate got a
verdict, and a search never is: random draws that stalled exhaust nothing.
"""
from __future__ import annotations

from collections import Counter
from pathlib import Path
from typing import Literal

from pydantic import BaseModel, ConfigDict

from ..kernel import targets
from ..search import catalog, loop
from . import campaign
from ..release import bindings
from ..search.seen import SeenRecord


type TargetCoverage = Literal["search", "single-check", "no-signature", "unchecked"]
type BindingCoverage = Literal["search", "single-checks", "incomplete"]
TARGET_COVERAGE: tuple[TargetCoverage, ...] = ("search", "single-check", "no-signature", "unchecked")
BINDING_COVERAGE: tuple[BindingCoverage, ...] = ("search", "single-checks", "incomplete")


class _Record(BaseModel):
    model_config = ConfigDict(extra="forbid", frozen=True)


class TargetRecord(_Record):
    target: str
    reading: bool  # a reading target that targets.add_readings derived from a claim
    coverage: TargetCoverage
    checked: int
    with_objects: int  # candidates that passed at least one object for a variable
    errors: int = 0  # candidates that ended as `error`
    complete: bool = False  # every candidate was checked to a verdict
    ended: loop.Ending | None = None  # how the search of the target ended; None where the run does not say
    checked_through: int | None = None  # every candidate up to this size was checked to a verdict
    decided: loop.Decision | None = None  # how the unrefuted ones up to that size were judged


class BindingRecord(_Record):
    run: str
    upstream: str
    solution_module: str
    theorem: str
    state: campaign.State  # the last state progress.jsonl gives
    coverage: BindingCoverage
    targets: list[TargetRecord]


class CoverageReport(_Record):
    campaign: str
    bindings: int
    states: dict[str, int]
    coverage: dict[BindingCoverage, int]
    coverage_by_state: dict[str, dict[BindingCoverage, int]]
    targets: dict[TargetCoverage, int]
    records: list[BindingRecord]


def _signed_targets(search: Path) -> list[tuple[str, bool]]:
    """(target id, has a signature), from signatures.tsv: written before the first candidate."""
    rows: list[tuple[str, bool]] = []
    for line in (search / "signatures.tsv").read_text().splitlines():
        target, _, binders = line.split("\t", 2)
        rows.append((target, binders != "-"))
    return rows


def _seen(search: Path) -> list[SeenRecord]:
    path = search / "seen.jsonl"
    if not path.is_file():
        return []
    # A running search may be writing its last line; every line before it is whole.
    lines = path.read_text(encoding="utf-8").split("\n")
    return [SeenRecord.model_validate_json(line) for line in lines[:-1]]


def target_records(search: Path) -> list[TargetRecord]:
    if not (search / "signatures.tsv").is_file():
        return []
    checked: Counter[str] = Counter()
    objects: Counter[str] = Counter()
    errors: Counter[str] = Counter()
    for record in _seen(search):
        checked[record.target] += 1
        objects[record.target] += any(key != catalog.PROVE.key for _, key in record.assignment)
        errors[record.target] += record.status == "error"
    bounds_file = search / loop.BOUNDS
    bounds = ({b.target: b for b in loop.Bounds.model_validate_json(bounds_file.read_text()).targets}
              if bounds_file.is_file() else None)
    out: list[TargetRecord] = []
    for target, signed in _signed_targets(search):
        coverage: TargetCoverage
        if not signed:
            coverage = "no-signature"
        elif objects[target]:
            coverage = "search"
        elif checked[target]:
            coverage = "single-check"
        else:
            coverage = "unchecked"
        bound = bounds.get(target) if bounds is not None else None
        if bound is not None:
            complete = bound.complete
        else:  # an older run: only a single check, its one candidate given a verdict, covers everything
            complete = bounds is None and coverage == "single-check" and checked[target] > errors[target]
        out.append(TargetRecord(target=target, reading=target.endswith(targets.READING_SUFFIX), coverage=coverage,
                                checked=checked[target], with_objects=objects[target], errors=errors[target],
                                complete=complete, ended=bound.ended if bound else None,
                                checked_through=bound.checked_through if bound else None,
                                decided=bound.decided if bound else None))
    return out


def binding_coverage(rows: list[TargetRecord]) -> BindingCoverage:
    if any(r.coverage == "search" for r in rows):
        return "search"
    if rows and all(r.coverage in ("single-check", "no-signature") for r in rows):
        return "single-checks"
    return "incomplete"


def _last_states(directory: Path) -> dict[str, campaign.State]:
    """The last state of each numbered run, keyed by its directory name."""
    states: dict[str, campaign.State] = {}
    lines = (directory / "progress.jsonl").read_text().split("\n")
    for line in lines[:-1]:  # the dispatcher may be writing the last line
        event = campaign.Event.model_validate_json(line)
        states[event.run.name] = event.state
    return states


def report(directory: Path) -> CoverageReport:
    """Read `references.json` and `progress.jsonl` of a campaign and each numbered run's search ledger."""
    references = bindings.References.model_validate_json((directory / "references.json").read_text()).references
    states = _last_states(directory)
    records: list[BindingRecord] = []
    for number, reference in enumerate(references, 1):
        run = directory / f"{number:04d}"
        rows = target_records(run / "search")
        records.append(BindingRecord(
            run=run.name, upstream=reference.upstream, solution_module=reference.solution_module,
            theorem=reference.theorem, state=states[run.name], coverage=binding_coverage(rows),
            targets=rows))
    by_state: dict[str, dict[BindingCoverage, int]] = {}
    for state in sorted({r.state for r in records}):
        by_state[state] = {c: sum(r.state == state and r.coverage == c for r in records) for c in BINDING_COVERAGE}
    target_counts = Counter(t.coverage for r in records for t in r.targets)
    return CoverageReport(
        campaign=str(directory), bindings=len(records),
        states=dict(sorted(Counter(r.state for r in records).items())),
        coverage={c: sum(r.coverage == c for r in records) for c in BINDING_COVERAGE},
        coverage_by_state=by_state,
        targets={c: target_counts[c] for c in TARGET_COVERAGE},
        records=records,
    )
