"""Opt-in test points from the difference between a proved theorem and a reading of it (#263).

When the published theorem and a frozen reading state the same property `C` under different premises,

    proved:   ∀ x, A x → C x
    reading:  ∀ x, B x → C x

any failure of the reading lies in `B x ∧ ¬ A x`. `GuardPlan.lean` aligns the two elaborated statements and, for
each premise only the theorem has that is an ordered comparison over aligned numeric binders (one binder against a
numeral, two binders, or arithmetic terms over them), either proves in Lean that the reading's premises imply it
(the difference is empty there) or gives points of the difference whose membership Lean proves. A point fixes
every binder of its comparison. Python reads no Lean syntax: it turns the points into the catalog's objects.

A pair may supply what the planner would otherwise infer (`Supplied`): the binder alignment, which Lean then uses
instead of the in-order one, and the mutable symbol and replacement a guarded edit uses at the points. The plan
records each supplied input as supplied (`PairPlan.alignment`, `PairPlan.guard`), never as the planner's step.

A point is a hint, never a finding. The search puts the points first in the reading's stream (`loop.run`'s
`hints`); a counterexample still needs the kernel-checked refutation and its replay. Guarded edits may select
a point as the guarded value (`published_guards.discover`). The reading is never narrowed to match the theorem.
"""
from __future__ import annotations

from fractions import Fraction
from pathlib import Path
from typing import Literal

from pydantic import BaseModel, ConfigDict, NonNegativeInt, PositiveInt

from ..kernel import targets
from ..kernel.choice import Choice
from ..kernel.lean_query import LeanQuery, Runner, run_query
from ..search import catalog
from . import published_guards
from .published_guards import SuppliedGuard

HELPER: Path = Path(__file__).with_name("GuardPlan.lean")
PLAN_FILE: str = "plan.json"
# Tactics that prove a closed membership or a one-variable implication; a toolchain without one skips it.
TACTICS: tuple[str, ...] = ("decide", "omega", "norm_num", "simp", "linarith")
POINTS_PER_ATOM: int = 3
TRIES_PER_ATOM: int = 64  # candidate points per atom whose membership Lean tries, nearest the numerals first

type PlanStatus = Literal["points", "empty", "no-point", "unsupported"]
type Comparison = Literal["lt", "le", "gt", "ge", "eq", "ne"]
type NumberDomain = Literal["Nat", "Int", "Rat", "Real"]
type Provenance = Literal["automatic", "supplied"]
type Transparency = Literal["reducible", "default"]  # how the conclusions were shown equal


class _Record(BaseModel):
    model_config = ConfigDict(extra="forbid", frozen=True)


class Abstraction(_Record):
    """A supplied abstraction over a new symbol `symbol : type` (checks/abstraction.py). `theorem` and `reading` are
    the two statements written over the symbol, as Lean source; `original` is the term the symbol stands for in
    both, `model` the edited symbol, and `proof` a tactic proving the theorem's statement at the model (it may
    cite the published theorem)."""

    symbol: str
    type: str
    original: str
    model: str
    theorem: str
    reading: str
    proof: str | None = None


class Supplied(_Record):
    """What a user supplies for one reading: the published theorem and the claim (as the reference names it)."""

    theorem: str
    claim: str
    alignment: list[str] | None = None  # the theorem's binder names, one per non-proof binder of the reading
    guard: SuppliedGuard | None = None
    abstraction: Abstraction | None = None


class PairInput(_Record):
    reading: str  # the reading target's constant
    theorem: str  # the published theorem
    alignment: list[str] | None = None  # supplied (`Supplied.alignment`)


class PlanInput(_Record):
    pairs: list[PairInput]
    points: PositiveInt = POINTS_PER_ATOM
    tries: PositiveInt = TRIES_PER_ATOM
    tactics: list[str] = list(TACTICS)


class AlignedBinder(_Record):
    index: NonNegativeInt  # in the reading's telescope, as its signature numbers binders
    name: str
    theorem_name: str
    domain: str  # GuardSites.domainOf: a guard domain or `other`


class Atom(_Record):
    """A comparison in `domain` over the reading's binders `binders`. With a value, it is `x op value` for the
    one binder `x`; otherwise `op` is the comparison's own relation."""

    binders: list[NonNegativeInt]
    domain: NumberDomain
    op: Comparison
    numerator: int | None = None
    denominator: PositiveInt | None = None
    text: str  # Lean's rendering, for the record only


class ReadingPremise(_Record):
    text: str
    atom: Atom | None


class Implied(_Record):
    """Whether Lean proved `∀ x, B_x x → atom x`: the difference is empty at this atom."""

    atom: str
    proved_by: str | None


class Coordinate(_Record):
    """The value of the reading's binder `binder` at a point."""

    binder: NonNegativeInt
    name: str
    domain: NumberDomain
    numerator: int
    denominator: PositiveInt
    value: str  # Lean's rendering

    def number(self) -> Fraction:
        return Fraction(self.numerator, self.denominator)


class Point(_Record):
    """Values of the binders of one atom at which Lean proved the reading's premises on them and `¬ excludes`."""

    values: list[Coordinate]
    excludes: str
    proved_by: str


class PairPlan(_Record):
    """One theorem–reading pair: `unsupported` (with `reason`) when the statements do not align or a premise only
    the theorem has is outside the supported comparisons; otherwise `empty` (proved in Lean), `points`, or
    `no-point` (the search for a point found none, which proves nothing). `alignment` says whether the binder
    alignment was the planner's or supplied; `guard` is a supplied mutable symbol and replacement, if any."""

    reading: str
    theorem: str
    status: PlanStatus
    reason: str | None = None
    part: NonNegativeInt | None = None  # 0: the whole statement; k: its k-th top-level conjunct
    alignment: Provenance | None = None
    conclusion: Transparency | None = None
    guard: SuppliedGuard | None = None
    binders: list[AlignedBinder] = []
    shared: list[str] = []
    theorem_only: list[Atom] = []
    reading_only: list[ReadingPremise] = []
    outside: list[str] = []
    implied: list[Implied] = []
    points: list[Point] = []
    unproved: NonNegativeInt = 0  # candidate points whose membership no tactic proved


class PlanOutput(_Record):
    pairs: list[PairPlan]

    def save(self, out: Path) -> PlanOutput:
        out.mkdir(parents=True, exist_ok=True)
        (out / PLAN_FILE).write_text(self.model_dump_json(indent=2) + "\n")
        return self


def _query(ts: targets.TargetSet, job: Path) -> LeanQuery[PlanInput, PlanOutput]:
    """The query over the reference's declarations, written next to the batch file."""
    blocks = job / "Reference.lean.in"
    blocks.parent.mkdir(parents=True, exist_ok=True)
    blocks.write_text("\n".join(ts.blocks[b] for b in dict.fromkeys(b for t in ts.targets for b in t.blocks)) + "\n")
    imports = list(ts.imports)
    return LeanQuery("#refuto_guard_plan", (blocks, published_guards.SITES, HELPER), PlanInput, PlanOutput,
                     lambda _: imports)


def readings(ts: targets.TargetSet) -> list[targets.Target]:
    """The targets of `ts` that are standalone readings."""
    return [t for t in ts.targets if t.id.endswith(targets.READING_SUFFIX)]


def plan_pairs(ts: targets.TargetSet, lean: Runner, job: Path, pairs: list[PairInput],
               overlay: Path | None = None, guards: dict[str, SuppliedGuard] | None = None) -> PlanOutput:
    """Plan each pair, its constants declared by `ts` or its imports; written to `job/plan.json`. `guards`, by
    reading constant, records a supplied mutable symbol and replacement on its pair."""
    if not pairs:
        return PlanOutput(pairs=[]).save(job)
    out = run_query(_query(ts, job), PlanInput(pairs=pairs), lean, job, overlay)
    given = guards or {}
    return PlanOutput(pairs=[p.model_copy(update={"guard": given.get(p.reading)}) for p in out.pairs]).save(job)


def supplied_by_reading(ts: targets.TargetSet, supplied: list[Supplied]) -> dict[str, Supplied]:
    """`supplied` by the constant of the reading each entry names. An entry that names no reading of `ts` is an
    error, so that a supplied input is never dropped in silence."""
    by_claim = {targets.claim_name(ts, t).removesuffix(targets.READING_SUFFIX): t.const for t in readings(ts)}
    out: dict[str, Supplied] = {}
    for entry in supplied:
        const = by_claim.get(entry.claim)
        if const is None:
            raise ValueError(f"{ts.name}: guard-plan input is supplied for {entry.claim!r}, which has no reading here")
        out[const] = entry
    return out


def plan(ts: targets.TargetSet, lean: Runner, job: Path, theorem: str, overlay: Path | None = None,
         supplied: list[Supplied] | None = None) -> PlanOutput:
    """Plan every reading of `ts` against `theorem`, with what `supplied` gives for some of them; written to
    `job/plan.json`."""
    given = supplied_by_reading(ts, [entry for entry in supplied or [] if entry.theorem == theorem])
    pairs = [PairInput(reading=t.const, theorem=theorem,
                       alignment=given[t.const].alignment if t.const in given else None) for t in readings(ts)]
    guards = {const: entry.guard for const, entry in given.items() if entry.guard is not None}
    return plan_pairs(ts, lean, job, pairs, overlay, guards)


def choice(coordinate: Coordinate) -> Choice | None:
    """The catalog's object for a coordinate, keyed as the enumeration keys it; None if the type has no such
    numeral."""
    return catalog.CATALOG.numbers_of(coordinate.domain).numeral(coordinate.number())


type Pins = dict[int, Choice]


def _pin(reading: str, point: Point, sig: targets.Signature) -> Pins | None:
    """The catalog's objects for the coordinates of `point`; None if one has none."""
    pin: Pins = {}
    for c in point.values:
        binder = sig.binders[c.binder] if c.binder < len(sig.binders) else None
        if binder is None or binder.name != c.name or published_guards.binder_domain(binder.type_spec) != c.domain:
            raise ValueError(f"{reading}: the plan's binder {c.binder} ({c.name}) is not the signature's")
        made = choice(c)
        if made is None:
            return None
        pin[c.binder] = made
    return pin


def hints(output: PlanOutput, ts: targets.TargetSet, sigs: dict[str, targets.Signature]) -> dict[str, list[Pins]]:
    """Per reading target id, one pin per point: the binders the point fixes, as the search numbers them."""
    by_const = {t.const: t.id for t in readings(ts)}
    found: dict[str, list[Pins]] = {}
    for pair in output.pairs:
        target = by_const.get(pair.reading)
        sig = sigs.get(pair.reading)
        if target is None or sig is None:
            continue
        for point in pair.points:
            pin = _pin(pair.reading, point, sig)
            keys = None if pin is None else {i: c.key for i, c in pin.items()}
            if pin is not None and all(keys != {i: c.key for i, c in p.items()} for p in found.get(target, [])):
                found.setdefault(target, []).append(pin)
    return found


def planned_values(output: PlanOutput | None) -> dict[str, dict[int, list[Fraction]]]:
    """Per reading constant and binder index, the points' values there, in the plan's order: guarded edits select
    among them."""
    values: dict[str, dict[int, list[Fraction]]] = {}
    for pair in output.pairs if output is not None else []:
        for point in pair.points:
            for c in point.values:
                at = values.setdefault(pair.reading, {}).setdefault(c.binder, [])
                if c.number() not in at:
                    at.append(c.number())
    return values


def supplied_guards(output: PlanOutput | None) -> dict[str, SuppliedGuard]:
    """Per reading constant, the supplied mutable symbol and replacement its plan records."""
    return {p.reading: p.guard for p in (output.pairs if output is not None else []) if p.guard is not None}


def describe(output: PlanOutput, ts: targets.TargetSet) -> dict[str, tuple[str, ...]]:
    """Per reading target id of `ts`, each point of its plan as one line an agent arm is shown: the binder values
    and the theorem's premise that fails there."""
    by_const = {t.const: t.id for t in readings(ts)}
    lines: dict[str, tuple[str, ...]] = {}
    for pair in output.pairs:
        target = by_const.get(pair.reading)
        if target is not None and pair.points:
            lines[target] = tuple(f"{', '.join(f'{c.name} = {c.value}' for c in point.values)}, where the theorem's "
                                  f"premise `{point.excludes}` fails" for point in pair.points)
    return lines
