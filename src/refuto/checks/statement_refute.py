"""Step 3, statement, refute direction: search the statement claims and their readings.

A statement claim states `S ↔ R`, where `S` is the statement of the binding's
published declaration `Decl` (a whole-statement claim) or one conjunct of it (a
conjunct claim). As `Decl` is proved, so is `S`, and a certificate for the
claim, or for its reading `R` searched as a target of its own
(targets.add_readings), means that the manuscript's reading is false of the
release. The prove direction is statement_prove, the separation direction
statement_separate. With `sampled` false the direction leaves out each
reading whose binders a generator fills; the claims and the other readings
are fixed comparisons, one candidate each: the fast tier of `refuto audit`.
"""
from __future__ import annotations

from collections.abc import Sequence
from pathlib import Path

from ..kernel import runinfo, targets
from ..kernel.compat import lean_version
from ..release.published import Declaration
from ..search import loop
from . import dispatch, guard_plan, reference
from .subjects import SubjectError

_CORE_NUMBER_NOTATION: str = """local notation (priority := high) "ℕ" => _root_.Nat
local notation (priority := high) "ℤ" => _root_.Int
"""
_CORE_RATIONAL_NOTATION: str = 'local notation (priority := high) "ℚ" => _root_.Rat\n'
_CORE_RATIONALS: tuple[int, int] = (4, 27)  # Lean core has `Rat` here; 4.17 and 4.22 do not


def open_target_set(label: str, declaration: Declaration, *, mathlib: bool, spelling: str | None = None,
                    toolchain: str = "") -> targets.TargetSet:
    """Search the imported challenge theorem itself, with no oracle or solution overlay."""
    theorem = declaration.theorem
    if theorem.splitlines() != [theorem] or "\t" in theorem or "\0" in theorem:
        raise SubjectError(f"{theorem!r}: resolved theorem name cannot be represented in search records")
    imports = list(declaration.challenge_modules)
    if mathlib and "Mathlib" not in imports:
        imports.insert(0, "Mathlib")
    blocks = {"open": ""}
    support: tuple[str, ...] = ()
    if not mathlib:
        # Generated numbers use these spellings; a core-only import does not provide them.
        version = lean_version(toolchain)
        rationals = version is None or version >= _CORE_RATIONALS
        blocks["core-numbers"] = _CORE_NUMBER_NOTATION + (_CORE_RATIONAL_NOTATION if rationals else "")
        support = ("core-numbers",)
    return targets.TargetSet(
        name=label, upstream=label, imports=imports, blocks=blocks,
        targets=[targets.Target(f"{label}/{theorem}", theorem, "open", support, spelling)],
        close_extra=list(targets.MATHLIB_CLOSE) if mathlib else [],
        prove_extra=list(targets.MATHLIB_PROVE) if mathlib else [],
    )


def add_readings(ts: targets.TargetSet, records: list[dispatch.ClaimRecord], theorem: str) -> None:
    """Add the reading of each target of `ts` that states `theorem` or a conjunct of it, as a target of its own."""
    targets.add_readings(ts, dispatch.statement_of(records, ts, theorem))


def select(ts: targets.TargetSet, records: list[dispatch.ClaimRecord], theorem: str) -> None:
    """Keep the targets of `ts` that this step tests, in their order, then add their readings."""
    selected = {t.id for t in ts.targets}
    whole = {claim: decl for claim, decl in dispatch.statement_of(records, ts, theorem).items() if claim in selected}
    ts.targets = [t for t in ts.targets if t.id in whole]
    targets.add_readings(ts, whole)


def sampled_readings(ts: targets.TargetSet, records: list[dispatch.ClaimRecord]) -> set[str]:
    """The target ids of the readings whose binders a generator fills: searches, not single checks."""
    return {f"{ts.name}/{r.claim}{targets.READING_SUFFIX}" for r in records
            if r.reading is not None and r.reading.instantiable}


def goals(ts: targets.TargetSet, release: reference.Release, out: Path, *, sampled: bool = True) -> bool:
    """Narrow `ts` to the statement claims and readings `run` would search, without searching them: the refute
    goals of an agent-mode audit. False if the direction does not apply."""
    theorem = release.declaration.theorem
    records = reference.read_shapes(ts, release, out, theorem)
    select(ts, records, theorem)
    if ts.targets and not sampled:
        left_out = sampled_readings(ts, records)
        ts.targets = [t for t in ts.targets if t.id not in left_out]
    if ts.targets:
        reference.require_elaborates(ts, release, out / "goals", theorem)
    return bool(ts.targets)


def planned_points(ts: targets.TargetSet, release: reference.Release, out: Path,
                   supplied: Sequence[guard_plan.Supplied] = ()) -> dict[str, tuple[str, ...]]:
    """The guard planner's points for the readings `goals` left in `ts`, by target id, as the agent arms are shown
    them (guard_plan.describe); the plan is in `out/plan/plan.json`."""
    planned = guard_plan.plan(ts, release.lean, out / "plan", release.declaration.theorem, release.overlay,
                              list(supplied))
    return guard_plan.describe(planned, ts)


def run(ts: targets.TargetSet, release: reference.Release, out: Path, budget: loop.Budget, *,
        batch_size: int, seed: int, info: runinfo.RunInfo, sampled: bool = True,
        heartbeats: int = loop.DEFAULT_HEARTBEATS, random_arm: bool = True,
        strong_steps: bool = False, planner: bool = False,
        supplied: Sequence[guard_plan.Supplied] = ()) -> loop.Summary | None:
    """Search the selected statement claims of `theorem` and their readings.

    None if no selected claim states `theorem` or a conjunct of it: the direction does not
    apply. The run's configuration hash covers the reading declarations, with
    or without `sampled`: it hashes the declarations, not the targets searched.
    `ts` keeps the targets searched, readings included, as the agent arms and replay rebuild them. `planner`
    puts the points of each reading's difference from the theorem first (guard_plan), with what `supplied` gives
    the planner; it does not change the hash."""
    theorem = release.declaration.theorem
    records = reference.read_shapes(ts, release, out, theorem)
    select(ts, records, theorem)
    if not ts.targets:
        return None
    info = info.model_copy(update={"config": loop.search_config(ts, heartbeats, random_arm, strong_steps)})
    if not sampled:
        left_out = sampled_readings(ts, records)
        ts.targets = [t for t in ts.targets if t.id not in left_out]
    return reference.search(ts, release, out, theorem, budget, batch_size=batch_size, seed=seed, info=info,
                            heartbeats=heartbeats, random_arm=random_arm, strong_steps=strong_steps, planner=planner,
                            supplied=supplied)
