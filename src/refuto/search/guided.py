"""Steer a search with the guard of an edit.

For an edit that changes a predicate at one value of a natural-number parameter
(release/edits.py, Guard), `steer` sets the binder of that name to the value in
three candidates out of four. `guided` gives this policy as a strategy for any
search; a planted audit with `guided = true` uses it on every guarded edit.
"""
from __future__ import annotations

import random
from collections.abc import Iterator
from typing import Protocol

from ..kernel import targets
from . import catalog, loop


class NatGuard(Protocol):
    """What steering reads of an edit's guard. `value` is None for a guard on another domain."""

    @property
    def declaration(self) -> str: ...

    @property
    def parameter(self) -> str: ...

    @property
    def value(self) -> int | None: ...


def referenced(sig: targets.Signature) -> set[int]:
    """The binders a later binder's type refers to: changing one would invalidate what was chosen after it."""
    return {ref for binder in sig.binders for ref in targets.references(binder.type_spec)}


def steer(sig: targets.Signature, assignment: catalog.Assignment, steering: random.Random, *, rank: int,
          parameter: str = "r") -> catalog.Assignment:
    """Stratify by the edited guard, retaining one out of four ordinary candidates.

    A natural-number binder named `parameter` that no later binder's type refers
    to is set to `rank`; the rest of the candidate stays as it was.
    """
    assignment = list(assignment)
    if steering.randrange(4) == 0:
        return assignment
    fixed = referenced(sig)
    for index, (binder, _) in enumerate(assignment):
        if binder.name == parameter and binder.type_spec == targets.FixedType(name="Nat") and index not in fixed:
            assignment[index] = binder, catalog.Choice(f"({rank} : ℕ)", f"{rank}:ℕ", value=rank, size=rank)
    return assignment


def steered(sig: targets.Signature, stream: Iterator[catalog.Drawn], steering: random.Random, *, rank: int,
            parameter: str = "r") -> Iterator[catalog.Drawn]:
    """The candidates of `stream`, steered. They are no longer in order of size, and repeat."""
    for drawn in stream:
        yield catalog.Drawn(steer(sig, drawn.assignment, steering, rank=rank, parameter=parameter), None)


def guided(guard: NatGuard, seed: int) -> loop.Strategy:
    """The guided arm as a strategy: the enumeration, steered at the guard's parameter and value,
    with its own steering stream."""
    steering = random.Random(f"graybox-steering:{seed}")
    if guard.value is None:
        raise ValueError(f"{guard.declaration}: the guided arm steers Nat guards only")
    rank = guard.value

    def policy(sig: targets.Signature, rng: random.Random) -> Iterator[catalog.Drawn]:
        return steered(sig, catalog.assignments(sig, rng), steering, rank=rank, parameter=guard.parameter)
    return policy
