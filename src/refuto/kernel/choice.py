"""The object a candidate passes for one binder (search.catalog makes them, render.py writes them)."""
from __future__ import annotations

from dataclasses import dataclass, field

# Stands in a term for a proof the prove chain gives, such as a proof field of a structure;
# render.py writes the chain in its place. It is not Lean syntax, so no term contains it otherwise.
PROVE_HOLE: str = "⦃⊢⦄"


@dataclass(frozen=True)
class Choice:
    term: str  # the Lean term passed as the argument (render._apply); PROVE_HOLE where the prove chain goes
    key: str  # its canonical text in the candidate key (search.seen.candidate_key)
    elements: tuple[str, ...] = ()  # a type's elements, for later binders of that type
    value: int | None = None  # a natural number's value, for a later `Fin n`
    number: tuple[int, int] | None = None  # a number of ℕ ℤ ℚ ℝ exactly, as numerator and denominator (search.evaluate)
    size: int = 0  # its size: the search checks smaller assignments first (search.catalog)
    # A structure's object: its data fields by name and term, when they determine it (no instance field, every
    # field nameable); proof fields are left out, equal by proof irrelevance (checks/witness_guards.py).
    fields: tuple[tuple[str, str], ...] | None = field(default=None, compare=False)


PROVE: Choice = Choice(term="", key="⊢")  # a hypothesis: proved by the prove chain
