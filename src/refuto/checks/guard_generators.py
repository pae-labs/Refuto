"""The guard generators a published-guarded screening runs, in order.

Each is a `published_guards.GuardGenerator`; it numbers its edits after those of the generators before it, so a
new generator goes at the end and no earlier identifier changes.
"""
from . import boundary_guards, drop_guards, published_guards, witness_guards

GENERATORS: tuple[published_guards.GuardGenerator, ...] = (
    published_guards.nat_guards,  # `Nat` values
    published_guards.domain_guards,  # `Int`, `Rat`, `Real` and collection values
    boundary_guards.generate,  # thresholds, signs, cardinalities and ranges
    drop_guards.generate,  # premises, conjuncts and structure fields deleted
    witness_guards.generate,  # type variables, functions and structures specialized to a catalog object
)
