"""Specialization witnesses: guards at a catalog object of a parameter that is a type variable, a function space
or a structure, so that the separation search can supply that object as a witness.

`GuardSites.lean` reports the shape of every reached explicit parameter beyond the guard domains
(`published_guards.Shape`), whether an edit can name an object of its type (`closed`: a type variable's sort is
exactly `Type`; a function space or structure type names no earlier parameter and no universe variable), and the
span of the predicate's term body. A parameter gives edits when a selected reading passes it a binder the catalog
fills, of a type that names no earlier binder: the witnesses are the first `WITNESSES_PER_PARAMETER` objects the
catalog lists for that binder's type (`catalog.Catalog.first_objects`, smallest first: pool types for a type
variable, tables and expressions for a function, constructor applications for a structure). Each witness `w` gives
`p = (w) ∨ (body)` (accept) and `p ≠ (w) ∧ (body)` (reject), wrapped around Lean's body span as the guards beyond
`Nat` are. The guard records the object as its `choice` (`GuardChoice`, with the shape as domain and `w<rank>` as
slot), so the premise filter and `guard_in_object` use the catalog's key as for a value guard. Its identifier is
`q<n>-witness-l<body line>p<index>-<replacement>-<shape>-w<rank>`.

Two forms reach what `p = (w)` cannot write:

- A structure object with a proof field (its term holds the prove chain's hole) is named by its data fields,
  `(p.x = a ∧ p.y = b) ∨ (body)` / `¬(p.x = a ∧ p.y = b) ∧ (body)`. Two objects with the same data fields are equal
  by proof irrelevance, so the guard holds exactly at the object. The catalog gives the fields (`Choice.fields`)
  only for a structure without instance fields; another structure object with a proof field gives no witness.
- A type variable `α : Type u` cannot be compared with `Fin 2 : Type`. When the predicate's module imports
  `Nat.card` (Mathlib), it is guarded on its size, `Nat.card α = n ∨ (body)` / `Nat.card α ≠ n ∧ (body)`, for the first
  `WITNESSES_PER_PARAMETER` sizes `n ≥ 1` of the finite pool types the catalog lists for the reading's binder. Such a
  guard holds at every type with `n` elements, not only at the pool type it records (slot `card-<n>`), so
  `guard_in_object` undercounts its use. `Nat.card` is 0 on an empty or infinite type, so those sizes are not used.
  Without `Nat.card`, or for `α : Sort u`, the parameter gives no edit.
"""
from __future__ import annotations

from dataclasses import dataclass
from itertools import islice

from ..kernel import evaluate, targets
from ..kernel.choice import PROVE_HOLE, Choice
from ..release.edits import Guard, GuardChoice, GuardReplacement, WitnessKind
from ..search import catalog
from .published_guards import REPLACEMENTS, Attempt, BodySpan, Generated, GuardContext, Reach, SkippedSlot, \
    by_parameter, ordered_parameters, sampled_binders, wrapped_lines

# The most witnesses one parameter gives edits for, and the largest catalog size a witness is looked for at.
WITNESSES_PER_PARAMETER: int = 2
WITNESS_SIZE: int = 4
# The parameter shapes a witness specializes.
SHAPES: tuple[WitnessKind, ...] = ("type", "function", "structure")


@dataclass(frozen=True)
class Witness:
    """A catalog object a guard selects, its slot in the identifier, and the text in front of the body span that makes
    the predicate True (`accept`) or False (`reject`) exactly there (for a size guard: at every type of that size)."""

    choice: Choice
    slot: str
    accept: str
    reject: str

    def prefix(self, replacement: GuardReplacement) -> str:
        return self.accept if replacement == "accept" else self.reject


def _objects(spec: targets.BinderType) -> list[Choice]:
    try:
        return list(catalog.CATALOG.first_objects(spec, WITNESS_SIZE))
    except catalog.Unproductive:
        return []


def _prefixes(parameter: str, choice: Choice) -> tuple[str, str] | None:
    """The accept and reject prefixes at an object: `p = (w)`, or the data fields of a structure object with a proof
    field; None when neither can be written."""
    if not choice.term:
        return None
    if PROVE_HOLE not in choice.term:
        return guard_prefix(parameter, choice.term, "accept"), guard_prefix(parameter, choice.term, "reject")
    if not choice.fields or any(PROVE_HOLE in term for _, term in choice.fields):
        return None
    fields = " ∧ ".join(f"{parameter}.{name} = ({term})" for name, term in choice.fields)
    return f"({fields}) ∨ (", f"¬({fields}) ∧ ("


def witnesses(parameter: str, spec: targets.BinderType) -> list[Witness]:
    """The first catalog objects of a closed binder type that an edit can name."""
    found = ((c, made) for c in _objects(spec) if (made := _prefixes(parameter, c)) is not None)
    return [Witness(c, f"w{rank}", *made) for rank, (c, made) in enumerate(islice(found, WITNESSES_PER_PARAMETER))]


def size_witnesses(parameter: str, spec: targets.BinderType) -> list[Witness]:
    """For a type variable `α : Type u`: the first sizes `n ≥ 1` of the finite pool types the catalog lists, each
    with the first pool type of that size."""
    out: list[Witness] = []
    for c in _objects(spec):
        size = catalog.CATALOG.cardinality(c)
        if isinstance(size, int) and size >= 1 and all(w.slot != f"card-{size}" for w in out):
            out.append(Witness(c, f"card-{size}", f"Nat.card {parameter} = {size} ∨ (",
                               f"Nat.card {parameter} ≠ {size} ∧ ("))
        if len(out) == WITNESSES_PER_PARAMETER:
            break
    return out


def guard_prefix(parameter: str, term: str, replacement: GuardReplacement) -> str:
    """The text in front of the body span at an object: `p = (w) ∨ (` or `p ≠ (w) ∧ (`."""
    return f"{parameter} = ({term}) ∨ (" if replacement == "accept" else f"{parameter} ≠ ({term}) ∧ ("


def generate(ctx: GuardContext, start: int) -> Generated:
    """The witness guards of every reached type-variable, function or structure parameter, after `start` edits."""
    out = Generated()
    sampled = {root: sampled_binders(ctx.sigs[root], None) for root in ctx.readings}
    shaped = (s for s in ctx.sites if s.domain == "other" and s.shape in SHAPES)
    for (module, declaration, index), uses in ordered_parameters(ctx, by_parameter(shaped)):
        site = uses[0]
        kind = next(k for k in SHAPES if k == site.shape)
        binders = sorted({(s.root, s.binder) for s in uses
                          if s.root in ctx.readings and s.binder is not None and s.binder in sampled[s.root]})
        if not binders:
            continue
        out.reachable = True
        body = site.body
        slot_id = f"l{body.start.line}p{index}" if isinstance(body, BodySpan) else f"p{index}"

        def skip(reason: str) -> None:
            out.skipped.append(SkippedSlot(module=module, declaration=declaration, kind="witness", slot=slot_id,
                                           reason=reason))

        if site.ambiguous or not targets.nameable(site.parameter):
            skip("the parameter has no unique source name")
            continue
        if not isinstance(body, BodySpan):
            skip(body.reason if body is not None else "no body span")
            continue
        sized = kind == "type" and site.polymorphic is True
        if sized and not site.card:
            skip("the type variable is universe-polymorphic and its module does not import Nat.card")
            continue
        if not site.closed and not sized:
            skip("the type variable is universe-polymorphic" if kind == "type"
                 else "the parameter's type names another parameter or a universe variable")
            continue
        root, binder = binders[0]
        spec = ctx.sigs[root].binders[binder].type_spec
        if spec is None or next(targets.references(spec), None) is not None:
            skip("the reading's binder type names an earlier binder")
            continue
        found = size_witnesses(site.parameter, spec) if sized else witnesses(site.parameter, spec)
        if not found:
            skip("the catalog lists no object an edit can write")
            continue
        file = ctx.source_files[module]
        lines = ctx.lines(file)
        for witness in found:
            choice = witness.choice
            reach: dict[str, Reach] = {}
            for r, i in binders:
                sig = ctx.sigs[r]
                if sig.binders[i].type_spec != spec or evaluate.false_hypothesis(
                        sig, {i: choice}, lambda _: None) is not None:
                    continue
                known = reach.get(ctx.readings[r])
                names = {sig.binders[i].name, *(known.binders if known is not None else [])}
                reach[ctx.readings[r]] = Reach(binders=sorted(names), literal=False)
            if not reach:
                continue
            record = GuardChoice(domain=kind, slot=witness.slot, term=choice.term, key=choice.key, number=None)
            for replacement in REPLACEMENTS:
                changed = wrapped_lines(lines, body, witness.prefix(replacement))
                program = ctx.program(file, changed)
                if program is None:
                    skip(f"the line edit for {record.slot} does not reproduce the guarded body")
                    continue
                n = start + len(out.attempts) + 1
                out.attempts.append(Attempt(
                    id=f"q{n:03d}-witness-{slot_id}-{replacement}-{kind}-{record.slot}", module=module, file=file,
                    line=body.start.line, sed=program,
                    guard=Guard(declaration=declaration, parameter=site.parameter, value=None,
                                replacement=replacement, choice=record),
                    parameter_index=index, readings=reach))
    return out
