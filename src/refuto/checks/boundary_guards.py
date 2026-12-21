"""Boundary edits: semantic edits that move a boundary of a predicate rather than its value at one point.

`GuardSites.lean` reports, for every predicate it reaches, the boundary slots of its term body
(`published_guards.BoundarySlot`) with their exact spans and stable identifiers (`l<line>c<column>`). From
them `generate` makes:

- `threshold` and `sign`: a comparison between a parameter and an integer literal or another parameter, made
  strict or non-strict (`<` ↔ `≤`, `>` ↔ `≥`); `sign` when the literal is `0`. The operator's span is
  replaced.
- `cardinality`: the literal `k` of `card = k` (or another comparison of a cardinality with `k`) made `k - 1`
  and `k + 1`. The literal's span is replaced.
- `range`: the predicate made True (accept) or False (reject) where a `range n` or an interval `Icc a b`,
  `Ico a b`, `Ioc a b` of the body is empty, by wrapping the body span as the guards beyond `Nat` do.
- `sign` on a half-line: the predicate made True or False at every negative value of an `Int`, `Rat` or `Real`
  parameter, `p < 0 ∨ (body)` / `0 ≤ p ∧ (body)`.

Python writes only the new operator, literal or guard prefix; it reads no Lean syntax. A slot gives edits when a
selected reading reaches one of the parameters it names, through a sampled binder or a literal, as for the other
guards (`Reach`). A slot that names a parameter the body binds again gives none (`SkippedSlot`). Each predicate
gives at most `SLOTS_PER_KIND` slots of each kind, in source order.
"""
from __future__ import annotations

from collections import defaultdict
from collections.abc import Callable
from dataclasses import dataclass
from fractions import Fraction

from ..kernel import evaluate, targets
from ..kernel.choice import Choice
from ..release.edits import Boundary, BoundaryKind, BoundaryMutation, Guard, GuardChoice, GuardDomain, \
    GuardReplacement
from .published_guards import REPLACEMENTS, Attempt, Bound, BodySpan, BoundaryDeclaration, BoundarySlot, \
    EmptyRange, Generated, GuardContext, Reach, Relation, Site, SkippedSlot, number_choice, replaced_lines, \
    sampled_binders, wrapped_lines

# A relation made strict or non-strict: the operator Python writes over the slot's span, and the mutation's name.
FLIPS: dict[Relation, tuple[str, BoundaryMutation]] = {
    "lt": ("≤", "nonstrict"), "le": ("<", "strict"), "gt": ("≥", "nonstrict"), "ge": (">", "strict")}
# The operators of a range's emptiness condition.
OPERATORS: dict[Relation, str] = {"lt": "<", "le": "≤", "gt": ">", "ge": "≥", "eq": "="}
NEGATED: dict[Relation, str] = {"lt": "≥", "le": ">", "gt": "≤", "ge": "<", "eq": "≠"}
# The domains of a parameter whose negative half-line a `sign` guard selects.
HALF_LINE: tuple[GuardDomain, ...] = ("Int", "Rat", "Real")
# The most slots of one kind a predicate gives edits for.
SLOTS_PER_KIND: int = 2


def _bound(bound: Bound) -> str:
    if bound.parameter is not None:
        return bound.parameter
    number = bound.number if bound.number is not None else 0
    return str(number) if number >= 0 else f"({number})"


def emptiness(empty: EmptyRange) -> tuple[str, str]:
    """The condition under which a range is empty, and its negation, as Lean terms."""
    left, right = _bound(empty.left), _bound(empty.right)
    holds = f"{left} {OPERATORS[empty.relation]} {right}"
    if empty.negated:
        return f"¬({holds})", holds
    return holds, f"{left} {NEGATED[empty.relation]} {right}"


@dataclass(frozen=True)
class At:
    """Where an edit changes the predicate at `parameter`: the literal arguments it changes the predicate at
    (`holds`), and the catalog object the premise filter tries for a sampled binder (`choice`; `-1` stands for
    the negative half-line)."""

    parameter: str
    holds: Callable[[Fraction | None], bool]
    choice: Choice


def slot_reach(ctx: GuardContext, uses: list[Site], parameters: list[str], at: At | None) -> dict[str, Reach]:
    """The readings that reach any of `parameters` of a predicate: through a binder the catalog fills (with
    `at`, a binder of that parameter only where the reading's premises allow `at.choice`), or through a literal
    argument (with `at`, only a literal where `at.holds`)."""
    out: dict[str, Reach] = {}
    for root, reading in ctx.readings.items():
        sig = ctx.sigs[root]
        free = sampled_binders(sig, None)
        names: set[str] = set()
        literal = False
        for site in uses:
            if site.root != root or site.parameter not in parameters:
                continue
            here = at if at is not None and site.parameter == at.parameter else None
            if site.binder is not None and site.binder in free and (here is None or evaluate.false_hypothesis(
                    sig, {site.binder: here.choice}, lambda _: None) is None):
                names.add(sig.binders[site.binder].name)
            given = (Fraction(site.value) if site.value is not None
                     else site.literal.value() if site.literal is not None else None)
            if site.value is not None or site.literal is not None:
                literal = literal or here is None or here.holds(given)
        literal = literal and evaluate.false_hypothesis(sig, {}, lambda _: None) is None
        if names or literal:
            out[reading] = Reach(binders=sorted(names), literal=literal)
    return out


def _choice(uses: list[Site], slot: BoundarySlot) -> tuple[GuardChoice, At] | None:
    """The one value at which a comparison of a parameter with a literal changes, as the catalog's object."""
    if slot.parameter is None or slot.literal is None:
        return None
    domain = next((s.domain for s in uses if s.parameter == slot.parameter), None)
    if domain is None or domain == "other":
        return None
    value = Fraction(slot.literal)
    made = number_choice(domain, value)
    if made is None:
        return None
    record, choice = made
    return record, At(slot.parameter, lambda given: given == value, choice)


def _mutations(slot: BoundarySlot, body: BodySpan, lines: list[str]
               ) -> list[tuple[BoundaryMutation, dict[int, str]]]:
    """Each edit of a slot: its mutation and the changed lines."""
    match slot.kind:
        case "threshold" | "sign" if slot.relation is not None and slot.relation in FLIPS:
            operator, mutation = FLIPS[slot.relation]
            return [(mutation, replaced_lines(lines, slot.span, operator))]
        case "cardinality" if slot.literal is not None:
            shifts: list[tuple[BoundaryMutation, int]] = [("minus-one", slot.literal - 1), ("plus-one", slot.literal + 1)]
            return [(m, replaced_lines(lines, slot.span, str(k))) for m, k in shifts if k >= 0]
        case "range" if slot.empty is not None:
            empty, nonempty = emptiness(slot.empty)
            guards: dict[GuardReplacement, str] = {"accept": f"({empty}) ∨ (", "reject": f"({nonempty}) ∧ ("}
            return [(r, wrapped_lines(lines, body, guards[r])) for r in REPLACEMENTS]
    raise ValueError(f"boundary slot {slot.slot} of kind {slot.kind} lacks its relation, literal or range")


def _attempt(n: int, module: str, file: str, program: str, line: int, declaration: str, parameter_index: int,
             boundary: Boundary, choice: GuardChoice | None, reach: dict[str, Reach]) -> Attempt:
    return Attempt(id=f"q{n:03d}-{boundary.kind}-{boundary.slot}-{boundary.mutation}", module=module, file=file,
                   line=line, sed=program,
                   guard=Guard(declaration=declaration, parameter=boundary.parameters[0], value=None,
                               replacement=None, choice=choice, boundary=boundary),
                   parameter_index=parameter_index, readings=reach)


def generate(ctx: GuardContext, start: int) -> Generated:
    """The boundary edits of every reached predicate with a term body, after `start` earlier edits."""
    out = Generated()
    by_declaration: dict[str, list[Site]] = defaultdict(list)
    for site in ctx.sites:
        by_declaration[site.declaration].append(site)
    declarations: dict[str, BoundaryDeclaration] = {d.declaration: d for d in ctx.boundaries}
    for name in ctx.first(declarations):
        decl = declarations[name]
        if decl.body is None:
            continue
        body = decl.body
        uses = by_declaration[name]
        index = {s.parameter: s.parameter_index for s in uses}
        file = ctx.source_files[decl.module]
        taken: dict[BoundaryKind, int] = defaultdict(int)

        def skip(kind: BoundaryKind, slot: str, reason: str) -> None:
            out.skipped.append(SkippedSlot(module=decl.module, declaration=name, kind=kind, slot=slot, reason=reason))

        def add(boundary: Boundary, changed: dict[int, str], line: int, choice: GuardChoice | None,
                reach: dict[str, Reach]) -> None:
            program = ctx.program(file, changed)
            if program is None:
                skip(boundary.kind, boundary.slot, f"the line edit for {boundary.mutation} does not reproduce the change")
                return
            out.attempts.append(_attempt(start + len(out.attempts) + 1, decl.module, file, program, line, name,
                                         index[boundary.parameters[0]], boundary, choice, reach))

        for slot in sorted(decl.slots, key=lambda s: (s.span.start.line, s.span.start.column)):
            named = [p for p in slot.parameters if p in index]
            made = _choice(uses, slot)
            reach = slot_reach(ctx, uses, named, made[1] if made is not None else None)
            if not reach:
                continue
            out.reachable = True
            if slot.shadowed:
                skip(slot.kind, slot.slot, f"the body binds {', '.join(slot.shadowed)} again")
                continue
            if not all(targets.nameable(p) for p in named):
                skip(slot.kind, slot.slot, "a parameter has no source name")
                continue
            if taken[slot.kind] >= SLOTS_PER_KIND:
                skip(slot.kind, slot.slot, f"the predicate has more than {SLOTS_PER_KIND} {slot.kind} slots")
                continue
            taken[slot.kind] += 1
            ordered = ([slot.parameter] if slot.parameter in named else []) + [p for p in named if p != slot.parameter]
            for mutation, changed in _mutations(slot, body, ctx.lines(file)):
                boundary = Boundary(kind=slot.kind, slot=slot.slot, mutation=mutation, parameters=tuple(ordered))
                add(boundary, changed, slot.span.start.line, made[0] if made is not None else None, reach)

        for site in sorted({s.parameter_index: s for s in uses if s.domain in HALF_LINE}.values(),
                           key=lambda s: s.parameter_index):
            negative = number_choice(site.domain, Fraction(-1)) if site.domain != "other" else None
            if negative is None:
                continue
            below = At(site.parameter, lambda given: given is not None and given < 0, negative[1])
            reach = slot_reach(ctx, uses, [site.parameter], below)
            if not reach:
                continue
            out.reachable = True
            slot_id = f"l{body.start.line}p{site.parameter_index}"
            if site.ambiguous or not targets.nameable(site.parameter) or not isinstance(site.body, BodySpan):
                skip("sign", slot_id, "the parameter has no unique source name or no body span")
                continue
            guards: dict[GuardReplacement, str] = {"accept": f"{site.parameter} < 0 ∨ (",
                                                   "reject": f"0 ≤ {site.parameter} ∧ ("}
            for replacement in REPLACEMENTS:
                boundary = Boundary(kind="sign", slot=slot_id, mutation=replacement, parameters=(site.parameter,))
                add(boundary, wrapped_lines(ctx.lines(file), site.body, guards[replacement]), body.start.line, None,
                    reach)
    return out
