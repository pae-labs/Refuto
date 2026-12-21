"""Drop edits: semantic edits that delete one hypothesis of a predicate, or one proposition field of a structure a
predicate takes.

`GuardSites.lean` reports, for every predicate it reaches, the premises (`a` of `a → b`) and conjuncts of its term
body under any `∀` and parentheses (`published_guards.DropSlot`), and, for every release-local structure a reached
predicate takes as an explicit argument, its proposition fields with the span of each one's own binder
(`published_guards.FieldSlot`). Each comes with the exact text an edit deletes and a stable identifier,
`l<line>c<column>` of the dropped term's or binder's first character. Python deletes that span; it reads no Lean
syntax.

Lean also reports the lower bound on what the release's own declarations use that `definitions.tsv` counts: the
first release constant that names an equation lemma of the predicate (`unfolded_by`), or that projects the field,
builds the structure or eliminates it (`used_by`, `use`). A predicate the proofs unfold and a field they use give
no edit (`SkippedSlot`), since its deletion would break them; unfolding by definitional equality leaves no trace,
so the recompiled proof still decides. A field that shares its binder with other fields, or that the structure
inherits, gives none either. Neither does any field under the `module` theory (kernel/retain.py): it keeps every
original theorem of the recompiled modules, and the projection of a proposition field is one, so a field drop can
only be kept under `main` or `interface`.

A drop gives edits when a selected reading reaches the predicate (for a field, any predicate that takes the
structure) through a sampled binder or a literal, as for the other guards. Each predicate gives at most
`DROPS_PER_KIND` premises and `DROPS_PER_KIND` conjuncts, and each structure at most `FIELDS_PER_STRUCTURE` fields,
in source order. A drop changes the predicate at many values: it has no `choice`, and `guard_in_object` is None.
"""
from __future__ import annotations

from collections import defaultdict

from ..kernel import targets
from ..release.edits import Drop, DropKind, Guard
from .boundary_guards import slot_reach
from .published_guards import Attempt, Generated, GuardContext, Reach, Site, SkippedSlot, deleted_lines

# The most premises, and the most conjuncts, one predicate gives edits for.
DROPS_PER_KIND: int = 2
# The most proposition fields one structure gives edits for.
FIELDS_PER_STRUCTURE: int = 2


def _merged(reaches: list[dict[str, Reach]]) -> dict[str, Reach]:
    """Every reading that reaches one of several sites, with the binders of all of them."""
    out: dict[str, Reach] = {}
    for reach in reaches:
        for reading, r in reach.items():
            known = out.get(reading)
            out[reading] = r if known is None else Reach(binders=sorted({*known.binders, *r.binders}),
                                                         literal=known.literal or r.literal)
    return out


def generate(ctx: GuardContext, start: int) -> Generated:
    """The premise and conjunct drops of every reached predicate with a term body, then the field drops of every
    reached release-local structure, after `start` earlier edits."""
    out = Generated()
    by_declaration: dict[str, list[Site]] = defaultdict(list)
    for site in ctx.sites:
        by_declaration[site.declaration].append(site)

    def skip(module: str, declaration: str, kind: DropKind, slot: str, reason: str) -> None:
        out.skipped.append(SkippedSlot(module=module, declaration=declaration, kind=kind, slot=slot, reason=reason))

    def add(module: str, declaration: str, parameter: str, index: int, drop: Drop, line: int, changed: dict[int, str],
            reach: dict[str, Reach]) -> None:
        file = ctx.source_files[module]
        program = ctx.program(file, changed)
        if program is None:
            skip(module, declaration, drop.kind, drop.slot, "the line edit does not reproduce the deletion")
            return
        n = start + len(out.attempts) + 1
        out.attempts.append(Attempt(
            id=f"q{n:03d}-{drop.kind}-{drop.slot}-drop", module=module, file=file, line=line, sed=program,
            guard=Guard(declaration=declaration, parameter=parameter, value=None, replacement=None, drop=drop),
            parameter_index=index, readings=reach))

    declarations = {d.declaration: d for d in ctx.boundaries}
    for name in ctx.first(declarations):
        decl = declarations[name]
        uses = by_declaration[name]
        if decl.body is None or not decl.drops or not uses:
            continue
        reach = slot_reach(ctx, uses, sorted({s.parameter for s in uses}), None)
        if not reach:
            continue
        out.reachable = True
        first = min(uses, key=lambda s: s.parameter_index)
        index = {s.parameter: s.parameter_index for s in uses}
        taken: dict[DropKind, int] = defaultdict(int)
        lines = ctx.lines(ctx.source_files[decl.module])
        for slot in sorted(decl.drops, key=lambda s: (s.span.start.line, s.span.start.column)):
            if decl.unfolded_by is not None:
                skip(decl.module, name, slot.kind, slot.slot, f"{decl.unfolded_by} names an equation lemma of it")
                continue
            if taken[slot.kind] >= DROPS_PER_KIND:
                skip(decl.module, name, slot.kind, slot.slot, f"the predicate has more than {DROPS_PER_KIND} {slot.kind}s")
                continue
            taken[slot.kind] += 1
            named = [p for p in slot.parameters if p in index and targets.nameable(p)]
            parameter = named[0] if named else first.parameter
            drop = Drop(kind=slot.kind, slot=slot.slot, parameters=tuple(named))
            add(decl.module, name, parameter, index.get(parameter, first.parameter_index), drop, slot.span.start.line,
                deleted_lines(lines, slot.span), reach)

    structures = {s.structure: s for s in ctx.structures}
    by_structure: dict[str, list[Site]] = defaultdict(list)
    for site in ctx.sites:
        if site.structure is not None and site.structure in structures:
            by_structure[site.structure].append(site)
    order = ctx.first(s.declaration for s in ctx.sites if s.structure in by_structure)
    for name in sorted(by_structure, key=lambda s: min(order.index(u.declaration) for u in by_structure[s])):
        fields = structures[name]
        sites = by_structure[name]
        reach = _merged([slot_reach(ctx, [s], [s.parameter], None) for s in sites])
        if not reach or not fields.fields:
            continue
        out.reachable = True
        predicate = min(sites, key=lambda s: (order.index(s.declaration), s.parameter_index))
        taken_fields = 0
        for f in fields.fields:
            field_slot = f.slot if f.slot is not None else f.field
            if f.used_by is not None:
                skip(fields.module, name, "field", field_slot, f"{f.used_by} {f.use} it")
                continue
            if ctx.theory == "module":
                skip(fields.module, name, "field", field_slot,
                     "the module theory keeps every original theorem, the field's projection among them")
                continue
            if f.span is None or f.slot is None:
                skip(fields.module, name, "field", field_slot, f.reason or "the field has no source span")
                continue
            if taken_fields >= FIELDS_PER_STRUCTURE:
                skip(fields.module, name, "field", field_slot,
                     f"the structure has more than {FIELDS_PER_STRUCTURE} proposition fields")
                continue
            taken_fields += 1
            drop = Drop(kind="field", slot=f.slot, parameters=(predicate.parameter,), predicate=predicate.declaration)
            add(fields.module, name, f.field, predicate.parameter_index, drop, f.span.start.line,
                deleted_lines(ctx.lines(ctx.source_files[fields.module]), f.span), reach)
    return out
