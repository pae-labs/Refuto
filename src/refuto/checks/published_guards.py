"""Screen guarded edits against the statement and standalone readings in the pinned build.

`GuardSites.lean` reports every explicit argument of a release-local predicate returning `Prop` that a
reading reaches, with its parameter's domain, as one JSON document (`SitesOutput`). A `Nat` parameter
keeps the original guard, `if p = v then True/False else body`, with its line edit and identifiers. A
parameter of another supported domain (`release.edits.GuardDomain`) is guarded propositionally,
`p = v ∨ (body)` (accept) or `p ≠ v ∧ (body)` (reject), at a value of `GUARD_CANDIDATES` or at a literal
a reading applies the predicate to. For every domain Lean parses the predicate's source and reports the exact
span of its term body; a `Nat` guard goes in front of its start and any other wraps the span, also across
lines, and Python reads no Lean syntax for either.
The chosen value is one `GuardChoice`: the same object is the edit's literal, the premise filter's
number and the key the guard-use diagnostic looks for in an attempted assignment. With the planner
(guard_plan), a point of a reading's difference from the theorem at a binder that reaches the site is a value
too, tried before the others (`Attempt.planned`). A supplied mutable symbol and replacement (`SuppliedGuard`)
confines a reading's points to that parameter and that replacement, and the attempt records it (`Attempt.supplied`).

Each kind of edit is a `GuardGenerator`: a function of the `GuardContext` (sites, Lean's boundary slots, the
readings and the sources) that numbers its edits after those of the generators before it. `discover` runs the
generators `guard_generators.GENERATORS` lists, in order: `nat_guards` and `domain_guards` here, then the
boundary edits of `boundary_guards`, the drops of `drop_guards` and the witnesses of `witness_guards`.
"""
from __future__ import annotations

import subprocess
from collections import defaultdict
from collections.abc import Iterable, Sequence
from dataclasses import dataclass, field
from fractions import Fraction
from pathlib import Path
from typing import Literal, Protocol, Self

from pydantic import BaseModel, ConfigDict, Field, NonNegativeInt, PositiveInt, model_validator

from . import guard_text
from ..kernel import evaluate, render, targets
from ..kernel.choice import Choice
from ..kernel.lean import Lean, LeanInvocationError, reached
from ..kernel.project import module_options as module_options  # statement_separate reads it here
from ..kernel.retain import Theory
from ..release.edits import BoundaryKind, DropKind, Edit, Guard, GuardChoice, GuardDomain, GuardReplacement
from ..search import catalog

SITES: Path = Path(__file__).with_name("GuardSites.lean")
SITES_TAG: str = "refuto.guard.sites"
SCREENING_FILE: str = "screening.json"
LAYOUT_FILE: str = "layout.json"  # `Layout`: the sources and Lean options the edited chains compile with
REPLACEMENTS: tuple[GuardReplacement, ...] = ("accept", "reject")

type SiteDomain = GuardDomain | Literal["other"]
# How a parameter beyond the guard domains may be specialized (GuardSites.lean, `shapeOf`).
type Shape = Literal["type", "function", "structure", "other"]
# The values a guard beyond `Nat` may select, in order of preference; None is the empty collection.
# Negative and fractional values come first: the `Nat` guards cannot reach them.
GUARD_CANDIDATES: dict[GuardDomain, tuple[Fraction | None, ...]] = {
    "Int": (Fraction(-1), Fraction(0), Fraction(1), Fraction(2)),
    "Rat": (Fraction(-1), Fraction(1, 2), Fraction(0), Fraction(1)),
    "Real": (Fraction(-1), Fraction(1, 2), Fraction(0), Fraction(1)),
    "Finset": (None,),
    "Set": (None,),
    "List": (None,),
}
# The number types a guard selects a value of, as the catalog names their numeral tables.
NUMBER_DOMAINS: dict[targets.FixedTypeName, GuardDomain] = {"Nat": "Nat", "Int": "Int", "Rat": "Rat", "Real": "Real"}
NUMERALS: dict[GuardDomain, targets.FixedTypeName] = {"Int": "Int", "Rat": "Rat", "Real": "Real"}
# Slot names of values: an edit's identifier names the slot, never the printed term.
SLOTS: dict[Fraction, str] = {Fraction(0): "zero", Fraction(1): "one", Fraction(-1): "neg-one",
                              Fraction(2): "two", Fraction(1, 2): "half"}
# The catalog's object for an empty collection, as its generators write it (search.catalog: `_set_text`
# for sets and finite sets, the constructor `List.nil` for lists).
EMPTY: dict[GuardDomain, Choice] = {
    "Finset": Choice("(∅)", "{}"),
    "Set": Choice("(∅)", "{}"),
    "List": Choice("(List.nil)", "List.nil()"),
}


type Skip = Literal["no-statement-reading", "no-current-build", "unsupported-reference-imports",
                    "unsupported-release-layout", "unsupported-guard", "no-reachable-guard"]


class _Record(BaseModel):
    model_config = ConfigDict(extra="forbid", frozen=True)


class Position(_Record):
    line: NonNegativeInt
    column: NonNegativeInt


class DefinitionSpan(_Record):
    """Lean's declaration range (`start` at its doc comment or attributes, if any) and its name. `keyword`, the
    start of the `def`/`abbrev` keyword, appears only in records written before the body span covered `Nat`."""

    start: Position
    end: Position
    name_start: Position
    name_end: Position
    keyword: Position | None = None


class BodySpan(_Record):
    """The term body of `def`/`abbrev P (… p …) : Prop := body`, as Lean parses the source: lines from 1,
    columns in code points, `end` just after its last token."""

    start: Position
    end: Position


class NoBody(_Record):
    """Why Lean found no body span to guard: the predicate is not such a definition."""

    reason: str


class SiteLiteral(_Record):
    """A typed literal argument of a domain beyond `Nat`: a number in lowest terms, or an empty collection."""

    kind: Literal["number", "empty"]
    numerator: int | None = None
    denominator: PositiveInt | None = None

    @model_validator(mode="after")
    def _shape(self) -> Self:
        if (self.kind == "number") != (self.numerator is not None and self.denominator is not None):
            raise ValueError("a number literal has a numerator and a denominator; an empty one has neither")
        return self

    def value(self) -> Fraction | None:
        if self.numerator is None or self.denominator is None:
            return None
        return Fraction(self.numerator, self.denominator)


class Site(_Record):
    """One explicit argument of a release-local predicate, reached from `root`. A record without `domain`
    (every legacy one) is a `Nat` site; `value` is its literal, and only a `Nat` site has one."""

    root: str
    module: str
    declaration: str
    parameter: str
    parameter_index: NonNegativeInt
    ambiguous: bool
    span: DefinitionSpan | None
    binder: NonNegativeInt | None
    value: NonNegativeInt | None
    domain: SiteDomain = "Nat"
    type: str | None = None  # the parameter's type as Lean prints it; beyond `Nat` only
    element: str | None = None  # a collection's element type
    literal: SiteLiteral | None = None
    body: BodySpan | NoBody | None = None  # for a guard domain or a shape; older records have none for `Nat`
    # Beyond the guard domains: a type variable, function space or structure (`shape`); `closed` when an edit can
    # name an object of it (a type variable's sort is exactly `Type`; another type names no earlier parameter and
    # no universe variable); `structure` names a structure type.
    shape: Shape | None = None
    closed: bool | None = None
    structure: str | None = None
    # A type variable `α : Type u` (`polymorphic`), and whether the predicate's module imports `Nat.card` (`card`).
    polymorphic: bool | None = None
    card: bool | None = None


class RootBinder(_Record):
    root: str
    index: NonNegativeInt
    name: str
    domain: SiteDomain


class SourceFile(_Record):
    module: str
    path: str  # relative to the project root, the working directory of the Lean run


class SitesInput(_Record):
    """What `#refuto_guard_sites` reads: the roots, the release-local modules and their source files."""

    roots: list[str]
    modules: list[str]
    files: list[SourceFile]


type Relation = Literal["lt", "le", "gt", "ge", "eq"]


class Bound(_Record):
    """An argument of a range: a header parameter of the predicate, or an integer literal."""

    parameter: str | None = None
    number: int | None = None

    @model_validator(mode="after")
    def _one(self) -> Self:
        if (self.parameter is None) == (self.number is None):
            raise ValueError("a bound is a parameter or a number")
        return self


class EmptyRange(_Record):
    """When a range is empty: `left relation right`, or its negation when `negated`."""

    relation: Relation
    negated: bool
    left: Bound
    right: Bound


class BoundarySlot(_Record):
    """One boundary slot of a predicate's term body, as Lean reports it (`GuardSites.lean`, "Boundary slots").

    `span` is the text an edit changes: a comparison's operator (`threshold`, `sign`), the literal a cardinality
    is compared with (`cardinality`), or the range term (`range`, which an edit leaves and guards the body on).
    `parameters` are the header parameters the slot names, `shadowed` those of them the body binds again.
    `parameter` and `literal` are set when one side of a comparison is exactly a parameter and the other an
    integer literal; `literal` is a cardinality's `k`. `form` is the cardinality or range function."""

    slot: str = Field(min_length=1)
    kind: BoundaryKind
    span: BodySpan
    parameters: list[str]
    shadowed: list[str]
    relation: Relation | None = None
    parameter: str | None = None
    literal: int | None = None
    form: str | None = None
    empty: EmptyRange | None = None


class DropSlot(_Record):
    """A premise or conjunct of a predicate's term body that a drop edit deletes, as Lean reports it: `span` is
    the deleted text, with the `→` or `∧` that joins it; `parameters` the header parameters the hypothesis names."""

    slot: str = Field(min_length=1)
    kind: DropKind
    span: BodySpan
    parameters: list[str]


class BoundaryDeclaration(_Record):
    """The boundary slots and droppable hypotheses of one reached predicate, with its term body; `reason` when it
    has no such body. `unfolded_by` is the first release constant that names an equation lemma of the predicate."""

    module: str
    declaration: str
    body: BodySpan | None = None
    reason: str | None = None
    slots: list[BoundarySlot] = []
    drops: list[DropSlot] = []
    unfolded_by: str | None = None


type FieldUse = Literal["projects", "builds", "eliminates"]


class FieldSlot(_Record):
    """A proposition field of a release-local structure: the span of its own binder (`slot`, `span`), or why it
    has none (`reason`), and the first release constant that projects it, builds the structure or eliminates it."""

    field: str
    slot: str | None = None
    span: BodySpan | None = None
    reason: str | None = None
    used_by: str | None = None
    use: FieldUse | None = None


class StructureFields(_Record):
    """The proposition fields of a release-local structure that a reached predicate takes."""

    module: str
    structure: str
    fields: list[FieldSlot] = []
    reason: str | None = None


class SitesOutput(_Record):
    """The one document `#refuto_guard_sites` prints: the sites, the outer binders of each root, and the boundary
    slots of each reached predicate."""

    sites: list[Site]
    binders: list[RootBinder]
    boundaries: list[BoundaryDeclaration] = []
    structures: list[StructureFields] = []


class Reach(_Record):
    """A source-level route to the guard; unknown premises may still prevent a candidate."""

    binders: list[str]
    literal: bool


class Attempt(_Record):
    id: str
    module: str
    file: str
    line: int
    sed: str
    guard: Guard
    parameter_index: NonNegativeInt
    readings: dict[str, Reach]  # reading target id -> occurrences that reach the guard
    planned: bool = False  # the value is a point of the planner (guard_plan); False in older records
    supplied: bool = False  # the parameter and replacement were supplied for the point (SuppliedGuard), not chosen

    def edit(self) -> Edit:
        return Edit(self.id, "guarded", "-", self.sed, self.guard.declaration, self.guard)


class Unguarded(_Record):
    """A reachable parameter beyond `Nat` that gave no edit, and why."""

    module: str
    declaration: str
    parameter: str
    parameter_index: NonNegativeInt
    domain: GuardDomain
    reason: str


class SkippedSlot(_Record):
    """A reachable boundary slot, droppable hypothesis or field, or specializable parameter that gave no edit, and
    why. A specialization's slot is `l<body line>p<parameter index>`."""

    module: str
    declaration: str
    kind: BoundaryKind | DropKind | Literal["witness"]
    slot: str
    reason: str


class Screening(_Record):
    """What screening found: the guard-domain sites, the boundary slots of each reached predicate, the proposed
    edits, and the reachable parameters (`unguarded`) and boundary slots (`skipped`) that gave none."""

    status: Literal["eligible"] | Skip
    detail: str
    sites: list[Site] = []
    attempts: list[Attempt] = []
    unguarded: list[Unguarded] = []
    boundaries: list[BoundaryDeclaration] = []
    skipped: list[SkippedSlot] = []
    structures: list[StructureFields] = []

    def save(self, out: Path) -> Screening:
        (out / SCREENING_FILE).write_text(self.model_dump_json(indent=2) + "\n")
        return self


class Layout(_Record):
    source_files: dict[str, str]
    lean_options: dict[str, tuple[str, ...]]


def source_files(root: Path, roots: list[Path], modules: list[str]) -> tuple[dict[str, str], list[str]]:
    """Map compiled module names to unambiguous project-local sources in Lake's search roots."""
    resolved: dict[str, str] = {}
    unsupported: list[str] = []
    for module in modules:
        rel = module.replace(".", "/") + ".lean"
        paths = {p.resolve() for d in roots if (p := d / rel).is_file()}
        if len(paths) != 1 or not (path := next(iter(paths))).is_relative_to(root):
            unsupported.append(module)
        else:
            resolved[module] = path.relative_to(root).as_posix()
    return resolved, unsupported


def lean_string(text: str) -> str:
    """A Lean string literal with the content `text`."""
    escaped = text.replace("\\", "\\\\").replace('"', '\\"').replace("\n", "\\n").replace("\t", "\\t")
    return f'"{escaped}"'


def sites_command(roots: list[str], modules: list[str], files: dict[str, str]) -> str:
    query = SitesInput(roots=roots, modules=modules,
                       files=[SourceFile(module=m, path=p) for m, p in files.items() if m in modules])
    return f"#refuto_guard_sites {lean_string(query.model_dump_json())}\n"


def parse_sites(output: str) -> SitesOutput:
    """The one document of the sites pass."""
    docs = [payload for line in output.splitlines()
            if (parts := line.partition("\t"))[0] == SITES_TAG and (payload := parts[2])]
    if len(docs) != 1:
        raise LeanInvocationError(f"expected one guard-sites document, got {len(docs)}")
    return SitesOutput.model_validate_json(docs[0])


def _screen_input(ts: targets.TargetSet, lean: Lean, job: Path, theorem: str, modules: list[str],
                  files: dict[str, str]
                  ) -> tuple[list[Site], SitesOutput, dict[str, targets.Signature]]:
    """Every reached explicit argument (also of no guard domain), Lean's document and the signatures."""
    roots = [theorem, *(t.const for t in ts.targets)]
    text = (render.render_signatures(ts, [m.term for m in catalog.CATALOG.pool]) + "\n" + SITES.read_text() + "\n"
            + sites_command(roots, modules, files)
            + '#eval IO.println "refuto.guard.sites.end"\n')
    result = lean.run(job, text)
    log = job / "lean.log"
    if not reached(result, "refuto.guard.sites.end\n", log) or result.returncode != 0:
        raise LeanInvocationError(f"guard discovery did not complete; see {log}")
    sigs = targets.parse_signatures(result.output)
    if targets.reference_broken(sigs, ts, result.output):
        raise ValueError(f"{ts.name}: a selected reading did not elaborate against the solution; see {log}")
    doc = parse_sites(result.output)
    sites: dict[tuple[str, str, str, int, int | None, int | None, SiteLiteral | None], Site] = {}
    for site in doc.sites:
        key = (site.root, site.module, site.declaration, site.parameter_index, site.binder, site.value, site.literal)
        sites[key] = site
    return list(sites.values()), doc, sigs


def binder_domain(spec: targets.BinderType | None) -> GuardDomain | None:
    """The guard domain of a binder the catalog fills, by its type."""
    match spec:
        case targets.FixedType(name=name):
            return NUMBER_DOMAINS.get(name)
        case targets.FinsetType():
            return "Finset"
        case targets.SetType():
            return "Set"
        case targets.InductiveType(name="List"):
            return "List"
    return None


def sampled_binders(sig: targets.Signature, domain: GuardDomain | None) -> set[int]:
    """Free binders of a domain (of any, with None) filled by the catalog, excluding ones a premise solves to a
    term."""
    solved = {b.solves.index for b in sig.binders if b.solves is not None}
    return {i for i, choice in evaluate.objects(sig, catalog.first_assignment(sig)).items()
            if (domain is None or binder_domain(sig.binders[i].type_spec) == domain) and i not in solved
            and choice is not catalog.PROVE}


def _sampled_nat(sig: targets.Signature) -> set[int]:
    """Free Nat binders filled by the catalog, excluding ones a premise solves to a term."""
    return sampled_binders(sig, "Nat")


type Planned = dict[str, dict[int, list[Fraction]]]  # reading constant -> binder index -> points (guard_plan)


class SuppliedGuard(_Record):
    """A user-supplied mutable symbol and replacement: guarded edits at the planner's points of a reading use only
    this parameter of this release-local predicate, with this replacement."""

    declaration: str
    parameter: str
    replacement: GuardReplacement


type SuppliedGuards = dict[str, SuppliedGuard]  # reading constant -> its supplied guard


def _here(planned: Planned | None, guards: SuppliedGuards | None, declaration: str, parameter: str
          ) -> tuple[Planned, tuple[GuardReplacement, ...] | None]:
    """The points that may guard this parameter, and the replacements a supplied guard here allows them (None:
    no supplied guard is here, so both)."""
    supplied = guards or {}
    here = {root: values for root, values in (planned or {}).items()
            if root not in supplied or (supplied[root].declaration, supplied[root].parameter) == (declaration, parameter)}
    chosen = {supplied[root].replacement for root in here if root in supplied}
    return here, tuple(r for r in REPLACEMENTS if r in chosen) if chosen else None


def _points(planned: Planned, root: str, binders: set[int]) -> list[Fraction]:
    """The planner's points at the binders of `root` that reach a site, in the plan's order."""
    out: list[Fraction] = []
    for i in sorted(binders):
        out.extend(v for v in planned.get(root, {}).get(i, []) if v not in out)
    return out


def _reachable(sites: list[Site], readings: dict[str, str], sigs: dict[str, targets.Signature],
               sampled: dict[str, set[int]], planned: Planned | None = None) -> dict[int, dict[str, Reach]]:
    by_value: dict[int, dict[str, Reach]] = {}
    literals: dict[str, set[int]] = defaultdict(set)
    variables: dict[str, set[int]] = defaultdict(set)
    for site in sites:
        if site.root not in readings:
            continue
        if site.value is not None:
            literals[site.root].add(site.value)
        if site.binder is not None and site.binder in sampled[site.root]:
            variables[site.root].add(site.binder)
    for root in sorted(literals.keys() | variables.keys()):
        fixed = literals[root]
        sig = sigs[root]
        points = {int(v) for v in _points(planned or {}, root, variables[root]) if v.denominator == 1 and v >= 0}
        for value in sorted(fixed | (set(guard_text.GUARD_VALUES) | points if variables[root] else set())):
            choice = Choice(term="", key="", value=value, number=(value, 1))
            binders = sorted({sig.binders[i].name for i in variables[root]
                              if evaluate.false_hypothesis(sig, {i: choice}, lambda _: None) is None})
            literal = value in fixed and evaluate.false_hypothesis(sig, {}, lambda _: None) is None
            if literal or binders:
                by_value.setdefault(value, {})[readings[root]] = Reach(binders=binders, literal=literal)
    return by_value


def slot(value: Fraction | None) -> str:
    """The name of a value in an edit's identifier, independent of how Lean prints it."""
    if value is None:
        return "empty"
    if value in SLOTS:
        return SLOTS[value]
    sign = "neg-" if value < 0 else ""
    over = f"-over-{value.denominator}" if value.denominator != 1 else ""
    return f"{sign}{abs(value.numerator)}{over}"


def guard_choice(domain: GuardDomain, value: Fraction | None) -> tuple[GuardChoice, Choice] | None:
    """The catalog's object for a value of a domain beyond `Nat`, and its record; None if it has none."""
    if domain == "Nat":
        raise ValueError("a Nat guard records its value, not a choice")
    if value is None:
        empty = EMPTY.get(domain)
        if empty is None:
            return None
        term = "[]" if domain == "List" else "∅"
        return GuardChoice(domain=domain, slot="empty", term=term, key=empty.key, number=None), empty
    return number_choice(domain, value) if domain in NUMERALS else None


def number_choice(domain: GuardDomain, value: Fraction) -> tuple[GuardChoice, Choice] | None:
    """The catalog's numeral for a value of a number domain, `Nat` included, and its record; None if the domain
    has no such element or is no number domain."""
    table = NUMERALS.get(domain, "Nat" if domain == "Nat" else None)
    if table is None:
        return None
    numeral = catalog.CATALOG.numbers_of(table).numeral(value)
    if numeral is None:
        return None
    term = str(value.numerator) if value.denominator == 1 else f"{value.numerator}/{value.denominator}"
    return GuardChoice(domain=domain, slot=slot(value), term=term, key=numeral.key, number=numeral.number), numeral


def _reachable_choices(domain: GuardDomain, sites: list[Site], readings: dict[str, str],
                       sigs: dict[str, targets.Signature], sampled: dict[str, set[int]],
                       planned: Planned | None = None) -> dict[Fraction | None, tuple[GuardChoice, dict[str, Reach]]]:
    """`_reachable` beyond `Nat`: per value, the readings whose literal or sampled binder reaches the site,
    filtered by the premises at the value's catalog object."""
    out: dict[Fraction | None, tuple[GuardChoice, dict[str, Reach]]] = {}
    literals: dict[str, list[Fraction | None]] = defaultdict(list)
    variables: dict[str, set[int]] = defaultdict(set)
    for site in sites:
        if site.root not in readings:
            continue
        if site.literal is not None and (v := site.literal.value()) not in literals[site.root]:
            literals[site.root].append(v)
        if site.binder is not None and site.binder in sampled[site.root]:
            variables[site.root].add(site.binder)
    for root in sorted(literals.keys() | variables.keys()):
        fixed = literals[root]
        sig = sigs[root]
        points = _points(planned or {}, root, variables[root])
        values = [*fixed, *(v for v in [*points, *GUARD_CANDIDATES[domain]] if variables[root] and v not in fixed)]
        values = list(dict.fromkeys(values))
        for value in values:
            made = guard_choice(domain, value)
            if made is None:
                continue
            record, choice = made
            binders = sorted({sig.binders[i].name for i in variables[root]
                              if evaluate.false_hypothesis(sig, {i: choice}, lambda _: None) is None})
            literal = value in fixed and evaluate.false_hypothesis(sig, {}, lambda _: None) is None
            if literal or binders:
                out.setdefault(value, (record, {}))[1][readings[root]] = Reach(binders=binders, literal=literal)
    return out


def body_start(lines: list[str], body: BodySpan) -> tuple[int, int]:
    """Where a `Nat` guard goes: the start of Lean's body span, as a row from 0 and a column."""
    row, col = body.start.line - 1, body.start.column
    if not 0 <= row < len(lines) or col >= len(lines[row]):
        raise ValueError(f"body span {body} is outside the source")
    return row, col


def _rows(lines: list[str], span: BodySpan) -> tuple[tuple[int, int], tuple[int, int]]:
    """A span's start and end as rows from 0 and columns, checked against the source."""
    (sr, sc), (er, ec) = (span.start.line - 1, span.start.column), (span.end.line - 1, span.end.column)
    if not (0 <= sr <= er < len(lines)) or sc > len(lines[sr]) or ec > len(lines[er]) or (sr == er and sc >= ec):
        raise ValueError(f"span {span} is outside the source")
    return (sr, sc), (er, ec)


def guarded_lines(lines: list[str], body: BodySpan, parameter: str, term: str, accept: bool) -> dict[int, str]:
    """The lines (from 0) that wrap Lean's body span in the propositional guard, and their new text."""
    return wrapped_lines(lines, body, f"{parameter} = {term} ∨ (" if accept else f"{parameter} ≠ {term} ∧ (")


def wrapped_lines(lines: list[str], body: BodySpan, prefix: str) -> dict[int, str]:
    """The lines (from 0) that put `prefix` in front of Lean's body span and `)` after it, and their new text."""
    (sr, sc), (er, ec) = _rows(lines, body)
    if sr == er:
        line = lines[sr]
        return {sr: f"{line[:sc]}{prefix}{line[sc:ec]}){line[ec:]}"}
    return {sr: f"{lines[sr][:sc]}{prefix}{lines[sr][sc:]}", er: f"{lines[er][:ec]}){lines[er][ec:]}"}


def replaced_lines(lines: list[str], span: BodySpan, text: str) -> dict[int, str]:
    """The line (from 0) that replaces a one-line span of the source (a token Lean reports) by `text`."""
    (sr, sc), (er, ec) = _rows(lines, span)
    if sr != er:
        raise ValueError(f"span {span} covers more than one line")
    return {sr: f"{lines[sr][:sc]}{text}{lines[sr][ec:]}"}


def deleted_lines(lines: list[str], span: BodySpan) -> dict[int, str]:
    """The lines (from 0) that delete Lean's span from the source, and their new text. A span over several lines
    leaves the lines between blank and the rest of its last line at its column, so every line keeps its number and
    every later token its column."""
    (sr, sc), (er, ec) = _rows(lines, span)
    if sr == er:
        return {sr: f"{lines[sr][:sc]}{lines[sr][ec:]}"}
    return {sr: lines[sr][:sc], **{row: "" for row in range(sr + 1, er)}, er: f"{' ' * ec}{lines[er][ec:]}"}


def line_program(path: Path, lines: list[str], changed: dict[int, str]) -> str | None:
    """A sed program that replaces whole lines by number, if sed changes exactly those lines."""
    program = "\n".join(f"{row + 1}c\\\n{text.replace(chr(92), chr(92) * 2)}" for row, text in sorted(changed.items()))
    result = subprocess.run(["sed", "--sandbox", "-e", program, str(path)], capture_output=True, text=True,
                            encoding="utf-8")
    if result.returncode != 0:
        raise RuntimeError(f"guard sed failed for {path} (exit {result.returncode}): {result.stderr.strip()}")
    expected = [changed.get(i, line) for i, line in enumerate(lines)]
    return program if result.stdout.split("\n") == expected else None


@dataclass
class GuardContext:
    """What every guard generator reads: the reached sites (`other` domain included), Lean's boundary slots, the
    selected readings (`const` -> target id) with their signatures, and the release's source lines."""

    theorem: str
    sites: list[Site]
    boundaries: list[BoundaryDeclaration]
    readings: dict[str, str]
    sigs: dict[str, targets.Signature]
    source_files: dict[str, str]  # module -> path relative to `root`
    root: Path
    planned: Planned | None = None  # the planner's points (guard_plan), tried first
    guards: SuppliedGuards | None = None  # the supplied guards that confine a reading's points
    structures: list[StructureFields] = field(default_factory=list)  # proposition fields of reached structures
    theory: Theory = "module"  # the retained theory the edits are checked under (kernel/retain.py)
    _lines: dict[str, list[str]] = field(default_factory=dict)

    def lines(self, file: str) -> list[str]:
        """The lines of a source file, read once."""
        if file not in self._lines:
            self._lines[file] = (self.root / file).read_text().split("\n")
        return self._lines[file]

    def program(self, file: str, changed: dict[int, str]) -> str | None:
        """`line_program` on a source file."""
        return line_program(self.root / file, self.lines(file), changed)

    def first(self, declarations: Iterable[str]) -> list[str]:
        """Declarations ordered as edits are numbered: those the published theorem reaches first, then by name."""
        on_theorem = {s.declaration for s in self.sites if s.root == self.theorem}
        return sorted(declarations, key=lambda d: (d not in on_theorem, d))


@dataclass
class Generated:
    """A generator's edits, whether any site or slot was reachable, and what was reachable but gave no edit."""

    attempts: list[Attempt] = field(default_factory=list)
    reachable: bool = False
    unguarded: list[Unguarded] = field(default_factory=list)
    skipped: list[SkippedSlot] = field(default_factory=list)


class GuardGenerator(Protocol):
    """One kind of guarded or semantic edit. `start` is the number of edits before it: it numbers its own after
    them, so that adding a generator at the end changes no earlier identifier."""

    def __call__(self, ctx: GuardContext, start: int) -> Generated: ...


def by_parameter(sites: Iterable[Site]) -> dict[tuple[str, str, int], list[Site]]:
    """Sites by the parameter they reach: module, declaration and parameter index."""
    out: dict[tuple[str, str, int], list[Site]] = defaultdict(list)
    for site in sites:
        out[site.module, site.declaration, site.parameter_index].append(site)
    return out


def ordered_parameters(ctx: GuardContext, groups: dict[tuple[str, str, int], list[Site]]
                       ) -> list[tuple[tuple[str, str, int], list[Site]]]:
    """Parameters in the order their edits are numbered: those the published theorem reaches first."""
    return sorted(groups.items(), key=lambda item: (not any(s.root == ctx.theorem for s in item[1]), item[0]))


def nat_guards(ctx: GuardContext, start: int) -> Generated:
    """`if p = v then True/False else body`, in front of the body's start, at a `Nat` parameter."""
    sampled = {root: _sampled_nat(ctx.sigs[root]) for root in ctx.readings}
    out = Generated()
    for (module, declaration, index), uses in ordered_parameters(ctx, by_parameter(s for s in ctx.sites if s.domain == "Nat")):
        here, supplied = _here(ctx.planned, ctx.guards, declaration, uses[0].parameter)
        values = _reachable(uses, ctx.readings, ctx.sigs, sampled, here)
        points = _planned_values(here, uses, ctx.readings, sampled)
        if not values:
            continue
        out.reachable = True
        site = uses[0]
        parameter, body = site.parameter, site.body
        if site.ambiguous or not targets.nameable(parameter) or not isinstance(body, BodySpan):
            continue
        file = ctx.source_files[module]
        lines = ctx.lines(file)
        row, col = body_start(lines, body)
        used = {s.value for s in uses if s.root == ctx.theorem}
        preferred = sorted(values, key=lambda v: (Fraction(v) not in points,
                                                  not any(r.literal for r in values[v].values()), v in used, v))
        for value in preferred[:guard_text.GUARDS_PER_PARAMETER]:
            fixed = supplied is not None and Fraction(value) in points
            for replacement in supplied if fixed and supplied is not None else REPLACEMENTS:
                program = guard_text.guard_program(ctx.root / file, lines, row, col, parameter, value,
                                                   replacement == "accept")
                if program is not None:
                    n = start + len(out.attempts) + 1
                    out.attempts.append(Attempt(
                        id=f"q{n:03d}-guard-l{row + 1}-{replacement}-{value}", module=module, file=file,
                        line=row + 1, sed=program,
                        guard=Guard(declaration=declaration, parameter=parameter, value=value,
                                    replacement=replacement),
                        parameter_index=index, readings=values[value], planned=Fraction(value) in points,
                        supplied=fixed))
    return out


def domain_guards(ctx: GuardContext, start: int) -> Generated:
    """`p = v ∨ (body)` / `p ≠ v ∧ (body)` at a parameter of a domain beyond `Nat`, at a `GUARD_CANDIDATES`
    value or a literal a reading applies the predicate to."""
    sampled: dict[GuardDomain, dict[str, set[int]]] = {}
    out = Generated()
    beyond = (s for s in ctx.sites if s.domain != "Nat" and s.domain != "other")
    for (module, declaration, index), uses in ordered_parameters(ctx, by_parameter(beyond)):
        site = uses[0]
        domain = site.domain
        if domain == "Nat" or domain == "other":
            raise ValueError(f"{declaration}: not a guard domain beyond Nat: {domain}")
        if domain not in sampled:
            sampled[domain] = {root: sampled_binders(ctx.sigs[root], domain) for root in ctx.readings}
        here, supplied = _here(ctx.planned, ctx.guards, declaration, site.parameter)
        values = _reachable_choices(domain, uses, ctx.readings, ctx.sigs, sampled[domain], here)
        points = _planned_values(here, uses, ctx.readings, sampled[domain])
        if not values:
            continue
        out.reachable = True

        def skip(reason: str) -> None:
            out.unguarded.append(Unguarded(module=module, declaration=declaration, parameter=site.parameter,
                                           parameter_index=index, domain=domain, reason=reason))

        body = site.body
        if site.ambiguous or not targets.nameable(site.parameter):
            skip("the parameter has no unique source name")
            continue
        if not isinstance(body, BodySpan):
            skip(body.reason if body is not None else "no body span")
            continue
        file = ctx.source_files[module]
        lines = ctx.lines(file)
        used = {s.literal.value() for s in uses if s.root == ctx.theorem and s.literal is not None}
        order = list(GUARD_CANDIDATES[domain])
        preferred = sorted(values, key=lambda v: (v not in points, not any(r.literal for r in values[v][1].values()),
                                                  v in used, order.index(v) if v in order else len(order)))
        for value in preferred[:guard_text.GUARDS_PER_PARAMETER]:
            record, reach = values[value]
            fixed = supplied is not None and value in points
            for replacement in supplied if fixed and supplied is not None else REPLACEMENTS:
                changed = guarded_lines(lines, body, site.parameter, record.term, replacement == "accept")
                program = ctx.program(file, changed)
                if program is None:
                    skip(f"the line edit for {record.slot} does not reproduce the guarded body")
                    continue
                n = start + len(out.attempts) + 1
                out.attempts.append(Attempt(
                    id=f"q{n:03d}-guard-l{body.start.line}-{replacement}-{domain.lower()}-{record.slot}",
                    module=module, file=file, line=body.start.line, sed=program,
                    guard=Guard(declaration=declaration, parameter=site.parameter, value=None,
                                replacement=replacement, choice=record),
                    parameter_index=index, readings=reach, planned=value in points, supplied=fixed))
    return out


def _planned_values(planned: Planned | None, uses: list[Site], readings: dict[str, str],
                    sampled: dict[str, set[int]]) -> set[Fraction | None]:
    """The planner's points at the sampled binders that reach these sites."""
    return {v for s in uses if s.root in readings and s.binder is not None and s.binder in sampled[s.root]
            for v in _points(planned or {}, s.root, {s.binder})}


def discover(ts: targets.TargetSet, lean: Lean, job: Path, theorem: str, modules: list[str],
             source_files: dict[str, str], generators: Sequence[GuardGenerator],
             planned: Planned | None = None, guards: SuppliedGuards | None = None,
             theory: Theory = "module") -> Screening:
    """Screen the reached predicates with each generator in turn (`guard_generators.GENERATORS`); `planned` adds
    the planner's points (guard_plan) to the value guards, and `guards` confines a reading's points to its
    supplied parameter and replacement. `theory` is the retained theory the edits are checked under."""
    sites, doc, sigs = _screen_input(ts, lean, job, theorem, modules, source_files)
    ctx = GuardContext(theorem=theorem, sites=sites, boundaries=doc.boundaries,
                       readings={t.const: t.id for t in ts.targets}, sigs=sigs, source_files=source_files,
                       root=lean.up.host_dir, planned=planned, guards=guards, structures=doc.structures,
                       theory=theory)
    attempts: list[Attempt] = []
    unguarded: list[Unguarded] = []
    skipped: list[SkippedSlot] = []
    reachable = False
    for generate in generators:
        made = generate(ctx, len(attempts))
        attempts.extend(made.attempts)
        unguarded.extend(made.unguarded)
        skipped.extend(made.skipped)
        reachable = reachable or made.reachable
    guard_sites = [s for s in sites if s.domain != "other"]
    beyond = any(s.domain != "Nat" for s in guard_sites)
    status: Literal["eligible"] | Skip
    if attempts:
        status, detail = "eligible", "guard sites are structurally reachable; known impossible premises were excluded"
    elif guard_sites and not reachable:
        status = "no-reachable-guard"
        detail = ("no literal or directly sampled binder of a guard domain remains after filtering proven-impossible"
                  " values" if beyond else
                  "no literal or directly sampled Nat binder remains after filtering proven-impossible values")
    elif not beyond:
        status = "unsupported-guard"
        detail = "no release-local predicate has a supported explicit Nat argument and editable term body"
    else:
        status = "unsupported-guard"
        detail = "no release-local predicate has a supported explicit argument and editable term body"
    return Screening(status=status, detail=detail, sites=guard_sites, attempts=attempts, unguarded=unguarded,
                     boundaries=doc.boundaries, skipped=skipped, structures=doc.structures)
