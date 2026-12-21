"""The objects the search passes for the binders of a statement: generators derived from the binder types.

Lean reports each binder type as structured data (Signature.lean): a number
type, `Fin n`, a set, a finite set or a graph on an element type, polynomials
over a coefficient type, a function from a domain to a codomain, or an inductive
type by its constructors and fields. A generator for the binder follows that
structure: the generator of `Set α` is made from the generator of `α`, the
generator of a structure from those of its fields, and so on. A proof field of a structure
goes to the prove chain, as a hypothesis does; a structure with forms valid
for every argument (`Structures`: subobjects as closures, a few morphisms) is
passed those first, or only those. The base cases are the number
types, `Fin n`, `Prop`, and the table of closed types passed for a type
variable.

Every generator lists its objects by size (`Generator.layer`), and
`assignments` enumerates the assignments of a statement's binders in order of
total size. A layer is finite, so the enumeration states how far it went: every
assignment up to some size was produced. When no generator has an object larger
than what is left, the enumeration is exhausted.

The whole catalog is one value, `CATALOG`, and the generators read nothing
else. Each part of it is a frozen model (`Part`): its fields are the tables
and parameters its objects depend on. `version()` hashes the fields, the
examples each part renders, and the first layers of the generators derived for
the probe's binder types, so it changes with any term, table, cost or
derivation, and does not change when this module is moved, reformatted or
imported under another name.
"""
from __future__ import annotations

import dataclasses
import hashlib
import json
import random
from collections.abc import Callable, Iterable, Iterator, Mapping, Sequence
from dataclasses import dataclass
from functools import cached_property
from itertools import islice, product
from fractions import Fraction
from math import gcd
from string import Formatter
from typing import Literal, Protocol, Self, get_args

from pydantic import BaseModel, ConfigDict, PositiveInt, model_validator

from ..kernel.choice import PROVE, PROVE_HOLE, Choice
from ..kernel.evaluate import Count, truth_of, value_of
from ..kernel.targets import (
    ArrowType, Binder, BinderType, BoundType, ClassType, Constructor, ConstructorField, FinsetType, FinSize, FinType,
    FixedType, CardTerm, CastTerm, Connective, FixedTypeName, FormulaSpec, GraphType, InductiveParam, InductiveType,
    LiteralSize, LitTerm, NumberFormula, OpaqueTerm, OpTerm, PolynomialType, RelFormula, SelfType, SetType, Signature,
    Solves, SortType, TermSpec, UnknownType, ValTerm, VarTerm, ZModType, references,
)


class _Part(BaseModel):
    model_config = ConfigDict(frozen=True, extra="forbid")


class Probe(_Part):
    """Where `version()` draws the examples of the parts and of the derivations."""

    sizes: tuple[int, ...]  # sizes `n` of `Fin n`
    layers: int  # the layers 0 .. layers - 1 of each generator are hashed
    types: tuple[BinderType, ...]  # binder types whose derived generators are hashed
    signatures: tuple[Signature, ...]  # signatures whose first `layers` assignments are hashed (solved binders)


class Part(Protocol):
    """A part of the catalog. Everything its objects depend on is a field, so `version()` hashes it."""

    def examples(self, probe: Probe) -> tuple[Choice, ...]:
        """Choices this part makes, the same on every call: `version()` hashes them."""
        ...


def _element(term: str, size: int) -> Choice:
    """An element of a type chosen earlier, passed as the catalog lists it."""
    return Choice(term, term, size=size)


class PoolType(_Part):
    """A closed type passed for a type variable, and its elements.

    Which members fit a type variable is not listed here: Lean's instance search decides it
    for each statement (`#fuzz_pool`, Signature.lean). A finite member lists its elements,
    or is the product of two members whose elements it pairs; an infinite number type takes
    its elements from the generator of `numbers`. Its size is the rank of its cardinality
    in the pool."""

    term: str
    cardinality: int | None  # None: infinite
    elements: tuple[str, ...]
    numbers: FixedTypeName | None

    @model_validator(mode="after")
    def _lists_every_element(self) -> Self:
        """A finite member lists each of its elements once; an infinite one takes them from `numbers`.

        Distinct texts need not be distinct elements: Lean decides that (tests/search/test_catalog.py)."""
        if (self.cardinality is None) != (self.numbers is not None):
            raise ValueError(f"{self.term}: an infinite member takes its elements from a numeral table, a finite one"
                             " lists them")
        if len(self.elements) != (self.cardinality or 0) or len(set(self.elements)) != len(self.elements):
            raise ValueError(f"{self.term}: lists {len(set(self.elements))} distinct elements of"
                             f" {self.cardinality or 0}")
        return self

    def examples(self, probe: Probe) -> tuple[Choice, ...]:
        return (Choice(self.term, self.term, self.elements), *(_element(e, i) for i, e in enumerate(self.elements)))


type NumberKind = Literal["natural", "integer", "rational", "gaussian"]


def _integer_of_size(size: int) -> int:
    """The integer of a size: sizes 0, 1, 2, 3, 4, … are 0, 1, -1, 2, -2, …"""
    return (size + 1) // 2 if size % 2 else -(size // 2)


class Numbers(_Part):
    """Every numeral of a number type, by size; `text` is how Lean writes the type.

    ℕ passes n at size n, ℤ z at size 0, 1, 2, … for 0, 1, -1, 2, -2, …; ℚ and ℝ every
    fraction p/q in lowest terms, at the size of p plus `denominator_cost` per unit of q
    above 1; ℂ the numbers a + b·i with a and b such fractions, `imaginary_cost` more
    when b is not 0."""

    name: FixedTypeName
    text: str
    kind: NumberKind
    denominator_cost: int
    imaginary_cost: int

    def _fraction(self, p: int, q: int) -> tuple[str, str]:
        return (str(p), str(p)) if q == 1 else (f"{p}/{q}", f"{p}/{q}")

    def _fractions(self, size: int) -> Iterator[tuple[int, int]]:
        cost = max(self.denominator_cost, 1)
        for q in range(1, size // cost + 2):
            rest = size - self.denominator_cost * (q - 1)
            if rest < 0:
                break
            p = _integer_of_size(rest)
            if gcd(p, q) == 1:
                yield p, q

    def _choice(self, term: str, key: str, size: int, value: int | None,
                number: tuple[int, int] | None) -> Choice:
        return Choice(f"({term} : {self.text})", f"{key}:{self.text}", value=value, number=number, size=size)

    def numeral(self, number: Fraction) -> Choice | None:
        """The numeral of a number, as `layer` writes it but of size 0; None if the type has no such element."""
        p, q = number.numerator, number.denominator
        match self.kind:
            case "natural" if q == 1 and p >= 0:
                return self._choice(str(p), str(p), 0, p, (p, 1))
            case "integer" if q == 1:
                return self._choice(str(p), str(p), 0, None, (p, 1))
            case "rational":
                return self._choice(*self._fraction(p, q), 0, None, (p, q))
        return None

    def layer(self, size: int) -> tuple[Choice, ...]:
        match self.kind:
            case "natural":
                return (self._choice(str(size), str(size), size, size, (size, 1)),)
            case "integer":
                z = _integer_of_size(size)
                return (self._choice(str(z), str(z), size, None, (z, 1)),)
            case "rational":
                return tuple(self._choice(*self._fraction(p, q), size, None, (p, q)) for p, q in self._fractions(size))
            case "gaussian":
                out: list[Choice] = []
                for real in range(size + 1):
                    imaginary = size - real - self.imaginary_cost
                    for a, qa in self._fractions(real):
                        ta, ka = self._fraction(a, qa)
                        if real == size:
                            out.append(self._choice(ta, ka, size, None, None))
                        if imaginary < 0:
                            continue
                        for b, qb in self._fractions(imaginary):
                            if b == 0:
                                continue
                            tb, kb = self._fraction(abs(b), qb)
                            unit = "Complex.I" if (abs(b), qb) == (1, 1) else f"{tb} * Complex.I"
                            sign = "-" if b < 0 else ""
                            term = f"{sign}{unit}" if a == 0 else f"{ta} {'-' if b < 0 else '+'} {unit}"
                            out.append(self._choice(term, f"{ka}{'-' if b < 0 else '+'}{kb}i", size, None, None))
                return tuple(out)

    def examples(self, probe: Probe) -> tuple[Choice, ...]:
        return tuple(c for s in range(probe.layers) for c in self.layer(s))


class FinElements(_Part):
    """Every element of `Fin n`; element i has size i."""

    kind: Literal["fin"]

    def choices(self, n: int) -> tuple[Choice, ...]:
        return tuple(Choice(f"({i} : Fin {n})", f"{i}:Fin {n}", size=i) for i in range(n))

    def examples(self, probe: Probe) -> tuple[Choice, ...]:
        return tuple(c for n in probe.sizes for c in self.choices(n))


class Polynomials(_Part):
    """Lists of coefficients in ascending exponent order, without trailing zeros."""

    kind: Literal["polynomials"]
    coefficient_cost: PositiveInt

    def examples(self, probe: Probe) -> tuple[Choice, ...]:
        return ()


class Topologies(_Part):
    """The inferred topology and the two extremes of Mathlib's `TopologicalSpace` lattice."""

    kind: Literal["topologies"]
    class_name: str
    alternatives: tuple[str, ...]
    alternative_cost: PositiveInt

    def choices(self) -> tuple[Choice, ...]:
        return (Choice("inferInstance", "inferInstance"),
                *(Choice(t, t, size=self.alternative_cost) for t in self.alternatives))

    def examples(self, probe: Probe) -> tuple[Choice, ...]:
        return self.choices()


class Propositions(_Part):
    """The propositions passed for a binder of type `Prop`; the i-th has size i."""

    kind: Literal["propositions"]
    terms: tuple[str, ...]

    def choices(self) -> tuple[Choice, ...]:
        return tuple(Choice(f"({t})", f"{t}:Prop", size=i) for i, t in enumerate(self.terms))

    def examples(self, probe: Probe) -> tuple[Choice, ...]:
        return self.choices()


class Subsets(_Part):
    """Finite subsets of the objects of a generator: of a `Set`, a `Finset`, the tuples a predicate
    holds of, the edges of a graph. A subset's size is the sum of its members' sizes plus
    `member_cost` per member."""

    kind: Literal["subsets"]
    member_cost: int

    def examples(self, probe: Probe) -> tuple[Choice, ...]:
        return ()


class Tables(_Part):
    """Functions on a finite domain of at most `domain_limit` objects, by their value at each;
    the size of a function is the sum of the sizes of its values."""

    kind: Literal["tables"]
    domain_limit: int
    empty_term: str

    def examples(self, probe: Probe) -> tuple[Choice, ...]:
        return ()


class Exceptions(_Part):
    """Functions on a larger domain that are constant but at finitely many points: the size of the
    constant plus, per exception, `exception_cost` and the sizes of the point and of the value."""

    kind: Literal["exceptions"]
    exception_cost: int

    def examples(self, probe: Probe) -> tuple[Choice, ...]:
        return ()


type Operation = Literal["+", "-", "*", "/", "neg", "pow"]


class Expressions(_Part):
    """Closed-form functions between number types: the terms built from the variables, the numerals of
    the codomain and `operations` (`pow` raises to a variable of type ℕ, `neg` is not on ℕ). A
    variable costs `variable_cost`, a numeral `constant_cost` plus its size, an operation
    `operation_cost` plus the sizes of its operands."""

    kind: Literal["expressions"]
    variable_cost: int
    constant_cost: int
    operation_cost: int
    operations: tuple[Operation, ...]

    def examples(self, probe: Probe) -> tuple[Choice, ...]:
        return ()


class Constructors(_Part):
    """Objects of an inductive type, one constructor applied to objects of its fields. The size is the
    sum of the fields' sizes, plus `constructor_cost` when the type has several constructors or the
    constructor is recursive (then at least 1, so that every layer is finite)."""

    kind: Literal["constructors"]
    constructor_cost: int

    def examples(self, probe: Probe) -> tuple[Choice, ...]:
        return ()


type FormArgKind = Literal["element", "subset"]


class FormArg(_Part):
    """An argument of a form: an object of a parameter of the structure, or a finite set of them."""

    param: str  # the parameter's name, as the structure names it (InductiveType.params)
    kind: FormArgKind


class Form(_Part):
    """A constructor of a structure whose result is an object of it for every argument.

    `template` is the Lean term, with `{0}`, `{1}`, … for the arguments. The form applies when
    the parameters of each pair in `same` are one type, and those of each pair in `differ` are
    two types known to differ, in the candidate. `complete`: on a finite carrier, its objects
    are every object of the structure."""

    template: str
    args: tuple[FormArg, ...]
    same: tuple[tuple[str, str], ...]
    differ: tuple[tuple[str, str], ...]
    cost: int
    complete: bool

    @model_validator(mode="after")
    def _one_place_per_argument(self) -> Self:
        """The template has a place for each argument, `{0}` … `{k-1}`, and no other."""
        places = {field for _, field, _, _ in Formatter().parse(self.template) if field is not None}
        if places != {str(i) for i in range(len(self.args))}:
            raise ValueError(f"{self.template}: needs the places {{0}} … {{{len(self.args) - 1}}}, one per argument")
        return self


class Structure(_Part):
    """The forms of the structure `name` (InductiveType.name)."""

    name: str
    forms: tuple[Form, ...]


class Structures(_Part):
    """Structures whose objects come from forms valid for every argument, rather than from their fields.

    A structure in `table` is passed the objects of every form that applies, by size: the
    arguments' sizes plus the form's cost. Unless a complete form applies, the objects built
    from its fields follow, `fields_cost` larger than they would be; their proof fields go
    to the prove chain."""

    kind: Literal["structures"]
    fields_cost: int
    table: tuple[Structure, ...]

    def rule(self, name: str) -> Structure | None:
        return next((s for s in self.table if s.name == name), None)

    def examples(self, probe: Probe) -> tuple[Choice, ...]:
        return ()


class Ties(_Part):
    """Assignments of the same total size are tried in an order the seed shuffles, `block` at a time.

    A generator keeps the first `memo` objects of a layer as it lists them; a loop that goes
    further lists the layer again. That changes how long a search takes, not
    which objects it passes."""

    kind: Literal["ties"]
    block: int
    memo: int
    work: int  # objects the generators may list for one assignment before they give up

    def examples(self, probe: Probe) -> tuple[Choice, ...]:
        return ()


class Exploration(_Part):
    """The random arm of a search: candidates drawn at random above the enumeration's frontier.

    One candidate in `every` of each target is drawn from it. Its total size is drawn
    uniformly between the size the enumeration has reached plus one and `window` times that,
    and split at random among the binders (each split as likely); each binder's object is one
    of the first `sample` objects of the largest layer up to its share that has one. A draw that
    comes out no larger than the frontier is tried again, at most `tries` times. Such candidates have no size in the bound: they never raise it."""

    kind: Literal["exploration"]
    every: int
    window: int
    sample: int
    tries: int

    def examples(self, probe: Probe) -> tuple[Choice, ...]:
        return ()


class Catalog(_Part):
    """Every table the generators read, and every parameter they take.

    Each field but `probe` holds parts, and `version()` hashes them all: a
    field added here is hashed without further change."""

    pool: tuple[PoolType, ...]
    numbers: tuple[Numbers, ...]
    fin: FinElements
    polynomials: Polynomials
    topologies: Topologies
    propositions: Propositions
    subsets: Subsets
    tables: Tables
    exceptions: Exceptions
    expressions: Expressions
    constructors: Constructors
    structures: Structures
    ties: Ties
    exploration: Exploration
    probe: Probe

    @model_validator(mode="after")
    def _one_table_each(self) -> Self:
        if [t.name for t in self.numbers] != list(get_args(FixedTypeName.__value__)):
            raise ValueError("the catalog needs one numeral table for each fixed type, in the order of coercion")
        return self

    def parts(self) -> Iterator[Part]:
        for name in type(self).model_fields:
            if name != "probe":
                value = getattr(self, name)
                yield from value if isinstance(value, tuple) else (value,)

    def derived_examples(self) -> list[list[Choice]]:
        """The first layers of the generator derived for each probe type."""
        out: list[list[Choice]] = []
        for spec in self.probe.types:
            generator = derive(spec, _Context(self, {}, _Work(self.ties.work, self.ties.memo, 0)), None)
            out.append([] if generator is None else [c for s in range(self.probe.layers) for c in generator.layer(s)])
        for sig in self.probe.signatures:
            drawn = islice(enumerate_assignments(sig, random.Random(0), self), self.probe.layers)
            out.append([c for d in drawn for _, c in d.assignment])
        return out

    def first_objects(self, spec: BinderType, largest: int) -> Iterator[Choice]:
        """The objects of a type that names no earlier binder, smallest first, up to size `largest`: what the search
        tries first for a binder of it. Raises `Unproductive` past the generators' work limit."""
        generator = derive(spec, _Context(self, {}, _Work(self.ties.work, self.ties.memo, 0)), None)
        if generator is not None:
            yield from generator.upto(largest)

    def version(self) -> str:
        """Changes with the catalog's content: one key must never stand for two different terms."""
        content = {"catalog": self.model_dump(mode="json"),
                   "examples": [[_content(c) for c in part.examples(self.probe)] for part in self.parts()],
                   "derived": [[_content(c) for c in layer] for layer in self.derived_examples()]}
        text = json.dumps(content, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
        return hashlib.sha256(text.encode()).hexdigest()

    @cached_property
    def _type_sizes(self) -> dict[str, int]:
        """A type's size is the rank of its cardinality among the table's; infinite types come last."""
        finite = sorted({t.cardinality for t in self.pool if t.cardinality is not None})
        rank = {c: i for i, c in enumerate(finite)}
        return {t.term: rank[t.cardinality] if t.cardinality is not None else len(finite) for t in self.pool}

    def type_choice(self, entry: PoolType) -> Choice:
        return Choice(entry.term, entry.term, entry.elements, size=self._type_sizes[entry.term])

    def cardinality(self, choice: Choice) -> Count:
        """How many elements the pool type chosen has: a count, `infinite`, or None for another object."""
        entry = self.entry(choice.key)
        if entry is None:
            return None
        return "infinite" if entry.cardinality is None else entry.cardinality

    def entry(self, term: str) -> PoolType | None:
        return next((t for t in self.pool if t.term == term), None)

    def numbers_of(self, name: FixedTypeName) -> Numbers:
        return next(t for t in self.numbers if t.name == name)

    def embeds(self, smaller: FixedTypeName, larger: FixedTypeName) -> bool:
        """Does Lean coerce `smaller` into `larger`? `numbers` lists the types in that order: ℕ ℤ ℚ ℝ ℂ."""
        order = [t.name for t in self.numbers]
        return order.index(smaller) <= order.index(larger)


def _content(choice: Choice) -> dict[str, object]:
    """What a catalog object contributes to `Catalog.version`: every field but `fields`, which only restates its term's
    data fields by name."""
    return {k: v for k, v in dataclasses.asdict(choice).items() if k != "fields"}


def _catalog() -> Catalog:
    numbers = (
        Numbers(name="Nat", text="ℕ", kind="natural", denominator_cost=0, imaginary_cost=0),
        Numbers(name="Int", text="ℤ", kind="integer", denominator_cost=0, imaginary_cost=0),
        Numbers(name="Rat", text="ℚ", kind="rational", denominator_cost=2, imaginary_cost=0),
        Numbers(name="Real", text="ℝ", kind="rational", denominator_cost=2, imaginary_cost=0),
        Numbers(name="Complex", text="ℂ", kind="gaussian", denominator_cost=2, imaginary_cost=1),
    )
    pool: list[PoolType] = []

    def add(term: str, cardinality: int | None, elements: list[str], numbers: FixedTypeName | None = None) -> None:
        pool.append(PoolType(term=term, cardinality=cardinality, elements=tuple(elements), numbers=numbers))

    # Small finite rings, groups and orders by their Mathlib formers, then the number types.
    for n in range(1, 7):
        add(f"ZMod {n}", n, [f"({k} : ZMod {n})" for k in range(n)])
        add(f"Multiplicative (ZMod {n})", n, [f"(Multiplicative.ofAdd ({k} : ZMod {n}))" for k in range(n)])
        add(f"Fin {n}", n, [f"({k} : Fin {n})" for k in range(n)])
    factorial = 1
    for n in range(1, 5):
        factorial *= n
        add(f"Equiv.Perm (Fin {n})", factorial, _permutations(n))
        add(f"DihedralGroup {n}", 2 * n, [f"(DihedralGroup.r ({k} : ZMod {n}))" for k in range(n)]
            + [f"(DihedralGroup.sr ({k} : ZMod {n}))" for k in range(n)])
    add("QuaternionGroup 2", 8, [f"(QuaternionGroup.a ({k} : ZMod 4) : QuaternionGroup 2)" for k in range(4)]
        + [f"(QuaternionGroup.xa ({k} : ZMod 4) : QuaternionGroup 2)" for k in range(4)])
    add("Bool", 2, ["false", "true"])
    # Products of two members with at most 4 elements each, in both additive and multiplicative form.
    for a in (2, 3, 4):
        for b in range(a, 5):
            for former, element in (("ZMod {}", "({} : ZMod {})"),
                                    ("Multiplicative (ZMod {})", "(Multiplicative.ofAdd ({} : ZMod {}))")):
                left, right = former.format(a), former.format(b)
                add(f"{left} × {right}", a * b,
                    [f"({element.format(x, a)}, {element.format(y, b)})" for x in range(a) for y in range(b)])
    for name in get_args(FixedTypeName.__value__):
        add(next(t.text for t in numbers if t.name == name), None, [], name)
    real_index = next(i for i, p in enumerate(pool) if p.numbers == "Real")
    add("Empty", 0, [])
    fin2, fin3 = FinType(size=LiteralSize(value=2)), FinType(size=LiteralSize(value=3))
    nat, rat, real = FixedType(name="Nat"), FixedType(name="Rat"), FixedType(name="Real")
    empty = InductiveType(name="Empty", constructors=())
    boolean = InductiveType(name="Bool", constructors=(Constructor(name="Bool.false", fields=()),
                                                        Constructor(name="Bool.true", fields=())))
    probe_types: tuple[BinderType, ...] = (
        SortType(is_prop=True), SetType(element=fin2), FinsetType(element=nat), GraphType(vertex=fin3),
        ArrowType(domain=empty, codomain=nat), ArrowType(domain=nat, codomain=SetType(element=empty)),
        PolynomialType(coefficient=rat), PolynomialType(coefficient=ZModType(modulus=LiteralSize(value=2))),
        ArrowType(domain=fin2, codomain=ArrowType(domain=fin2, codomain=SortType(is_prop=True))),
        ArrowType(domain=fin3, codomain=nat), ArrowType(domain=nat, codomain=fin2),
        ArrowType(domain=real, codomain=real), ArrowType(domain=nat, codomain=real),
        InductiveType(name="Option", constructors=(
            Constructor(name="Option.none", fields=()),
            Constructor(name="Option.some", fields=(_field("val", boolean),)))),
        InductiveType(name="List", constructors=(
            Constructor(name="List.nil", fields=()),
            Constructor(name="List.cons", fields=(_field("head", fin2), _field("tail", SelfType()))))),
        InductiveType(name="Subtype", constructors=(
            Constructor(name="Subtype.mk", fields=(_field("val", nat), _proof("property"))),)),
        # Structures built from forms (`Structures`): a subobject, and morphisms with and without a complete form.
        InductiveType(name="AddSubgroup", params=(InductiveParam(name="G", type_spec=rat),), constructors=(
            Constructor(name="AddSubgroup.mk", fields=(_field("carrier", SetType(element=rat)), _proof("neg_mem'"))),)),
        *(InductiveType(name="LinearMap", params=tuple(InductiveParam(name=n, type_spec=t) for n, t in (
            ("R", rat), ("S", rat), ("M", module), ("M₂", module))), constructors=(Constructor(name="LinearMap.mk", fields=(
                _field("toFun", ArrowType(domain=module, codomain=module)), _proof("map_smul'"))),))
          for module in (rat, real)),
    )
    return Catalog(pool=tuple(pool), numbers=numbers, fin=FinElements(kind="fin"),
                   polynomials=Polynomials(kind="polynomials", coefficient_cost=1),
                   topologies=Topologies(kind="topologies", class_name="TopologicalSpace",
                                         alternatives=("(⊥ : TopologicalSpace _)", "(⊤ : TopologicalSpace _)"),
                                         alternative_cost=1),
                   propositions=Propositions(kind="propositions", terms=("False", "True")),
                   subsets=Subsets(kind="subsets", member_cost=1),
                   tables=Tables(kind="tables", domain_limit=16, empty_term="_root_.Empty.elim"),
                   exceptions=Exceptions(kind="exceptions", exception_cost=1),
                   expressions=Expressions(kind="expressions", variable_cost=1, constant_cost=1, operation_cost=1,
                                           operations=("+", "-", "*", "/", "neg", "pow")),
                   constructors=Constructors(kind="constructors", constructor_cost=1),
                   structures=_structures(),
                   ties=Ties(kind="ties", block=4096, memo=10000, work=2000000),
                   exploration=Exploration(kind="exploration", every=4, window=2, sample=64, tries=8),
                   probe=Probe(sizes=(0, 1, 2, 3, 4), layers=5, types=probe_types,
                               signatures=_probe_signatures(real_index)))


def _structures() -> Structures:
    """The structures built from forms. A subobject (a subgroup, a submodule, an ideal, …) is the
    closure of a finite set of elements, or ⊤; every subobject of a finite carrier is the closure
    of itself, so these forms are complete. A morphism is one of a few maps valid for any
    parameters: zero or one, the identity times a scalar, a conjugation; these are not all of
    them, so its field-built objects follow."""
    def arg(param: str, kind: FormArgKind = "element") -> FormArg:
        return FormArg(param=param, kind=kind)

    def form(template: str, args: tuple[FormArg, ...] = (), *, same: tuple[tuple[str, str], ...] = (),
             differ: tuple[tuple[str, str], ...] = (), cost: int = 0, complete: bool = False) -> Form:
        return Form(template=template, args=args, same=same, differ=differ, cost=cost, complete=complete)

    def subobject(name: str, param: str, closure: str) -> Structure:
        return Structure(name=name, forms=(form(f"({closure} {{0}})", (arg(param, "subset"),), complete=True),
                                           form("⊤", cost=1)))

    subobjects = [subobject(name, param, closure) for name, param, closure in (
        ("Subsemigroup", "M", "Subsemigroup.closure"), ("AddSubsemigroup", "M", "AddSubsemigroup.closure"),
        ("Submonoid", "M", "Submonoid.closure"), ("AddSubmonoid", "M", "AddSubmonoid.closure"),
        ("Subgroup", "G", "Subgroup.closure"), ("AddSubgroup", "G", "AddSubgroup.closure"),
        ("Subsemiring", "R", "Subsemiring.closure"), ("Subring", "R", "Subring.closure"),
        ("Subfield", "K", "Subfield.closure"), ("Submodule", "M", "Submodule.span _"),
        ("Subalgebra", "A", "Algebra.adjoin _"), ("IntermediateField", "L", "IntermediateField.adjoin _"))]
    linear = (("R", "S"),)
    morphisms = [
        Structure(name="LinearMap", forms=(
            # A linear map on the ring itself is fixed by its value at 1: every one is of this form.
            form("(LinearMap.toSpanSingleton _ _ {0})", (arg("M₂"),), same=(*linear, ("M", "R")), complete=True),
            form("({0} • LinearMap.id)", (arg("R"),), same=(*linear, ("M", "M₂")), differ=(("M", "R"),)),
            form("0", differ=(("M", "R"), ("M", "M₂"))))),
        Structure(name="AddMonoidHom", forms=(form("0"), form("(AddMonoidHom.id _)", same=(("M", "N"),), cost=1))),
        Structure(name="MonoidHom", forms=(form("1"), form("(MonoidHom.id _)", same=(("M", "N"),), cost=1))),
        Structure(name="MulEquiv", forms=(form("(MulAut.conj {0})", (arg("M"),), same=(("M", "N"),)),)),
        Structure(name="RingHom", forms=(form("(RingHom.id _)", same=(("α", "β"),)),)),
        Structure(name="Equiv", forms=(form("(Equiv.refl _)", same=(("α", "β"),)),)),
    ]
    return Structures(kind="structures", fields_cost=4, table=(*subobjects, *morphisms))


def _probe_signatures(real_index: int) -> tuple[Signature, ...]:
    """Probe signatures for solved binders, cardinality filters, and generated topology arguments."""
    nat = FixedType(name="Nat")
    t = VarTerm(type="Nat", index=1)
    values: tuple[tuple[str, TermSpec], ...] = (
        ("(4 : ℕ) * refuto_hole_1_ + (3 : ℕ)", OpTerm(type="Nat", op="add", args=(
            OpTerm(type="Nat", op="mul", args=(LitTerm(type="Nat", value=4), t)), LitTerm(type="Nat", value=3)))),
        ("Nat.fib refuto_hole_1_", OpaqueTerm()))
    solved = tuple(Signature(universes=0, binders=(
        Binder(name="p", info="explicit", is_prop=False, type="ℕ", type_spec=nat, deps=()),
        Binder(name="t", info="explicit", is_prop=False, type="ℕ", type_spec=nat, deps=()),
        Binder(name="hp", info="explicit", is_prop=True, type="p = e", type_spec=UnknownType(), deps=(0, 1),
               formula=RelFormula(rel="eq", lhs=VarTerm(type="Nat", index=0), rhs=value),
               solves=Solves(index=0, side="lhs", term=text, deps=(1,)))))
        for text, value in values)
    # `(G : Type) (n : ℕ) (h : Fintype.card G = n + 1)`: `n` is passed the objects at which `h` holds.
    card = Signature(universes=0, binders=(
        Binder(name="G", info="explicit", is_prop=False, type="Type", type_spec=SortType(is_prop=False), deps=()),
        Binder(name="n", info="explicit", is_prop=False, type="ℕ", type_spec=nat, deps=()),
        Binder(name="h", info="explicit", is_prop=True, type="Fintype.card G = n + 1", type_spec=UnknownType(),
               deps=(0, 1), formula=RelFormula(rel="eq", lhs=CardTerm(type="Nat", index=0, card="fintype"), rhs=OpTerm(
                   type="Nat", op="add", args=(VarTerm(type="Nat", index=1), LitTerm(type="Nat", value=1)))))))
    topology = Signature(universes=0, topology_order=True, binders=(
        Binder(name="X", info="explicit", is_prop=False, type="Type",
               type_spec=SortType(is_prop=False, fits=(real_index,)), deps=()),
        Binder(name="inst✝1", info="inst", is_prop=False, type="TopologicalSpace X",
               type_spec=ClassType(name="TopologicalSpace", index=0), deps=(0,), class_name="TopologicalSpace")))
    solved_topology = Signature(universes=0, topology_order=True, binders=(*topology.binders,
        Binder(name="s", info="explicit", is_prop=False, type="Set X",
               type_spec=SetType(element=BoundType(index=0)), deps=(0,)),
        Binder(name="hs", info="explicit", is_prop=True, type="s = closure ∅", type_spec=UnknownType(),
               deps=(0, 1, 2), solves=Solves(index=2, side="lhs", term="closure ∅", deps=(0, 1)))))
    return (*solved, card, topology, solved_topology)


def _permutations(n: int) -> list[str]:
    """Every permutation of `Fin n` as a Lean term: the identity, then products of transpositions,
    fewest factors first, each by the first word for it in lexicographic order."""
    perm = f"Equiv.Perm (Fin {n})"
    swaps = [(i, j) for i in range(n) for j in range(i + 1, n)]
    words: dict[tuple[int, ...], tuple[tuple[int, int], ...]] = {tuple(range(n)): ()}
    for length in range(1, n):  # every permutation of n points is a product of at most n - 1 of them
        for word in product(swaps, repeat=length):
            image = list(range(n))
            for i, j in reversed(word):  # `σ * τ` applies `τ` first
                image = [j if x == i else i if x == j else x for x in image]
            words.setdefault(tuple(image), word)
    terms = [f"(1 : {perm})"]
    for word in list(words.values())[1:]:
        factors = " * ".join(f"Equiv.swap ({i} : Fin {n}) {j}" for i, j in word)
        terms.append(f"({factors} : {perm})")
    return terms


def _field(name: str, spec: BinderType) -> ConstructorField:
    return ConstructorField(name=name, info="explicit", is_prop=False, type_spec=spec)


def _proof(name: str) -> ConstructorField:
    return ConstructorField(name=name, info="explicit", is_prop=True, type_spec=None)


CATALOG: Catalog = _catalog()


def version() -> str:
    """The catalog's content hash; it enters every search configuration (loop.search_config)."""
    return CATALOG.version()


# --- generators ----------------------------------------------------------------------------------

type Assignment = list[tuple[Binder, Choice]]


@dataclass(frozen=True)
class Generator:
    """Every object of one type, by size: `layer(s)` lists the objects of size `s`, in a fixed order.

    Every layer is finite, and listed lazily: a search takes the first objects of a layer
    without making the rest. `largest` bounds the sizes from above (None: there is no
    bound), so a search that has passed it has seen every object; it may overstate, never
    understate. `count` is the number of objects where it is known and finite. A generator
    has an object unless it is the generator of an empty type (`empty`, such as `Fin 0`):
    that one can still make the empty set or the empty predicate on it, but no binder of it."""

    layer: Callable[[int], Iterable[Choice]]
    largest: int | None
    count: int | None

    @property
    def empty(self) -> bool:
        return self.largest is not None and self.largest < 0

    def upto(self, size: int) -> Iterator[Choice]:
        """Every object of size at most `size`, smallest first."""
        top = size if self.largest is None else min(size, self.largest)
        for s in range(top + 1):
            yield from self.layer(s)

    def everything(self, limit: int) -> tuple[Choice, ...] | None:
        """Every object, if there are known to be at most `limit`; else None."""
        if self.count is None or self.count > limit or self.largest is None:
            return None
        return tuple(self.upto(self.largest))


class Unproductive(Exception):
    """The generators did not give the next assignment within their work limit (`Ties.work`).

    An expected outcome of a search, not a failure: the search of the target ends there, and
    says so (loop.TargetBound: `ended` is `unproductive`)."""


@dataclass
class _Work:
    """The objects listed since the last assignment, against the limit; and how many a layer keeps."""

    limit: int
    memo: int
    spent: int

    def step(self) -> None:
        self.spent += 1
        if self.spent > self.limit:
            raise Unproductive(f"no assignment within {self.limit} listed objects")


class _Replay[T]:
    """One layer, listed lazily and kept as it is listed, so that a nested loop over it lists it once.

    Past `memo` objects it is no longer kept: a loop that goes further lists the layer again."""

    def __init__(self, make: Callable[[], Iterable[T]], work: _Work) -> None:
        self.make, self.work, self.memo = make, work, work.memo
        self.items: list[T] = []
        self.live: Iterator[T] | None = None
        self.done = False

    def __iter__(self) -> Iterator[T]:
        i = 0
        while True:
            self.work.step()
            if i < len(self.items):
                yield self.items[i]
                i += 1
                continue
            if self.done:
                return
            if len(self.items) >= self.memo:
                yield from islice(self.make(), i, None)
                return
            if self.live is None:
                self.live = iter(self.make())
            item = next(self.live, None)
            if item is None:
                self.done = True
                return
            self.items.append(item)


def _replayed[T](make: Callable[[int], Iterable[T]], work: _Work) -> Callable[[int], Iterable[T]]:
    """`make` with each layer listed once and kept (`_Replay`); every object listed counts as work."""
    stored: dict[int, _Replay[T]] = {}

    def layer(s: int) -> Iterable[T]:
        if s not in stored:
            stored[s] = _Replay(lambda: make(s), work)
        return stored[s]

    return layer


def _generator(make: Callable[[int], Iterable[Choice]], largest: int | None, count: int | None,
               work: _Work) -> Generator:
    return Generator(_replayed(make, work), largest, count)


def _finite(choices: Sequence[Choice]) -> Generator | None:
    """The generator of a finite list of objects, or None if there is none."""
    if not choices:
        return None
    by_size: dict[int, list[Choice]] = {}
    for c in choices:
        by_size.setdefault(c.size, []).append(c)
    layers = {s: tuple(cs) for s, cs in by_size.items()}
    return Generator(lambda s: layers.get(s, ()), max(layers), len(choices))


def _nothing() -> Generator:
    """The generator of an empty type."""
    return Generator(lambda s: (), -1, 0)


def _sum(sizes: Sequence[int | None]) -> int | None:
    return None if any(s is None for s in sizes) else sum(s for s in sizes if s is not None)


def _product_count(counts: Sequence[int | None]) -> int | None:
    if any(c is None for c in counts):
        return None
    out = 1
    for c in counts:
        out *= c or 0
    return out


def _tuples(generators: Sequence[Generator], size: int) -> Iterator[tuple[Choice, ...]]:
    """Every tuple of one object of each generator whose sizes add up to `size`."""
    if not generators:
        if size == 0:
            yield ()
        return
    first, rest = generators[0], generators[1:]
    for c in first.upto(size):
        for tail in _tuples(rest, size - c.size):
            yield (c, *tail)


def _subsets[T](items: Callable[[int], Iterable[T]], member: int, size: int,
                fits: Callable[[T, Sequence[T]], bool]) -> Iterator[list[T]]:
    """Every set of items whose sizes plus `member` each add up to `size`; `items(s)` lists the items
    of size s. Members come in order of size, then of place in their layer.

    `fits(item, chosen)` says whether an item may join the members chosen before it."""
    def walk(low: int, start: int, left: int, chosen: list[T]) -> Iterator[list[T]]:
        if left == 0:
            yield list(chosen)
            return
        for s in range(low, left - member + 1):
            for i, item in enumerate(items(s)):
                if (s, i) < (low, start) or not fits(item, chosen):
                    continue
                chosen.append(item)
                yield from walk(s, i + 1, left - member - s, chosen)
                chosen.pop()

    yield from walk(0, 0, size, [])


def _always[T](item: T, chosen: Sequence[T]) -> bool:
    return True


def _subset_bounds(element: Generator, member: int) -> tuple[int | None, int | None]:
    """The largest size and the count of the finite subsets of a finite generator's objects."""
    if element.empty:
        return 0, 1
    if element.largest is None or element.count is None:
        return None, None
    return element.count * (member + element.largest), 2 ** element.count


@dataclass(frozen=True)
class _Context:
    catalog: Catalog
    env: Mapping[int, Choice]  # earlier choices, by binder index
    work: _Work

    def nested(self) -> _Context:
        """The context of a part of the binder's type."""
        return _Context(self.catalog, self.env, self.work)


def _sets(element: Generator, ctx: _Context, render: Callable[[list[Choice]], tuple[str, str]]) -> Generator:
    catalog = ctx.catalog
    member = catalog.subsets.member_cost

    def layer(s: int) -> Iterator[Choice]:
        for members in _subsets(element.layer, member, s, _always):
            term, key = render(members)
            yield Choice(term, key, size=s)

    return _generator(layer, *_subset_bounds(element, member), ctx.work)


def _set_text(members: list[Choice]) -> tuple[str, str]:
    if not members:
        return "(∅)", "{}"
    return "{" + ", ".join(c.term for c in members) + "}", "{" + ",".join(c.key for c in members) + "}"


def _predicate(domains: Sequence[Generator], ctx: _Context) -> Generator:
    """The predicates on `domains` that hold of finitely many tuples, written as membership in their list."""
    catalog = ctx.catalog
    member = catalog.subsets.member_cost
    names = [f"x{i}" for i in range(len(domains))]
    head = " ".join(names)
    var = names[0] if len(names) == 1 else "(" + ", ".join(names) + ")"

    def item(t: tuple[Choice, ...]) -> tuple[str, str]:
        if len(t) == 1:
            return t[0].term, t[0].key
        return "(" + ", ".join(c.term for c in t) + ")", "(" + ",".join(c.key for c in t) + ")"

    tuple_layer = _replayed(lambda k: _tuples(domains, k), ctx.work)

    def layer(s: int) -> Iterator[Choice]:
        for members in _subsets(tuple_layer, member, s, _always):
            texts = [item(t) for t in members]
            term = f"(fun {head} => {var} ∈ [{', '.join(t for t, _ in texts)}])"
            yield Choice(term, f"pred[{','.join(k for _, k in texts)}]", size=s)

    tuples = Generator(lambda s: (), _sum([g.largest for g in domains]),
                       _product_count([g.count for g in domains]))
    bounds: tuple[int | None, int | None] = (0, 1)  # with an empty domain, only the empty predicate
    if not any(g.empty for g in domains):
        bounds = _subset_bounds(tuples, member)
    largest, count = bounds
    return _generator(layer, largest, count, ctx.work)


def _before(a: Choice, b: Choice) -> bool:
    """The canonical order of a generator's objects: by size, then by key."""
    return (a.size, a.key) < (b.size, b.key)


def _graphs(vertex: Generator, ctx: _Context) -> Generator:
    """Simple graphs by their finite edge sets, as `SimpleGraph.fromRel` of the edge list."""
    catalog = ctx.catalog
    member = catalog.subsets.member_cost

    def pairs(s: int) -> Iterator[tuple[Choice, Choice]]:
        for first in range(s + 1):
            for u in vertex.layer(first):
                for v in vertex.layer(s - first):
                    if _before(u, v):
                        yield u, v

    pair_layer = _replayed(pairs, ctx.work)

    def layer(s: int) -> Iterator[Choice]:
        for edges in _subsets(pair_layer, member, s, _always):
            items = ", ".join(f"({u.term}, {v.term})" for u, v in edges)
            term = f"(SimpleGraph.fromRel (fun x0 x1 => (x0, x1) ∈ [{items}]))"
            yield Choice(term, "graph[" + ",".join(f"{u.key}-{v.key}" for u, v in edges) + "]", size=s)

    largest: int | None = None
    count: int | None = None
    if vertex.largest is not None and vertex.count is not None:
        edges = vertex.count * (vertex.count - 1) // 2
        largest, count = (0, 1) if vertex.empty else (edges * (member + 2 * vertex.largest), 2 ** edges)
    return _generator(layer, largest, count, ctx.work)


def _tables(domain: tuple[Choice, ...], codomain: Generator, ctx: _Context) -> Generator:
    """Every function on a finite domain, as a chain of `if` on the domain's objects."""
    def layer(s: int) -> Iterator[Choice]:
        for values in _tuples([codomain] * len(domain), s):
            body = values[-1].term
            for d, v in zip(reversed(domain[:-1]), reversed(values[:-1])):
                body = f"if x0 = {d.term} then {v.term} else {body}"
            term = f"(fun {'x0' if len(domain) > 1 else '_'} => {body})"
            yield Choice(term, "table[" + ",".join(v.key for v in values) + "]", size=s)

    largest = None if codomain.largest is None else codomain.largest * len(domain)
    count = None if codomain.count is None else codomain.count ** len(domain)
    return _generator(layer, largest, count, ctx.work)


def _constant_exception(default: Choice) -> Choice:
    return Choice(f"(fun _ => {default.term})", f"fun[;{default.key}]", size=default.size)


def _exceptions(domain: Generator, codomain: Generator, ctx: _Context) -> Generator:
    """Functions that are constant but at finitely many points of the domain."""
    if codomain.count == 1 and codomain.largest is not None:
        [default] = codomain.upto(codomain.largest)
        choices = (_constant_exception(default),)
        return Generator(lambda s: choices if s == default.size else (), default.size, 1)

    catalog = ctx.catalog
    cost = catalog.exceptions.exception_cost

    def points(s: int) -> Iterator[tuple[Choice, Choice]]:
        for first in range(s + 1):
            for d in domain.layer(first):
                for v in codomain.layer(s - first):
                    yield d, v

    point_layer = _replayed(points, ctx.work)

    def layer(s: int) -> Iterator[Choice]:
        for default in codomain.upto(s):
            def fits(p: tuple[Choice, Choice], chosen: Sequence[tuple[Choice, Choice]]) -> bool:
                return p[1].key != default.key and all(p[0].key != q[0].key for q in chosen)
            for chosen in _subsets(point_layer, cost, s - default.size, fits):
                if not chosen:
                    yield _constant_exception(default)
                    continue
                ordered = sorted(chosen, key=lambda p: (p[0].size, p[0].key))
                body = default.term
                for d, v in reversed(ordered):
                    body = f"if x0 = {d.term} then {v.term} else {body}"
                term = f"(fun x0 => {body})"
                key = "fun[" + ",".join(f"{d.key}↦{v.key}" for d, v in ordered) + f";{default.key}]"
                yield Choice(term, key, size=s)

    largest = None
    if domain.largest is not None and domain.count is not None and codomain.largest is not None:
        largest = codomain.largest + domain.count * (cost + domain.largest + codomain.largest)
    return _generator(layer, largest, None, ctx.work)


def _expressions(domains: Sequence[FixedTypeName], codomain: FixedTypeName, ctx: _Context) -> Generator:
    """Closed-form terms over the variables, the codomain's numerals and the catalog's operations."""
    catalog = ctx.catalog
    spec = catalog.expressions
    numbers = catalog.numbers_of(codomain)
    text = numbers.text
    names = [f"x{i}" for i in range(len(domains))]
    atoms: list[Choice] = [Choice(name if d == codomain else f"({name} : {text})", name, size=spec.variable_cost)
                           for name, d in zip(names, domains)]
    exponents = [name for name, d in zip(names, domains) if d == "Nat"]
    zero, one = numbers.layer(0)[0].key, numbers.layer(1)[0].key
    # An operation with a neutral or absorbing numeral gives a term that is listed already.
    trivial: dict[str, Callable[[str, str], bool]] = {
        "+": lambda a, b: zero in (a, b), "-": lambda a, b: zero in (a, b),
        "*": lambda a, b: bool({zero, one} & {a, b}), "/": lambda a, b: a == zero or b in (zero, one)}

    def make(s: int) -> Iterator[Choice]:
        """The terms of size s. A numeral's key names its type (`2:ℝ`), a term with a variable's does not."""
        yield from (a for a in atoms if a.size == s)
        if s >= spec.constant_cost:
            yield from (Choice(c.term, c.key, size=s) for c in numbers.layer(s - spec.constant_cost))
        rest = s - spec.operation_cost
        if rest < 0:
            return
        if "neg" in spec.operations and codomain != "Nat":
            yield from (Choice(f"(-{e.term})", f"(-{e.key})", size=s) for e in terms.layer(rest)
                        if not constant(e) and not e.key.startswith("(-"))
        if "pow" in spec.operations and rest >= spec.variable_cost:
            for name in exponents:
                yield from (Choice(f"({e.term} ^ {name})", f"({e.key}^{name})", size=s)
                            for e in terms.layer(rest - spec.variable_cost))
        for op in ("+", "-", "*", "/"):
            if op not in spec.operations:
                continue
            for left in range(rest + 1):
                for a in terms.layer(left):
                    for b in terms.layer(rest - left):
                        if op in ("+", "*") and a.key > b.key:
                            continue  # one order of a commutative operation
                        if (constant(a) and constant(b)) or trivial[op](a.key, b.key):
                            continue  # a constant is a numeral of its own
                        yield Choice(f"({a.term} {op} {b.term})", f"({a.key}{op}{b.key})", size=s)

    def constant(e: Choice) -> bool:
        return e.key.endswith(f":{text}") and not e.key.startswith("(")

    terms = _generator(make, None, None, ctx.work)

    def layer(s: int) -> Iterator[Choice]:
        for e in terms.layer(s):
            yield Choice(f"(fun {' '.join(names)} => {e.term})", f"fun {' '.join(names)} => {e.key}", size=s)

    return _generator(layer, None, None, ctx.work)


def _peel(spec: ArrowType) -> tuple[list[BinderType], BinderType]:
    """The domains of a curried function type and its final codomain."""
    domains: list[BinderType] = []
    current: BinderType = spec
    while isinstance(current, ArrowType):
        domains.append(current.domain)
        current = current.codomain
    return domains, current


def _arrow(spec: ArrowType, ctx: _Context, self_: Generator | None) -> Generator | None:
    domains, final = _peel(spec)
    # Empty.elim has any codomain, including one the signature cannot describe.
    if _type_key(spec.domain, ctx) == "Empty" or (
            isinstance(spec.domain, InductiveType) and spec.domain.name == "Empty"):
        term = ctx.catalog.tables.empty_term
        return _finite([Choice(term, term)])
    if isinstance(final, SortType) and final.is_prop:
        gens = [derive(d, ctx.nested(), self_) for d in domains]
        return None if any(g is None for g in gens) else _predicate([g for g in gens if g is not None], ctx)
    if isinstance(final, FixedType) and all(isinstance(d, FixedType) for d in domains):
        names = [d.name for d in domains if isinstance(d, FixedType)]
        if all(ctx.catalog.embeds(n, final.name) for n in names):
            return _expressions(names, final.name, ctx)
    nested = ctx.nested()
    domain = derive(spec.domain, nested, self_)
    codomain = derive(spec.codomain, nested, self_)
    if domain is None or codomain is None or domain.empty:
        return None  # an empty domain other than Empty has no function rule here
    if codomain.empty:
        return _nothing()
    points = domain.everything(ctx.catalog.tables.domain_limit)
    if points is not None:
        return _tables(points, codomain, ctx)
    return _exceptions(domain, codomain, ctx)


def _has_self(spec: BinderType | None) -> bool:
    match spec:
        case SelfType():
            return True
        case SetType(element=inner) | FinsetType(element=inner) | GraphType(vertex=inner):
            return _has_self(inner)
        case PolynomialType(coefficient=inner):
            return _has_self(inner)
        case ArrowType(domain=domain, codomain=codomain):
            return _has_self(domain) or _has_self(codomain)
    return False


def _inductive(spec: InductiveType, ctx: _Context) -> Generator | None:
    """Objects of an inductive type: a constructor applied to objects of its data fields.

    Instance fields are left to Lean, proof fields to the prove chain; a constructor with
    a data field that has no generator, or that cannot be passed by name, is not used."""
    if not spec.constructors:
        return _nothing()
    cell: list[Generator] = []
    recursive_self = Generator(lambda s: cell[0].layer(s), None, None)
    nested = ctx.nested()
    plans: list[tuple[Constructor, list[tuple[str, Generator | None]], bool]] = []
    # A structure's data fields determine its object when it has no instance field and every field is nameable.
    named = len(spec.constructors) == 1 and all(f.info != "inst" and f.nameable for f in spec.constructors[0].fields)
    for ctor in spec.constructors:
        fields: list[tuple[str, Generator | None]] = []  # (how it is passed, its generator; None for a proof)
        usable = True
        for f in ctor.fields:
            if f.info == "inst":
                continue
            if f.info != "explicit" and not f.nameable:
                usable = False
                break
            name = "" if f.info == "explicit" else f.name
            if f.is_prop:
                fields.append((name, None))
                continue
            g = None if f.type_spec is None else derive(f.type_spec, nested, recursive_self)
            if g is None or g.empty:
                usable = False
                break
            fields.append((name, g))
        if usable:
            plans.append((ctor, fields, any(_has_self(f.type_spec) for f in ctor.fields)))
    if not any(not recursive for _, _, recursive in plans):
        return None  # no constructor that does without the type itself
    several = len(spec.constructors) > 1
    base_cost = ctx.catalog.constructors.constructor_cost

    def cost(recursive: bool) -> int:
        if recursive:
            return max(base_cost, 1)
        return base_cost if several else 0

    def layer(s: int) -> Iterator[Choice]:
        for ctor, fields, recursive in plans:
            rest = s - cost(recursive)
            if rest < 0:
                continue
            data = [g for _, g in fields if g is not None]
            for values in _tuples(data, rest):
                it = iter(values)
                args: list[str] = []
                keys: list[str] = []
                given: list[tuple[str, str]] = []
                for (name, g), f in zip(fields, (f for f in ctor.fields if f.info != "inst")):
                    value = PROVE if g is None else next(it)
                    term = PROVE_HOLE if g is None else value.term
                    args.append(f"({name} := {term})" if name else term)
                    keys.append(value.key)
                    if g is not None:
                        given.append((f.name, value.term))
                term = f"({ctor.name}{''.join(' ' + a for a in args)})"
                # A subtype's element is the number its value is (`Subtype.val`, search.evaluate).
                number = values[0].number if ctor.name == "Subtype.mk" and values else None
                yield Choice(term, f"{ctor.name}({','.join(keys)})", number=number, size=s,
                             fields=tuple(given) if named else None)

    largest: int | None = None
    count: int | None = None
    if not any(recursive for _, _, recursive in plans):
        data = [[g for _, g in fields if g is not None] for _, fields, _ in plans]
        sizes = [_sum([g.largest for g in gs]) for gs in data]
        largest = None if any(x is None for x in sizes) else max(cost(False) + (x or 0) for x in sizes)
        counts = [_product_count([g.count for g in gs]) for gs in data]
        count = None if any(c is None for c in counts) else sum(c or 0 for c in counts)
    generator = _generator(layer, largest, count, ctx.work)
    cell.append(generator)
    return generator


def _type_key(spec: BinderType | None, ctx: _Context) -> str | None:
    """Which type a parameter is in the candidate, as the catalog writes it; None if not known."""
    match spec:
        case BoundType(index=index):
            choice = ctx.env.get(index)
            return None if choice is None else choice.key
        case FixedType(name=name):
            return ctx.catalog.numbers_of(name).text
    return None


def _form(form: Form, spec: InductiveType, ctx: _Context) -> Generator | None:
    """The objects of one form of a structure, or None if it does not apply to the candidate."""
    def known(a: str, b: str) -> tuple[str, str] | None:
        ka, kb = _type_key(spec.param(a), ctx), _type_key(spec.param(b), ctx)
        return None if ka is None or kb is None else (ka, kb)

    for pair in form.same:
        keys = known(*pair)
        if keys is None or keys[0] != keys[1]:
            return None
    for pair in form.differ:
        keys = known(*pair)
        if keys is None or keys[0] == keys[1]:
            return None
    args: list[Generator] = []
    for a in form.args:
        param = spec.param(a.param)
        element = None if param is None else derive(param, ctx.nested(), None)
        if element is None:
            return None
        if a.kind == "subset":
            args.append(_sets(element, ctx, _set_text))
        elif element.empty:
            return None
        else:
            args.append(element)

    def layer(s: int) -> Iterator[Choice]:
        if s < form.cost:
            return
        for values in _tuples(args, s - form.cost):
            yield Choice(form.template.format(*(v.term for v in values)),
                         form.template.format(*(v.key for v in values)), size=s)

    largest = _sum([form.cost, *(g.largest for g in args)])
    return _generator(layer, largest, _product_count([g.count for g in args]), ctx.work)


def _shifted(generator: Generator, shift: int) -> Generator:
    """The same objects, each `shift` larger."""
    def layer(s: int) -> Iterable[Choice]:
        return () if s < shift else (dataclasses.replace(c, size=s) for c in generator.layer(s - shift))

    return Generator(layer, None if generator.largest is None else generator.largest + shift, generator.count)


def _structure(spec: InductiveType, ctx: _Context) -> Generator | None:
    """An inductive type: from the forms of its structure (`Structures`) where it has any, else from
    its constructors. Field-built objects follow the forms unless a complete form applies."""
    rule = ctx.catalog.structures.rule(spec.name)
    if rule is None:
        return _inductive(spec, ctx)
    applicable = [(f, g) for f in rule.forms for g in (_form(f, spec, ctx),) if g is not None]
    parts = [g for _, g in applicable]
    shift = ctx.catalog.structures.fields_cost
    fields = None if any(f.complete for f, _ in applicable) else _inductive(spec, ctx)
    if fields is not None:
        parts.append(_shifted(fields, shift))
    if not parts:
        return None
    largest = None if any(g.largest is None for g in parts) else max(g.largest or 0 for g in parts)
    count = _sum([g.count for g in parts])
    return Generator(lambda s: (c for g in parts for c in g.layer(s)), largest, count)


def _elements(choice: Choice, catalog: Catalog) -> Generator | None:
    entry = catalog.entry(choice.key)
    if entry is None:
        return None
    if entry.cardinality == 0:
        return _nothing()
    if entry.numbers is not None:
        return Generator(catalog.numbers_of(entry.numbers).layer, None, None)
    return _finite([_element(e, i) for i, e in enumerate(entry.elements)])


def _size_value(size: FinSize, env: Mapping[int, Choice]) -> int | None:
    if isinstance(size, LiteralSize):
        return size.value
    choice = env.get(size.index)
    return choice.value if choice else None


def _coefficients(spec: BinderType, ctx: _Context) -> Generator | None:
    """Coefficient choices where layer zero consists of zero alone."""
    if isinstance(spec, FixedType):
        return derive(spec, ctx, None)
    if isinstance(spec, BoundType):
        choice = ctx.env.get(spec.index)
        entry = None if choice is None else ctx.catalog.entry(choice.key)
        if entry is not None and (entry.numbers is not None or entry.term == f"ZMod {entry.cardinality}"):
            return _elements(ctx.env[spec.index], ctx.catalog)
    if isinstance(spec, ZModType):
        n = _size_value(spec.modulus, ctx.env)
        if n is not None and n > 0:
            def layer(s: int) -> tuple[Choice, ...]:
                return (_element(f"({s} : ZMod {n})", s),) if 0 <= s < n else ()
            return Generator(layer, n - 1, n)
    return None


def _polynomials(spec: PolynomialType, ctx: _Context) -> Generator | None:
    coefficients = _coefficients(spec.coefficient, ctx)
    if coefficients is None:
        return None
    zero = Choice("0", "poly[]")
    if coefficients.count == 1:
        return _finite([zero])
    cost = ctx.catalog.polynomials.coefficient_cost
    maximum = coefficients.largest
    work = ctx.work

    def options(slots: int, remaining: int) -> Iterator[Choice]:
        if slots == 1:  # the leading coefficient must be nonzero
            low = high = remaining
        else:
            low = 0 if maximum is None else max(0, remaining - (slots - 1) * maximum)
            high = remaining - 1 if maximum is None else min(remaining - 1, maximum)
        for n in range(low, high + 1):
            work.step()
            yield from coefficients.layer(n)

    def layer(s: int) -> Iterator[Choice]:
        if s == 0:
            yield zero
        # A length l consumes l * cost, at least 1 and at most l * maximum in coefficients.
        capacity = None if maximum is None else cost + maximum
        shortest = 1 if capacity is None else max(1, (s + capacity - 1) // capacity)
        for length in range(shortest, (s - 1) // cost + 1):
            work.step()
            remaining = s - length * cost
            prefix: list[Choice] = []
            stack = [options(length, remaining)]
            while stack:
                c = next(stack[-1], None)
                if c is None:
                    stack.pop()
                    if prefix:
                        remaining += prefix.pop().size
                    continue
                work.step()
                prefix.append(c)
                remaining -= c.size
                slots = length - len(prefix)
                if slots:
                    stack.append(options(slots, remaining))
                    continue
                terms = " + ".join(f"_root_.Polynomial.monomial {i} {v.term}"
                                   for i, v in enumerate(prefix) if v.size != 0)
                yield Choice(f"({terms})", f"poly[{','.join(v.key for v in prefix)}]", size=s)
                remaining += prefix.pop().size

    return _generator(layer, None, None, ctx.work)


def derive(spec: BinderType, ctx: _Context, self_: Generator | None) -> Generator | None:
    """The generator for a binder or field of type `spec`, or None if the catalog has no object of it.

    `self_` is the generator of the inductive type whose field this is, if any."""
    catalog = ctx.catalog
    match spec:
        case SortType(is_prop=True):
            return _finite(catalog.propositions.choices())
        case SortType():
            members = range(len(catalog.pool)) if spec.fits is None else spec.fits
            return _finite([catalog.type_choice(catalog.pool[i]) for i in members if i < len(catalog.pool)])
        case BoundType(index=index):
            choice = ctx.env.get(index)
            return None if choice is None else _elements(choice, catalog)
        case FixedType(name=name):
            return Generator(catalog.numbers_of(name).layer, None, None)
        case FinType():
            n = _size_value(spec.size, ctx.env)
            if n is None:
                return None
            return _finite(catalog.fin.choices(n)) if n else _nothing()
        case SetType(element=inner) | FinsetType(element=inner):
            element = derive(inner, ctx.nested(), self_)
            return None if element is None else _sets(element, ctx, _set_text)
        case GraphType(vertex=inner):
            vertex = derive(inner, ctx.nested(), self_)
            return None if vertex is None else _graphs(vertex, ctx)
        case PolynomialType():
            return _polynomials(spec, ctx)
        case ArrowType():
            return _arrow(spec, ctx, self_)
        case SelfType():
            return self_
        case InductiveType():
            return _structure(spec, ctx)
    return None


# --- assignments -----------------------------------------------------------------------------------

@dataclass(frozen=True)
class Drawn:
    """One assignment and its total size; `layer` is None for a stream not ordered by size."""

    assignment: Assignment
    layer: int | None


def _type_deps(b: Binder) -> tuple[int, ...]:
    """The earlier binders a binder's type mentions."""
    return tuple(sorted(set(references(b.type_spec)) | set(b.deps or ())))


@dataclass(frozen=True)
class _Plan:
    """In which order a signature's binders are filled, which are solved from a hypothesis, and
    which hypotheses choose among the objects of a binder.

    A data binder `x` with a hypothesis `x = e` or `e = x` (Solves) is not enumerated: it takes
    `e` at the other binders' objects. So it is filled after the binders `e` mentions, with the
    hypotheses between that mention it, unless a data binder between has a type that mentions
    it; then it is enumerated as usual. A hypothesis `f x = e` with `f x` the cardinality of a
    type binder or the value of a subtype binder (`filters`) is evaluated (kernel.evaluate) as
    soon as every binder it mentions has an object: the last of them is passed only the objects
    at which it is not false."""

    order: tuple[int, ...]
    solved: Mapping[int, Solves]
    filters: Mapping[int, tuple[Binder, ...]]
    topologies: frozenset[int]


def _refs(spec: TermSpec | FormulaSpec) -> set[int]:
    """The binders a formula or a term mentions."""
    match spec:
        case VarTerm(index=i) | ValTerm(index=i) | CardTerm(index=i):
            return {i}
        case OpTerm(args=args) | Connective(args=args):
            return set().union(*(_refs(a) for a in args))
        case CastTerm(arg=arg) | NumberFormula(arg=arg):
            return _refs(arg)
        case RelFormula(lhs=lhs, rhs=rhs):
            return _refs(lhs) | _refs(rhs)
    return set()


def _determining(b: Binder) -> bool:
    """Is `b` a hypothesis `f x = e` with `f x` a cardinality or a subtype's value, `e` free of `x`?"""
    f = b.formula
    if not b.is_prop or not isinstance(f, RelFormula) or f.rel != "eq":
        return False
    return any(isinstance(side, (CardTerm, ValTerm)) and side.index not in _refs(other)
               for side, other in ((f.lhs, f.rhs), (f.rhs, f.lhs)))


def _plan(sig: Signature, catalog: Catalog) -> _Plan:
    binders = sig.binders
    solved: dict[int, Solves] = {}
    for b in binders:
        s = b.solves
        if (b.is_prop and s is not None and s.index not in solved and not binders[s.index].is_prop
                and binders[s.index].info != "inst"):
            solved[s.index] = s
    while True:
        order = list(range(len(binders)))
        moved: set[int] = set()
        for x in sorted(solved):
            last = max((j for j in solved[x].deps if binders[j].info != "inst"), default=-1)
            if last > x:
                between = order[order.index(x) + 1:order.index(last) + 1]
                carried = [k for k in between if binders[k].is_prop and x in _type_deps(binders[k])]
                for k in (x, *carried):
                    order.remove(k)
                at = order.index(last) + 1
                order[at:at] = [x, *carried]
                moved.add(x)
        place = {i: k for k, i in enumerate(order)}
        early = {i for i in range(len(binders)) if any(place[j] > place[i] for j in _type_deps(binders[i]))}
        late = {x for x in solved
                if any(place[j] > place[x] for j in solved[x].deps if binders[j].info != "inst")
                or (x in moved and (x in early or any(x in _type_deps(binders[i]) for i in early)))}
        if early and not late:
            late = set(moved)  # an order the moves broke otherwise: enumerate the moved binders instead
        if not late:
            break
        for x in late:
            del solved[x]
    filters: dict[int, list[Binder]] = {}
    for b in binders:
        if b.formula is None or b.solves is not None and b.solves.index in solved or not _determining(b):
            continue
        refs = _refs(b.formula)
        if refs and all(not binders[j].is_prop and binders[j].info != "inst" for j in refs):
            filters.setdefault(max(refs, key=lambda j: place[j]), []).append(b)
    return _Plan(tuple(order), solved, {t: tuple(hs) for t, hs in filters.items()}, _topology_binders(sig, catalog, solved))


def _solution(s: Solves, sig: Signature, env: Mapping[int, Choice], catalog: Catalog) -> Choice | None:
    """The object of a solved binder at the objects of the binders its hypothesis mentions: the
    numeral of its value where the search computes it and the binder is a number, else the
    hypothesis's term with those objects put in. None if one of them has no object."""
    binder = sig.binders[s.index]
    hypothesis = next(b for b in sig.binders if b.solves is s)
    spec = binder.type_spec
    if isinstance(spec, FixedType) and isinstance(hypothesis.formula, RelFormula):
        value = value_of(hypothesis.formula.rhs if s.side == "lhs" else hypothesis.formula.lhs, env,
                              catalog.cardinality)
        numeral = None if value is None else catalog.numbers_of(spec.name).numeral(value)
        if numeral is not None:
            return numeral
    term, key = s.term, s.term
    for j in s.deps:
        hole = f"refuto_hole_{j}_"
        if hole not in s.term:
            continue
        if j not in env:
            return None
        term, key = term.replace(hole, f"({env[j].term})"), key.replace(hole, f"({env[j].key})")
    if "refuto_hole_" in term:
        return None
    return Choice(f"({term})", f"≔{key}", size=0)


def _layer(sig: Signature, catalog: Catalog, size: int, generators: Callable[[int, Mapping[int, Choice]], Generator | None],
           cut: list[bool], plan: _Plan) -> Iterator[Assignment]:
    """Every assignment of total size `size`, its binders filled in `order` (_Plan) and listed in
    binder order. `cut[0]` becomes true if some assignment is larger."""
    binders = sig.binders
    env: dict[int, Choice] = {}
    out: list[tuple[int, Binder, Choice]] = []

    def end(left: int) -> Iterator[Assignment]:
        if left == 0:
            yield [(b, c) for _, b, c in sorted(out, key=lambda t: t[0])]

    def fill(pos: int, left: int, skipped: frozenset[int]) -> Iterator[Assignment]:
        if pos == len(plan.order):
            yield from end(left)
            return
        i = plan.order[pos]
        b = binders[i]
        blocked = _blocked(b, skipped)

        def leave_out() -> Iterator[Assignment]:
            if _can_leave_out(binders, i):
                yield from fill(pos + 1, left, skipped | {i})
            else:
                yield from end(left)

        if b.info == "inst":
            if not blocked and not _jointly_fits(b, env, catalog):
                return  # the types chosen have no such instance: no assignment
            if blocked or i not in plan.topologies:
                yield from (end(left) if blocked else fill(pos + 1, left, skipped))
                return
        elif not b.nameable or blocked:
            yield from leave_out()
            return
        if b.is_prop:
            out.append((i, b, PROVE))
            yield from fill(pos + 1, left, skipped)
            out.pop()
            return
        generator = generators(i, env)
        if generator is None or generator.empty:
            if b.info == "inst":
                yield from fill(pos + 1, left, skipped)
                return
            yield from leave_out()
            return
        if generator.largest is None or generator.largest > left:
            cut[0] = True
        for c in generator.upto(left):
            env[i] = c
            out.append((i, b, c))
            yield from fill(pos + 1, left - c.size, skipped)
            out.pop()
            del env[i]

    yield from fill(0, size, frozenset())


def _jointly_fits(b: Binder, env: Mapping[int, Choice], catalog: Catalog) -> bool:
    """Does Lean's instance search find this instance binder for the pool types chosen for the type
    variables it mentions (`Binder.joint`)? True where it was not asked, or a variable is not chosen."""
    if b.joint is None or any(k not in env for k in b.joint.binders):
        return True
    index = {t.term: n for n, t in enumerate(catalog.pool)}
    chosen = tuple(index.get(env[k].key, -1) for k in b.joint.binders)
    return chosen in set(b.joint.members)


def _blocked(b: Binder, skipped: frozenset[int]) -> bool:
    """A binder whose type mentions a binder left out is left out too; without `deps`, it ends the prefix."""
    return bool(skipped) and (b.deps is None or not skipped.isdisjoint(b.deps))


def _can_leave_out(binders: tuple[Binder, ...], i: int) -> bool:
    """Can binder `i` stay quantified while later ones are filled? Lean allows it for an explicit
    binder, which the arguments after it turn into a premise (render.py)."""
    b = binders[i]
    return b.info == "explicit" and b.deps is not None


def _admitted(generator: Generator, i: int, hypotheses: Sequence[FormulaSpec], env: Mapping[int, Choice],
              catalog: Catalog, work: _Work) -> Generator:
    """The objects of binder `i` at which no hypothesis is false (kernel.evaluate), the other binders'
    objects as in `env`. How many there are is not known any more; each object looked at is work,
    so that layers with nothing left end the search as `Unproductive` rather than never."""
    def admitted(c: Choice) -> bool:
        work.step()
        at = {**env, i: c}
        return all(truth_of(h, at, catalog.cardinality) is not False for h in hypotheses)

    return Generator(lambda s: (c for c in generator.layer(s) if admitted(c)), generator.largest, None)


def _topology_binders(sig: Signature, catalog: Catalog, solved: Mapping[int, Solves]) -> frozenset[int]:
    """Generate topologies only where later data, instance inference, and solved terms do not
    depend on the chosen topology. Solved term text can omit implicit instance arguments."""
    if not sig.topology_order:
        return frozenset()
    solved_deps = {j for solution in solved.values() for j in solution.deps}
    slots: set[int] = set()
    for i, b in enumerate(sig.binders):
        spec = b.type_spec
        if (i in solved_deps or b.info != "inst" or not isinstance(spec, ClassType)
                or spec.name != catalog.topologies.class_name):
            continue
        carrier = sig.binders[spec.index].type_spec
        if not isinstance(carrier, SortType) or carrier.fits is None:
            continue
        if all((other.is_prop and other.info != "inst") or (other.deps is not None and i not in other.deps)
               for other in sig.binders[i + 1:]):
            slots.add(i)
    return frozenset(slots)


def _generators(sig: Signature, catalog: Catalog, work: _Work, plan: _Plan,
                pins: Mapping[int, Choice] | None) -> Callable[[int, Mapping[int, Choice]], Generator | None]:
    """The generator of each binder for the choices before it, made once. A solved binder (_Plan) has
    one object, of size 0, or none; so has a pinned binder (`pins`), its pinned object."""
    binders = sig.binders
    deps = [tuple(sorted(set(references(b.type_spec)) | set(plan.solved[i].deps if i in plan.solved else ())
                         | {j for h in plan.filters.get(i, ()) if h.formula is not None for j in _refs(h.formula)}))
            for i, b in enumerate(binders)]
    made: dict[tuple[int, tuple[str, ...]], Generator | None] = {}

    topology = _finite(catalog.topologies.choices()) if plan.topologies else None

    def generators(i: int, env: Mapping[int, Choice]) -> Generator | None:
        key = (i, tuple(env[d].key if d in env else "" for d in deps[i]))
        if key not in made:
            made_now: Generator | None
            if pins is not None and i in pins:
                made_now = _finite([pins[i]])
            elif i in plan.solved:
                solution = _solution(plan.solved[i], sig, env, catalog)
                made_now = None if solution is None else _finite([solution])
            elif i in plan.topologies:
                spec = binders[i].type_spec
                assert isinstance(spec, ClassType)
                made_now = topology if spec.index in env else None
            else:
                made_now = derive(binders[i].type_spec, _Context(catalog, dict(env), work), None)
            hypotheses = [h.formula for h in plan.filters.get(i, ()) if h.formula is not None]
            if made_now is not None and hypotheses:
                made_now = _admitted(made_now, i, hypotheses, dict(env), catalog, work)
            made[key] = made_now
        return made[key]

    return generators


def enumerate_assignments(sig: Signature, rng: random.Random, catalog: Catalog) -> Iterator[Drawn]:
    """`_enumerate` with no binder pinned."""
    return _enumerate(sig, rng, catalog, None)


def pinned_assignments(sig: Signature, rng: random.Random, pins: Mapping[int, Choice]) -> Iterator[Drawn]:
    """`_enumerate` with the catalog, each binder of `pins` passed its pinned object only."""
    return _enumerate(sig, rng, CATALOG, pins)


def _enumerate(sig: Signature, rng: random.Random, catalog: Catalog,
               pins: Mapping[int, Choice] | None) -> Iterator[Drawn]:
    """Every assignment of the binders, smallest total size first; the iterator ends when there is no
    larger one. Within a size `rng` orders the assignments, `catalog.ties.block` at a time.

    Eligible topology binders get explicit arguments, other instances go to Lean, and hypotheses go
    to the prove chain. A binder that has no name to pass it by, or no generator, is left quantified,
    and so is every later binder whose type mentions it. The others are still filled. Where Lean
    cannot leave a binder quantified (an implicit or instance binder, a signature without `deps`)
    it ends the assignment instead. A pinned binder (`pins`) has its pinned object only."""
    work = _Work(catalog.ties.work, catalog.ties.memo, 0)
    plan = _plan(sig, catalog)
    generators = _generators(sig, catalog, work, plan, pins)
    size = 0
    while True:
        cut = [False]
        block: list[Assignment] = []
        produced = False
        for a in _layer(sig, catalog, size, generators, cut, plan):
            block.append(a)
            produced = True
            work.spent = 0
            if len(block) == catalog.ties.block:
                rng.shuffle(block)
                yield from (Drawn(x, size) for x in block)
                block = []
        rng.shuffle(block)
        yield from (Drawn(x, size) for x in block)
        if produced:  # the work counts until the next assignment, across sizes that have none
            work.spent = 0
        if not cut[0]:
            return
        size += 1


def _pick(layer: Iterable[Choice], rng: random.Random, sample: int) -> Choice | None:
    """One of the first `sample` objects of a layer, each as likely."""
    chosen: Choice | None = None
    for n, c in enumerate(islice(layer, sample), 1):
        if rng.randrange(n) == 0:
            chosen = c
    return chosen


def _composition(total: int, parts: int, rng: random.Random) -> list[int]:
    """`total` split into `parts` nonnegative sizes, each split as likely (stars and bars)."""
    if parts == 0:
        return []
    cuts = sorted(rng.sample(range(total + parts - 1), parts - 1))
    bounds = [-1, *cuts, total + parts - 1]
    return [bounds[k + 1] - bounds[k] - 1 for k in range(parts)]


def _draw(sig: Signature, generators: Callable[[int, Mapping[int, Choice]], Generator | None], total: int,
          rng: random.Random, sample: int, catalog: Catalog, plan: _Plan) -> Assignment:
    """One assignment of total size at most `total`, under the enumeration's rules for what is filled
    and what is left quantified, filled in `order` (_Plan). The total is split at random among the
    data binders, each split as likely; each binder takes an object of the largest size up to its
    share (and what earlier binders left of theirs) that has one."""
    binders = sig.binders
    data = sum(i in plan.topologies or (b.info != "inst" and not b.is_prop) for i, b in enumerate(binders))
    shares = iter(_composition(total, data, rng))
    env: dict[int, Choice] = {}
    out: list[tuple[int, Binder, Choice]] = []
    skipped: frozenset[int] = frozenset()
    carry = 0
    for i in plan.order:
        b = binders[i]
        blocked = _blocked(b, skipped)
        if b.info == "inst":
            if blocked:
                break
            if not _jointly_fits(b, env, catalog):
                return []  # the types drawn have no such instance: no draw
            if i not in plan.topologies:
                continue
        usable = (b.nameable or b.info == "inst") and not blocked
        if usable and b.is_prop:
            out.append((i, b, PROVE))
            continue
        if not b.is_prop:
            carry += next(shares)
        generator = generators(i, env) if usable else None
        if generator is None or generator.empty:
            if b.info == "inst":
                continue
            if not _can_leave_out(binders, i):
                break
            skipped |= {i}
            continue
        top = carry if generator.largest is None else min(carry, generator.largest)
        choice = None
        for s in range(top, -1, -1):
            choice = _pick(generator.layer(s), rng, sample)
            if choice is not None:
                break
        if choice is None:
            break
        env[i] = choice
        out.append((i, b, choice))
        carry -= choice.size
    return [(b, c) for _, b, c in sorted(out, key=lambda t: t[0])]


def explore(sig: Signature, rng: random.Random, catalog: Catalog,
            frontier: Callable[[], int]) -> Iterator[Drawn | None]:
    """The random arm (`Exploration`): for ever, a candidate drawn above the size `frontier()` the
    enumeration has reached, or None when `tries` draws found none there. Its candidates carry no size."""
    spec = catalog.exploration
    work = _Work(catalog.ties.work, catalog.ties.memo, 0)
    plan = _plan(sig, catalog)
    generators = _generators(sig, catalog, work, plan, None)
    while True:
        floor = frontier()
        found: Drawn | None = None
        for _ in range(spec.tries):
            assignment = _draw(sig, generators, rng.randint(floor + 1, spec.window * (floor + 1)), rng, spec.sample,
                               catalog, plan)
            work.spent = 0
            if sum(c.size for _, c in assignment) > floor:
                found = Drawn(assignment, None)
                break
        yield found


def assignments(sig: Signature, rng: random.Random) -> Iterator[Drawn]:
    """`enumerate_assignments` with the catalog."""
    return enumerate_assignments(sig, rng, CATALOG)


def first_assignment(sig: Signature) -> Assignment:
    """The prefix the enumeration fills, as its first assignment shows it; empty if it fills none,
    or if the generators give no assignment within their work limit."""
    try:
        first = next(assignments(sig, random.Random(0)), None)
    except Unproductive:
        return []
    return [] if first is None else first.assignment
