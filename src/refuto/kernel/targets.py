"""What the fuzzer tries to refute: statements closed by `sorry`, in target sets.

A target set is one Lean environment (an upstream, a list of imports) plus the
blocks of Lean text that declare the statements. `oracle(f)` reads a
reference-reading file, such as one under samples/oracles/: definitions written
from the manuscript, and agreement claims that tie them to the upstream
definitions. Downstream extensions can also build target sets directly.
"""
from __future__ import annotations

import hashlib
from collections.abc import Iterator
from dataclasses import dataclass, field
from pathlib import Path
from typing import Annotated, Literal, Self, get_args

from pydantic import BaseModel, ConfigDict, Field, NonNegativeInt, field_validator, model_validator

READING = Path(__file__).with_name("Reading.lean")
READING_SUFFIX: str = ".reading"
READING_BLOCK: str = "refuto.kernel.Reading"  # the block that holds Reading.lean, shared by every reference

# Tactics that need Mathlib; added only to target sets that import it.
MATHLIB_CLOSE = ["(norm_num; done)", "(intro hc; norm_num at hc; done)", "(intro hc; simp_all; norm_num; done)"]
MATHLIB_PROVE = ["(norm_num; done)", "positivity"]


@dataclass(frozen=True)
class Target:
    id: str
    const: str
    block: str
    support: tuple[str, ...] = ()  # more blocks the statement needs, rendered after `block`
    spelling: str | None = None  # Lean syntax when the canonical name needs escaping

    @property
    def source(self) -> str:
        return self.spelling or self.const

    @property
    def blocks(self) -> tuple[str, ...]:
        return (self.block, *self.support)


type _Nonempty = Annotated[str, Field(min_length=1)]
type BinderInfo = Literal["explicit", "implicit", "strict", "inst"]
type FixedTypeName = Literal["Nat", "Int", "Rat", "Real", "Complex"]


def nameable(name: str) -> bool:
    """Can a named argument reach a binder or a field of this name? Hygienic names cannot."""
    return name != "_" and "_@" not in name and "✝" not in name and name != "[anonymous]"


class _SignatureModel(BaseModel):
    model_config = ConfigDict(strict=True, frozen=True, extra="forbid")


class SortType(_SignatureModel):
    kind: Literal["sort"] = "sort"
    is_prop: bool  # The sort is Prop itself, not a proposition inhabiting Prop.
    # For a type variable read with a pool declared (catalog.CATALOG.pool): the members, by number,
    # that have every instance its later instance binders ask of it. None: no pool was declared.
    fits: tuple[NonNegativeInt, ...] | None = None


class ClassType(_SignatureModel):
    kind: Literal["class"] = "class"
    name: _Nonempty  # Fully qualified Lean constant name.
    index: NonNegativeInt  # Zero-based position of the argument in the same telescope.


class BoundType(_SignatureModel):
    kind: Literal["bound"] = "bound"
    index: NonNegativeInt


class BoundSize(_SignatureModel):
    kind: Literal["bound"] = "bound"
    index: NonNegativeInt


class LiteralSize(_SignatureModel):
    kind: Literal["literal"] = "literal"
    value: NonNegativeInt


type FinSize = Annotated[BoundSize | LiteralSize, Field(discriminator="kind")]


class FinType(_SignatureModel):
    kind: Literal["fin"] = "fin"
    size: FinSize



class ZModType(_SignatureModel):
    """A polynomial's coefficient type `ZMod n`."""

    kind: Literal["zmod"] = "zmod"
    modulus: FinSize


class PolynomialType(_SignatureModel):
    kind: Literal["polynomial"] = "polynomial"
    coefficient: BinderType


class FixedType(_SignatureModel):
    kind: Literal["fixed"] = "fixed"
    name: FixedTypeName


class SetType(_SignatureModel):
    kind: Literal["set"] = "set"
    element: BinderType


class FinsetType(_SignatureModel):
    kind: Literal["finset"] = "finset"
    element: BinderType


class GraphType(_SignatureModel):
    """`SimpleGraph V`."""

    kind: Literal["graph"] = "graph"
    vertex: BinderType


class ArrowType(_SignatureModel):
    """A non-dependent function type `domain → codomain`; `Prop` as codomain makes it a predicate."""

    kind: Literal["arrow"] = "arrow"
    domain: BinderType
    codomain: BinderType


class SelfType(_SignatureModel):
    """In a constructor field: the inductive type whose constructor it is."""

    kind: Literal["self"] = "self"


class ConstructorField(_SignatureModel):
    name: _Nonempty
    info: BinderInfo
    is_prop: bool  # a proof: the prove chain fills it, as it does a hypothesis
    type_spec: BinderType | None  # None for a proof

    @property
    def nameable(self) -> bool:
        return nameable(self.name)


class Constructor(_SignatureModel):
    name: _Nonempty  # full Lean name
    fields: tuple[ConstructorField, ...]


class InductiveParam(_SignatureModel):
    """A parameter of an inductive type, by the name the type gives it; described if it is a type."""

    name: str  # empty if the type does not name it
    type_spec: BinderType


class InductiveType(_SignatureModel):
    """An inductive type with no indices, by its parameters and its constructors; a structure has one."""

    kind: Literal["inductive"] = "inductive"
    name: _Nonempty
    params: tuple[InductiveParam, ...] = ()
    constructors: tuple[Constructor, ...]

    def param(self, name: str) -> BinderType | None:
        """The parameter of this name, if the type has one."""
        return next((p.type_spec for p in self.params if p.name == name), None)


class UnknownType(_SignatureModel):
    kind: Literal["unknown"] = "unknown"


type BinderType = Annotated[
    SortType | ClassType | BoundType | FinType | FixedType | SetType | FinsetType | GraphType | ArrowType
    | PolynomialType | ZModType | SelfType | InductiveType | UnknownType,
    Field(discriminator="kind"),
]

for _model in (PolynomialType, SetType, FinsetType, GraphType, ArrowType, ConstructorField, Constructor, InductiveParam,
               InductiveType):
    _model.model_rebuild()


def references(spec: BinderType) -> Iterator[int]:
    """The earlier binders a type refers to, at any depth."""
    match spec:
        case BoundType(index=ref) | ClassType(index=ref) | FinType(size=BoundSize(index=ref)):
            yield ref
        case ZModType(modulus=BoundSize(index=ref)):
            yield ref
        case PolynomialType(coefficient=inner):
            yield from references(inner)
        case SetType(element=inner) | FinsetType(element=inner) | GraphType(vertex=inner):
            yield from references(inner)
        case ArrowType(domain=domain, codomain=codomain):
            yield from references(domain)
            yield from references(codomain)
        case InductiveType(params=params, constructors=constructors):
            for p in params:
                yield from references(p.type_spec)
            for c in constructors:
                for f in c.fields:
                    if f.type_spec is not None:
                        yield from references(f.type_spec)


class JointFits(_SignatureModel):
    """For an instance binder that mentions two or more type variables (`[Module F V]`): the tuples of
    pool members, one per variable in `binders`, for which Lean's instance search finds it."""

    binders: tuple[NonNegativeInt, ...]
    members: tuple[tuple[NonNegativeInt, ...], ...]

    @model_validator(mode="after")
    def _one_member_per_binder(self) -> Self:
        if len(self.binders) < 2 or any(len(t) != len(self.binders) for t in self.members):
            raise ValueError("a joint filter needs two or more binders and one member of each per tuple")
        return self
# A hypothesis, as far as the search can evaluate it on its objects (Signature.lean, "Hypotheses").
type NumberTypeName = Literal["Nat", "Int", "Rat", "Real"]
type Operation = Literal["add", "sub", "mul", "div", "mod", "pow", "neg"]
type Relation = Literal["eq", "ne", "lt", "le", "dvd"]
type CardKind = Literal["fintype", "nat"]


class VarTerm(_SignatureModel):
    """An earlier binder whose type is the number type `type`."""

    kind: Literal["var"] = "var"
    type: NumberTypeName
    index: NonNegativeInt


class LitTerm(_SignatureModel):
    kind: Literal["lit"] = "lit"
    type: NumberTypeName
    value: NonNegativeInt


class OpTerm(_SignatureModel):
    kind: Literal["op"] = "op"
    type: NumberTypeName
    op: Operation
    args: tuple[TermSpec, ...]


class CastTerm(_SignatureModel):
    """`Nat.cast`, `Int.cast` or `Rat.cast` of `arg` into `type`."""

    kind: Literal["cast"] = "cast"
    type: NumberTypeName
    arg: TermSpec


class ValTerm(_SignatureModel):
    """`Subtype.val` of an earlier binder of a subtype of `type`."""

    kind: Literal["val"] = "val"
    type: NumberTypeName
    index: NonNegativeInt


class CardTerm(_SignatureModel):
    """`Fintype.card` or `Nat.card` of an earlier type binder."""

    kind: Literal["card"] = "card"
    type: NumberTypeName
    index: NonNegativeInt
    card: CardKind


class OpaqueTerm(_SignatureModel):
    kind: Literal["opaque"] = "opaque"


type TermSpec = Annotated[VarTerm | LitTerm | OpTerm | CastTerm | ValTerm | CardTerm | OpaqueTerm,
                          Field(discriminator="kind")]


class RelFormula(_SignatureModel):
    """`lhs rel rhs`; `>` and `≥` come as `<` and `≤` with the sides swapped."""

    kind: Literal["rel"] = "rel"
    rel: Relation
    lhs: TermSpec
    rhs: TermSpec


class NumberFormula(_SignatureModel):
    """`Nat.Prime arg`, `Even arg`, `Odd arg`."""

    kind: Literal["prime", "even", "odd"]
    arg: TermSpec


class Connective(_SignatureModel):
    kind: Literal["not", "and", "or", "iff", "implies"]
    args: tuple[FormulaSpec, ...]


class ConstantFormula(_SignatureModel):
    kind: Literal["true", "false", "opaque"]


type FormulaSpec = Annotated[RelFormula | NumberFormula | Connective | ConstantFormula, Field(discriminator="kind")]


class Solves(_SignatureModel):
    """A hypothesis `x = e` (`side` "lhs") or `e = x` (`side` "rhs"), `e` free of `x`: the binder
    `x`, `e` as Lean text with `refuto_hole_<j>_` for each earlier binder `j`, and the binders `e` mentions."""

    index: NonNegativeInt
    side: Literal["lhs", "rhs"]
    term: _Nonempty
    deps: tuple[NonNegativeInt, ...]


for _formula_model in (OpTerm, CastTerm, RelFormula, NumberFormula, Connective):
    _formula_model.model_rebuild()


class Binder(_SignatureModel):
    name: _Nonempty
    info: BinderInfo
    is_prop: bool
    type: _Nonempty  # Pretty-printed type for diagnostics, never for choosing a generator.
    type_spec: BinderType
    deps: tuple[NonNegativeInt, ...] | None = None  # the earlier binders its type mentions; None if not read
    class_name: _Nonempty | None = None  # an instance binder: the constant at the head of its type
    default: bool = False  # it has a default value (`optParam`, `autoParam`), which Lean fills by itself
    joint: JointFits | None = None  # an instance binder over several type variables; None if not read
    formula: FormulaSpec | None = None  # a hypothesis as a formula; None if not read
    solves: Solves | None = None  # a hypothesis that fixes an earlier binder

    @field_validator("type")
    @classmethod
    def _one_line_display(cls, value: str) -> str:
        return " ".join(value.split())

    @property
    def nameable(self) -> bool:
        """Can a named argument reach this binder? Hygienic names cannot."""
        return nameable(self.name)


class Signature(_SignatureModel):
    universes: NonNegativeInt
    binders: tuple[Binder, ...]
    # The definitions of the statement's own file that it mentions (a close step unfolds them).
    definitions: tuple[_Nonempty, ...] = ()
    topology_order: bool = False  # Lean can synthesize Bot and Top on a generic TopologicalSpace.

    @model_validator(mode="after")
    def _references_precede_binder(self) -> Self:
        for index, binder in enumerate(self.binders):
            joint = binder.joint.binders if binder.joint is not None else ()
            solved = () if binder.solves is None else (binder.solves.index, *binder.solves.deps)
            for ref in [*references(binder.type_spec), *(binder.deps or ()), *joint, *solved]:
                if ref >= index:
                    raise ValueError(f"referenced binder {ref} does not precede binder {index}")
        return self


class _UniverseRecord(_SignatureModel):
    const: _Nonempty
    universes: NonNegativeInt
    topology_order: bool = False


class _DefinitionsRecord(_SignatureModel):
    const: _Nonempty
    definitions: tuple[_Nonempty, ...]


class _BinderRecord(_SignatureModel):
    const: _Nonempty
    index: NonNegativeInt
    binder: Binder


@dataclass(frozen=True)
class Claims:
    """The claims the oracle reader found in one reference block, all under `namespace`. The signature pass
    has Lean list the theorems in that namespace whose proof is `sorry` (`#fuzz_claims`, Claims.lean), and
    `reference_broken` requires the two lists to agree."""
    namespace: str
    consts: tuple[str, ...]


@dataclass
class TargetSet:
    name: str
    upstream: str
    imports: list[str]
    blocks: dict[str, str]
    targets: list[Target]
    opens: list[str] = field(default_factory=list)
    close_extra: list[str] = field(default_factory=list)
    prove_extra: list[str] = field(default_factory=list)
    # By block: the claims Lean must confirm when the block is rendered. Not part of `config`: it is read
    # from the blocks themselves.
    claims: dict[str, Claims] = field(default_factory=dict)

    def config(self, render_version: str) -> str:
        h = hashlib.sha256()
        parts = [render_version, self.upstream, *self.imports, *sorted(self.blocks.items()),
                 *self.opens, *self.close_extra, *self.prove_extra]
        parts.extend((target.const, target.spelling) for target in self.targets if target.spelling is not None)
        for part in parts:
            h.update(repr(part).encode())
            h.update(b"\0")
        return h.hexdigest()


# Refuto's restricted oracle format (docs/pipeline-en.md, "The reference oracle format"). The reader is
# line-based and reads no Lean syntax beyond it: a line that only resembles the format is an error.
DirectiveKind = Literal["upstream", "open", "close", "prove"]
DIRECTIVE_KINDS: tuple[DirectiveKind, ...] = get_args(DirectiveKind)
DIRECTIVE_PREFIX: str = "-- fuzz-"
# Words that may begin a declaration line before `theorem` or `lemma`.
_DECLARATION_MODIFIERS: frozenset[str] = frozenset(
    {"private", "protected", "noncomputable", "nonrec", "unsafe", "partial", "/--"})


def _directive(path: Path, line: str) -> tuple[DirectiveKind, str]:
    """A `-- fuzz-KIND: VALUE` line, with VALUE stripped."""
    kind, sep, value = line.removeprefix(DIRECTIVE_PREFIX).partition(": ")
    for known in DIRECTIVE_KINDS:
        if kind == known and sep and value.strip():
            return known, value.strip()
    raise ValueError(f"{path}: `{line}` is not a directive `{DIRECTIVE_PREFIX}KIND: VALUE` "
                     f"with KIND one of {', '.join(DIRECTIVE_KINDS)}")


def _closed_by_sorry(body: str, start: int, stop: int) -> bool:
    """Whether some `:=` in `body[start:stop]` is followed, after whitespace, by the word `sorry`.

    Not only the first: a statement may itself contain `:=`, as in `(n := n)` or `let x := e`."""
    at = body.find(":=", start, stop)
    while at >= 0:
        rest = body[at + 2:].lstrip()
        if rest.startswith("sorry") and not (len(rest) > 5 and (rest[5].isalnum() or rest[5] == "_")):
            return True
        at = body.find(":=", at + 2, stop)
    return False


@dataclass(frozen=True)
class _Line:
    start: int  # offset of the line in the body
    text: str
    tokens: list[str]  # empty for a blank line

    @property
    def top(self) -> list[str]:
        """The tokens of a line at column 0, the only place a namespace or a claim is read; else none."""
        return self.tokens if self.text[:1].strip() else []

    def declares_a_theorem(self) -> bool:
        """Whether the line may declare a theorem the reader does not take as a claim: `lemma`, an
        indented `theorem`, or `theorem`/`lemma` after a modifier, an attribute or a doc comment."""
        if not self.tokens or self.top[:1] == ["theorem"]:
            return False
        first = self.tokens[0]
        return first in ("theorem", "lemma") or ((first in _DECLARATION_MODIFIERS or first.startswith("@["))
                                                 and ("theorem" in self.tokens or "lemma" in self.tokens))


def oracle(path: Path, *, text: str | None = None, upstream: str | None = None) -> TargetSet:
    """The reference oracle at `path`; `upstream`, an audit's project label, replaces its directive."""
    if text is None:
        text = path.read_text()
    directives: dict[DirectiveKind, list[str]] = {kind: [] for kind in DIRECTIVE_KINDS}
    imports: list[str] = []
    lines: list[_Line] = []
    start = 0
    for raw in text.splitlines():
        tokens = raw.split()
        if raw.startswith(DIRECTIVE_PREFIX):
            kind, value = _directive(path, raw)
            directives[kind].append(value)
        elif raw.startswith("import") and tokens[0] == "import":
            if len(tokens) != 2:
                raise ValueError(f"{path}: `{raw}` must import exactly one module")
            imports.append(tokens[1])
        else:
            lines.append(_Line(start, raw, tokens))
            start += len(raw) + 1
    if upstream is None:
        if len(directives["upstream"]) != 1:
            raise ValueError(f"{path}: needs exactly one `{DIRECTIVE_PREFIX}upstream:` line")
        upstream = directives["upstream"][0]
    body = "".join(f"{line.text}\n" for line in lines)
    for line in lines:
        if line.top[:1] in (["namespace"], ["theorem"]) and len(line.top) == 1:
            raise ValueError(f"{path}: `{line.text}` must name its {line.top[0]} on the same line")
    namespaces = [line.top[1] for line in lines if line.top[:1] == ["namespace"]]
    if len(namespaces) != 1:
        raise ValueError(f"{path}: needs exactly one namespace")
    claims = [line for line in lines if line.top[:1] == ["theorem"]]
    for i, claim in enumerate(claims):
        # The statement runs from the name to a `:= sorry`, which must come before the next claim.
        name = claim.tokens[1]
        after = claim.start + claim.text.index(name, len("theorem")) + len(name)
        if not _closed_by_sorry(body, after, claims[i + 1].start if i + 1 < len(claims) else len(body)):
            raise ValueError(f"{path}: every theorem must be a claim closed by `:= sorry`; `{name}` is not")
    for line in lines:
        if line.declares_a_theorem():
            stop = min((c.start for c in claims if c.start > line.start), default=len(body))
            if _closed_by_sorry(body, line.start, stop):
                raise ValueError(f"{path}: a claim must be a line `theorem NAME ...`; `{line.text}` is not")
    key = path.stem
    targets = [Target(f"{key}/{c.tokens[1]}", f"{namespaces[0]}.{c.tokens[1]}", key) for c in claims]
    opens = " ".join(directives["open"]).split()
    return TargetSet(key, upstream, imports, {key: body}, targets,
                     opens, directives["close"], directives["prove"],
                     {key: Claims(namespaces[0], tuple(t.const for t in targets))})


def claim_name(ts: TargetSet, target: Target) -> str:
    """The claim's name inside its reference namespace, as a manifest lists it."""
    return target.id.removeprefix(f"{ts.name}/")


def add_readings(ts: TargetSet, statement_of: dict[str, str]) -> list[Target]:
    """Add the reading of each statement claim as a target of its own.

    `statement_of` maps the target id of a claim `(type_of% @Decl) ↔ R`, or
    `C ↔ R` for a conjunct `C` of that statement, to the full name of `Decl`. The new target is `Claim.reading`, whose statement is
    `R` (`reading_of%` in Reading.lean). Its leading variables are the
    reading's own quantifiers, so the search can instantiate them. The claims
    themselves stay as they are.
    """
    by_id = {target.id: target for target in ts.targets}
    unknown = sorted(statement_of.keys() - by_id.keys())
    if unknown:
        raise ValueError(f"{ts.name}: no claim {', '.join(unknown)} to read")
    block = f"{ts.name}#readings"
    if block in ts.blocks:
        raise ValueError(f"{ts.name}: readings were added already")
    if not statement_of:
        return []  # leave the blocks, and with them the configuration hash, as they are
    added: list[Target] = []
    declarations: dict[str, list[str]] = {}
    for target_id, decl in statement_of.items():
        claim = by_id[target_id]
        name = claim_name(ts, claim)
        namespace = claim.const.removesuffix(f".{name}")
        if namespace == claim.const or not decl:
            raise ValueError(f"{target_id}: cannot place its reading")
        reading = Target(f"{target_id}{READING_SUFFIX}", f"{claim.const}{READING_SUFFIX}", claim.block,
                         (READING_BLOCK, block))
        if reading.id in by_id:
            raise ValueError(f"{reading.id}: the reference already has a claim of that name")
        declarations.setdefault(namespace, []).append(
            f"/-- `{name}` without the published statement `{decl}`: the reading on its own. -/\n"
            f"theorem {name}{READING_SUFFIX} : reading_of% (@{name}) (@{decl}) := sorry\n")
        added.append(reading)
    ts.blocks[READING_BLOCK] = READING.read_text()
    ts.blocks[block] = "".join(f"namespace {namespace}\n\n" + "\n".join(decls) + f"\nend {namespace}\n"
                               for namespace, decls in declarations.items())
    ts.targets.extend(added)
    return added


class _StatementRecord(_SignatureModel):
    const: _Nonempty
    type: _Nonempty


def parse_statements(output: str) -> dict[str, str]:
    """Read the records printed by `#fuzz_statement` (Statement.lean): each constant's type, ignoring Lean diagnostics."""
    statements: dict[str, str] = {}
    for line in output.split("\n"):
        tag, _, payload = line.partition("\t")
        if tag == "refuto.statement":
            record = _StatementRecord.model_validate_json(payload)
            if statements.setdefault(record.const, record.type) != record.type:
                raise ValueError(f"{record.const}: two different statement records")
    return statements


class _DefinitionsOfRecord(_SignatureModel):
    const: _Nonempty
    definitions: tuple[_Nonempty, ...]


def parse_definitions(output: str) -> dict[str, tuple[str, ...]]:
    """Read the records printed by `#fuzz_definitions` (Definitions.lean): the definitions each constant's type uses."""
    found: dict[str, tuple[str, ...]] = {}
    for line in output.split("\n"):
        tag, _, payload = line.partition("\t")
        if tag == "refuto.definitions.of":
            record = _DefinitionsOfRecord.model_validate_json(payload)
            if found.setdefault(record.const, record.definitions) != record.definitions:
                raise ValueError(f"{record.const}: two different definitions records")
    return found


def parse_signatures(output: str) -> dict[str, Signature]:
    """Read the JSON records printed by `#fuzz_signature`, ignoring Lean diagnostics."""
    rows: dict[str, tuple[_UniverseRecord, list[Binder]]] = {}
    definitions: dict[str, tuple[str, ...]] = {}
    for line in output.split("\n"):
        tag, _, payload = line.partition("\t")
        if tag == "refuto.univ":
            record = _UniverseRecord.model_validate_json(payload)
            if record.const in rows:
                raise ValueError(f"{record.const}: duplicate universe record")
            rows[record.const] = (record, [])
        elif tag == "refuto.defs":
            defs = _DefinitionsRecord.model_validate_json(payload)
            if defs.const not in rows or defs.const in definitions:
                raise ValueError(f"{defs.const}: definitions record out of place")
            definitions[defs.const] = defs.definitions
        elif tag == "refuto.sig":
            row = _BinderRecord.model_validate_json(payload)
            if row.const not in rows:
                raise ValueError(f"{row.const}: binder before universe record")
            _, binders = rows[row.const]
            if row.index != len(binders):
                raise ValueError(f"{row.const}: binder {row.index} out of order")
            binders.append(row.binder)
    return {name: Signature(universes=row.universes, binders=tuple(binders), definitions=definitions.get(name, ()),
                            topology_order=row.topology_order)
            for name, (row, binders) in rows.items()}


class _ClaimsRecord(_SignatureModel):
    namespace: _Nonempty
    claims: tuple[_Nonempty, ...]


class ClaimsMismatch(ValueError):
    """Lean's list of a reference's claims differs from the oracle reader's: the reader missed or invented one."""


def parse_claims(output: str) -> dict[str, tuple[str, ...]]:
    """Read the records printed by `#fuzz_claims`: namespace to the claims Lean found there."""
    found: dict[str, tuple[str, ...]] = {}
    for line in output.split("\n"):
        tag, _, payload = line.partition("\t")
        if tag == "refuto.claims":
            record = _ClaimsRecord.model_validate_json(payload)
            if record.namespace in found:
                raise ValueError(f"{record.namespace}: duplicate claims record")
            found[record.namespace] = record.claims
    return found


def confirm_claims(ts: TargetSet, output: str) -> None:
    """Raise `ClaimsMismatch` unless, for every reference block the signature pass rendered, Lean's claims in
    its namespace are exactly those the oracle reader found. Readings Refuto added (`add_readings`) are not
    the reference's own claims and are not compared."""
    found = parse_claims(output)
    for block in dict.fromkeys(b for t in ts.targets for b in t.blocks):
        claims = ts.claims.get(block)
        if claims is None:
            continue
        if claims.namespace not in found:
            raise ClaimsMismatch(f"{ts.name}: the signature pass printed no claims record for {claims.namespace}")
        readings = {f"{c}{READING_SUFFIX}" for c in claims.consts}
        lean = sorted(c for c in found[claims.namespace] if c not in readings)
        reader = sorted(claims.consts)
        if lean != reader:
            raise ClaimsMismatch(
                f"{ts.name}: the claims Lean declares under {claims.namespace} differ from the oracle reader's\n"
                f"  Lean:   {', '.join(lean) or '(none)'}\n  reader: {', '.join(reader) or '(none)'}\n"
                f"  only Lean: {', '.join(c for c in lean if c not in reader) or '(none)'}\n"
                f"  only reader: {', '.join(c for c in reader if c not in lean) or '(none)'}")


def _number(s: str) -> bool:
    return s.isascii() and s.isdigit()


def _lean_error_line(line: str) -> bool:
    """Whether `line` starts an error message: `<file>:<line>:<column>: error: …` or `…: error(<name>): …`,
    where the file has no colon or tab and the name no whitespace, parenthesis or colon."""
    parts = line.split(":", 3)
    if len(parts) < 4 or not parts[0] or "\t" in parts[0] or not (_number(parts[1]) and _number(parts[2])):
        return False
    rest = parts[3].removeprefix(" error")
    if rest == parts[3]:
        return False
    if rest.startswith(":"):
        return True
    name, close, after = rest.removeprefix("(").partition(")")
    return (rest.startswith("(") and bool(close) and after.startswith(":") and bool(name)
            and not any(c.isspace() or c in "():" for c in name))


def reference_broken(sigs: dict[str, Signature], ts: TargetSet, log: str) -> bool:
    """A claim that does not elaborate: no signature, an error in the log, or `sorry` in a binder type.

    Lean still declares a claim whose statement failed to elaborate, with `sorry` in its type. A reference
    that elaborates must declare exactly the claims the oracle reader found (`confirm_claims`); a difference
    is a misread, not an outcome, and raises `ClaimsMismatch`."""
    if any(t.const not in sigs for t in ts.targets):
        return True
    # Lean prints `: error: ...` or `: error(<name>): ...` after the source position.
    if (any(_lean_error_line(line) for line in log.split("\n"))
            or any("sorry" in b.type for t in ts.targets for b in sigs[t.const].binders)):
        return True
    confirm_claims(ts, log)
    return False
