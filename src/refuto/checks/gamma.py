"""The theorems Γ of an edit, compared one by one with the original statements (Gamma.lean).

`snapshot` reads, once per run and in the original build, every non-internal theorem of the modules an
edit recompiles (and the names of their private theorems, which are internal), and the selected target: module, name, universe parameters and closed type. It also
reads the generated constants (internal names and matchers) those statements reach, with their types and
a definition's value, so that a generated constant compares by what it is rather than by its name, and
likewise the auto-named instances (declared without a written name, as Lean's declaration ranges show)
of those modules that they reach, which also match an instance of the same name. A constant Lean creates on
demand for a reserved name (`f.eq_1`, `S.mk.congr_simp`) is no theorem of a module: neither query lists it
there, and a target or member that is one is compared wherever Lean created it.
`compare` reads the same modules in an edited build. Each original theorem the edit retains is
`unchanged`, `changed` or `missing` there; a theorem the original build did not have is `new`. Present
rows carry the axioms of their theorem, and the union over every theorem of the modules, internal ones
included, is the module-wide axiom check that `statement_separate` has always made. `compare_members`
compares only the selected members of a retained theory, and its axioms are the union over those rows.
Both queries are `LeanQuery`s (kernel/lean_query.py); this module is the only caller of them.

Γ is *strict* when every retained theorem is present and unchanged and only the three standard axioms
occur, in the module-wide union and in each retained row. Compilation is checked before Γ is read.

A strict Γ does not make the edited build a model of the original Γ with one symbol changed: a helper can change
value without changing any statement (#293). The snapshot therefore also records the constants Γ reaches through
content (`definitions`), and each comparison carries Lean's model check (`ModelCheck`): one inferred symbol may
change its value, and every other reached constant must keep its type and content. The reference's claims get the
same check in queries of their own (#331), because a copy-mode reference imports the challenge's own copies of the
definitions, which cannot be elaborated beside Γ's modules, and the reference is elaborated again at each edit:
`reference_snapshot` reads what the claims reach in the original build (`REFERENCE_BASELINE`), and
`reference_check`, run in an edited build where the search has shown the reference elaborates, compares it there.
The two checks describe one model only when the two builds agree on every constant both reach, before and after the
edit, and they change no two different symbols (`conflicts`). `ExactGamma.single_symbol` is a strict Γ with both
checks verified; a snapshot without `definitions` gives no model check.
"""
from __future__ import annotations

from collections import Counter
from collections.abc import Sequence
from pathlib import Path
from typing import Literal, Protocol, Self

from pydantic import BaseModel, ConfigDict, Field, JsonValue, NonNegativeInt, model_validator

from ..kernel import lean_query, targets
from ..kernel.axioms import ALLOWED
from ..kernel.lean_query import LeanQuery, Runner

HELPER: Path = Path(__file__).with_name("Gamma.lean")
EXPR: Path = Path(targets.__file__).with_name("ProofExpr.lean")
BASELINE: str = "original-gamma.json"  # the snapshot, in the run directory
REFERENCE_BASELINE: str = "original-reference.json"  # the reference's snapshot (ReferenceSnapshot), likewise
RECORD: str = "gamma.json"  # the comparison, in an edit's directory
UNAVAILABLE: str = "exact comparison unavailable"

type GammaStatus = Literal["unchanged", "changed", "missing", "new"]
type GeneratedKind = Literal["definition", "theorem"]
type NamePart = str | NonNegativeInt


class _Model(BaseModel):
    model_config = ConfigDict(extra="forbid", frozen=True)


class Reference(_Model):
    """The reference a separation run judges, as the reference queries elaborate it before their command: the model
    check starts from its claims as well as from Γ."""

    imports: list[str]
    text: str  # the reference's Lean text after its imports
    claims: list[str]  # the claims' constants


class SnapshotInput(_Model):
    modules: list[str]
    targets: list[str]  # theorems retained wherever they are declared


class Original(_Model):
    """One original theorem, as the original build states it."""

    module: str
    name: str
    parts: list[NamePart]  # the name, component by component
    levels: list[list[NamePart]]  # the universe parameters, in order
    type: JsonValue  # the closed statement, in the format of Refuto.Checker.decode
    target: bool  # a selected target: retained by every edit


class GeneratedConstant(_Model):
    """A generated constant (an internal name or a matcher) that an original statement reaches. In the edited
    build it matches a generated constant of the same kind, whatever its name, whose type and, for a
    definition, value are the same (Gamma.lean); a theorem's proof is not compared. An auto-named instance
    (`Snapshot.instances`) has the same record and matches an auto-named instance the same way, or an
    instance of its own name."""

    name: str
    parts: list[NamePart]
    levels: list[list[NamePart]]
    kind: GeneratedKind
    type: JsonValue
    value: JsonValue  # a definition's value; None for a theorem

    @model_validator(mode="after")
    def _value_of_a_definition(self) -> Self:
        if (self.value is None) != (self.kind == "theorem"):
            raise ValueError(f"{self.name}: a {self.kind} {'without' if self.value is None else 'with'} a value")
        return self


class PrivateTheorem(_Model):
    """A private theorem the user wrote in a module an edit recompiles. It is internal, so Γ does not compare it,
    but a failed proof of it is an unrelated failed proof under a retained theory (`kernel/retain.build_status`)."""

    module: str
    name: str  # Lean's private name, `_private.<module>.0.<name>`


type HelperKind = Literal["definition", "opaque", "theorem", "axiom", "inductive", "constructor", "recursor"]
# How the model check compares a constant (Gamma.lean): `generated` and `instance` as the statements do, `named`
# (declared in a recompiled module) by name and content, `local` (declared by the reference) never.
type HelperRole = Literal["generated", "instance", "named", "local"]


class Helper(_Model):
    """A constant that Γ or the reference reaches through content, declared in a recompiled module or by the
    reference, or generated: what the model check compares. A definition's or an opaque constant's value is
    content; a theorem's proof is not; an inductive type has its parameters, indices and constructors."""

    def content(self) -> dict[str, object]:
        """The record without its role: what two builds must agree on to give one model of a constant."""
        return self.model_dump(exclude={"role"})

    name: str
    parts: list[NamePart]
    levels: list[list[NamePart]]
    kind: HelperKind
    role: HelperRole
    type: JsonValue
    value: JsonValue  # a definition's or an opaque constant's value; None otherwise
    params: NonNegativeInt
    indices: NonNegativeInt
    constructors: list[list[NamePart]]

    @model_validator(mode="after")
    def _value_of_a_definition(self) -> Self:
        if (self.value is None) == (self.kind in ("definition", "opaque")):
            raise ValueError(f"{self.name}: a {self.kind} {'without' if self.value is None else 'with'} a value")
        return self


class Root(_Model):
    """A claim of the reference, elaborated in the original build: a root of the model check."""

    name: str
    parts: list[NamePart]
    levels: list[list[NamePart]]
    type: JsonValue


class ModelCheck(_Model):
    """Whether the edited build is the original one with at most one symbol's value changed, as far as the roots
    reach (Gamma.lean): `symbol` is that symbol (None when nothing they reach changed, or the candidate tried first
    when none fits), `drift` the path from a root to each content that differs with it free, and `reference`
    whether the reference's claims were roots: in the statements' check of #293, and in every reference check."""

    symbol: str | None
    drift: list[list[str]]
    reference: bool


class ReferenceInput(_Model):
    reference: Reference
    modules: list[str]  # the recompiled modules; the query keeps those the reference imports


class ReferenceSnapshot(_Model):
    """`original-reference.json`: what the reference's claims reach through content in the original build."""

    modules: list[str]  # the recompiled modules the reference imports, whose constants it compares by content
    definitions: list[Helper]
    references: list[Root]


class ReferenceCompareInput(_Model):
    reference: Reference
    modules: list[str]  # ReferenceSnapshot.modules
    definitions: list[Helper]
    references: list[Root]
    symbol: str | None  # tried first: the symbol of Γ's check
    elaborated: bool  # ReferenceCheck.elaborated


class ReferenceComparison(_Model):
    model: ModelCheck
    reached: list[Helper]  # what the claims reach in the edited build


class ReferenceCheck(_Model):
    """The model check from the reference's claims in an edited build, against `REFERENCE_BASELINE` (#331), and
    why it and Γ's check do not describe one model (`conflicts`; empty when they do)."""

    model: ModelCheck
    conflicts: list[str]
    # Whether the reference was elaborated again in the edited build, so that its own definitions were compared.
    # Where the search did not show that it elaborates there (a published run searches frozen readings, not the
    # reference), the check starts from the claims as the original build stated them, and a definition of the
    # reference itself, reached from a claim, is a difference.
    elaborated: bool

    @property
    def verified(self) -> bool:
        return not self.model.drift and not self.conflicts


class Snapshot(_Model):
    theorems: list[Original]
    # Absent from a snapshot written before generated constants were compared by content: there every
    # constant compares by name.
    generated: list[GeneratedConstant] = Field(default_factory=list)
    # The auto-named instances of the modules that the statements reach. Absent from a snapshot written
    # before they were compared by content: there every instance compares by name.
    instances: list[GeneratedConstant] = Field(default_factory=list)
    # Absent from a snapshot written before private theorems were recorded: there a failed private theorem
    # rejects an edit under a retained theory.
    private: list[PrivateTheorem] = Field(default_factory=list)
    # What the model check compares. None in a snapshot written before the check existed, which never gains it.
    definitions: list[Helper] | None = None
    # The reference's claims, in a snapshot of #293 only: there they are roots of the statements' check, and the
    # reference's own constants never match. Since #331 they are in REFERENCE_BASELINE.
    references: list[Root] | None = None

    def retained(self, modules: list[str]) -> list[Original]:
        """The originals an edit that recompiles `modules` retains: their theorems, and the targets."""
        return [o for o in self.theorems if o.module in modules or o.target]


class CompareInput(_Model):
    modules: list[str]
    originals: list[Original]
    generated: list[GeneratedConstant]
    instances: list[GeneratedConstant]
    # From the snapshot; absent from the input without them, and then the comparison has no model check.
    definitions: list[Helper] | None = Field(default=None, exclude_if=lambda value: value is None)
    references: list[Root] | None = Field(default=None, exclude_if=lambda value: value is None)
    named: list[str] = Field(default_factory=list)  # the recompiled modules whose constants `reached` follows


class GammaRow(_Model):
    module: str
    name: str
    status: GammaStatus
    axioms: list[str] | None  # None exactly when missing
    generated: list[str] = Field(default_factory=list, exclude_if=lambda value: not value)

    @model_validator(mode="after")
    def _axioms_when_present(self) -> Self:
        if (self.axioms is None) != (self.status == "missing"):
            raise ValueError(f"{self.name}: a {self.status} row {'lacks' if self.axioms is None else 'has'} axioms")
        if self.generated and self.status != "changed":
            raise ValueError(f"{self.name}: generated constants on a {self.status} row")
        return self


class Comparison(_Model):
    rows: list[GammaRow]
    axioms: list[str]  # the module-wide union, internal theorems included
    model: ModelCheck | None = None  # None without the snapshot's `definitions`
    # What the edited statements reach in the edited build, for `conflicts`; None without a model check.
    reached: list[Helper] | None = None


def _compare_imports(value: CompareInput) -> list[str]:
    return [*value.modules, *value.named, *(o.module for o in value.originals)]


def _reference_imports(value: ReferenceInput | ReferenceCompareInput) -> list[str]:
    return value.reference.imports


def _reference_preamble(value: ReferenceInput | ReferenceCompareInput) -> str:
    # In its own section, so that its `open`s and options do not reach the helpers.
    if isinstance(value, ReferenceCompareInput) and not value.elaborated:
        return ""
    return f"section\n{value.reference.text}\nend\n\n"


SNAPSHOT: LeanQuery[SnapshotInput, Snapshot] = LeanQuery(
    "#refuto_gamma_baseline", (EXPR, HELPER), SnapshotInput, Snapshot, lambda value: value.modules)
COMPARE: LeanQuery[CompareInput, Comparison] = LeanQuery(
    "#refuto_gamma", (EXPR, HELPER), CompareInput, Comparison, _compare_imports)
REFERENCE_SNAPSHOT: LeanQuery[ReferenceInput, ReferenceSnapshot] = LeanQuery(
    "#refuto_gamma_reference_baseline", (EXPR, HELPER), ReferenceInput, ReferenceSnapshot, _reference_imports,
    _reference_preamble)
REFERENCE_COMPARE: LeanQuery[ReferenceCompareInput, ReferenceComparison] = LeanQuery(
    "#refuto_gamma_reference", (EXPR, HELPER), ReferenceCompareInput, ReferenceComparison, _reference_imports,
    _reference_preamble)


def strict(rows: list[GammaRow], axioms: list[str]) -> bool:
    """Every retained original present and unchanged, and only the standard axioms."""
    return (all(r.status in ("unchanged", "new") for r in rows) and set(axioms) <= ALLOWED
            and all(set(r.axioms or ()) <= ALLOWED for r in rows if r.status != "new"))


class ExactGamma(_Model):
    """`edits/<id>/gamma.json`: the comparison of one edit's Γ with the original theorems it retains."""

    baseline: str  # the snapshot, relative to the run directory
    modules: list[str]
    rows: list[GammaRow]
    axioms: list[str]
    strict: bool
    # The model check; absent where the snapshot has no `definitions` (every record written before it existed).
    model: ModelCheck | None = Field(default=None, exclude_if=lambda value: value is None)
    # The reference's model check; absent where it did not run: no model check, no reference snapshot, or a
    # reference that does not elaborate in this build.
    reference: ReferenceCheck | None = Field(default=None, exclude_if=lambda value: value is None)

    @model_validator(mode="after")
    def _consistent(self) -> Self:
        if self.strict != strict(self.rows, self.axioms):
            raise ValueError("the strict flag does not follow from the rows")
        return self

    @property
    def single_symbol(self) -> bool | None:
        """Whether the edited build is a model of the original Γ and reference with one symbol's value changed:
        Γ strict, nothing differing in Γ's model check, and the reference checked, in the same check (#293) or
        verified in its own (#331). None without a model check, which is never this evidence."""
        if self.model is None:
            return None
        checked = self.model.reference or (self.reference is not None and self.reference.verified)
        return self.strict and not self.model.drift and checked

    def counts(self) -> dict[GammaStatus, int]:
        return dict(Counter(r.status for r in self.rows))

    def matches_all(self) -> bool:
        """Whether every row is an unchanged original: what the identity control must give."""
        return all(r.status == "unchanged" for r in self.rows)


def snapshot(lean: Runner, modules: list[str], target: str | None, job: Path,
             overlay: Path | None = None, members: Sequence[str] = ()) -> Snapshot:
    """The original theorems of `modules`, the `target` and the selected `members` of a retained theory, in
    the original build: the package's own build, or the unedited build in `overlay` where the package has no
    build output for them. With the model check's constants, from Γ."""
    chosen = [*([target] if target else []), *(m for m in members if m != target)]
    return lean_query.run_query(SNAPSHOT, SnapshotInput(modules=modules, targets=chosen), lean, job, overlay)


def _model_input(baseline: Snapshot, named: Sequence[str]) -> CompareInput:
    """The model check's part of the input from `baseline` (none without its `definitions`), with no originals."""
    return CompareInput(modules=[], originals=[], generated=baseline.generated, instances=baseline.instances,
                        definitions=baseline.definitions, references=baseline.references,
                        named=list(named) if baseline.definitions is not None else [])


def compare(lean: Runner, modules: list[str], baseline: Snapshot | None, overlay: Path | None,
            job: Path) -> Comparison:
    """Γ of the build with `overlay` in front, against the originals of `baseline` that an edit of `modules`
    retains; every theorem is `new` without a baseline."""
    value = (CompareInput(modules=modules, originals=[], generated=[], instances=[]) if baseline is None else
             _model_input(baseline, modules).model_copy(update={"modules": modules,
                                                                 "originals": baseline.retained(modules)}))
    return lean_query.run_query(COMPARE, value, lean, job, overlay)


def compare_members(lean: Runner, members: Sequence[str], baseline: Snapshot, overlay: Path,
                    job: Path, named: Sequence[str] = ()) -> Comparison:
    """Γ of a `main` or `interface` edit: each selected original compared in the edited build, wherever it is
    declared; the axioms are the union over those members alone. An unrelated theorem's failure is not in Γ.
    `named` are the recompiled modules, whose constants the model check follows in the edited build."""
    chosen = [o for o in baseline.theorems if o.name in members]
    if {o.name for o in chosen} != set(members):
        raise ValueError(f"the original snapshot lacks {', '.join(sorted(set(members) - {o.name for o in chosen}))}")
    got = lean_query.run_query(COMPARE, _model_input(baseline, named).model_copy(update={"originals": chosen}),
                               lean, job, overlay)
    return got.model_copy(update={"axioms": sorted({a for row in got.rows for a in row.axioms or ()})})


def reference_snapshot(lean: Runner, reference: Reference, modules: Sequence[str], job: Path,
                       overlay: Path | None = None) -> ReferenceSnapshot:
    """What the `reference`'s claims reach through content in the original build (the unedited build in `overlay`),
    following the constants of those recompiled `modules` the reference imports. Each recompiled module the
    reference imports directly must be among them: one Lean does not recognise is an error, not a module whose
    constants go unchecked."""
    got = lean_query.run_query(REFERENCE_SNAPSHOT, ReferenceInput(reference=reference, modules=list(modules)), lean,
                               job, overlay)
    if unseen := sorted(set(reference.imports) & set(modules) - set(got.modules)):
        raise ValueError(f"the reference imports {', '.join(unseen)}, which its snapshot does not list")
    return got


def conflicts(baseline: Snapshot, comparison: Comparison, original: ReferenceSnapshot,
              edited: ReferenceComparison) -> list[str]:
    """Why Γ's model check (`baseline`, `comparison`) and the reference's (`original`, `edited`) do not describe
    one model with one symbol changed: a constant both reach whose records differ between their original builds
    or between their edited builds (in copy mode the challenge's copy is not the solution's), or two different
    symbols."""
    out: list[str] = []
    for when, ours, theirs in (("original", baseline.definitions or [], original.definitions),
                               ("edited", comparison.reached or [], edited.reached)):
        mine = {h.name: h.content() for h in ours}
        other = {h.name: h.content() for h in theirs}
        out += [f"{name} differs between Γ's and the reference's {when} builds"
                for name in sorted(mine.keys() & other.keys()) if mine[name] != other[name]]
    symbols = (comparison.model.symbol if comparison.model is not None else None, edited.model.symbol)
    if None not in symbols and symbols[0] != symbols[1]:
        out.append(f"Γ changes {symbols[0]} and the reference {symbols[1]}")
    return out


def reference_check(lean: Runner, reference: Reference, baseline: Snapshot, comparison: Comparison,
                    original: ReferenceSnapshot, overlay: Path, job: Path, elaborated: bool) -> ReferenceCheck:
    """The model check from the `reference`'s claims in the build with `overlay` in front, and its conflicts with
    Γ's (`comparison`, against `baseline`). With `elaborated` the query elaborates the reference again: run it so
    only where the search has shown the reference elaborates there, since a failure is an execution error."""
    edited = lean_query.run_query(REFERENCE_COMPARE, ReferenceCompareInput(
        reference=reference, modules=original.modules, definitions=original.definitions,
        references=original.references, symbol=comparison.model.symbol if comparison.model is not None else None,
        elaborated=elaborated), lean, job, overlay)
    return ReferenceCheck(model=edited.model, conflicts=conflicts(baseline, comparison, original, edited),
                          elaborated=elaborated)


def listing(comparison: Comparison, modules: list[str]) -> list[tuple[str, str]]:
    """The (module, theorem) pairs of the modules' non-internal theorems, as `gamma.tsv` lists them."""
    return [(r.module, r.name) for r in comparison.rows if r.status != "missing" and r.module in modules]


class Linked(Protocol):
    """What an edit record (statement_separate.Gamma) says about its Γ."""

    @property
    def modules(self) -> list[str]: ...
    @property
    def axioms(self) -> list[str]: ...
    @property
    def exact(self) -> str | None: ...
    @property
    def strict(self) -> bool | None: ...
    @property
    def model(self) -> bool | None: ...


def load(run_dir: Path, linked: Linked) -> ExactGamma | None:
    """The exact comparison an edit record links to, checked against the record; None for a listing of
    names only (every record written before the comparison existed), which is never strict evidence."""
    if linked.exact is None:
        if linked.strict is not None or linked.model is not None:
            raise ValueError("a strict or model flag without an exact comparison")
        return None
    record = ExactGamma.model_validate_json((run_dir / linked.exact).read_bytes())
    if ((record.modules, record.axioms, record.strict, record.single_symbol)
            != (linked.modules, linked.axioms, linked.strict, linked.model)):
        raise ValueError(f"{run_dir / linked.exact} does not match its edit record")
    return record


def model_summary(model: ModelCheck, reference: ReferenceCheck | None = None) -> str:
    """The model checks for a reader: verified (with the symbol), or withheld with the first path that differs, the
    first conflict, or because the reference was not checked."""
    symbol = model.symbol if model.symbol is not None or reference is None else reference.model.symbol
    named = f" for {symbol}" if symbol is not None else ""
    for check in (model, *([reference.model] if reference is not None else [])):
        if check.drift:
            return f"one-symbol model withheld{f' for {check.symbol}' if check.symbol else ''}: " \
                   f"{' → '.join(check.drift[0])} differs"
    if reference is not None and reference.conflicts:
        return f"one-symbol model withheld: {reference.conflicts[0]}"
    if model.reference or reference is not None:
        return f"one-symbol model verified{named}"
    return "one-symbol model withheld: the reference was not checked"


def summary(counts: dict[GammaStatus, int], is_strict: bool, model: ModelCheck | None = None,
            reference: ReferenceCheck | None = None) -> str:
    """One line for a reader."""
    parts = ", ".join(f"{counts.get(s, 0)} {s}" for s in ("unchanged", "changed", "missing", "new"))
    checked = "" if model is None else f"; {model_summary(model, reference)}"
    return f"{parts}; {'strict' if is_strict else 'not strict'}{checked}"


def describe(record: ExactGamma | None) -> str:
    """One line for a reader; a listing of names only has no exact comparison."""
    return UNAVAILABLE if record is None else summary(record.counts(), record.strict, record.model, record.reference)
