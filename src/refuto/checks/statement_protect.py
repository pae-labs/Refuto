"""Step 3, protection direction: does a fixed interface rule out every separation of a reading?

A separation (statement_separate) is one interpretation that satisfies the retained theorems Γ and violates the
reference R. Its complement is *protection*: a kernel-checked proof of `∀ P, Γ P → R P`, together with `Γ D` at the
original definition D so that the interface is not vacuous. Instantiating that proof with any proposed separating
model gives a contradiction, so it rules out every separation in that scope, not only the edits of a generator.

The input is a protection spec (`ProtectionSpec`, TOML): a pinned upstream and its imports; the frozen interface
(Lean modules holding the shared predicate type, D, the retained statements with D abstracted and any proposed
laws, the reference template and the query arguments); the scopes, each a set of interface members; and the
supplied evidence (Lean modules with candidates and proofs, cited by name). With `[interface] generate` the host
writes the interface module itself (`generated_module`), abstracting one constant in the frozen upstream statements;
Lean refuses an abstraction that is not exact. The host states every goal itself:

  original member      `γ D`, for each member γ (an upstream member cites the upstream theorem itself, so this
                       also checks that specializing the abstract statement at D gives the frozen statement)
  original agreement   `R_q D`, for each query q (recorded beside the verdicts, never part of one)
  protection           `∀ P : T, Γ_S P → R_q P`, one shared binder for all of Γ_S
  candidate member     `γ Q`, for each member a candidate supplies a model proof of
  candidate rejection  `¬ R_q Q`
  judgment             `(∀ P, Γ_S P → R_q P) ∧ Γ_S D` (protected), `Γ_S Q ∧ ¬ R_q Q` (separated), each composed
                       from the obligations above

Each goal is one reducible definition (a goal about a candidate Q is a function of Q, applied to it). Lean
elaborates the definitions twice, once without the supplied modules (`work/goals/`) and once in the file that
cites the supplied proofs (`work/obligations/`); a goal counts only when both give the same expression. The supplied and
interface modules are replayed through the kernel (`Protection.lean`), each obligation's axioms must be among the
three standard ones, and the interface statements, the reference template and the query arguments must not reach
an abstracted constant. A judgment is `protected` or `separated` only when its judgment theorem is accepted; a
missing, rejected or unsupported certificate leaves it `unknown` with the reasons. A failed proof search is never
evidence of protection. Both judgments accepted for one scope and query is an integrity failure.

`replay` checks a run directory again from its copied inputs in a fresh Lean process and compares the goals, the
obligation statuses and the verdicts with the record.
"""
from __future__ import annotations

import hashlib
import json
import shutil
import tomllib
from collections.abc import Callable, Collection, Iterable, Sequence
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Annotated, Literal, Self

from pydantic import AfterValidator, BaseModel, ConfigDict, Field, StringConstraints, model_validator

from ..kernel.axioms import ALLOWED, axioms_of, in_kernel, kernel_query
from ..kernel.lean import Lean, LeanInvocationError, Package, ending, load_upstream
from ..kernel.proof import EXPR, ProofExpression

HELPER: Path = Path(__file__).with_name("Protection.lean")
# Inlined, after ProofExpr.lean, into an obligations file that cites proposed rules (`ProposedRule`).
PROPOSED_HELPER: Path = Path(__file__).with_name("ProtectionProposed.lean")
PROPOSALS: str = "proposals.json"  # the proposed rules of a run, under inputs/
HELPER_MODULE: str = "Refuto.Protection"
# The interface module the host writes for `[interface] generate` (`generated_module`), and its namespace.
GENERATED_MODULE: str = "Refuto.GeneratedInterface"
GENERATED_NAMESPACE: str = "Refuto.Generated"
RECORD: str = "protection.json"
INPUTS: str = "inputs"
SPEC_COPY: str = "protection.toml"
REPORT_PREFIX: str = "refuto.protect\t"
CANDIDATE: str = "Q"  # the bound variable of a goal about a candidate; the goal is applied to the candidate
SCHEMA: int = 1
# Characters of a Lean name component besides letters and digits; no other text reaches the generated files.
NAME_EXTRA: frozenset[str] = frozenset("_'!?")

type MemberSource = Literal["upstream", "proposed-law"]
type ObligationKind = Literal["original-member", "original-agreement", "protection", "candidate-member",
                              "candidate-rejects", "candidate-violates", "candidate-holds", "order", "generated-rule",
                              "proposed-rule",
                              "judgment-protected", "judgment-separated", "family-forced", "vacuity-unconditional",
                              "vacuity-restates", "vacuity-pins"]
type VacuityKind = Literal["unconditional", "restates", "pins"]
type ObligationStatus = Literal["accepted", "rejected"]
type Verdict = Literal["protected", "separated", "unknown"]
type AgreementStatus = Literal["holds", "not-established"]
type IndependenceStatus = Literal["independent", "depends", "unknown-constant", "not-reported"]
type IndependenceRole = Literal["member", "reference", "query-argument", "predicate-type", "order"]
type ReplayStatus = Literal["ok", "rejected", "missing-module", "not-reported"]


class ProtectionError(ValueError):
    """The spec or the run directory cannot be used: nothing about protection was decided."""


class IntegrityError(RuntimeError):
    """Both a protection and a separation were accepted for the same judgment."""


def _lean_name(text: str) -> str:
    for part in text.split("."):
        if not part or part[0].isdigit() or not all(c.isalnum() or c in NAME_EXTRA for c in part):
            raise ValueError(f"not a plain Lean name: {text!r}")
    return text


type Ident = Annotated[str, StringConstraints(min_length=1)]
type LeanName = Annotated[str, AfterValidator(_lean_name)]


class _Model(BaseModel):
    model_config = ConfigDict(extra="forbid", frozen=True)


def _target_id(text: str) -> str:
    name, _, claim = text.partition("/")
    if not name or not claim or "/" in claim:
        raise ValueError(f"not a reference target id `Name/claim`: {text!r}")
    return text


type TargetId = Annotated[str, AfterValidator(_target_id)]


class SpecBinding(_Model):
    """The published declaration whose audit the run belongs to; the upstream is the package the run checks."""

    solution_module: LeanName
    theorem: LeanName


class Background(_Model):
    upstream: Ident  # a table of samples/upstreams.toml: commit and toolchain are pinned there
    imports: list[LeanName] = Field(min_length=1)
    binding: SpecBinding | None = None  # needed for the audit report (audit/outcomes.py) and `refuto audit`


class Member(_Model):
    """One retained statement γ : T → Prop of the interface."""

    id: Ident
    statement: LeanName
    source: MemberSource  # an upstream theorem with D abstracted, or a law the audit proposes
    at_original: LeanName  # a proof of γ D: the upstream theorem itself for an upstream member


class Generate(_Model):
    """Build the interface from the frozen statements: `abstract` is the constant the shared predicate replaces."""

    abstract: LeanName


class InterfaceSpec(_Model):
    id: Ident
    modules: list[LeanName] = []  # frozen; compiled in order, after the generated module
    generate: Generate | None = None
    predicate: LeanName  # the type T of the shared predicate
    original: LeanName  # D : T
    abstracts: list[LeanName] = Field(min_length=1)  # the constants whose meaning the shared predicate replaces
    members: list[Member] = Field(min_length=1)


class Reference(_Model):
    """`R_q(P) := template P a₁ … aₙ` for a query q with arguments a₁ … aₙ; frozen."""

    id: Ident
    template: LeanName
    statement_of: LeanName | None = None  # with `generate`: the theorem whose type, D abstracted, is the template
    origin: str  # where the template comes from, as text for the record
    at_original: LeanName  # applied to a query's arguments, a proof of R_q D
    # The reference claim (`Name/claim`) of which each R_q is an instance, for the reading outcomes; the host does not
    # check that the template transcribes it.
    claim: TargetId | None = None


class Query(_Model):
    id: Ident
    arguments: list[LeanName]


class Scope(_Model):
    id: Ident
    members: list[Ident] = Field(min_length=1)


class Supplied(_Model):
    modules: list[LeanName] = Field(min_length=1)


class Candidate(_Model):
    """A supplied interpretation Q : T with proofs of some members at Q and of some rejections. `violates` and
    `holds` are deletion witnesses and controls: they are checked and recorded, and enter no verdict."""

    id: Ident
    predicate: LeanName
    models: dict[Ident, LeanName] = {}  # member id -> proof of γ Q
    rejects: dict[Ident, LeanName] = {}  # query id -> proof of ¬ R_q Q
    violates: dict[Ident, LeanName] = {}  # member id -> proof of ¬ γ Q
    holds: dict[Ident, LeanName] = {}  # query id -> proof of R_q Q


class ProtectionProof(_Model):
    scope: Ident
    query: Ident
    proof: LeanName  # a proof of ∀ P : T, Γ_S P → R_q P


class OrderSpec(_Model):
    """The preorder that makes one member, the law L, downward closure; frozen, with supplied proofs.

    With an order, the host generates for each query input x the candidate `tabulate (fun y => ¬ below x y)`, the
    greatest downward-closed predicate rejecting x, and decides it with the rules: a scope `{H, L}` is separated
    when `H` holds of the candidate, and protected when `H` fails of it and `H` is upward (`upward`)."""

    point: LeanName  # the type X of inputs
    below: LeanName  # X → X → Prop
    evaluate: LeanName  # T → X → Prop
    tabulate: LeanName  # (X → Prop) → T
    input: LeanName  # applied to a query's arguments, its input x : X
    refl: LeanName  # ∀ x, below x x
    trans: LeanName  # ∀ x y z, below x y → below y z → below x z
    law: Ident  # the member that is downward closure
    law_iff: LeanName  # ∀ P : T, L P ↔ ∀ a b, below a b → evaluate P b → evaluate P a
    upward: dict[Ident, LeanName] = {}  # member H -> ∀ P Q : T, (∀ y, evaluate P y → evaluate Q y) → H P → H Q
    reduction: LeanName  # applied to a query's arguments and a side condition: ∀ P : T, R_q P ↔ evaluate P x
    evaluate_tabulate: LeanName | None = None  # ∀ p x, evaluate (tabulate p) x ↔ p x; default `fun _ _ => Iff.rfl`


class Rule(_Model):
    """A supplied domain lemma about the generated candidate: applied to a query's arguments and one side
    condition, which the host discharges by `decide +kernel` only, it proves `H Q` (separates) or `¬ H Q`
    (protects) for the member H. A rule that does not apply is no verdict."""

    id: Ident
    member: Ident
    kind: Literal["separates", "protects"]
    lemma: LeanName


class SameObservation(_Model):
    forced: Ident  # a query the interface protects
    query: Ident  # a query with the same observation
    proof: LeanName  # observe (input forced) = observe (input query)


class Observation(_Model):
    """What an edit that sees only `observe` of an input can depend on: `P := tabulate (fun z => f (observe z))`."""

    id: Ident
    observe: LeanName  # X → O
    codomain: LeanName  # O
    same: list[SameObservation] = Field(min_length=1)


class ProposedRule(_Model):
    """A rule proposed for one query, by an agent session (`protection_propose`) or by hand: a proof of `H Q` (separates)
    or `¬ H Q` (protects) for the member H and the query's generated candidate Q, as the structured expression a
    proof service certified (`ProofExpression`), never as source. The host states the goal itself and adds the proof
    through the kernel; a proposal it rejects is no verdict."""

    id: Ident
    member: Ident
    kind: Literal["separates", "protects"]
    query: Ident
    proof: ProofExpression
    source: str = ""  # where it came from, for the record (a session directory); never read as Lean


class Proposals(_Model):
    rules: list[ProposedRule] = []


class ProtectionSpec(_Model):
    background: Background
    interface: InterfaceSpec
    reference: Reference
    queries: list[Query] = Field(min_length=1)
    scopes: list[Scope] = Field(min_length=1)
    supplied: Supplied
    candidates: list[Candidate] = []
    protections: list[ProtectionProof] = []
    order: OrderSpec | None = None
    rules: list[Rule] = []
    observations: list[Observation] = []

    @model_validator(mode="before")
    @classmethod
    def _generated_names(cls, data: object) -> object:
        """With `[interface] generate`, name what the host generates: T, D, each member without a `statement`, and a
        reference without a `template`. The names are fixed (`GENERATED_NAMESPACE`); `generated_module` declares them."""
        if not isinstance(data, dict) or not isinstance(data.get("interface"), dict):
            return data
        interface = data["interface"]
        generate = interface.get("generate")
        if not isinstance(generate, dict):
            return data
        interface = {**interface, "predicate": interface.get("predicate", f"{GENERATED_NAMESPACE}.Predicate"),
                     "original": interface.get("original", f"{GENERATED_NAMESPACE}.original"),
                     "abstracts": interface.get("abstracts", [generate.get("abstract")])}
        if isinstance(interface.get("members"), list):
            interface["members"] = [
                {"statement": f"{GENERATED_NAMESPACE}.member{i}", **m} if isinstance(m, dict) else m
                for i, m in enumerate(interface["members"], 1)]
        out = {**data, "interface": interface}
        if isinstance(data.get("reference"), dict):
            out["reference"] = {"template": f"{GENERATED_NAMESPACE}.reference", **data["reference"]}
        return out

    @model_validator(mode="after")
    def _consistent(self) -> Self:
        generated = self.generated_members()
        if self.interface.generate is None:
            if not self.interface.modules:
                raise ValueError("the interface needs frozen modules or [interface] generate")
            if generated or self.generates_reference() or self.reference.statement_of is not None:
                raise ValueError(f"names under {GENERATED_NAMESPACE} need [interface] generate")
        for m in generated:
            if m.source != "upstream":
                raise ValueError(f"member {m.id}: only an upstream member is generated, from its at_original")
        if self.generates_reference():
            if self.reference.statement_of is None:
                raise ValueError("a generated reference needs [reference] statement_of")
            if any(q.arguments for q in self.queries):
                raise ValueError("a generated reference takes no query arguments")
        if self.interface.generate is not None and not generated and not self.generates_reference():
            raise ValueError("[interface] generate generates no member and no reference")
        members = _unique("member", (m.id for m in self.interface.members))
        queries = _unique("query", (q.id for q in self.queries))
        _unique("scope", (s.id for s in self.scopes))
        _unique("candidate", (c.id for c in self.candidates))
        _unique("protection", (f"{p.scope}/{p.query}" for p in self.protections))
        _unique("module", (*self.interface_modules(), *self.supplied.modules, HELPER_MODULE))
        scopes = {s.id for s in self.scopes}
        for scope in self.scopes:
            _known(f"scope {scope.id}: member", scope.members, members)
            _unique(f"scope {scope.id}: member", scope.members)
        for candidate in self.candidates:
            _known(f"candidate {candidate.id}: model of member", candidate.models, members)
            _known(f"candidate {candidate.id}: rejection of query", candidate.rejects, queries)
            _known(f"candidate {candidate.id}: violation of member", candidate.violates, members)
            _known(f"candidate {candidate.id}: agreement on query", candidate.holds, queries)
            for both in set(candidate.models) & set(candidate.violates):
                raise ValueError(f"candidate {candidate.id}: member {both!r} is both modelled and violated")
            for both in set(candidate.rejects) & set(candidate.holds):
                raise ValueError(f"candidate {candidate.id}: query {both!r} is both rejected and held")
        for proof in self.protections:
            _known("protection: scope", [proof.scope], scopes)
            _known("protection: query", [proof.query], queries)
        _unique("rule", (r.id for r in self.rules))
        _unique("observation", (o.id for o in self.observations))
        if self.order is None:
            if self.rules or self.observations:
                raise ValueError("rules and observations need an [order]")
            return self
        _known("order: law", [self.order.law], members)
        _known("order: upward member", self.order.upward, members)
        if self.order.law in self.order.upward:
            raise ValueError(f"order: the law {self.order.law!r} cannot also be upward")
        for rule in self.rules:
            _known(f"rule {rule.id}: member", [rule.member], members)
            if rule.member == self.order.law:
                raise ValueError(f"rule {rule.id}: the member is the law")
        for observation in self.observations:
            for same in observation.same:
                _known(f"observation {observation.id}: query", [same.forced, same.query], queries)
        return self

    def generated_members(self) -> list[Member]:
        return [m for m in self.interface.members if m.statement.startswith(f"{GENERATED_NAMESPACE}.")]

    def generates_reference(self) -> bool:
        return self.reference.template.startswith(f"{GENERATED_NAMESPACE}.")

    def interface_modules(self) -> list[str]:
        """The frozen modules in compile order: the generated one last, since it may use a given `predicate`."""
        return [*self.interface.modules, *([GENERATED_MODULE] if self.interface.generate is not None else [])]

    def generates_predicate(self) -> bool:
        return self.interface.predicate == f"{GENERATED_NAMESPACE}.Predicate"

    def ordered_scopes(self) -> list[tuple[Scope, str]]:
        """The scopes `{H, L}` the generated candidate decides, with their member H."""
        if self.order is None:
            return []
        law = self.order.law
        return [(s, next(m for m in s.members if m != law)) for s in self.scopes
                if len(s.members) == 2 and law in s.members]


def _unique(what: str, ids: Iterable[str]) -> set[str]:
    seen: set[str] = set()
    for i in ids:
        if i in seen:
            raise ValueError(f"duplicate {what} {i!r}")
        seen.add(i)
    return seen


def _known(what: str, ids: Iterable[str], known: set[str]) -> None:
    for i in ids:
        if i not in known:
            raise ValueError(f"{what} {i!r} is not declared")


def module_file(module: str) -> Path:
    return Path(*module.split(".")).with_suffix(".lean")


def generated_module(spec: ProtectionSpec) -> str:
    """The interface module of `[interface] generate`: `Protection.lean`'s commands abstract the constant in each
    frozen statement with one shared variable, check that substituting it back gives the frozen statement, and
    refuse an occurrence at other universe levels, a constant that still leads to it, or a place where its value
    matters, rather than specialising."""
    generate = spec.interface.generate
    assert generate is not None
    sources = [*((m.statement.removeprefix(f"{GENERATED_NAMESPACE}."), m.at_original) for m in spec.generated_members()),
               *([("reference", spec.reference.statement_of)] if spec.generates_reference() else [])]
    lines = [*(f"import {m}" for m in (*spec.background.imports, *spec.interface.modules, HELPER_MODULE)), "",
             f"namespace {GENERATED_NAMESPACE}", ""]
    if spec.generates_predicate():
        lines.append(f"refuto_abstract_predicate Predicate original := {sources[0][1]} abstracting {generate.abstract}")
    # A given predicate must be the abstraction's type up to binder annotations; the members are then stated over it.
    lines += [f"refuto_abstract {name} : {spec.interface.predicate} := {source} abstracting {generate.abstract}"
              for name, source in sources]
    return "\n".join([*lines, "", f"end {GENERATED_NAMESPACE}", ""])


def check_proposals(spec: ProtectionSpec, proposals: Proposals) -> None:
    """Refuse proposals the spec cannot state a goal for: an unknown query or member, the law, or no [order]."""
    if proposals.rules and spec.order is None:
        raise ProtectionError("proposed rules need an [order]")
    members, queries = {m.id for m in spec.interface.members}, {q.id for q in spec.queries}
    try:
        _unique("proposed rule", (r.id for r in proposals.rules))
        for rule in proposals.rules:
            _known(f"proposed rule {rule.id}: member", [rule.member], members)
            _known(f"proposed rule {rule.id}: query", [rule.query], queries)
    except ValueError as err:
        raise ProtectionError(str(err)) from err
    for rule in proposals.rules:
        assert spec.order is not None
        if rule.member == spec.order.law:
            raise ProtectionError(f"proposed rule {rule.id}: the member is the law")


def load_proposals(path: Path, spec: ProtectionSpec) -> Proposals:
    try:
        proposals = Proposals.model_validate_json(path.read_bytes())
    except ValueError as err:
        raise ProtectionError(f"{path}: {err}") from err
    check_proposals(spec, proposals)
    return proposals


def load_spec(path: Path) -> ProtectionSpec:
    try:
        return ProtectionSpec.model_validate(tomllib.loads(path.read_text()))
    except (tomllib.TOMLDecodeError, ValueError) as err:
        raise ProtectionError(f"{path}: {err}") from err


# ---------------------------------------------------------------- obligations


class Obligation(_Model):
    """One goal the host states and the proof it cites; `lean` names the theorem in Obligations.lean."""

    id: str
    lean: str
    kind: ObligationKind
    goal: str
    proof: str
    scope: str | None = None
    query: str | None = None
    candidate: str | None = None
    member: str | None = None
    at: str | None = None  # the candidate Q a goal about `CANDIDATE` is applied to
    cites: list[str] = []  # the supplied or upstream constants the goal is applied to and the proof names
    components: list[str] = []  # the obligation ids a judgment is composed of
    requires: list[str] = []  # the generated candidates (labels) the goal is applied to


class GeneratedCandidate(_Model):
    """The candidate the host builds for a query input x: `tabulate (fun y => ¬ below x y)`, declared in both files
    as `lean` and compared like a goal."""

    label: str
    query: str
    lean: str
    term: str


GENERATED: str = "generated"  # the candidate id of the generated candidates in obligation ids


def generated_candidates(spec: ProtectionSpec) -> list[GeneratedCandidate]:
    order = spec.order
    if order is None:
        return []
    return [GeneratedCandidate(label=f"candidate/{GENERATED}/{q.id}", query=q.id, lean=f"refuto_candidate_{i}",
                               term=_app(order.tabulate,
                                         f"fun y => ¬ {_app(order.below, _app(order.input, *q.arguments))} y"))
            for i, q in enumerate(spec.queries, 1)]


def _app(head: str, *args: str) -> str:
    return " ".join([f"({head})", *(f"({a})" for a in args)])


def _tuple(parts: Sequence[str]) -> str:
    """A proof of the conjunction of the parts' statements, nested to the right as `∧` is."""
    return parts[0] if len(parts) == 1 else f"⟨{', '.join(parts)}⟩"


class _Goals:
    def __init__(self, spec: ProtectionSpec):
        self.spec = spec
        self.members = {m.id: m for m in spec.interface.members}
        self.queries = {q.id: q for q in spec.queries}

    def gamma(self, scope: Scope, at: str) -> str:
        return " ∧ ".join(_app(self.members[m].statement, at) for m in scope.members)

    def reference(self, query: Query, at: str) -> str:
        return _app(self.spec.reference.template, at, *query.arguments)

    def reorder(self, scope: Scope, h: str) -> tuple[str, str]:
        """Adapters from the criterion's `H Q ∧ L Q` to the scope's member order, for a separation and a
        protection."""
        if scope.members[0] == h:
            return "fun t => t", "fun t => t"
        return "fun t => ⟨⟨t.1.2, t.1.1⟩, t.2⟩", "fun t P hp => t P ⟨hp.2, hp.1⟩"


def obligations(spec: ProtectionSpec, proposals: Proposals = Proposals()) -> list[Obligation]:
    """Every goal of the run, in the order Obligations.lean declares them: components before judgments."""
    goals = _Goals(spec)
    d = spec.interface.original
    out: list[Obligation] = []

    def add(**fields: object) -> Obligation:
        ob = Obligation.model_validate({**fields, "lean": f"refuto_obligation_{len(out) + 1}"})
        out.append(ob)
        return ob

    original: dict[str, Obligation] = {}
    for m in spec.interface.members:
        original[m.id] = add(id=f"original/{m.id}", kind="original-member", member=m.id,
                             goal=_app(m.statement, d), proof=m.at_original, cites=[m.at_original])
    for q in spec.queries:
        add(id=f"original/agrees/{q.id}", kind="original-agreement", query=q.id, goal=goals.reference(q, d),
            proof=_app(spec.reference.at_original, *q.arguments), cites=[spec.reference.at_original])
    protection: dict[tuple[str, str], Obligation] = {}
    scopes = {s.id: s for s in spec.scopes}
    for p in spec.protections:
        scope, query = scopes[p.scope], goals.queries[p.query]
        protection[(p.scope, p.query)] = add(
            id=f"protection/{p.scope}/{p.query}", kind="protection", scope=p.scope, query=p.query,
            goal=f"∀ P : {spec.interface.predicate}, {goals.gamma(scope, 'P')} → {goals.reference(query, 'P')}",
            proof=p.proof, cites=[p.proof])
    model: dict[tuple[str, str], Obligation] = {}
    rejects: dict[tuple[str, str], Obligation] = {}
    for c in spec.candidates:
        for member, proof in c.models.items():
            model[(c.id, member)] = add(
                id=f"candidate/{c.id}/model/{member}", kind="candidate-member", candidate=c.id, member=member,
                goal=_app(goals.members[member].statement, CANDIDATE), at=c.predicate, proof=proof,
                cites=[c.predicate, proof])
        for query_id, proof in c.rejects.items():
            rejects[(c.id, query_id)] = add(
                id=f"candidate/{c.id}/rejects/{query_id}", kind="candidate-rejects", candidate=c.id, query=query_id,
                goal=f"¬ {goals.reference(goals.queries[query_id], CANDIDATE)}", at=c.predicate, proof=proof,
                cites=[c.predicate, proof])
        for member, proof in c.violates.items():
            add(id=f"candidate/{c.id}/violates/{member}", kind="candidate-violates", candidate=c.id, member=member,
                goal=f"¬ {_app(goals.members[member].statement, CANDIDATE)}", at=c.predicate, proof=proof,
                cites=[c.predicate, proof])
        for query_id, proof in c.holds.items():
            add(id=f"candidate/{c.id}/holds/{query_id}", kind="candidate-holds", candidate=c.id, query=query_id,
                goal=goals.reference(goals.queries[query_id], CANDIDATE), at=c.predicate, proof=proof,
                cites=[c.predicate, proof])
    reductions: dict[str, Obligation] = {}
    evaluate_tabulate: Obligation | None = None
    if spec.order is not None:
        evaluate_tabulate, reductions = _order_obligations(spec, goals, add, original, proposals)
    for scope in spec.scopes:
        for q in spec.queries:
            if (scope.id, q.id) in protection:
                prot = protection[(scope.id, q.id)]
                parts = [original[m] for m in scope.members]
                add(id=f"judgment/protected/{scope.id}/{q.id}", kind="judgment-protected", scope=scope.id,
                    query=q.id,
                    goal=(f"(∀ P : {spec.interface.predicate}, {goals.gamma(scope, 'P')} → "
                          f"{goals.reference(q, 'P')}) ∧ ({goals.gamma(scope, d)})"),
                    proof=f"⟨{prot.lean}, {_tuple([o.lean for o in parts])}⟩",
                    components=[prot.id, *(o.id for o in parts)])
            for c in spec.candidates:
                if (c.id, q.id) not in rejects or any((c.id, m) not in model for m in scope.members):
                    continue
                parts = [model[(c.id, m)] for m in scope.members]
                rej = rejects[(c.id, q.id)]
                add(id=f"judgment/separated/{scope.id}/{q.id}/{c.id}", kind="judgment-separated", scope=scope.id,
                    query=q.id, candidate=c.id,
                    goal=f"({goals.gamma(scope, CANDIDATE)}) ∧ ¬ {goals.reference(q, CANDIDATE)}", at=c.predicate,
                    proof=f"⟨{_tuple([o.lean for o in parts])}, {rej.lean}⟩",
                    components=[*(o.id for o in parts), rej.id])
    if evaluate_tabulate is not None:
        judgments = [o for o in out if o.kind == "judgment-protected"]
        _family_obligations(spec, goals, add, evaluate_tabulate, reductions, judgments)
    _vacuity_obligations(spec, goals, add)
    return out


type _Add = Callable[..., Obligation]
SIDE: str = "by decide +kernel"  # the only way a rule's or a reduction's side condition is discharged


def _order_obligations(spec: ProtectionSpec, goals: _Goals, add: _Add, original: dict[str, Obligation],
                       proposals: Proposals) -> tuple[Obligation, dict[str, Obligation]]:
    """The side conditions of the order, the reduction of each query, the rules on each generated candidate and
    the judgments they give. Returns the evaluate/tabulate obligation and the reductions."""
    order = spec.order
    assert order is not None
    t, x = spec.interface.predicate, order.point
    below, evaluate, tabulate = order.below, order.evaluate, order.tabulate
    law = goals.members[order.law].statement
    refl = add(id="order/refl", kind="order", goal=f"∀ x : ({x}), {_app(below, 'x', 'x')}", proof=order.refl,
               cites=[order.refl])
    trans = add(id="order/trans", kind="order",
                goal=f"∀ x y z : ({x}), {_app(below, 'x', 'y')} → {_app(below, 'y', 'z')} → {_app(below, 'x', 'z')}",
                proof=order.trans, cites=[order.trans])
    evtab = add(id="order/evaluate-tabulate", kind="order",
                goal=f"∀ (p : ({x}) → Prop) (x : ({x})), {_app(evaluate, _app(tabulate, 'p'), 'x')} ↔ p x",
                proof=order.evaluate_tabulate or "fun _ _ => Iff.rfl",
                cites=[order.evaluate_tabulate] if order.evaluate_tabulate else [])
    law_ob = add(id="order/law", kind="order", member=order.law,
                 goal=(f"∀ P : {t}, {_app(law, 'P')} ↔ ∀ a b : ({x}), {_app(below, 'a', 'b')} → "
                       f"{_app(evaluate, 'P', 'b')} → {_app(evaluate, 'P', 'a')}"),
                 proof=order.law_iff, cites=[order.law_iff])
    upward: dict[str, Obligation] = {}
    for member, proof in order.upward.items():
        h = goals.members[member].statement
        upward[member] = add(
            id=f"order/upward/{member}", kind="order", member=member,
            goal=(f"∀ P Q : {t}, (∀ y : ({x}), {_app(evaluate, 'P', 'y')} → {_app(evaluate, 'Q', 'y')}) → "
                  f"{_app(h, 'P')} → {_app(h, 'Q')}"),
            proof=proof, cites=[proof])
    reductions: dict[str, Obligation] = {}
    candidates = {c.query: c for c in generated_candidates(spec)}
    for q in spec.queries:
        x_q = _app(order.input, *q.arguments)
        reference = f"(fun P => {goals.reference(q, 'P')})"
        reductions[q.id] = add(
            id=f"generated/{q.id}/reduction", kind="order", query=q.id,
            goal=f"∀ P : {t}, {goals.reference(q, 'P')} ↔ {_app(evaluate, 'P', x_q)}",
            proof=_app(order.reduction, *q.arguments, SIDE), cites=[order.reduction])
        c = candidates[q.id]

        def judgments_of(label: str, h_id: str, kind: Literal["separates", "protects"], rule_ob: Obligation) -> None:
            h = goals.members[h_id].statement
            for scope, member in spec.ordered_scopes():
                if member != h_id:
                    continue
                separation, protection = goals.reorder(scope, member)
                if kind == "separates":
                    add(id=f"judgment/separated/{scope.id}/{q.id}/{GENERATED}:{label}", kind="judgment-separated",
                        scope=scope.id, query=q.id, candidate=GENERATED, at=c.lean, requires=[c.label],
                        goal=f"({goals.gamma(scope, CANDIDATE)}) ∧ ¬ {goals.reference(q, CANDIDATE)}",
                        proof=(f"({separation}) (Refuto.Protection.avoid_separates ({below}) ({evaluate}) "
                               f"({tabulate}) {refl.lean} {trans.lean} {evtab.lean} ({h}) ({law}) {reference} "
                               f"{law_ob.lean} ({x_q}) {reductions[q.id].lean} {rule_ob.lean})"),
                        components=[refl.id, trans.id, evtab.id, law_ob.id, reductions[q.id].id, rule_ob.id])
                elif member in upward:
                    parts = [original[m] for m in scope.members]
                    add(id=f"judgment/protected/{scope.id}/{q.id}/{GENERATED}:{label}", kind="judgment-protected",
                        scope=scope.id, query=q.id, candidate=GENERATED,
                        goal=(f"(∀ P : {t}, {goals.gamma(scope, 'P')} → {goals.reference(q, 'P')}) ∧ "
                              f"({goals.gamma(scope, spec.interface.original)})"),
                        proof=(f"⟨({protection}) (Refuto.Protection.avoid_protects ({below}) ({evaluate}) "
                               f"({tabulate}) {evtab.lean} ({h}) ({law}) {reference} {law_ob.lean} "
                               f"{upward[member].lean} ({x_q}) {reductions[q.id].lean} {rule_ob.lean}), "
                               f"{_tuple([o.lean for o in parts])}⟩"),
                        components=[evtab.id, law_ob.id, upward[member].id, reductions[q.id].id, rule_ob.id,
                                    *(o.id for o in parts)])

        def rule_goal(h_id: str, kind: Literal["separates", "protects"]) -> str:
            h = goals.members[h_id].statement
            return _app(h, CANDIDATE) if kind == "separates" else f"¬ {_app(h, CANDIDATE)}"

        for rule in spec.rules:
            judgments_of(rule.id, rule.member, rule.kind, add(
                id=f"generated/{q.id}/rule/{rule.id}", kind="generated-rule", query=q.id, member=rule.member,
                candidate=GENERATED, goal=rule_goal(rule.member, rule.kind), at=c.lean, requires=[c.label],
                proof=_app(rule.lemma, *q.arguments, SIDE), cites=[rule.lemma]))
        for n, proposed in enumerate((r for r in proposals.rules if r.query == q.id), 1):
            # The proof is the theorem the obligations file adds from the proposed expression (`obligations_file`).
            judgments_of(f"proposed:{proposed.id}", proposed.member, proposed.kind, add(
                id=f"generated/{q.id}/proposed/{proposed.id}", kind="proposed-rule", query=q.id,
                member=proposed.member, candidate=GENERATED, goal=rule_goal(proposed.member, proposed.kind),
                at=c.lean, requires=[c.label], proof=f"refuto_proposed_{n}_{c.lean}"))
    return evtab, reductions


# The host's own attempts at the vacuity goals: fixed tactics, no supplied proof. A failed attempt says nothing.
VACUITY_TACTIC: dict[VacuityKind, str] = {
    "unconditional": "by intro P; first | trivial | (intro h; exact h) | simp",
    "restates": "by intro P; first | exact Iff.rfl | simp",
    "pins": "by intro P h; first | exact h | exact h.symm | simpa using h",
}


def _vacuity_obligations(spec: ProtectionSpec, goals: _Goals, add: _Add) -> None:
    """Goals whose proof makes a protection hold for a trivial reason: `∀ P, R_q P` with no premise, a member
    equivalent to `R_q`, or a member that pins `P = D`. They are data beside the judgments, never part of one."""
    t, d = spec.interface.predicate, spec.interface.original
    for q in spec.queries:
        add(id=f"vacuity/unconditional/{q.id}", kind="vacuity-unconditional", query=q.id,
            goal=f"∀ P : {t}, {goals.reference(q, 'P')}", proof=VACUITY_TACTIC["unconditional"])
    for m in spec.interface.members:
        for q in spec.queries:
            add(id=f"vacuity/restates/{m.id}/{q.id}", kind="vacuity-restates", member=m.id, query=q.id,
                goal=f"∀ P : {t}, {_app(m.statement, 'P')} ↔ {goals.reference(q, 'P')}",
                proof=VACUITY_TACTIC["restates"])
        add(id=f"vacuity/pins/{m.id}", kind="vacuity-pins", member=m.id,
            goal=f"∀ P : {t}, {_app(m.statement, 'P')} → P = ({d})", proof=VACUITY_TACTIC["pins"])


def vacuity(spec: ProtectionSpec, scope: Scope, query: Query, accepted: Collection[str]) -> list[str]:
    """Why a judgment of `scope` and `query` holds for a trivial reason, from the accepted vacuity obligations."""
    flags: list[str] = []
    if f"vacuity/unconditional/{query.id}" in accepted:
        flags.append("unconditional: the reference holds of every P, with no premise")
    for m in scope.members:
        if f"vacuity/restates/{m}/{query.id}" in accepted:
            flags.append(f"restates: member {m} is equivalent to the reference")
        if f"vacuity/pins/{m}" in accepted:
            flags.append(f"pins: member {m} admits only P = D")
    return flags


def _family_obligations(spec: ProtectionSpec, goals: _Goals, add: _Add, evtab: Obligation,
                        reductions: dict[str, Obligation], judgments: Sequence[Obligation]) -> None:
    """For each pair of queries with the same observation, and each protection judgment of the first: no
    interpretation that sees only the observation separates the second."""
    order = spec.order
    assert order is not None
    scopes = {s.id: s for s in spec.scopes}
    for o in spec.observations:
        lift = _app(order.tabulate, f"fun z => f ({_app(o.observe, 'z')})")
        for same in o.same:
            q_forced, q_query = goals.queries[same.forced], goals.queries[same.query]
            x_forced, x_query = _app(order.input, *q_forced.arguments), _app(order.input, *q_query.arguments)
            same_ob = add(id=f"observation/{o.id}/same/{same.forced}/{same.query}", kind="order",
                          goal=f"{_app(o.observe, x_forced)} = {_app(o.observe, x_query)}", proof=same.proof,
                          cites=[same.proof])
            for judgment in judgments:
                if judgment.query != same.forced or judgment.scope is None:
                    continue
                scope = scopes[judgment.scope]
                suffix = judgment.id.removeprefix(f"judgment/protected/{scope.id}/{same.forced}")
                add(id=f"family/{o.id}/{scope.id}/{same.query}/from/{same.forced}{suffix}", kind="family-forced",
                    scope=scope.id, query=same.query, candidate=o.id,
                    goal=(f"∀ f : ({o.codomain}) → Prop, {goals.gamma(scope, lift)} → "
                          f"{goals.reference(q_query, lift)}"),
                    proof=(f"Refuto.Protection.observation_forced ({order.evaluate}) ({order.tabulate}) {evtab.lean} "
                           f"(fun P => {goals.gamma(scope, 'P')}) (fun P => {goals.reference(q_forced, 'P')}) "
                           f"(fun P => {goals.reference(q_query, 'P')}) ({o.observe}) ({x_forced}) ({x_query}) "
                           f"{reductions[same.forced].lean} {reductions[same.query].lean} {judgment.lean}.1 "
                           f"{same_ob.lean}"),
                    components=[evtab.id, reductions[same.forced].id, reductions[same.query].id, judgment.id,
                                same_ob.id])


def independence_roots(spec: ProtectionSpec) -> list[tuple[IndependenceRole, str]]:
    """The constants whose meaning must not reach an abstracted one: what Γ and R say apart from P."""
    roots: list[tuple[IndependenceRole, str]] = [("predicate-type", spec.interface.predicate)]
    roots += [("member", m.statement) for m in spec.interface.members]
    roots.append(("reference", spec.reference.template))
    roots += [("query-argument", a) for q in spec.queries for a in q.arguments]
    if spec.order is not None:  # the generated candidates are built from these; an observation may read D
        order = spec.order
        roots += [("order", name) for name in (order.point, order.below, order.evaluate, order.tabulate, order.input)]
    return list(dict.fromkeys(roots))


def _name_literal(name: str) -> str:
    return f"`{name}"


def _goal_definitions(spec: ProtectionSpec, obs: Sequence[Obligation]) -> list[str]:
    """One reducible definition per goal; a goal about a candidate is a function of it. Both files declare these
    and report their values, and each theorem of Obligations.lean is stated as one of them."""
    lines: list[str] = []
    for c in generated_candidates(spec):
        lines.append(f"abbrev {c.lean} : {spec.interface.predicate} := {c.term}")
        lines.append(f"run_cmd Refuto.Protection.reportStatement \"{c.label}\" {_name_literal(c.lean)}")
    for ob in obs:
        if ob.at is None:
            lines.append(f"abbrev refuto_goal_{ob.lean} : Prop := {ob.goal}")
        else:
            lines.append(f"abbrev refuto_goal_{ob.lean} : ({spec.interface.predicate}) → Prop := "
                         f"fun {CANDIDATE} => {ob.goal}")
        lines.append(f"run_cmd Refuto.Protection.reportStatement \"{ob.id}\" {_name_literal('refuto_goal_' + ob.lean)}")
    return lines


def goals_file(spec: ProtectionSpec, obs: Sequence[Obligation]) -> str:
    """Elaborate each goal without the supplied modules, and check the abstraction."""
    lines = [*(f"import {m}" for m in (*spec.background.imports, *spec.interface_modules(), HELPER_MODULE)), ""]
    lines += _goal_definitions(spec, obs)
    roots = ", ".join(_name_literal(name) for _, name in independence_roots(spec))
    targets = ", ".join(_name_literal(name) for name in spec.interface.abstracts)
    lines.append(f"run_cmd Refuto.Protection.reportIndependence [{roots}] [{targets}]")
    return "\n".join(lines) + "\n"


def _lean_string(text: str) -> str:
    """A Lean string literal of ASCII `text` (a JSON document with `ensure_ascii`): only `\\` and `"` need escaping."""
    if not text.isascii() or any(c in text for c in "\n\r\t"):
        raise ValueError("a proposed proof must be serialised as one line of ASCII")
    return '"' + text.replace("\\", "\\\\").replace('"', '\\"') + '"'


def obligations_file(spec: ProtectionSpec, obs: Sequence[Obligation], proposals: Proposals = Proposals()) -> str:
    """Cite the supplied proofs for the same goals; report axioms, the kernel, the statements and the replay. Each
    proposed rule's expression is first added as a theorem of its host-stated goal (`ProtectionProposed.lean`)."""
    modules = (*spec.interface_modules(), *spec.supplied.modules, HELPER_MODULE)
    lines = [*(f"import {m}" for m in (*spec.background.imports, *modules)), "import Lean", ""]
    lines += _goal_definitions(spec, obs)
    lines.append("")
    proposed = {(r.query, r.id): r for r in proposals.rules}
    if any(ob.kind == "proposed-rule" for ob in obs):
        lines += [EXPR.read_text(), PROPOSED_HELPER.read_text()]
    for ob in obs:
        if ob.kind == "proposed-rule":
            assert ob.query is not None and ob.at is not None
            rule = proposed[(ob.query, ob.id.removeprefix(f"generated/{ob.query}/proposed/"))]
            lines.append(f"run_cmd Refuto.Protection.addProposed {_name_literal(ob.proof)} "
                         f"{_name_literal('refuto_goal_' + ob.lean)} {_name_literal(ob.at)} "
                         f"{_lean_string(json.dumps(rule.proof.model_dump(mode='json'), separators=(',', ':')))}")
    for ob in obs:
        statement = f"refuto_goal_{ob.lean}" if ob.at is None else f"refuto_goal_{ob.lean} ({ob.at})"
        lines.append(f"theorem {ob.lean} : {statement} := {ob.proof}")
    lines.append("")
    lines += [f"#print axioms {ob.lean}" for ob in obs]
    lines.append(f"run_cmd Refuto.Protection.reportReplay [{', '.join(_name_literal(m) for m in modules)}]")
    return "\n".join(lines) + kernel_query([ob.lean for ob in obs])


# ---------------------------------------------------------------- reports


class LeanReport(_Model):
    statements: dict[str, str | None]  # obligation id -> elaborated expression
    independence: dict[str, tuple[IndependenceStatus, list[str]]]
    replay: tuple[ReplayStatus, str]


def read_reports(output: str) -> LeanReport:
    statements: dict[str, str | None] = {}
    independence: dict[str, tuple[IndependenceStatus, list[str]]] = {}
    replay: tuple[ReplayStatus, str] = ("not-reported", "")
    for line in output.splitlines():
        if not line.startswith(REPORT_PREFIX):
            continue
        row = json.loads(line.removeprefix(REPORT_PREFIX))
        if row["kind"] == "statement":
            statements[row["label"]] = row["expr"]
        elif row["kind"] == "independence":
            independence[row["constant"]] = (row["status"], row.get("path", []))
        elif row["kind"] == "replay":
            replay = (row["status"], row.get("detail", row.get("module", "")))
    return LeanReport(statements=statements, independence=independence, replay=replay)


class ObligationRecord(_Model):
    obligation: Obligation
    status: ObligationStatus
    detail: str
    axioms: list[str] | None
    elaborated: str | None  # the goal as Lean elaborated it without the supplied modules


class IndependenceRecord(_Model):
    role: IndependenceRole
    constant: str
    status: IndependenceStatus
    path: list[str]


class Agreement(_Model):
    query: str
    status: AgreementStatus
    obligation: str


class Judgment(_Model):
    scope: str
    query: str
    verdict: Verdict
    evidence: list[str]  # the accepted judgment obligations
    reasons: list[str]  # why the verdict is unknown; empty otherwise
    # Why the judgment holds for a trivial reason (`vacuity`), from accepted vacuity obligations; data, never a verdict.
    vacuous: list[str] = []


class FamilyJudgment(_Model):
    """No interpretation that sees only the observation of an input, and models the scope, rejects the query."""

    observation: str
    scope: str
    query: str
    verdict: Literal["forced", "unknown"]
    evidence: list[str]


class MemberRecord(_Model):
    id: str
    statement: str
    source: MemberSource
    at_original: str


class ProtectionRecord(_Model):
    schema_version: int = SCHEMA
    upstream: str
    commit: str  # "" for a project audited in place, which has no pin
    toolchain: str
    imports: list[str]
    inputs: dict[str, str]  # path under inputs/ -> sha256
    interface: str
    predicate: str
    original: str
    abstracts: list[str]
    members: list[MemberRecord]
    reference: str
    reference_origin: str
    scopes: dict[str, list[str]]
    queries: dict[str, list[str]]
    supplied_modules: list[str]
    independence: list[IndependenceRecord]
    replay: ReplayStatus
    replay_detail: str
    realized: dict[str, bool]  # scope -> every member of it proved at D
    obligations: list[ObligationRecord]
    agreements: list[Agreement]
    judgments: list[Judgment]
    generated: dict[str, str | None] = {}  # generated candidate label -> its elaborated expression
    families: list[FamilyJudgment] = []
    claim: str | None = None  # Reference.claim; None in a record written before it
    binding: SpecBinding | None = None  # Background.binding; None in a record written before it


def _sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def stage_inputs(spec_path: Path, spec: ProtectionSpec, inputs: Path, proposals: Path | None = None) -> dict[str, str]:
    """Copy the spec, the interface and supplied modules, the helper and any proposed rules under `inputs`; return
    their hashes."""
    root = spec_path.parent
    files: dict[str, Path] = {SPEC_COPY: spec_path}
    if proposals is not None:
        load_proposals(proposals, spec)
        files[PROPOSALS] = proposals
    for module in (*spec.interface.modules, *spec.supplied.modules):
        source = root / module_file(module)
        if not source.is_file():
            raise ProtectionError(f"{spec_path}: module {module} has no file {source}")
        files[module_file(module).as_posix()] = source
    files[module_file(HELPER_MODULE).as_posix()] = HELPER
    for rel, source in files.items():
        (inputs / rel).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, inputs / rel)
    written = [module_file(GENERATED_MODULE).as_posix()] if spec.interface.generate is not None else []
    for rel in written:
        (inputs / rel).parent.mkdir(parents=True, exist_ok=True)
        (inputs / rel).write_text(generated_module(spec))
    return {rel: _sha256(inputs / rel) for rel in sorted([*files, *written])}


def _check_upstream(up: Package) -> tuple[str, str]:
    """The pinned commit and toolchain of a registry upstream; for a project, no commit and its toolchain."""
    if up.pin is None:
        return "", up.toolchain
    commit, toolchain = up.pin
    found = (up.host_dir / "lean-toolchain").read_text().strip()
    if found != toolchain:
        raise ProtectionError(f"upstream {up.name}: lean-toolchain is {found}, pinned {toolchain}")
    return commit, toolchain


def check(spec: ProtectionSpec, inputs: Path, work: Path, lean: Lean, timeout: float) -> tuple[
        list[ObligationRecord], LeanReport, LeanReport]:
    """Compile the modules under `inputs` into `work/overlay` and run the two files; read what Lean reported."""
    overlay = work / "overlay"
    overlay.mkdir(parents=True, exist_ok=True)
    for module in (HELPER_MODULE, *spec.interface_modules()):
        if not lean.compile(inputs, module_file(module).as_posix(), overlay, work / "logs"):
            raise ProtectionError(f"frozen module {module} does not compile; see {work / 'logs'}")
    supplied_ok = all(lean.compile(inputs, module_file(m).as_posix(), overlay, work / "logs")
                      for m in spec.supplied.modules)
    proposals = load_proposals(inputs / PROPOSALS, spec) if (inputs / PROPOSALS).is_file() else Proposals()
    obs = obligations(spec, proposals)
    jobs: list[tuple[Path, str]] = [(work / "goals", goals_file(spec, obs))]
    if supplied_ok:
        jobs.append((work / "obligations", obligations_file(spec, obs, proposals)))
    with ThreadPoolExecutor(len(jobs)) as pool:
        results = list(pool.map(lambda job: lean.run(job[0], job[1], overlay=overlay, timeout=timeout), jobs))
    for (job, _), res in zip(jobs, results, strict=True):
        if ending(res, job / "lean.log") == "stopped":
            raise LeanInvocationError(f"Lean was stopped after {timeout} s; see {job / 'lean.log'}")
    clean = read_reports(results[0].output)
    if not supplied_ok:
        cited = LeanReport(statements={}, independence={}, replay=("not-reported", "a supplied module does not compile"))
        return [ObligationRecord(obligation=ob, status="rejected", detail="a supplied module does not compile",
                                 axioms=None, elaborated=clean.statements.get(ob.id)) for ob in obs], clean, cited
    output = results[1].output
    cited = read_reports(output)
    records: list[ObligationRecord] = []
    status: dict[str, ObligationStatus] = {}
    for ob in obs:
        axioms = axioms_of(output, ob.lean)
        expected = clean.statements.get(ob.id)
        if expected is None:
            detail = "the goal does not elaborate from the frozen inputs"
        elif cited.statements.get(ob.id) != expected:
            detail = "the goal elaborates differently next to the supplied modules"
        elif moved := [c for c in ob.requires
                       if clean.statements.get(c) is None or cited.statements.get(c) != clean.statements.get(c)]:
            detail = f"the generated candidate elaborates differently next to the supplied modules: {', '.join(moved)}"
        elif ob.kind == "generated-rule" and axioms is not None and "sorryAx" in axioms:
            detail = "the rule does not apply: its side condition is not decided true, or the lemma does not check"
        elif ob.kind.startswith("vacuity-") and axioms is not None and "sorryAx" in axioms:
            detail = "not established: the host's tactics did not prove it, which says nothing"
        elif axioms is None:
            detail = "no single axiom report"
        elif "sorryAx" in axioms:
            detail = "the cited proof does not check"
        elif bad := [a for a in axioms if a not in ALLOWED]:
            detail = f"disallowed axioms: {' '.join(bad)}"
        elif not in_kernel(output, ob.lean):
            detail = "not accepted by the kernel"
        elif cited.replay[0] != "ok":
            detail = f"kernel replay of the modules: {cited.replay[0]}"
        elif bad_parts := [c for c in ob.components if status.get(c) != "accepted"]:
            detail = f"composed from rejected obligations: {', '.join(bad_parts)}"
        else:
            detail = ""
        status[ob.id] = "accepted" if not detail else "rejected"
        records.append(ObligationRecord(obligation=ob, status=status[ob.id], detail=detail or " ".join(axioms or []),
                                        axioms=axioms, elaborated=expected))
    return records, clean, cited


def judge(spec: ProtectionSpec, records: Sequence[ObligationRecord],
          independence: Sequence[IndependenceRecord]) -> tuple[list[Judgment], list[Agreement], dict[str, bool],
                                                               list[FamilyJudgment]]:
    """The verdict of every scope and query from the accepted obligations alone."""
    by_id = {r.obligation.id: r for r in records}
    accepted = {i for i, r in by_id.items() if r.status == "accepted"}
    leaks = [f"{i.constant} reaches {i.path[-1]}" if i.path else f"{i.constant}: {i.status}"
             for i in independence if i.status != "independent"]
    realized = {s.id: all(f"original/{m}" in accepted for m in s.members) for s in spec.scopes}
    agreements = [Agreement(query=q.id, obligation=f"original/agrees/{q.id}",
                            status="holds" if f"original/agrees/{q.id}" in accepted else "not-established")
                  for q in spec.queries]
    judgments: list[Judgment] = []
    def accepted_of(kind: ObligationKind, scope: Scope, q: Query) -> list[str]:
        return [r.obligation.id for r in records if r.obligation.kind == kind and r.obligation.scope == scope.id
                and r.obligation.query == q.id and r.obligation.id in accepted]

    for scope in spec.scopes:
        for q in spec.queries:
            prots = accepted_of("judgment-protected", scope, q)
            seps = accepted_of("judgment-separated", scope, q)
            if prots and seps:
                raise IntegrityError(f"scope {scope.id}, query {q.id}: both {prots[0]} and {seps[0]} were accepted")
            if leaks:
                judgments.append(Judgment(scope=scope.id, query=q.id, verdict="unknown", evidence=[],
                                          reasons=[f"the interface is not abstracted from D: {', '.join(leaks)}"]))
            elif prots:
                judgments.append(Judgment(scope=scope.id, query=q.id, verdict="protected", evidence=prots, reasons=[],
                                          vacuous=vacuity(spec, scope, q, accepted)))
            elif seps:
                judgments.append(Judgment(scope=scope.id, query=q.id, verdict="separated", evidence=seps, reasons=[]))
            else:
                judgments.append(Judgment(scope=scope.id, query=q.id, verdict="unknown", evidence=[],
                                          reasons=_unknown_reasons(spec, scope, q, by_id)))
    families: list[FamilyJudgment] = []
    queries = {q.id: q for q in spec.queries}
    for o in spec.observations:
        for scope in spec.scopes:
            for q_id in dict.fromkeys(same.query for same in o.same):
                forced = [r.obligation.id for r in records if r.obligation.kind == "family-forced"
                          and r.obligation.candidate == o.id and r.obligation.scope == scope.id
                          and r.obligation.query == queries[q_id].id and r.obligation.id in accepted]
                families.append(FamilyJudgment(observation=o.id, scope=scope.id, query=q_id,
                                               verdict="forced" if forced and not leaks else "unknown",
                                               evidence=[] if leaks else forced))
    return judgments, agreements, realized, families


def _unknown_reasons(spec: ProtectionSpec, scope: Scope, q: Query, by_id: dict[str, ObligationRecord]) -> list[str]:
    reasons: list[str] = []
    for ordered, member in spec.ordered_scopes():
        if ordered.id != scope.id:
            continue
        rules = [r for r in spec.rules if r.member == member]
        if not rules:
            reasons.append(f"no rule decides {member} on the generated candidate")
        for rule in rules:
            ob = by_id[f"generated/{q.id}/rule/{rule.id}"]
            if ob.status != "accepted":
                reasons.append(f"rule {rule.id}: {ob.detail}")
            elif rule.kind == "protects" and spec.order is not None and member not in spec.order.upward:
                reasons.append(f"rule {rule.id} applies but no proof that {member} is upward")
            else:
                judgment = by_id.get(f"judgment/{'separated' if rule.kind == 'separates' else 'protected'}/"
                                     f"{scope.id}/{q.id}/{GENERATED}:{rule.id}")
                if judgment is not None:
                    reasons.append(f"rule {rule.id} applies but the judgment is rejected: {judgment.detail}")
    for r in by_id.values():
        if r.obligation.kind == "proposed-rule" and r.obligation.query == q.id and r.status != "accepted":
            reasons.append(f"proposed rule {r.obligation.id.removeprefix(f'generated/{q.id}/proposed/')}: {r.detail}")
    prot = by_id.get(f"protection/{scope.id}/{q.id}")
    if prot is None:
        reasons.append("no protection proof supplied")
    elif prot.status != "accepted":
        reasons.append(f"protection proof rejected: {prot.detail}")
    else:
        missing = [m for m in scope.members if by_id[f"original/{m}"].status != "accepted"]
        reasons.append(f"protection proof accepted but the interface is not realized at D: {', '.join(missing)}")
    rejecting = [c for c in spec.candidates if q.id in c.rejects]
    if not rejecting and spec.order is None:
        reasons.append("no candidate rejects the query")
    for c in rejecting:
        missing = [m for m in scope.members if m not in c.models]
        failed = [f"{k}: {by_id[k].detail}" for k in (*(f"candidate/{c.id}/model/{m}" for m in scope.members
                                                         if m in c.models), f"candidate/{c.id}/rejects/{q.id}")
                  if by_id[k].status != "accepted"]
        if missing:
            reasons.append(f"candidate {c.id}: no model proof of {', '.join(missing)}")
        reasons += [f"candidate {c.id}: {f}" for f in failed]
    return reasons


def _independence(spec: ProtectionSpec, clean: LeanReport) -> list[IndependenceRecord]:
    return [IndependenceRecord(role=role, constant=name,
                               status=clean.independence.get(name, ("not-reported", []))[0],
                               path=clean.independence.get(name, ("not-reported", []))[1])
            for role, name in independence_roots(spec)]


def run(spec_path: Path, run_dir: Path, *, upstream: Package | None = None, timeout: float = 1800,
        proposals: Path | None = None) -> ProtectionRecord:
    """Check a protection spec in a fresh run directory and write `RECORD` there. `upstream` is the package to check
    against; by default the spec's pinned upstream. `proposals` (a `Proposals` file) adds proposed rules, copied to
    the inputs so that replay checks them again."""
    spec = load_spec(spec_path)
    if run_dir.exists():
        raise ProtectionError(f"{run_dir} exists; give a fresh run directory")
    up = upstream or load_upstream(spec.background.upstream)
    commit, toolchain = _check_upstream(up)
    run_dir.mkdir(parents=True)
    hashes = stage_inputs(spec_path, spec, run_dir / INPUTS, proposals)
    record = _evaluate(spec, run_dir / INPUTS, run_dir / "work", up, commit, toolchain, hashes, timeout)
    (run_dir / RECORD).write_text(record.model_dump_json(indent=2) + "\n")
    return record


def _evaluate(spec: ProtectionSpec, inputs: Path, work: Path, up: Package, commit: str, toolchain: str,
              hashes: dict[str, str], timeout: float) -> ProtectionRecord:
    lean = Lean(up, work / "cache")
    records, clean, cited = check(spec, inputs, work, lean, timeout)
    independence = _independence(spec, clean)
    judgments, agreements, realized, families = judge(spec, records, independence)
    return ProtectionRecord(
        upstream=up.name, commit=commit, toolchain=toolchain, imports=spec.background.imports, inputs=hashes,
        interface=spec.interface.id, predicate=spec.interface.predicate, original=spec.interface.original,
        abstracts=spec.interface.abstracts,
        members=[MemberRecord(id=m.id, statement=m.statement, source=m.source, at_original=m.at_original)
                 for m in spec.interface.members],
        reference=spec.reference.id, reference_origin=spec.reference.origin,
        scopes={s.id: s.members for s in spec.scopes}, queries={q.id: q.arguments for q in spec.queries},
        supplied_modules=spec.supplied.modules, independence=independence, replay=cited.replay[0],
        replay_detail=cited.replay[1], realized=realized, obligations=records, agreements=agreements,
        judgments=judgments, generated={c.label: clean.statements.get(c.label) for c in generated_candidates(spec)},
        families=families, claim=spec.reference.claim, binding=spec.background.binding)


# ---------------------------------------------------------------- replay


class ReplayResult(_Model):
    run_dir: str
    replay_dir: str
    mismatches: list[str]
    judgments: list[Judgment]


def is_run(run_dir: Path) -> bool:
    return (run_dir / RECORD).is_file() and (run_dir / INPUTS / SPEC_COPY).is_file()


def replay(run_dir: Path, *, upstream: Package | None = None, timeout: float = 1800) -> ReplayResult:
    """Check the record of `run_dir` again from its copied inputs, in a fresh Lean process and overlay."""
    try:
        saved = ProtectionRecord.model_validate_json((run_dir / RECORD).read_bytes())
    except ValueError as err:
        raise ProtectionError(f"{run_dir / RECORD}: {err}") from err
    inputs = run_dir / INPUTS
    spec = load_spec(inputs / SPEC_COPY)
    mismatches: list[str] = []
    for rel, digest in saved.inputs.items():
        if not (inputs / rel).is_file() or _sha256(inputs / rel) != digest:
            mismatches.append(f"input {rel} differs from the recorded one")
    if spec.interface.generate is not None and (
            not (inputs / module_file(GENERATED_MODULE)).is_file()
            or (inputs / module_file(GENERATED_MODULE)).read_text() != generated_module(spec)):
        mismatches.append("the generated interface module is not the one the spec gives")
    if saved.queries != {q.id: q.arguments for q in spec.queries}:
        mismatches.append("the recorded queries differ from the spec's")
    if saved.scopes != {s.id: s.members for s in spec.scopes}:
        mismatches.append("the recorded scopes differ from the spec's")
    up = upstream or load_upstream(spec.background.upstream)
    commit, toolchain = _check_upstream(up)
    if (saved.upstream, saved.commit, saved.toolchain) != (up.name, commit, toolchain):
        mismatches.append("the pinned upstream differs from the recorded one")
    if mismatches:  # the record is not one of these inputs: nothing it claims can be checked
        return ReplayResult(run_dir=str(run_dir), replay_dir="", mismatches=mismatches, judgments=[])
    attempt = 1
    while (run_dir / f"replay-{attempt}").exists():
        attempt += 1
    fresh_dir = run_dir / f"replay-{attempt}"
    fresh = _evaluate(spec, inputs, fresh_dir, up, commit, toolchain, saved.inputs, timeout)
    (fresh_dir / RECORD).write_text(fresh.model_dump_json(indent=2) + "\n")
    goals = {r.obligation.id: (r.obligation.goal, r.obligation.proof) for r in fresh.obligations}
    for r in saved.obligations:
        ob = r.obligation
        if goals.get(ob.id) != (ob.goal, ob.proof):
            mismatches.append(f"obligation {ob.id}: the recorded goal or proof is not the one the spec gives")
    if [r.obligation.id for r in saved.obligations] != [r.obligation.id for r in fresh.obligations]:
        mismatches.append("the recorded obligations are not the ones the spec gives")
    statuses = {r.obligation.id: r.status for r in fresh.obligations}
    for r in saved.obligations:
        if r.obligation.id in statuses and statuses[r.obligation.id] != r.status:
            mismatches.append(f"obligation {r.obligation.id}: recorded {r.status}, replayed {statuses[r.obligation.id]}")
    if saved.judgments != fresh.judgments:
        mismatches.append("the recorded verdicts differ from the replayed ones")
    if saved.agreements != fresh.agreements:
        mismatches.append("the recorded original agreement differs from the replayed one")
    if saved.generated != fresh.generated:
        mismatches.append("the recorded generated candidates differ from the replayed ones")
    if saved.families != fresh.families:
        mismatches.append("the recorded observation verdicts differ from the replayed ones")
    if (saved.claim, saved.binding) != (fresh.claim, fresh.binding):
        mismatches.append("the recorded claim or binding differs from the spec's")
    return ReplayResult(run_dir=str(run_dir), replay_dir=str(fresh_dir), mismatches=mismatches,
                        judgments=fresh.judgments)
