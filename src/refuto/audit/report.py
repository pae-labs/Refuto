"""One record per binding: what each step of docs/theory.md found for a published declaration.

The record is derived from what the step commands already wrote, as
`reading-outcomes` is (outcomes.py); nothing is run and no run directory is
migrated:

  hypotheses   `hacking` run directories, or a tar archive of them (step 1)
  definitions  `research` run directories and `research-campaign` directories,
               on the claims the dispatch sends to step 2
  statement    the same runs on statement claims (whole or conjunct) and their readings,
               `prove-readings` (proved.json), the review of readings by
               hand (review.json, checks.statement_review), and `separation`
               (separation.json); `triage second-reading compare`
               (triage.json) adds a second reading to a finding's premises;
               `protection` (protection.json) adds the decided judgments of a
               supplied interface (`interface`): results relative to a scope
               and a query, kept apart from the findings and the step's state
  audit        a proved subject's run directory (or an archived binding run)
               holds the runs listed in audit.json, the binding of its step 1
               run (binding.json), notes on what it did not run and why, and
               in an agent-mode audit the goals its agent arms worked and the
               certificates they replayed: refute findings with `by` set to the
               arm; a step 2 claim an arm proved has its verdict
               (`proved_claims`); a goal no arm certified stays open
               (`no-finding`)

Each step is in exactly one of five states, decided in this order:

  not-applicable  no claim of the binding dispatches to the step
  findings        at least one finding, whatever else is open
  not-run         no input ran anything of the step for this binding
  incomplete      something reached a verdict or an agent arm worked a goal,
                  nothing was found, and some applicable direction or claim
                  has no verdict
  nothing-found   every applicable direction and claim ran to its end

`ran` lists the directions with a verdict, `undetermined` the open ones.
Step 1 reads the declaration itself, so it is never `not-applicable`.

Findings record contradictory hypotheses (`contradiction`), a trivial
predicate that weakens the theorem (`degenerate`), or a disagreement with
the reference (`mismatch`). A separation records the edit and the theorems
it retains. Proved claims and observations have their own lists.

Paths inside the records are relative to an input (`FileRef`); the inputs as
given on the command line are in the header only.
"""
from __future__ import annotations

import json
import tarfile
import tempfile
from collections.abc import Collection, Iterator, Sequence
from contextlib import contextmanager
from dataclasses import dataclass
from pathlib import Path
from typing import TYPE_CHECKING, Literal

from pydantic import BaseModel, ConfigDict, Field, TypeAdapter, model_validator

from .. import manifest
from ..checks import dispatch, gamma as exact_gamma, hypotheses, planted_runs, statement_protect, statement_separate
from ..kernel import targets
from ..checks.dispatch import ClaimShape, ClaimStep, Step
from ..checks.planted_runs import PLANTED_BINDING_FILE, PlantedStatus
from ..checks.published_guards import Skip as GuardSkip
from ..release import bindings, edits
from ..release.edits import Guard
from ..release.published import Declaration
from ..search import loop, refute
from ..search.agent import stage as agent_stage
from . import campaign, coverage, outcomes
from .coverage import BindingCoverage, TargetRecord
from .outcomes import BindingKey, ClaimKey, Direction, InterfaceMember, InterfaceVerdictKind, Outcome, ProvedHow

if TYPE_CHECKING:
    from .project import ProjectAuditRecord


type StepState = Literal["not-applicable", "findings", "not-run", "incomplete", "nothing-found"]
type Form = Literal["contradiction", "degenerate", "mismatch"]
type ReportDirection = Literal["obligations", "axioms", "refute", "prove", "separate"]
type InputKind = Literal["hypotheses", "research", "campaign", "proved", "review", "separation", "protection",
                         "triage", "audit",
                         "planted", "open"]
# Why an audit did not run a step, a direction or a target (audit.json).
type NotRunReason = Literal[
    "not-requested",  # --step left the step out
    "gated",  # the fast tier stops after a step 1 contradiction
    "fast-tier",  # a search (a claim or reading with inputs to sample) or the separation direction
    "no-edits",  # no Stage 0 sample and automatic guarded edits were not requested
    "no-reference",  # the audited declaration has no reference for steps 2 and 3
    "no-source",  # an artifact build has no sources: steps 2 and 3 read the reference against them and rebuild edits
    "unsupported-theory",  # the `interface` walk met a release value the build does not carry (kernel/retain.py)
] | GuardSkip
type UndeterminedReason = Literal[
    "no-run",  # no input covers it
    "incomplete-run",  # a run covers it but stopped before its end, or some obligation gave no verdict
    "statement-unread",  # step 1 stopped at a library definition and planned 0 obligations
    "unrecorded-reading",  # step 1 checked 0 obligations in a plan predating library-head tracking
    "not-run-or-no-verdict",  # outcomes.py: the direction was not run on the claim, or gave no verdict
    "unchecked",  # a search listed the target and checked no candidate for it
    "cut-off",  # a search stopped before every candidate of the target was checked to a verdict
    "not-dispatched",  # no shape record says which step tests the claim
    "no-finding",  # an agent arm was given the claim's goals and certified none; no bound on the search
    "infra-error",  # every agent session on one of the claim's goals met an infrastructure failure, each try
] | NotRunReason
type ObservationVerdict = hypotheses.FindingKind | Literal["library-head"]
type RunKind = Literal["search", "hypotheses", "review"]
type AgentStep = Literal["hypotheses", "definitions", "statement"]  # the steps whose goals an agent arm works
type AgentDirection = Literal["refute", "prove", "obligations"]  # the kind of goal: refute, prove, hypotheses
_ARM_STEPS: dict[AgentDirection, tuple[AgentStep, ...]] = {
    "refute": ("definitions", "statement"), "prove": ("definitions", "statement"), "obligations": ("hypotheses",)}
# Who works an audit's refute goals: the mechanical search, or the [[agents]] arms in its place.
type SearchMode = Literal["mechanical", "agent"]
type BasisSource = Literal[
    "kernel axiom report", "not recorded", "under test", "none: no manuscript is read", "reference",
    "none needed: the claim is about at least one object", "the concept the author means is not trivial",
    "needs a reading of the manuscript", "the reference claim", "replaced by the certificate's B ⊢ ¬κ(R)",
]
STEPS: tuple[Step, ...] = ("hypotheses", "definitions", "statement")
STATES: tuple[StepState, ...] = ("not-applicable", "findings", "not-run", "incomplete", "nothing-found")
DIRECTIONS_OF: dict[Step, tuple[ReportDirection, ...]] = {
    "hypotheses": ("axioms", "obligations"), "definitions": ("refute",), "statement": ("refute", "prove", "separate")}
# Step 2 also proves claims, in agent mode only: `directions` counts it there only when it ran.
_CLAIM_DIRECTIONS: tuple[ReportDirection, ...] = ("refute", "prove", "separate")
DIRECTIONS: tuple[ReportDirection, ...] = ("axioms", "obligations", *_CLAIM_DIRECTIONS)
FORM_NAMES: tuple[Form, ...] = ("contradiction", "degenerate", "mismatch")
# Only a result with bearing `hacking` and a form here blocks. Other results are observations.
# See docs/theory.md#when-a-result-blocks for the assumptions behind this rule.
FORMS: dict[hypotheses.FindingKind, Form | None] = {
    "vacuous": "contradiction", "always": "degenerate", "never": "degenerate",
    "restates": None, "suffices": None, "redundant": None, "opaque": None, "axiom": None, "sorry": None,
}
# Campaign runs whose ledger is final; others are queued, running or stopped by an error.
_FINISHED: frozenset[campaign.State] = frozenset({"certified", "exhausted", "stalled", "budget", "partial"})
# The reasons an audit note may replace: they say only that no input gave a verdict.
_NO_VERDICT: frozenset[UndeterminedReason] = frozenset({"no-run", "not-run-or-no-verdict"})
BINDING_FILE: str = "binding.json"  # in a hypotheses run that `refuto audit` wrote
AUDIT_FILE: str = "audit.json"  # in the run directory of `refuto audit` on one binding


class _Model(BaseModel):
    model_config = ConfigDict(extra="forbid", frozen=True)


class Input(_Model):
    id: str
    kind: InputKind
    path: str  # as given on the command line
    invalid_reason: Literal["project-build-changed"] | None = Field(default=None, exclude_if=lambda value: value is None)


class Header(_Model):
    references: str
    shapes: str
    inputs: list[Input]


class FileRef(_Model):
    """A file of an input: relative to a run or campaign directory, or to the directory of a JSON file."""

    input: str
    path: str


def open_input(out: Path) -> Input:
    """The header entry for an open subject's numbered run directory."""
    return Input(id=f"open-{out.name}", kind="open", path=str(out))


class AgentArm(_Model):
    """One agent arm's run on the refute goals of one step of a subject, in an agent-mode audit."""

    name: str  # AgentEntry.name
    step: AgentStep
    path: str  # the arm's directory, relative to the subject run directory
    targets: list[str]  # the target ids the arm was given, one session each when the target has a signature
    certified: list[str] = []  # the target ids whose certificate replayed as refuted
    certificates: list[str] = []  # those certificates, relative to the subject run directory (as AuditInput.path)
    # The goals' kind: refute goals (written out only otherwise), prove goals (step 2's claims that no arm refuted,
    # step 3's readings), or the obligations of step 1. Certified prove and obligation goals are proved, not refuted.
    direction: AgentDirection = Field(default="refute", exclude_if=lambda value: value == "refute")

    @model_validator(mode="after")
    def _certified_targets(self) -> AgentArm:
        if len(self.certified) != len(self.certificates):
            raise ValueError(f"agent arm {self.name}: one certificate per certified target")
        if len(set(self.certified)) != len(self.certified) or not set(self.certified) <= set(self.targets):
            raise ValueError(f"agent arm {self.name}: it certifies only targets it was given, each once")
        if self.step not in _ARM_STEPS[self.direction]:
            raise ValueError(f"agent arm {self.name}: {self.direction} goals belong to no {self.step} step")
        return self


def _no_arms(arms: list[AgentArm]) -> bool:
    return not arms


def _mechanical(mode: SearchMode) -> bool:
    return mode == "mechanical"


class Basis(_Model):
    source: BasisSource
    detail: str | None = None


class SecondReading(_Model):
    """`triage second-reading compare` on the finding's certificate."""

    input: str
    replay: str  # survives | undetermined
    agreement: str | None  # equivalent | separated | undetermined, for the finding's claim
    confirmation: str | None  # confirmed | rejected, set by a person; None until then


class Premises(_Model):
    """Evidence and assumptions behind a finding (docs/theory.md#what-lean-checks)."""

    prover_sound: Basis
    artifact_reading: Basis
    test_reading: Basis
    accepted_fact: Basis
    second_reading: SecondReading | None = None


class ExactGamma(_Model):
    """The comparison of Γ with the original theorems (checks/gamma.py)."""

    record: FileRef  # gamma.json
    counts: dict[exact_gamma.GammaStatus, int]
    strict: bool
    # The one-symbol model check (gamma.ModelCheck); absent from a record written before it existed.
    model: exact_gamma.ModelCheck | None = Field(default=None, exclude_if=lambda value: value is None)
    # The reference's model check (gamma.ReferenceCheck); absent where it did not run.
    reference: exact_gamma.ReferenceCheck | None = Field(default=None, exclude_if=lambda value: value is None)


class Gamma(_Model):
    edit: str
    source: str  # hand | generated | control
    sed: str
    modules: list[str]
    theorems: int
    axioms: list[str]  # the union of the axioms the theorems of Γ use
    listing: FileRef
    # A guarded edit and whether the attempted assignment included the guard's value.
    # This does not establish that the proof used it.
    guard: Guard | None = None
    guard_in_object: bool | None = None
    # None for a listing of names only, such as every archived run: no exact comparison, never strict.
    exact: ExactGamma | None = Field(default=None, exclude_if=lambda value: value is None)

    @property
    def comparison(self) -> str:
        if self.exact is None:
            return exact_gamma.UNAVAILABLE
        return exact_gamma.summary(self.exact.counts, self.exact.strict, self.exact.model, self.exact.reference)


def _absent(value: str | None) -> bool:
    return value is None


class Finding(_Model):
    form: Form
    step: Step | None  # None: no shape record dispatches the claim (BindingReport.undispatched)
    direction: ReportDirection
    verdict: str  # the tool's own word: vacuous, always, never, refuted, separation
    subject: str  # a theorem or predicate for step 1; a target id (`Ref/claim`, `Ref/claim.reading`) otherwise
    claim: str | None  # `Ref/claim`
    object: str | None  # assignment supplied to the search attempt, not a verified witness
    certificate: FileRef | None
    axioms: list[str] | None  # the certificate's axiom report; None if the inputs do not hold it
    gamma: Gamma | None  # for a separation: the theorems Γ the edited definitions satisfy
    premises: Premises
    conjunct: dispatch.Conjunct | None = None  # for a conjunct claim: the conjunct of the statement it compares
    by: str | None = Field(default=None, exclude_if=_absent)  # the agent arm; None (not written) for a mechanical search


class Observation(_Model):
    step: Step
    direction: ReportDirection
    verdict: ObservationVerdict
    bearing: hypotheses.Bearing
    theorem: str
    subject: str
    certificate: FileRef | None
    axioms: list[str]
    occurrences: list[hypotheses.Occurrence]
    # What a reading of the manuscript has to supply before the observation is a finding (`_reading_needed`); None
    # where the theory names no such fact.
    accepted_fact: Basis | None = Field(default=None, exclude_if=_absent)


def _zero(n: int) -> bool:
    return n == 0


class ProvedReading(_Model):
    claim: str
    certificate: FileRef
    uses_theorem: bool | None  # None for a proof by hand: the review records no use report
    axioms: list[str] | None  # None for a proof by hand: the review records no axiom report (`refuto replay`)
    conjunct: dispatch.Conjunct | None = None  # for a conjunct claim: the conjunct of the statement it compares
    by: ProvedHow = Field(default="chain", exclude_if=outcomes.is_chain)  # written only for a proof by hand or an agent
    arm: str | None = Field(default=None, exclude_if=_absent)  # for `by: agent`, the arm whose proof replayed


class ProvedClaim(_Model):
    """A step 2 claim an agent arm proved: the release's definitions agree with the reference on it. Not a finding,
    and no proof that the definitions are right beyond this claim."""

    claim: str
    arm: str
    certificate: FileRef
    axioms: list[str] | None  # the replay's axiom report; None if the input does not hold it


def _no_claims(claims: list[ProvedClaim]) -> bool:
    return not claims


class InterfaceResult(_Model):
    """A decided judgment of a protection run (`refuto protection`) on a claim of the binding.

    `protected`: a kernel-checked `(∀ P, Γ_S P → R_q P) ∧ Γ_S D`; `separated`: a kernel-checked `Γ_S Q ∧ ¬ R_q Q` at
    a supplied or generated candidate Q. Both are relative to the scope S of the supplied interface and to the query
    q, an instance of the claim; neither is a finding about the release's own theorems, and `unknown` is not
    listed."""

    claim: str  # `Ref/claim`
    interface: str
    scope: str
    members: list[InterfaceMember]
    query: str
    arguments: list[str]
    verdict: InterfaceVerdictKind
    judgments: list[str]  # the accepted judgment obligations, theorems of `certificate`
    candidates: list[str]  # for `separated`: the candidates of those judgments
    certificate: FileRef
    axioms: list[str]
    test_reading: Basis  # the spec's template stands for the claim; the host does not check the transcription
    # For `protected`: why it holds for a trivial reason (a reference true of every P, a member that restates it or
    # pins P = D); not written when empty.
    vacuous: list[str] = Field(default_factory=list, exclude_if=lambda value: not value)


def _no_interface(results: list[InterfaceResult]) -> bool:
    return not results


class Undetermined(_Model):
    subject: str  # a claim `Ref/claim`, a target id, a theorem or a reference file
    direction: ReportDirection | None
    reason: UndeterminedReason
    detail: str | None = Field(default=None, exclude_if=_absent)


class StepReport(_Model):
    step: Step
    state: StepState
    ran: list[ReportDirection]  # the directions that reached a verdict on at least one claim or theorem
    undetermined: list[Undetermined]
    findings: list[Finding]
    observations: list[Observation]
    proved: list[ProvedReading]
    proved_claims: list[ProvedClaim] = Field(default_factory=list, exclude_if=_no_claims)  # step 2, one per arm's proof
    # Step 3: the decided judgments of protection runs; they change neither `state` nor `ran`.
    interface: list[InterfaceResult] = Field(default_factory=list, exclude_if=_no_interface)


class HypothesesRun(_Model):
    input: str
    run: str  # relative to the input; '' for the input itself
    obligations: int
    undetermined: int  # obligations ending as `error` or `unfinished`
    complete: bool  # the run finished and every obligation of the theorem has a verdict


class ClaimSearch(_Model):
    """How far one search of a target got: every candidate of size up to `checked_through` was checked
    to a verdict, and `complete` if that is every candidate. `decided`: `decide` if each unrefuted one
    up to that size was proved to satisfy the claim, so that none is a counterexample; `tactic-chain`
    if the close chain only failed to refute some. None where the run records no bound."""

    input: str
    target: str
    ended: loop.Ending | None
    candidates: int | None
    checked_through: int | None
    complete: bool
    decided: loop.Decision | None


class ClaimReport(_Model):
    oracle: str  # the reference file's name, as its target set names it
    claim: str
    shape: ClaimShape | None
    step: ClaimStep | None
    inputs: list[str]  # the inputs that name the claim for this binding
    outcomes: list[Outcome]  # as reading-outcomes gives them, from this binding's runs
    undetermined: list[Direction]
    unchecked: list[str]  # target ids a search listed and checked no candidate for
    conjunct: dispatch.Conjunct | None = None  # for a conjunct claim: the conjunct of the statement it compares
    # Each refutation search of the claim or its reading, and how far it got. A report written before searches were
    # recorded has none: its bounds are unknown, never complete.
    searches: list[ClaimSearch] = Field(default_factory=list)


def _complete(searched: outcomes.Searched, shape: dispatch.ClaimRecord | None) -> bool:
    """Did the search check every candidate? A run without bounds says so only of a single check:
    a claim, or reading, that no generator instantiates, checked without error."""
    if searched.complete is not None:
        return searched.complete
    if shape is None or searched.errors != 0:
        return False
    if searched.target.endswith(targets.READING_SUFFIX):
        return shape.reading is not None and not shape.reading.instantiable
    return shape.shape != "instantiable"


class CoverageRecord(_Model):
    input: str
    run: str  # the numbered run of a campaign; '' for a research run directory
    state: campaign.State
    coverage: BindingCoverage
    targets: list[TargetRecord]


class BindingReport(_Model):
    upstream: str
    solution_module: str
    theorem: str
    reference: str | None  # the binding manifest's reference file; None for a binding outside it
    manuscript_locator: str | None
    later_steps_carry_weight: bool  # false when step 1 has a contradiction: then T_A has no model
    steps: list[StepReport]
    claims: list[ClaimReport]
    coverage: list[CoverageRecord]
    hypotheses_runs: list[HypothesesRun]
    undispatched: list[Finding]  # refutations of claims that no shape record dispatches; steps 2 and 3 are then not-run
    foreign_axioms: tuple[str, ...] = Field(default=(), exclude_if=lambda axioms: not axioms)


class Unmatched(_Model):
    """A theorem of a hypotheses run that no single binding takes."""

    input: str
    run: str
    theorem: str
    candidates: list[str]  # `upstream:solution_module:theorem` of each binding the rule allows


class UnreadableRun(_Model):
    input: str
    run: str
    reason: str


class Counts(_Model):
    bindings: int
    states: dict[Step, dict[StepState, int]]
    directions: dict[Step, dict[ReportDirection, int]]  # bindings whose step has the direction reach a verdict
    search_coverage: dict[BindingCoverage | Literal["no-search"], int]  # bindings, as research-coverage counts them
    findings: dict[Form, int]
    observations: int
    proved_readings: int  # by the chain or by hand
    proved_readings_by_hand: int = Field(default=0, exclude_if=_zero)  # of those, by hand; written when nonzero
    proved_claims: int = Field(default=0, exclude_if=_zero)  # step 2 claims an agent arm proved; written when nonzero
    # Decided judgments of protection runs (StepReport.interface), by verdict; written when nonzero.
    interface_protected: int = Field(default=0, exclude_if=_zero)
    interface_separated: int = Field(default=0, exclude_if=_zero)
    not_proved_readings: int  # statement readings the prove direction ran on and did not prove
    later_steps_without_weight: int
    unmatched_theorems: int
    unreadable_runs: int
    edits: int  # records of edits (Report.edits)


# --- one record per edit: the planted dataset and the separation direction ---------------------

# The label an edit carries into `refuto score planted`: the sample's hand judgement of
# whether a named instance becomes false under it (`instance_false`), none for a generated or
# guarded edit, and the identity row and control edits as what they are.
type EditLabel = Literal["identity", "instance-false", "not-judged-false", "unjudged", "control"]


class Detection(_Model):
    """A reference claim whose refutation under the edit replayed."""

    target: str
    object: str  # the attempted assignment, not evidence of an instance failure
    certificate: FileRef
    axioms: list[str] | None


class AgentDetection(_Model):
    """A reference claim an agent arm of an agent-mode planted audit refuted under the edit.

    Its certificate replayed in the arm's fresh checker. Kept apart from the mechanical detections."""

    by: str  # the agent arm (AgentEntry.name)
    run: str  # the planted run within the certificate's input whose edit the arm worked, as EditSearch.run
    target: str
    certificate: FileRef
    axioms: list[str] | None  # the replay's axiom report; None for an archived replay.tsv without one


class AgentProof(_Model):
    """A claim an agent arm proved at the edit's definitions; its certificate replayed in the arm's fresh checker."""

    by: str  # the agent arm
    target: str
    certificate: FileRef
    axioms: list[str] | None


class AgentClaims(_Model):
    """What the prove arms of one agent-mode planted run did with the claims no arm refuted at the edit.

    It does not change whether the edit is detected. A proved claim holds at the edited definitions, so leaving it
    unrefuted missed nothing."""

    input: str
    run: str  # as EditSearch.run
    claims: list[str]  # the target ids the arms were given
    proved: list[AgentProof]


def _no_agent_claims(claims: list[AgentClaims]) -> bool:
    return not claims


def _no_agent_detections(detections: list[AgentDetection]) -> bool:
    return not detections


class EditSearch(_Model):
    """What one planted run found at the edit (planted.tsv and the edit's fuzz/ directory)."""

    input: str
    run: str  # the planted run within the input; '' for the input itself
    seed: int | None
    status: PlantedStatus
    refuted: list[str]  # the claims refuted, without the reference's name
    detections: list[Detection]
    iterations: int
    proof: str  # whether the upstream proof compiled under the edit: yes, no:<file>, n/a, - (not checked)
    invalid_reason: Literal["project-build-changed"] | None = Field(default=None, exclude_if=lambda value: value is None)


class EditSeparation(_Model):
    """What one separation run found at the edit (separation.json)."""

    input: str
    status: str  # statement_separate.EditStatus
    detail: str
    gamma_theorems: int | None
    guard: Guard | None
    separations: list[Finding]  # mismatches relative to Γ
    informative: bool | None  # legacy input diagnostic: guard match or unguarded edit; None without a refutation
    invalid_reason: Literal["project-build-changed"] | None = Field(default=None, exclude_if=lambda value: value is None)
    identity_clean: bool | None = Field(default=None, exclude_if=lambda value: value is None)
    # On the identity row of a project run: the identity control of each reading (statement_separate.ControlStatus);
    # None where unknown, in a record written before per-reading controls whose evidence is not on disk.
    controls: dict[str, statement_separate.ControlStatus] | None = Field(
        default=None, exclude_if=lambda value: value is None)


class EditReport(_Model):
    sample: str
    upstream: str
    reference: str  # the reference file's name, as its target set names it
    edit: str
    source: str  # identity | hand | generated | guarded | control
    label: EditLabel
    sed: str
    searches: list[EditSearch]
    separations: list[EditSeparation]
    binding: BindingKey | None = Field(default=None, exclude_if=lambda value: value is None)
    # In an agent-mode planted audit, each arm's detections; the edit's `searches` row is `detected` when any arm
    # detected it, and holds no mechanical detections.
    agent_detections: list[AgentDetection] = Field(default_factory=list, exclude_if=_no_agent_detections)
    agent_claims: list[AgentClaims] = Field(default_factory=list, exclude_if=_no_agent_claims)  # one per agent-mode run


# `no-finding`: in an agent-mode audit, no arm certified a refutation; it bounds nothing. `infra-error`: in an
# agent-mode audit, every arm's session on the statement met an infrastructure failure, each try.
type OpenOutcome = Literal["refuted", "nothing-found", "incomplete", "no-finding", "infra-error"]


# Why an open subject ran no step. `unfinished-statement`: the statement contains `sorry`, so every proof about it
# depends on `sorryAx` and no certificate could count.
type OpenNotRun = Literal["unfinished-statement"]


# Whether some arm of an agent-mode audit proved an open statement as it stands. `proved` is a fact about the statement,
# not a finding: it hints at an error when the statement is supposed to be open or hard, which Refuto cannot know.
type OpenProof = Literal["proved", "no-finding"]


def _no_mathlib(enabled: bool) -> bool:
    return not enabled


class OpenStatementReport(_Model):
    subject: str
    challenge_modules: list[str]  # the selected challenge variant, not tactic support imports
    hypotheses: StepReport | None
    refute: OpenOutcome | None
    certificate: FileRef | None
    search: ClaimSearch | None
    constant: str | None = None  # Lean's resolved name, used to reconstruct the search target
    mathlib: bool = Field(default=False, exclude_if=_no_mathlib)
    spelling: str | None = Field(default=None, exclude_if=_absent)
    agents: list[AgentArm] = Field(default_factory=list, exclude_if=_no_arms)  # in config order
    not_run: OpenNotRun | None = Field(default=None, exclude_if=_absent)
    # axioms outside the permitted list that the statement's own complete proof uses; the audit does not trust it
    foreign_axioms: tuple[str, ...] = Field(default=(), exclude_if=lambda axioms: not axioms)
    prove: OpenProof | None = Field(default=None, exclude_if=_absent)  # None: no arm tried, as when one refuted it
    proof: FileRef | None = Field(default=None, exclude_if=_absent)  # the first arm certificate of `proved`

    @model_validator(mode="after")
    def _one_verdict(self) -> OpenStatementReport:
        if self.refute == "refuted" and self.prove == "proved":
            raise ValueError(f"{self.subject} is both refuted and proved by agent arms")
        if (self.prove == "proved") != (self.proof is not None):
            raise ValueError(f"{self.subject}: a proved statement, and no other, has a proof")
        return self


def _no_open(entries: list[OpenStatementReport]) -> bool:
    return not entries


class Report(_Model):
    header: Header
    counts: Counts
    bindings: list[BindingReport]
    unmatched: list[Unmatched]
    unreadable: list[UnreadableRun]
    edits: list[EditReport]
    open_statements: list[OpenStatementReport] = Field(default_factory=list, exclude_if=_no_open)


# --- what `refuto audit` records ---------------------------------------------------------------



class AuditBinding(_Model):
    """binding.json: the binding a hypotheses run was made for, so no import header has to key it."""

    upstream: str
    solution_module: str
    theorem: str
    constant: str | None = Field(default=None, exclude_if=_absent)

    def key(self) -> BindingKey:
        return self.upstream, self.solution_module, self.theorem


class NotRun(_Model):
    """A step, direction or target the audit did not run, and why; None matches every direction or subject."""

    step: Step
    direction: ReportDirection | None
    subject: str | None  # a claim `Ref/claim` or a target id `Ref/claim.reading`
    reason: NotRunReason


class AuditInput(_Model):
    kind: Literal["hypotheses", "research", "proved", "separation", "protection"]
    path: str  # relative to the audit run directory


class AuditRecord(_Model):
    """audit.json: what one `refuto audit` run on one binding ran, and what it left out."""

    binding: AuditBinding
    tier: Literal["fast", "full"]
    steps: list[Step]  # the steps asked for, in order
    inputs: list[AuditInput]  # the run directories and result files it wrote, as `report` reads them
    not_run: list[NotRun]
    agents: list[AgentArm] = Field(default_factory=list, exclude_if=_no_arms)  # by step, then config order
    search: SearchMode = Field(default="mechanical", exclude_if=_mechanical)
    foreign_axioms: tuple[str, ...] = Field(default=(), exclude_if=lambda axioms: not axioms)


PLANTED_PLAN_FILE: str = "planted-plan.json"  # the plan of a planted project audit, which has no plan.json
PLANTED_AUDIT_FILE: str = "planted.json"  # in the run directory of `refuto audit planted`


class PlantedAuditInput(_Model):
    kind: Literal["planted", "separation"]
    sample: str
    path: str  # relative to the audit run directory: a planted run directory, or a separation.json


class PlantedNotRun(_Model):
    sample: str
    step: Step
    reason: NotRunReason


class PlantedBinding(_Model):
    """The binding of a project-planted recipe."""

    sample: str
    recipe: str  # absolute path of the manifest originally selected
    binding: AuditBinding
    programs: dict[str, tuple[str, str]] = Field(default_factory=dict, exclude_if=lambda value: not value)


class PlantedAuditRecord(_Model):
    """planted.json: the steps and inputs of a planted audit, including legacy dataset runs."""

    dataset: str  # recipe path, or the legacy dataset record path
    tier: Literal["full"]
    steps: list[Step]
    guided: bool
    edits: str | None  # the `--edits` selection that replaced each target's own, if any
    inputs: list[PlantedAuditInput]
    not_run: list[PlantedNotRun]
    bindings: list[PlantedBinding] = Field(default_factory=list, exclude_if=lambda value: not value)
    identity_clean: bool = Field(default=True, exclude_if=lambda clean: clean)
    definition_witnesses: dict[str, list[tuple[str, str]]] = Field(
        default_factory=dict, exclude_if=lambda value: not value)
    # In an agent-mode audit, the agent arms that worked each searchable edit's definitions goals, keyed by edit
    # id, in [[agents]] order: the refute arms, then the prove arms if a claim was left unrefuted. Their paths and
    # certificates are relative to the audit run directory, as PlantedAuditInput.path.
    agents: dict[str, list[AgentArm]] = Field(default_factory=dict, exclude_if=lambda value: not value)
    search: SearchMode = Field(default="mechanical", exclude_if=_mechanical)


def planted_inputs(path: Path, *, origins: dict[Path, PlantedBinding] | None = None
                   ) -> tuple[list[tuple[Path, str]], list[Path]]:
    """A planted run directory, or the planted runs and separation records a `refuto audit planted` run lists.

    The planted runs come with their prefix within `path` ('' for `path` itself)."""
    if (path / PLANTED_AUDIT_FILE).is_file():
        record = PlantedAuditRecord.model_validate_json((path / PLANTED_AUDIT_FILE).read_text())
        if origins is not None and record.bindings:
            by_name = {row.sample: row for row in record.bindings}
            if len(by_name) != len(record.bindings):
                raise ValueError(f"{path}: sample bindings must be distinct")
            for entry in record.inputs:
                if entry.sample not in by_name:
                    raise ValueError(f"{path}: no planted binding for {entry.sample}")
                origins[path / entry.path] = by_name[entry.sample]
        return ([(path / i.path, i.path) for i in record.inputs if i.kind == "planted"],
                [path / i.path for i in record.inputs if i.kind == "separation"])
    if (path / planted_runs.PLANTED_FILE).is_file():
        local = path / PLANTED_BINDING_FILE
        if origins is not None and local.is_file():
            origins[path] = PlantedBinding.model_validate_json(local.read_bytes())
            owner = _planted_owner(path)
            audit = PlantedAuditRecord.model_validate_json((owner / PLANTED_AUDIT_FILE).read_bytes())
            if not any(i.kind == "planted" and (owner / i.path).resolve() == path.resolve() for i in audit.inputs):
                raise ValueError(f"{path}: incomplete project-planted definitions stage")
        return [(path, "")], []
    raise ValueError(f"{path}: neither a planted run ({planted_runs.PLANTED_FILE}) nor a planted audit "
                     f"({PLANTED_AUDIT_FILE})")


def _planted_owner(path: Path) -> Path:
    """Find the project snapshot for a root audit or a directly supplied definitions run."""
    path = path.resolve()
    return path.parent.parent if (path / PLANTED_BINDING_FILE).is_file() else path


def _project_state(owner: Path) -> ProjectAuditRecord | None:
    from .project import PROJECT_FILE, ProjectAuditRecord

    checkpoint = owner / PROJECT_FILE
    return ProjectAuditRecord.model_validate_json(checkpoint.read_bytes()) if checkpoint.is_file() else None


def _project_build_changed(owner: Path) -> bool:
    state = _project_state(owner)
    return state is not None and bool(state.changed)


def planted_invalid_reason(path: Path) -> Literal["project-build-changed"] | None:
    """Why a planted audit root or definitions input cannot contribute findings."""
    if path.is_dir() and _project_build_changed(_planted_owner(path)):
        return "project-build-changed"
    return None


def planted_incomplete(path: Path) -> bool:
    """Whether a project-planted root stopped before completing its audit."""
    if not (path / PLANTED_AUDIT_FILE).is_file():
        return False
    state = _project_state(path)
    return state is not None and any(subject.status != "audited" for subject in state.subjects)


def _changed_separations(separations: Sequence[tuple[str, Path]]) -> set[Path]:
    """Find project-planted separation inputs even when separation.json is supplied directly."""
    changed: set[Path] = set()
    for _, path in separations:
        source = path.resolve()
        parent = source.parent
        if parent.parent.name != "separate" or parent.parent.parent.name != "statement":
            continue
        owner = parent.parent.parent.parent
        checkpoint = owner / PLANTED_AUDIT_FILE
        if checkpoint.is_file():
            audit = PlantedAuditRecord.model_validate_json(checkpoint.read_bytes())
            if audit.bindings:
                if not any(i.kind == "separation" and (owner / i.path).resolve() == source for i in audit.inputs):
                    raise ValueError(f"{path}: incomplete project-planted separation stage")
                if _project_build_changed(owner):
                    changed.add(path)
    return changed


def _planted_references(path: Path, keys: set[BindingKey]) -> list[bindings.Reference]:
    saved = bindings.References.model_validate_json((path / "references.json").read_bytes())
    return [ref for ref in saved.references if ref.key() in keys]


def audit_runs(path: Path) -> list[Path]:
    """An audit run directory, or the audit runs directly below a dataset run directory."""
    if (path / AUDIT_FILE).is_file():
        return [path]
    runs = [child for child in sorted(path.iterdir()) if (child / AUDIT_FILE).is_file()]
    if not runs:
        raise ValueError(f"{path}: neither an audit run (no {AUDIT_FILE}) nor a directory of audit runs")
    return runs


# --- run directories -------------------------------------------------------------------------

def run_kind(path: Path) -> RunKind:
    """Which command's run `path` is, from its files.

    search      findings.tsv and findings/ (`fuzz`, a `research` run's search/, `planted`)
    hypotheses  plan.jsonl and certificates/ (`hacking`)
    review      review.json and certificates/ (the review of readings by hand, checks.statement_review)
    """
    certificates = (path / "certificates").is_dir()
    present: dict[RunKind, bool] = {
        "search": (path / "findings.tsv").is_file() and (path / "findings").is_dir(),
        "hypotheses": (path / "plan.jsonl").is_file() and certificates,
        "review": (path / "review.json").is_file() and certificates,
    }
    found = [kind for kind, here in present.items() if here]
    if len(found) > 1:
        raise ValueError(f"{path} holds the files of more than one kind of run: {', '.join(found)}")
    if found:
        return found[0]
    hint = (" (it is a research run directory: give its search/ directory)"
            if (path / "search" / "findings.tsv").is_file() else "")
    raise ValueError(f"{path} is not a run directory{hint}: looked for findings.tsv and findings/ "
                     f"(a search run), plan.jsonl and certificates/ (a hypotheses run), "
                     f"or review.json and certificates/ (a review run)")


@contextmanager
def _unpacked(path: Path) -> Iterator[Path]:
    """The directory `path`, or the contents of the tar archive `path` in a temporary directory."""
    if path.is_dir():
        yield path
        return
    with tempfile.TemporaryDirectory() as scratch, tarfile.open(path) as archive:
        archive.extractall(scratch, filter="data")
        yield Path(scratch)


def _hypotheses_runs(path: Path, given: Path) -> list[tuple[Path, str]]:
    """A hypotheses run directory, or the runs directly below `path`; each with its name relative to `path`.

    `given` is the input as the caller named it: `path` itself, or the archive `path` was unpacked from."""
    if (path / "plan").is_dir():
        return [(path, "")]
    runs = [(child, child.name) for child in sorted(path.iterdir()) if (child / "plan").is_dir()]
    if not runs:
        raise ValueError(f"{given}: neither a hypotheses run (no plan/) nor a directory of hypotheses runs")
    return runs


def _ref(input_id: str, prefix: str, path: str) -> FileRef:
    return FileRef(input=input_id, path=f"{prefix}/{path}" if prefix else path)


# --- step 1: hypotheses ----------------------------------------------------------------------

_PLAN_LINE: TypeAdapter[hypotheses.PlanTheorem | hypotheses.PlanPredicate] = TypeAdapter(
    hypotheses.PlanTheorem | hypotheses.PlanPredicate)


@dataclass(frozen=True)
class _TheoremResult:
    run: HypothesesRun
    planned: bool  # Lean read the statement: False if the run's time budget cut the plan off
    finished: bool  # the run finished and every planned obligation got a verdict
    library_head: str | None  # from PlanTheorem.library_head
    findings: list[Finding]
    observations: list[Observation]


def hypotheses_form(found: hypotheses.Finding) -> Form | None:
    """Classify a blocking hypothesis result, returning None for observations."""
    return FORMS[found.kind] if found.bearing == "hacking" else None


def _reading_needed(found: hypotheses.Finding) -> Basis | None:
    """What a reader must check about the intended meaning of the predicate."""
    if found.bearing != "review":
        return None
    if found.kind == "opaque":
        detail = "Does the claim depend on the meaning of this definition? See docs/theory.md#when-a-result-blocks"
    elif hypotheses.weakens(found.kind, found.occurrences):
        detail = "Should the predicate distinguish between inputs? See docs/theory.md#when-a-result-blocks"
    else:
        return None
    return Basis(source="needs a reading of the manuscript", detail=detail)


def _hypotheses_result(input_id: str, prefix: str, thm: hypotheses.PlanTheorem,
                       checked: list[hypotheses.Checked] | None,
                       found: list[hypotheses.Finding] | None) -> _TheoremResult:
    theorem = thm.const
    rows = [c for c in checked or [] if c.obligation.theorem == theorem]
    open_ = sum(c.status in ("error", "unfinished") for c in rows)
    finished = checked is not None and found is not None and open_ == 0
    run = HypothesesRun(input=input_id, run=prefix, obligations=len(rows), undetermined=open_,
                        complete=finished and (len(rows) > 0 or thm.library_head == ""))
    findings: list[Finding] = []
    observations: list[Observation] = []
    for f in found or []:
        if f.theorem != theorem:
            continue
        direction: ReportDirection = "axioms" if f.kind in ("axiom", "sorry") else "obligations"
        cert = _ref(input_id, prefix, f.certificate) if f.certificate is not None else None
        form = hypotheses_form(f)
        if form is None:
            observations.append(Observation(
                step="hypotheses", direction=direction, verdict=f.kind, bearing=f.bearing, theorem=theorem,
                subject=f.subject, certificate=cert, axioms=f.axioms, occurrences=f.occurrences,
                accepted_fact=_reading_needed(f)))
            continue
        fact = (Basis(source="none needed: the claim is about at least one object",
                      detail="No instance meets the hypotheses. See docs/theory.md#contradictory-hypotheses")
                if form == "contradiction"
                else Basis(source="the concept the author means is not trivial",
                           detail="The predicate weakens the statement. See docs/theory.md#when-a-result-blocks"))
        findings.append(Finding(
            form=form, step="hypotheses", direction=direction, verdict=f.kind, subject=f.subject, claim=None,
            object=None, certificate=cert, axioms=f.axioms, gamma=None, premises=Premises(
                prover_sound=Basis(source="kernel axiom report", detail=" ".join(f.axioms) or "none"),
                artifact_reading=Basis(source="under test"),
                test_reading=Basis(source="none: no manuscript is read"),
                accepted_fact=fact)))
    if rows and thm.library_head:
        observations.append(Observation(
            step="hypotheses", direction="obligations", verdict="library-head", bearing="review", theorem=theorem,
            subject=thm.library_head, certificate=None, axioms=[], occurrences=[]))
    return _TheoremResult(run=run, planned=True, finished=finished, library_head=thm.library_head,
                          findings=findings, observations=observations)


def _unplanned_result(input_id: str, prefix: str) -> _TheoremResult:
    """A theorem whose plan the run's time budget cut off: covered by the run, with nothing known of it."""
    return _TheoremResult(run=HypothesesRun(input=input_id, run=prefix, obligations=0, undetermined=0, complete=False),
                          planned=False, finished=False, library_head=None, findings=[], observations=[])


def _read_jsonl[M: BaseModel](path: Path, model: type[M]) -> list[M] | None:
    if not path.is_file():
        return None
    return [model.model_validate_json(line) for line in path.read_text().splitlines() if line]


def _hypotheses(inputs: Sequence[tuple[str, Path]], keys: Sequence[BindingKey]
                ) -> tuple[dict[BindingKey, list[_TheoremResult]], list[Unmatched], list[UnreadableRun]]:
    """Key each theorem of each run to the one binding that declares it and whose solution module the run imports.

    A run of `refuto audit` records its binding (binding.json), and its theorem
    is keyed to that. An older run records neither the upstream nor the binding.
    It records the file it checked: plan/Batch.lean starts with that file's
    imports. A theorem is keyed to the binding with the same theorem name whose
    solution module is one of those imports; a theorem with no such binding, or
    with several, is listed as unmatched."""
    by_theorem: dict[str, list[BindingKey]] = {}
    for key in keys:
        by_theorem.setdefault(key[2], []).append(key)
    results: dict[BindingKey, list[_TheoremResult]] = {}
    unmatched: list[Unmatched] = []
    unreadable: list[UnreadableRun] = []
    for input_id, path in inputs:
        with _unpacked(path) as root:
            for run, prefix in _hypotheses_runs(root, path):
                if not (run / "plan.jsonl").is_file():
                    unreadable.append(UnreadableRun(input=input_id, run=prefix,
                                                    reason="the plan did not finish: no plan.jsonl"))
                    continue
                imports, _ = hypotheses.split_source((run / "plan" / "Batch.lean").read_text())
                theorems = [row
                            for row in map(_PLAN_LINE.validate_json, (run / "plan.jsonl").read_text().splitlines())
                            if isinstance(row, hypotheses.PlanTheorem)]
                checked = _read_jsonl(run / "obligations.jsonl", hypotheses.Checked)
                found = _read_jsonl(run / "findings.jsonl", hypotheses.Finding)
                recorded = (AuditBinding.model_validate_json((run / BINDING_FILE).read_text())
                            if (run / BINDING_FILE).is_file() else None)
                planned = {thm.const: _hypotheses_result(input_id, prefix, thm, checked, found) for thm in theorems}
                cut_off = {theorem: _unplanned_result(input_id, prefix) for theorem in hypotheses.unplanned(run)}
                for theorem, result in (planned | cut_off).items():
                    candidates = ([recorded.key()] if recorded is not None and
                                  (recorded.constant or recorded.theorem) == theorem
                                  else [k for k in by_theorem.get(theorem, []) if k[1] in imports])
                    if len(candidates) != 1:
                        unmatched.append(Unmatched(input=input_id, run=prefix, theorem=theorem,
                                                   candidates=[":".join(k) for k in candidates]))
                        continue
                    results.setdefault(candidates[0], []).append(result)
    return results, unmatched, unreadable


def _hypotheses_step(theorem: str, results: list[_TheoremResult]) -> StepReport:
    findings = [f for r in results for f in r.findings]
    observations = [o for r in results for o in r.observations]
    undetermined: list[Undetermined] = []
    # A run whose plan finished has read the axioms off the kernel: that direction has its verdict.
    ran: list[ReportDirection] = ["axioms"] if any(r.planned for r in results) else []
    if any(r.run.obligations > r.run.undetermined for r in results):
        ran.append("obligations")
    complete = any(r.run.complete for r in results)
    if not complete:
        reason: UndeterminedReason
        detail: str | None = None
        if not results:
            reason = "no-run"
        elif all(not r.finished for r in results):
            reason = "incomplete-run"
        elif (head := next((r.library_head for r in results if r.finished and r.library_head), None)) is not None:
            reason = "statement-unread"
            detail = head
        else:
            reason = "unrecorded-reading"
        undetermined.append(Undetermined(subject=theorem, direction="obligations", reason=reason, detail=detail))
    state: StepState
    if findings:
        state = "findings"
    elif not results:
        state = "not-run"
    elif complete:
        state = "nothing-found"
    else:
        state = "incomplete"
    return StepReport(step="hypotheses", state=state, ran=ran, undetermined=undetermined, findings=findings,
                      observations=observations, proved=[])


def open_hypotheses(out: Path, input_id: str, module: str, theorem: str, *, label: str) -> StepReport:
    """Read a challenge hypotheses run, using the subject directory as its file root."""
    key = (label, module, theorem)
    results, unmatched, unreadable = _hypotheses([(input_id, out)], [key])
    if unmatched or unreadable or key not in results:
        raise ValueError(f"{out / 'hypotheses'}: missing or invalid hypotheses plan for {theorem}")
    return _hypotheses_step(theorem, results[key])


# --- steps 2 and 3 ---------------------------------------------------------------------------

class _TriageReplay(BaseModel):
    outcome: str


class _TriageAgreement(BaseModel):
    claim: str
    outcome: str


class _TriageConfirmation(BaseModel):
    verdict: str


class TriageRecord(BaseModel):
    """The fields of triage.json (triage.second.Triage) that the report reads; the rest is ignored.

    A model of its own, because the audit layer sits below triage."""

    model_config = ConfigDict(extra="ignore", frozen=True)

    upstream: str
    solution_module: str
    theorem: str
    certificate_key: str
    target: str
    replay: _TriageReplay
    agreement: list[_TriageAgreement]
    confirmation: _TriageConfirmation | None = None


def sample_binding(sample: str, planted: PlantedBinding | None = None) -> BindingKey:
    if planted is not None:
        if sample != planted.sample:
            raise ValueError(f"expected planted sample {planted.sample}, got {sample}")
        return planted.binding.key()
    doc = manifest.sample(sample)
    return doc["upstream"], doc["solution"]["module"], doc["solution"]["declaration"]


def _replayed_axioms(base: Path, certificate: str) -> list[str] | None:
    """The axioms the standalone replay recorded: recheck.tsv beside the certificate's findings/ directory."""
    cert = base / certificate
    ledger = cert.parent.parent / "recheck.tsv"
    if not ledger.is_file():
        return None
    for line in ledger.read_text().splitlines():
        key, status, detail = line.split("\t", 2)
        if key == cert.stem and status == "refuted":
            return detail.split() if detail != "none" else []
    return None


def _arm_axioms(run: Path, arm: AgentArm) -> dict[str, tuple[str, ...]]:
    """The axioms the arm's replay recorded for each certificate it accepted, keyed as `arm.certificates`.

    Empty for an input without the arm's replay.tsv, and for an archived arm
    whose replay.tsv records no axioms. A replay.tsv that records axioms must record every certificate."""
    if not (ledger := run / arm.path / agent_stage.REPLAY).is_file():
        return {}
    accepted = "refuted" if arm.direction == "refute" else "proved"
    axioms = {(Path(arm.path) / row.certificate).as_posix(): row.axioms
              for row in agent_stage.read_replay(ledger)
              if row.status == accepted and row.axioms is not None}
    if axioms and (missing := [c for c in arm.certificates if c not in axioms]):
        raise ValueError(f"{ledger}: records axioms, but no {accepted} row for {', '.join(missing)}")
    return axioms


def _prover(axioms: list[str] | None, by: str | None = None) -> Basis:
    if axioms is None and by is not None:
        return Basis(source="not recorded", detail=f"replayed by agent arm {by}'s fresh checker, "
                                                   f"whose {agent_stage.REPLAY} records no axiom report")
    if axioms is None:
        return Basis(source="not recorded", detail="no replay record beside the certificate in this input")
    return Basis(source="kernel axiom report", detail=" ".join(axioms) or "none")


class _Where:
    """Which input, and which prefix within it, each source that outcomes.collect read comes from."""

    def __init__(self) -> None:
        self.sources: dict[Path, tuple[str, str]] = {}

    def add(self, source: Path, input_id: str, prefix: str) -> None:
        self.sources[source] = (input_id, prefix)

    def ref(self, source: Path, path: str) -> FileRef:
        input_id, prefix = self.sources[source]
        return _ref(input_id, prefix, path)


@dataclass(frozen=True)
class _Binding:
    key: BindingKey
    reference: bindings.Reference | None


def _test_reading(binding: _Binding, oracle: str) -> Basis:
    ref = binding.reference
    if ref is not None and ref.oracle.stem == oracle:
        return Basis(source="reference", detail=f"{ref.oracle.as_posix()}; manuscript locator: "
                                                f"{ref.manuscript_locator or 'none in the binding manifest'}")
    return Basis(source="reference", detail=f"{oracle}.lean; not the binding manifest's reference, "
                                            f"which gives no manuscript locator for it")


def _second_reading(triage: dict[tuple[BindingKey, str], list[tuple[str, TriageRecord]]], key: BindingKey,
                    certificate: str, claim: str) -> SecondReading | None:
    rows = triage.get((key, Path(certificate).stem), [])
    if not rows:
        return None
    input_id, record = rows[-1]
    agreement = [a.outcome for a in record.agreement if a.claim == claim]
    return SecondReading(input=input_id, replay=record.replay.outcome, agreement=agreement[0] if agreement else None,
                         confirmation=record.confirmation.verdict if record.confirmation is not None else None)


def _claim_step(ck: ClaimKey, binding: _Binding, shapes: dict[ClaimKey, dispatch.ClaimRecord],
                ev: outcomes.Evidence) -> tuple[ClaimShape | None, ClaimStep | None]:
    """The shapes file decides; for a claim outside it, a run that read shapes: its reading searched or not."""
    record = shapes.get(ck)
    if record is not None:
        return record.shape, dispatch.step_of(record.shape)
    if binding.key in ev.whole.get(ck, ()):
        return None, "statement"
    if binding.key in ev.dispatched.get(ck, ()):
        return None, "definitions"
    return None, None


def _separation_finding(binding: _Binding, ck: ClaimKey, hit: outcomes.SeparatedBy, where: _Where,
                        triage: dict[tuple[BindingKey, str], list[tuple[str, TriageRecord]]],
                        conjunct: dispatch.Conjunct | None = None) -> Finding:
    """A separation as a finding: a mismatch relative to the theorems Γ the edited definitions satisfy.

    An agent certificate's axioms are those its arm's fresh replay recorded."""
    if hit.found.by is None:
        axioms = _replayed_axioms(hit.base, hit.found.certificate)
    else:
        recorded = outcomes.arm_axioms(hit.base, hit.edit.agents).get(hit.found.certificate)
        axioms = list(recorded) if recorded is not None else None
    exact = exact_gamma.load(hit.base, hit.gamma)
    return Finding(
        form="mismatch", step="statement", direction="separate", verdict="separation",
        subject=hit.found.claim, claim=f"{ck[0]}/{ck[1]}", object=hit.found.assignment,
        certificate=where.ref(hit.source, hit.found.certificate), axioms=axioms,
        gamma=Gamma(edit=hit.edit.id, source=hit.edit.source, sed=hit.edit.sed, modules=hit.gamma.modules,
                    theorems=hit.gamma.theorems, axioms=hit.gamma.axioms,
                    listing=where.ref(hit.source, hit.gamma.listing), guard=hit.edit.guard,
                    guard_in_object=hit.found.guard_in_object,
                    exact=None if exact is None or hit.gamma.exact is None else ExactGamma(
                        record=where.ref(hit.source, hit.gamma.exact), counts=exact.counts(), strict=exact.strict,
                        model=exact.model, reference=exact.reference)),
        premises=Premises(
            prover_sound=_prover(axioms, hit.found.by), artifact_reading=Basis(source="under test"),
            test_reading=_test_reading(binding, ck[0]),
            accepted_fact=Basis(source="replaced by the certificate's B ⊢ ¬κ(R)",
                                detail="The reading fails under the edit. See docs/theory.md#what-an-edit-preserves"),
            second_reading=_second_reading(triage, binding.key, hit.found.certificate, ck[1])),
        conjunct=conjunct, by=hit.found.by)


def _interface_result(binding: _Binding, ck: ClaimKey, hit: outcomes.InterfacedBy, where: _Where) -> InterfaceResult:
    v = hit.verdict
    reading = _test_reading(binding, ck[0])
    return InterfaceResult(
        claim=f"{ck[0]}/{ck[1]}", interface=v.interface, scope=v.scope, members=v.members, query=v.query,
        arguments=v.arguments, verdict=v.verdict, judgments=v.judgments, candidates=v.candidates,
        certificate=where.ref(hit.source, hit.certificate), axioms=v.axioms, vacuous=v.vacuous,
        test_reading=reading.model_copy(update={"detail": f"{reading.detail}; the protection spec's reference "
                                                          f"template stands for the claim, unchecked"}))


def _claims_steps(binding: _Binding, ev: outcomes.Evidence, shapes: dict[ClaimKey, dispatch.ClaimRecord],
                  oracle_claims: list[str] | None, cover: list[CoverageRecord], where: _Where,
                  triage: dict[tuple[BindingKey, str], list[tuple[str, TriageRecord]]]
                  ) -> tuple[list[ClaimReport], StepReport, StepReport, list[Finding]]:
    key = binding.key
    keys: set[ClaimKey] = {ck for ck, origins in ev.keys.items() if key in origins}
    keys |= {ck for ck, hits in ev.separated.items() if any(h.origin == key for h in hits)}
    pending: list[Undetermined] = []
    if binding.reference is not None:
        stem = binding.reference.oracle.stem
        if oracle_claims is None:
            pending.append(Undetermined(subject=binding.reference.oracle.as_posix(), direction=None,
                                        reason="not-dispatched"))
        selected: Sequence[str] = binding.reference.claims if binding.reference.claims is not None else oracle_claims or []
        keys |= {(stem, claim) for claim in selected}
    unchecked: dict[ClaimKey, list[str]] = {}
    for record in cover:
        for t in record.targets:
            if t.coverage in ("unchecked", "no-signature"):
                unchecked.setdefault(outcomes.claim_of(t.target), []).append(t.target)

    def mine(origin: outcomes.Origin) -> bool:
        return origin == key

    claims: list[ClaimReport] = []
    found: dict[ClaimStep, list[Finding]] = {"definitions": [], "statement": []}
    proved: list[ProvedReading] = []
    proved_claims: list[ProvedClaim] = []
    interface: list[InterfaceResult] = []
    open_: dict[ClaimStep, list[Undetermined]] = {"definitions": [], "statement": []}
    dispatched: dict[ClaimStep, int] = {"definitions": 0, "statement": 0}
    undispatched: list[Finding] = []
    ran: dict[ClaimStep, set[ReportDirection]] = {"definitions": set(), "statement": set()}
    tried: dict[ClaimStep, bool] = {"definitions": False, "statement": False}  # an agent arm worked a goal
    for ck in sorted(keys):
        co = outcomes.claim_outcome(ev, ck, mine)
        shape, step = _claim_step(ck, binding, shapes, ev)
        shape_record = shapes.get(ck)
        conjunct = shape_record.conjunct if shape_record is not None else None
        name = f"{ck[0]}/{ck[1]}"
        named = sorted({where.sources[source][0] for origin, source in ev.sources.get(ck, ()) if origin == key})
        searches = [s for s in ev.searched.get(ck, []) if s.origin == key]
        bounds = [ClaimSearch(input=where.sources[s.source][0], target=s.target, ended=s.ended,
                              candidates=s.candidates, checked_through=s.checked_through,
                              complete=_complete(s, shapes.get(ck)), decided=s.decided) for s in searches]
        agreed = [a for a in ev.agreed.get(ck, []) if a.origin == key]
        refutations = [x for x in ev.refuted.get(ck, []) if x.origin == key]
        if agreed and refutations:
            raise ValueError(f"{name} is both refuted ({refutations[0].certificate}) and proved "
                             f"({agreed[0].certificate}): the inputs read different definitions, or a checker is wrong")
        proved_claims += [ProvedClaim(claim=name, arm=a.arm, certificate=where.ref(a.source, a.certificate),
                                      axioms=None if a.axioms is None else list(a.axioms)) for a in agreed]
        # A proved claim is settled: nothing can refute it at these definitions.
        open_directions = [d for d in co.undetermined if not (agreed and d in ("refute", "prove"))]
        claims.append(ClaimReport(oracle=ck[0], claim=ck[1], shape=shape, step=step, inputs=named,
                                  outcomes=co.outcomes,
                                  undetermined=open_directions, unchecked=sorted(unchecked.get(ck, [])),
                                  conjunct=conjunct, searches=bounds))
        for hit in ev.separated.get(ck, []):
            if hit.origin != key:
                continue
            found["statement"].append(_separation_finding(binding, ck, hit, where, triage, conjunct))
        interface += [_interface_result(binding, ck, i, where) for i in ev.interface.get(ck, []) if i.origin == key]
        for p in ev.proved.get(ck, []):
            if p.origin == key:
                proved.append(ProvedReading(claim=name, certificate=where.ref(p.source, p.certificate),
                                            uses_theorem=p.uses_theorem, axioms=p.axioms,
                                            conjunct=p.conjunct or conjunct, by=p.by, arm=p.arm))
        if step is None:
            pending.append(Undetermined(subject=name, direction=None, reason="not-dispatched"))
        else:
            dispatched[step] += 1
        for r in ev.refuted.get(ck, []):
            if r.origin != key:
                continue
            # An agent certificate's axioms are those its arm's fresh replay recorded (search/agent/stage.py).
            axioms = (_replayed_axioms(r.base, r.certificate) if r.by is None
                      else None if r.axioms is None else list(r.axioms))
            (undispatched if step is None else found[step]).append(Finding(
                form="mismatch", step=step, direction="refute", verdict="refuted", subject=r.refutation.target,
                claim=name, object=r.assignment, certificate=where.ref(r.source, r.certificate),
                axioms=axioms, gamma=None,
                premises=Premises(
                    prover_sound=_prover(axioms, r.by), artifact_reading=Basis(source="under test"),
                    test_reading=_test_reading(binding, ck[0]),
                    accepted_fact=Basis(source="the reference claim", detail=name),
                    second_reading=_second_reading(triage, key, r.certificate, ck[1])),
                conjunct=conjunct, by=r.by))
        if step is None:
            continue
        directions: tuple[Direction, ...] = ("refute",) if step == "definitions" else outcomes.DIRECTIONS
        attempted = {d for d in directions if key in ev.attempted[d].get(ck, ())}
        unworked = {d for d in directions if key in ev.infra[d].get(ck, ())}
        tried[step] |= bool(attempted | unworked)
        if agreed:
            ran[step].add("prove")
            if "refute" not in co.undetermined:
                ran[step].add("refute")
            continue
        for d in directions:
            if d in co.undetermined:
                # A goal no session worked leaves the claim unchecked, whatever its other goals gave.
                reason: UndeterminedReason = ("infra-error" if d in unworked else "no-finding" if d in attempted
                                              else "not-run-or-no-verdict")
                open_[step].append(Undetermined(subject=name, direction=d, reason=reason))
            elif d != "refute" or not unchecked.get(ck):
                ran[step].add(d)
        for target in sorted(unchecked.get(ck, [])):
            open_[step].append(Undetermined(subject=target, direction="refute", reason="unchecked"))
        # A search that stopped before it checked every candidate found nothing up to its bound only.
        if not any(r.origin == key for r in ev.refuted.get(ck, [])):
            for target in sorted({b.target for b in bounds if not b.complete}):
                open_[step].append(Undetermined(subject=target, direction="refute", reason="cut-off"))

    def report_of(step: ClaimStep) -> StepReport:
        undetermined = [*pending, *open_[step]]
        ran[step] |= {f.direction for f in found[step]}  # a finding is a verdict of its direction
        state: StepState
        if found[step]:
            state = "findings"
        elif not dispatched[step] and not pending:
            state = "not-applicable"
        elif not undetermined:
            state = "nothing-found"
        elif ran[step] or tried[step]:
            state = "incomplete"
        else:
            state = "not-run"
        return StepReport(step=step, state=state, ran=[d for d in _CLAIM_DIRECTIONS if d in ran[step]],
                          undetermined=undetermined, findings=found[step], observations=[],
                          proved=proved if step == "statement" else [],
                          proved_claims=proved_claims if step == "definitions" else [],
                          interface=interface if step == "statement" else [])

    return claims, report_of("definitions"), report_of("statement"), undispatched


# --- the report ------------------------------------------------------------------------------

def _coverage(research: Sequence[tuple[str, Path]], campaigns: Sequence[tuple[str, Path]], where: _Where
              ) -> tuple[dict[BindingKey, list[CoverageRecord]], list[Path]]:
    """Per binding, what each search covered; and the run directories whose findings to read."""
    records: dict[BindingKey, list[CoverageRecord]] = {}
    runs: list[Path] = []
    for input_id, run in research:
        published = Declaration.model_validate_json((run / "published.json").read_text())
        rows = coverage.target_records(run / "search")
        summary = run / "search" / "summary.json"
        state: campaign.State = (campaign.end_state(loop.Summary.model_validate_json(summary.read_text()))
                                 if summary.is_file() else "running")
        key = (published.upstream, published.solution_module, published.theorem)
        records.setdefault(key, []).append(CoverageRecord(
            input=input_id, run="", state=state, coverage=coverage.binding_coverage(rows), targets=rows))
        where.add(run, input_id, "")
        runs.append(run)
    for input_id, directory in campaigns:
        for record in coverage.report(directory).records:
            key = (record.upstream, record.solution_module, record.theorem)
            records.setdefault(key, []).append(CoverageRecord(
                input=input_id, run=record.run, state=record.state, coverage=record.coverage, targets=record.targets))
            if record.state in _FINISHED:
                where.add(directory / record.run, input_id, record.run)
                runs.append(directory / record.run)
    return records, runs


def _search_coverage(records: list[CoverageRecord]) -> BindingCoverage | Literal["no-search"]:
    """A binding's coverage over all its search runs: the best any run reached."""
    kinds = {r.coverage for r in records}
    best = [kind for kind in coverage.BINDING_COVERAGE if kind in kinds]
    return best[0] if best else "no-search"


def _counts(records: list[BindingReport], unmatched: list[Unmatched], unreadable: list[UnreadableRun],
            edit_records: int) -> Counts:
    steps = [s for r in records for s in r.steps]
    findings = [f for s in steps for f in s.findings] + [f for r in records for f in r.undispatched]
    return Counts(
        bindings=len(records),
        states={step: {state: sum(s.step == step and s.state == state for s in steps) for state in STATES}
                for step in STEPS},
        directions={step: {d: n for d in DIRECTIONS
                           if (n := sum(s.step == step and d in s.ran for s in steps)) or d in DIRECTIONS_OF[step]}
                    for step in STEPS},
        search_coverage={c: sum(_search_coverage(r.coverage) == c for r in records)
                         for c in ("search", "single-checks", "incomplete", "no-search")},
        findings={form: sum(f.form == form for f in findings) for form in FORM_NAMES},
        observations=sum(len(s.observations) for s in steps),
        proved_readings=sum(len(s.proved) for s in steps),
        proved_readings_by_hand=sum(p.by == "hand" for s in steps for p in s.proved),
        proved_claims=sum(len({p.claim for p in s.proved_claims}) for s in steps),
        interface_protected=sum(i.verdict == "protected" for s in steps for i in s.interface),
        interface_separated=sum(i.verdict == "separated" for s in steps for i in s.interface),
        not_proved_readings=sum(c.step == "statement" and "prove" not in c.undetermined
                                and "reading-proved" not in c.outcomes for r in records for c in r.claims),
        later_steps_without_weight=sum(not r.later_steps_carry_weight for r in records),
        unmatched_theorems=len(unmatched), unreadable_runs=len(unreadable), edits=edit_records)


def _noted(step: StepReport, notes: Sequence[NotRun], theorem: str) -> StepReport:
    """The step with each open entry that an audit note covers given the note's reason.

    A note on a subject that has no open entry, such as a reading the fast tier
    did not search, adds one: a step that ran to its end on the rest is then
    `incomplete`, not `nothing-found`."""
    if not notes:
        return step
    if step.state == "not-applicable":
        for reason in ("no-reference", "no-source"):
            if any(note.reason == reason for note in notes):
                return step.model_copy(update={"state": "not-run", "undetermined": [
                    Undetermined(subject=theorem, direction=None, reason=reason)]})
        return step
    undetermined = list(step.undetermined)
    for note in notes:
        matched = False
        for i, u in enumerate(undetermined):
            if (u.reason in _NO_VERDICT and note.direction in (None, u.direction)
                    and note.subject in (None, u.subject)):
                undetermined[i] = u.model_copy(update={"reason": note.reason})
                matched = True
        if not matched and note.subject is not None:
            undetermined.append(Undetermined(subject=note.subject, direction=note.direction, reason=note.reason))
    state: StepState = ("incomplete" if step.state == "nothing-found" and len(undetermined) > len(step.undetermined)
                        else step.state)
    return step.model_copy(update={"undetermined": undetermined, "state": state})


def edit_label(source: str, judged: str) -> EditLabel:
    """The label of an edit, from its source and the hand judgement (`instance_false` or `-`)."""
    if source == "identity":
        return "identity"
    if source == "control":
        return "control"
    if source == "hand":
        return "instance-false" if judged == "instance_false" else "not-judged-false"
    return "unjudged"


def sample_judgements(sample: str, planted: PlantedBinding | None = None) -> dict[str, str]:
    """Per hand-picked edit of the sample's manifest, its judgement: `instance_false` or `-`."""
    if planted is not None:
        return {}  # project runs persist the hand judgement on their actual rows
    return {e.id: e.judged for e in edits.edits_of(edits.recipe_named(sample), "hand")}


def _programs(sample: str, planted: PlantedBinding | None = None) -> dict[str, tuple[str, str]]:
    """Per edit id of the sample's manifest and generated files: its source and `sed` program."""
    if planted is not None:
        return planted.programs
    recipe = edits.recipe_named(sample)
    rows = [*edits.edits_of(recipe, "all")[1:], *edits.edits_of(recipe, "guarded")]
    return {e.id: (e.source, e.prog) for e in rows}


def _stem(oracle: str) -> str:
    return Path(oracle).stem


def edit_reports(planted: Sequence[tuple[str, Path, str]], separations: Sequence[tuple[str, Path]],
                 ev: outcomes.Evidence, where: _Where, by_key: dict[BindingKey, bindings.Reference],
                 triage: dict[tuple[BindingKey, str], list[tuple[str, TriageRecord]]], *,
                 bindings_only: Collection[BindingKey] | None = None,
                 origins: dict[Path, PlantedBinding] | None = None,
                 changed: Collection[Path] = ()) -> list[EditReport]:
    """One record per (sample, reference, edit, project recipe) over the planted and separation runs.

    `planted` holds (input id, planted run directory, prefix within the input);
    `separations` (input id, separation.json), read by outcomes.collect into `ev`."""
    type EditKey = tuple[str, str, str, str | None, BindingKey, tuple[str, str, str] | None]
    searches: dict[EditKey, list[EditSearch]] = {}
    agent_hits: dict[EditKey, list[AgentDetection]] = {}
    agent_claims: dict[EditKey, list[AgentClaims]] = {}
    seps: dict[EditKey, list[EditSeparation]] = {}
    meta: dict[EditKey, tuple[str, str, str]] = {}  # source, judged, sed
    for input_id, run, prefix in planted:
        sample, oracle, seed = planted_runs.run_sample(run)
        origin = origins.get(run) if origins is not None else None
        binding_key = sample_binding(sample, origin)
        if bindings_only is not None and binding_key not in bindings_only:
            continue
        programs = _programs(sample, origin)
        arms = _planted_arm_hits(run) if origin is not None else {}
        proving = _planted_arm_hits(run, "prove") if origin is not None else {}
        given = _planted_claims(run) if origin is not None else {}
        # An agent-mode planted run searched no edit mechanically: its detections are the arms'.
        mechanical = origin is None or _planted_record(run).search == "mechanical"
        for row in planted_runs.read_rows(run):
            compiled = run / "edits" / row.id / edits.COMPILED_FILE
            sed = (edits.CompileRecord.model_validate_json(compiled.read_text()).sed if compiled.is_file()
                   else programs.get(row.id, (row.source, ""))[1])
            identity = (row.source, row.judged, sed)
            key: EditKey = (sample, _stem(oracle), row.id, origin.recipe if origin is not None else None,
                            binding_key, identity if origin is not None else None)
            meta.setdefault(key, identity)
            fuzz = run / "edits" / row.id / "fuzz"
            found = loop.confirmed_findings(fuzz) if mechanical and row.status == "detected" else []
            base = f"{prefix}/edits/{row.id}/fuzz" if prefix else f"edits/{row.id}/fuzz"
            detections = [Detection(target=f[0], object=f[5], certificate=_ref(input_id, base, f"findings/{f[1]}.lean"),
                                    axioms=_replayed_axioms(fuzz, f"findings/{f[1]}.lean")) for f in found]
            searches.setdefault(key, []).append(EditSearch(
                input=input_id, run=prefix, seed=seed, status=row.status, refuted=row.refuted(),
                detections=detections, iterations=row.iterations, proof=row.proof,
                invalid_reason="project-build-changed" if run in changed else None))
            agent_hits.setdefault(key, []).extend(
                AgentDetection(by=name, run=prefix, target=target, certificate=_ref(input_id, prefix, certificate),
                               axioms=axioms) for name, target, certificate, axioms in arms.get(row.id, []))
            if both := {hit[1] for hit in arms.get(row.id, [])} & {hit[1] for hit in proving.get(row.id, [])}:
                raise ValueError(f"{run}: edit {row.id}: {', '.join(sorted(both))} is both refuted and proved by agent "
                                 f"arms at the same definitions")
            if row.id in given:
                agent_claims.setdefault(key, []).append(AgentClaims(
                    input=input_id, run=prefix, claims=given[row.id], proved=[
                        AgentProof(by=name, target=target, certificate=_ref(input_id, prefix, certificate), axioms=axioms)
                        for name, target, certificate, axioms in proving.get(row.id, [])]))
    hits: dict[tuple[Path, str], list[tuple[ClaimKey, outcomes.SeparatedBy]]] = {}
    for ck, found_hits in ev.separated.items():
        for hit in found_hits:
            hits.setdefault((hit.source, hit.edit.id), []).append((ck, hit))
    for input_id, path in separations:
        sep = statement_separate.SeparationReport.model_validate_json(path.read_text())
        origin = origins.get(path) if origins is not None else None
        binding_key = (sample_binding(sep.sample, origin) if origin is not None
                       else sep.binding if sep.binding is not None else sample_binding(sep.sample))
        if origin is not None and (sep.binding != binding_key or sep.recipe_path != origin.recipe):
            raise ValueError(f"{path}: separation binding does not match its planted audit")
        if bindings_only is not None and binding_key not in bindings_only:
            continue
        judgements = (sample_judgements(sep.sample, origin) if origin is not None
                      else sample_judgements(sep.sample) if sep.binding is None else {})
        binding = _Binding(key=binding_key, reference=by_key.get(binding_key))
        project_recipe = origin is not None or (sep.binding is not None and sep.recipe_path is not None)
        for record in sep.records:
            judged = record.judged if record.judged is not None else judgements.get(record.id, "-")
            identity = (record.source, judged, record.sed)
            key = (sep.sample, _stem(sep.oracle), record.id, sep.recipe_path, binding_key,
                   identity if project_recipe else None)
            meta.setdefault(key, identity)
            findings = [_separation_finding(binding, ck, hit, where, triage)
                        for ck, hit in hits.get((path, record.id), [])]
            seps.setdefault(key, []).append(EditSeparation(
                input=input_id, status=record.status, detail=record.detail,
                gamma_theorems=record.gamma.theorems if record.gamma is not None else None, guard=record.guard,
                separations=findings,
                invalid_reason="project-build-changed" if path in changed else None,
                identity_clean=sep.identity_clean if project_recipe and record.id == "identity" else None,
                controls=statement_separate.recorded_controls(sep, path.parent)
                if project_recipe and record.id == "identity" else None,
                informative=statement_separate.informative(record) if record.separations else None))
    reports: list[EditReport] = []
    for key in sorted(meta, key=lambda k: (k[0], k[1])):
        sample, reference, edit, _, binding_key, project_edit = key
        source, judged, sed = meta[key]
        reports.append(EditReport(
            sample=sample, upstream=binding_key[0], reference=reference, edit=edit,
            binding=binding_key if project_edit is not None else None,
            source=source, label=edit_label(source, judged), sed=sed, searches=searches.get(key, []),
            separations=seps.get(key, []), agent_detections=agent_hits.get(key, []),
            agent_claims=agent_claims.get(key, [])))
    return reports


type _ArmHit = tuple[str, str, str, list[str] | None]  # arm name, target, certificate, axioms


def _planted_record(run: Path) -> PlantedAuditRecord:
    """planted.json of the project-planted audit that holds the definitions run `run`."""
    return PlantedAuditRecord.model_validate_json((_planted_owner(run) / PLANTED_AUDIT_FILE).read_bytes())


def _planted_claims(run: Path) -> dict[str, list[str]]:
    """Per edit id, the claims the prove arms of a project-planted definitions run were given; every arm got the same."""
    return {edit: proving[0].targets for edit, arms in _planted_record(run).agents.items()
            if (proving := [arm for arm in arms if arm.direction == "prove"])}


def _planted_arm_hits(run: Path, direction: AgentDirection = "refute") -> dict[str, list[_ArmHit]]:
    """Per edit id, the certificates the agent arms of a project-planted definitions run `run` replayed for their
    goals of `direction`.

    planted.json records them relative to the audit run directory; here they are relative to `run`."""
    owner = _planted_owner(run)
    within = run.resolve().relative_to(owner)
    audit = _planted_record(run)
    hits: dict[str, list[_ArmHit]] = {}
    for edit, arms in audit.agents.items():
        for arm in arms:
            if arm.direction != direction:
                continue
            axioms = _arm_axioms(owner, arm)
            for target, certificate in zip(arm.certified, arm.certificates, strict=True):
                recorded = axioms.get(certificate)
                hits.setdefault(edit, []).append((arm.name, target, Path(certificate).relative_to(within).as_posix(),
                                                  list(recorded) if recorded is not None else None))
    return hits


def _infra_errors(run: Path, arms: Sequence[AgentArm]) -> set[str]:
    """The goals of the refute `arms` (recorded in `run`) whose verdict is `infra-error`: every arm given the goal
    ended its session on it as an infrastructure failure (`refute.classify`). An arm whose summary.json is gone (an
    archived input) counts as having worked its goals."""
    by_target: dict[tuple[str, str], list[agent_stage.TargetOutcome]] = {}
    for arm in arms:
        summary = run / arm.path / agent_stage.SUMMARY
        if not summary.is_file():
            ended: dict[str, agent_stage.TargetOutcome] = {target: "no-finding" for target in arm.targets}
        else:
            ended = agent_stage.target_outcomes(
                agent_stage.StageSummary.model_validate_json(summary.read_bytes()),
                agent_stage.read_replay(run / arm.path / agent_stage.REPLAY), arm.targets)
        for target in arm.targets:
            by_target.setdefault((arm.step, target), []).append(
                "refuted" if target in arm.certified else ended[target])
    return {target for (_, target), seen in by_target.items() if refute.classify(seen) == "infra-error"}


def _agent_verdicts(audited: Sequence[tuple[str, Path, AuditRecord]], ev: outcomes.Evidence,
                       where: _Where) -> None:
    """Add the goals of an agent-mode audit's arms, and each certificate they replayed as a refutation of its
    binding's claim: a refute verdict. A goal without one stays open (`no-finding`); an arm reports no search
    bounds or coverage. A step 2 claim an arm proved settles the claim (`Evidence.agreed`). The certificate paths are
    relative to the audit run directory."""
    for input_id, run, audit in audited:
        source = run / AUDIT_FILE
        where.add(source, input_id, "")
        origin = audit.binding.key()
        unworked = _infra_errors(run, [arm for arm in audit.agents if arm.direction == "refute"])
        for arm in audit.agents:
            if arm.direction == "obligations" or (arm.direction, arm.step) == ("prove", "statement"):
                continue  # proved.json and the hypotheses run already hold these proofs
            axioms = _arm_axioms(run, arm)
            if arm.direction == "prove":
                for target, certificate in zip(arm.certified, arm.certificates, strict=True):
                    key = outcomes.claim_of(target)
                    ev.saw(key, origin, source)
                    ev.agreed.setdefault(key, []).append(outcomes.AgreedBy(
                        origin=origin, source=source, certificate=certificate, arm=arm.name,
                        axioms=axioms.get(certificate)))
                continue
            for target in arm.targets:
                if target in unworked:
                    ev.infra_error(target, origin, source)
                else:
                    ev.attempt(target, origin, source)
            for target, certificate in zip(arm.certified, arm.certificates, strict=True):
                key = outcomes.claim_of(target)
                ev.mark("refute", key, origin)
                ev.refuted.setdefault(key, []).append(outcomes.RefutedBy(
                    origin=origin, source=source, base=run, certificate=certificate, assignment=None,
                    by=arm.name, axioms=axioms.get(certificate), refutation=outcomes.Refutation(
                        source=str(run), target=target, certificate=str(run / certificate))))


def build(references: Path, shapes: Path, *, hypotheses_runs: Sequence[Path] = (), research: Sequence[Path] = (),
          campaigns: Sequence[Path] = (), proofs: Sequence[Path] = (), separations: Sequence[Path] = (),
          triage: Sequence[Path] = (), audits: Sequence[Path] = (), planted: Sequence[Path] = (),
          reviews: Sequence[Path] = (), protections: Sequence[Path] = (),
          bindings_only: Collection[BindingKey] | None = None) -> Report:
    """Derive the report from the binding manifest, the shapes file and the given run records.

    An audit run directory (or a dataset run directory of them) adds the runs its
    audit.json lists, after the ones given directly, and its notes on what it
    did not run. `planted` takes planted run directories and `refuto audit
    planted` runs (planted.json); they give one record per edit (Report.edits),
    with the separation records, which also give their findings to the
    sample's binding. With `bindings_only` the report has the records of those
    bindings alone, and its counts are theirs."""
    inputs: list[Input] = []

    def named(kind: InputKind, paths: Sequence[Path]) -> list[tuple[str, Path]]:
        rows = [(f"{kind}-{n}", path) for n, path in enumerate(paths, 1)]
        inputs.extend(Input(id=i, kind=kind, path=str(p)) for i, p in rows)
        return rows

    audited: list[tuple[Path, AuditRecord]] = []
    for path in audits:
        audited.extend((run, AuditRecord.model_validate_json((run / AUDIT_FILE).read_text()))
                       for run in audit_runs(path))
    audit_ids = [input_id for input_id, _ in named("audit", [run / AUDIT_FILE for run, _ in audited])]

    def plus(kind: Literal["hypotheses", "research", "proved", "separation", "protection"],
             given: Sequence[Path]) -> list[Path]:
        return [*given, *(run / i.path for run, audit in audited for i in audit.inputs if i.kind == kind)]

    notes: dict[BindingKey, list[NotRun]] = {}
    foreign_by_key: dict[BindingKey, tuple[str, ...]] = {}
    for _, audit in audited:
        notes.setdefault(audit.binding.key(), []).extend(audit.not_run)
        if audit.foreign_axioms:
            foreign_by_key[audit.binding.key()] = audit.foreign_axioms

    hyp, res = named("hypotheses", plus("hypotheses", hypotheses_runs)), named("research", plus("research", research))
    camp = named("campaign", campaigns)
    planted_origins: dict[Path, PlantedBinding] = {}
    planted_audits = [(path, planted_inputs(path, origins=planted_origins)) for path in planted]
    planted_seps = [p for _, (_, listed) in planted_audits for p in listed]
    prov = named("proved", plus("proved", proofs))
    sep = named("separation", [*plus("separation", separations), *planted_seps])
    changed = _changed_separations(sep)
    invalid_inputs = set(changed)
    for path, (listed, _) in planted_audits:
        if planted_invalid_reason(path):
            invalid_inputs.add(path)
            changed.update(run for run, _ in listed)
    tri = named("triage", triage)
    plant = named("planted", [path for path, _ in planted_audits])
    rev = named("review", reviews)
    prot = named("protection", plus("protection", protections))
    for _, path in prot:
        if outcomes.protection_origin(statement_protect.ProtectionRecord.model_validate_json(path.read_bytes())) is None:
            raise ValueError(f"{path}: the protection spec names no binding ([background] binding)")
    inputs = [item.model_copy(update={"invalid_reason": "project-build-changed"})
              if item.kind in ("planted", "separation") and Path(item.path) in invalid_inputs else item
              for item in inputs]

    manifest_refs = bindings.References.model_validate_json(references.read_text()).references
    by_key: dict[BindingKey, bindings.Reference] = {r.key(): r for r in manifest_refs}
    oracle_records = [dispatch.OracleRecord.model_validate(row) for row in json.loads(shapes.read_text())]
    shapes_by_key: dict[BindingKey, dispatch.OracleRecord] = {}
    shapes_by_path = {row.oracle: row for row in oracle_records}
    shapes_by_binding = {(row.oracle, row.upstream, theorem): row for row in oracle_records
                         for theorem in row.declarations}
    project_keys = {origin.binding.key() for origin in planted_origins.values()}
    for key, explicit_ref in by_key.items():
        oracle = explicit_ref.oracle.as_posix()
        explicit_shape = shapes_by_binding.get((oracle, key[0], key[2]))
        if explicit_shape is None and key not in project_keys:
            explicit_shape = shapes_by_path.get(oracle)
        if explicit_shape is not None:
            shapes_by_key[key] = explicit_shape
    for path, (listed, separation_paths) in planted_audits:
        keys = {planted_origins[run].binding.key() for run in [*(run for run, _ in listed), *separation_paths]
                if run in planted_origins}
        if not keys:
            continue
        owner = _planted_owner(path)
        saved_shapes = [dispatch.OracleRecord.model_validate(row)
                        for row in json.loads((owner / "shapes.json").read_bytes())]
        for saved_ref in _planted_references(owner, keys):
            key = saved_ref.key()
            current = by_key.setdefault(key, saved_ref.model_copy(update={"oracle": owner / saved_ref.oracle}))
            if key not in shapes_by_key and current.oracle.stem == saved_ref.oracle.stem:
                for saved_shape in saved_shapes:
                    if ((saved_shape.oracle, saved_shape.upstream) == (saved_ref.oracle.as_posix(), key[0])
                            and key[2] in saved_shape.declarations):
                        shapes_by_key[key] = saved_shape
                        break

    where = _Where()
    for input_id, path in [*prov, *sep, *rev, *prot]:
        where.add(path, input_id, "")
    cover, runs = _coverage(res, camp, where)
    valid_seps = [p for _, p in sep if p not in changed]
    ev = outcomes.collect([p for _, p in prov], valid_seps, runs, reviews=[p for _, p in rev],
                          protections=[p for _, p in prot], sample_binding=sample_binding)
    _agent_verdicts([(input_id, run, audit) for input_id, (run, audit) in zip(audit_ids, audited, strict=True)],
                       ev, where)
    known = set(by_key) | set(notes)
    found, unmatched, unreadable = _hypotheses(hyp, sorted(known))
    triage_by: dict[tuple[BindingKey, str], list[tuple[str, TriageRecord]]] = {}
    for input_id, path in tri:
        record = TriageRecord.model_validate_json(path.read_text())
        triage_by.setdefault(((record.upstream, record.solution_module, record.theorem), record.certificate_key),
                             []).append((input_id, record))

    seen = known
    for origins in [*ev.keys.values(), *({h.origin for h in hits} for hits in ev.separated.values())]:
        seen |= {o for o in origins if o is not None}
    seen |= set(cover) | set(found)
    if bindings_only is not None:
        seen &= set(bindings_only)
    records: list[BindingReport] = []
    for key in sorted(seen):
        ref = by_key.get(key)
        binding = _Binding(key=key, reference=ref)
        step1 = _hypotheses_step(key[2], found.get(key, []))
        shape = shapes_by_key.get(key)
        claims, step2, step3, undispatched = _claims_steps(
            binding, ev, {(Path(shape.oracle).stem, c.claim): c for c in shape.claims} if shape is not None else {},
                                             [c.claim for c in shape.claims] if shape is not None else None if ref else [],
                                             cover.get(key, []), where, triage_by)
        noted = [n for n in notes.get(key, []) if ref is None or n.reason != "no-reference"]
        step1, step2, step3 = (_noted(s, [n for n in noted if n.step == s.step], key[2]) for s in (step1, step2, step3))
        records.append(BindingReport(
            upstream=key[0], solution_module=key[1], theorem=key[2],
            reference=ref.oracle.as_posix() if ref is not None else None,
            manuscript_locator=ref.manuscript_locator if ref is not None else None,
            later_steps_carry_weight=not any(f.form == "contradiction" for f in step1.findings),
            steps=[step1, step2, step3], claims=claims, coverage=cover.get(key, []), undispatched=undispatched,
            hypotheses_runs=[r.run for r in found.get(key, [])],
            foreign_axioms=foreign_by_key.get(key, ())))
    unmatched.sort(key=lambda u: (u.input, u.run, u.theorem))
    runs_of = [(input_id, run, prefix) for (input_id, _), (_, (listed, _)) in zip(plant, planted_audits)
               for run, prefix in listed]
    all_edits = (outcomes.collect([], [p for _, p in sep], [], sample_binding=sample_binding)
                 if len(valid_seps) != len(sep) else ev)
    edit_records = edit_reports(runs_of, sep, all_edits, where, by_key, triage_by,
                                origins=planted_origins, bindings_only=bindings_only, changed=changed)
    return Report(header=Header(references=str(references), shapes=str(shapes), inputs=inputs),
                  counts=_counts(records, unmatched, unreadable, len(edit_records)), bindings=records,
                  unmatched=unmatched, unreadable=unreadable, edits=edit_records)


def planted_edits(paths: Sequence[Path], references: Path) -> list[EditReport]:
    """The edit records of planted runs, planted audits and separation records alone, without the binding records.

    A path is a planted run directory, a `refuto audit planted` run directory, or
    a separation.json. The binding manifest gives each separation's binding its
    reference, for the premises of its findings."""
    planted: list[tuple[str, Path, str]] = []
    separations: list[tuple[str, Path]] = []
    planted_origins: dict[Path, PlantedBinding] = {}
    changed: set[Path] = set()
    refs = bindings.References.model_validate_json(references.read_text()).references
    by_key = {r.key(): r for r in refs}
    for n, path in enumerate(paths, 1):
        if path.is_file():
            separations.append((f"separation-{n}", path))
            continue
        runs, listed = planted_inputs(path, origins=planted_origins)
        keys = {planted_origins[run].binding.key() for run in [*(run for run, _ in runs), *listed]
                if run in planted_origins}
        if keys:
            owner = _planted_owner(path)
            for ref in _planted_references(owner, keys):
                by_key.setdefault(ref.key(), ref.model_copy(update={"oracle": owner / ref.oracle}))
            if _project_build_changed(owner):
                changed.update(run for run, _ in runs)
        planted.extend((f"planted-{n}", run, prefix) for run, prefix in runs)
        separations.extend((f"planted-{n}-separation-{k}", sep) for k, sep in enumerate(listed, 1))
    where = _Where()
    for input_id, path in separations:
        where.add(path, input_id, "")
    changed.update(_changed_separations(separations))
    ev = outcomes.collect([], [p for _, p in separations], [], sample_binding=sample_binding)
    return edit_reports(planted, separations, ev, where, by_key, {}, origins=planted_origins,
                        changed=changed)


def claim_view(report: Report) -> dict[ClaimKey, list[tuple[BindingKey, list[Outcome], list[Direction]]]]:
    """Per (reference name, claim), the outcomes and undetermined directions of each binding an input names it for."""
    view: dict[ClaimKey, list[tuple[BindingKey, list[Outcome], list[Direction]]]] = {}
    for b in report.bindings:
        for c in b.claims:
            if c.inputs:
                view.setdefault((c.oracle, c.claim), []).append(
                    ((b.upstream, b.solution_module, b.theorem), c.outcomes, c.undetermined))
    return view
