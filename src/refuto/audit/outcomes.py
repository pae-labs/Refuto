"""One record per reference claim: the four outcomes of docs/theory-en.md.

The record combines what three commands found:

  reading refuted  a replayed certificate for the claim or its reading at the
                   release's own definitions: a `research` run, or the
                   `identity` row of a `separation` run
  reading proved   `prove-readings`: a proof of the reading from the published
                   proof (proved.json); or a proof by hand, a `reading-proved`
                   entry of a review of readings (review.json,
                   checks.statement_review), marked `by: hand`
  separation       `separation`: a replayed certificate at a surviving edit,
                   with the edit and the theorems Γ it satisfies, for a target
                   whose identity control is `clear` (statement_separate.control_of;
                   at any other target the separate direction gives no verdict); or
                   `protection`: an accepted separation judgment
                   `Γ_S Q ∧ ¬ R_q Q` of a supplied interface scope S at a
                   supplied or generated candidate Q (protection.json)
  protected        `protection`: an accepted protection judgment
                   `(∀ P, Γ_S P → R_q P) ∧ Γ_S D` of a supplied interface
                   scope S, for a query q, an instance of the claim

Both protection outcomes are relative to the interface scope and the query
they name (`protections`), not to the release's theorems or the whole claim.
The protection direction is optional: it never enters `undetermined`, and an
`unknown` verdict is no outcome.

`outcomes` lists those found. It is `["none"]` only when every direction was
run on the claim and found nothing. A direction that was not run, or gave no
verdict (`undetermined`, `not-tried`), is listed under `undetermined` and is
not an outcome: then `outcomes` lists only what was found, and may be empty.
"""
from __future__ import annotations

from collections.abc import Callable, Sequence
from dataclasses import dataclass, field
from pathlib import Path
from typing import Literal

from pydantic import BaseModel, ConfigDict, Field

from ..checks import dispatch, statement_protect, statement_prove, statement_review, statement_separate
from ..kernel import targets
from ..release.published import Declaration
from ..search import loop
from ..search.agent import stage as agent_stage
from . import coverage


type Outcome = Literal["reading-refuted", "reading-proved", "separation", "protected", "none"]
type InterfaceVerdictKind = Literal["protected", "separated"]
type Direction = Literal["refute", "prove", "separate"]
# by the fixed chain of prove-readings, by a review by hand, or by an agent arm of an agent-mode audit
type ProvedHow = Literal["chain", "hand", "agent"]


def is_chain(how: ProvedHow) -> bool:
    return how == "chain"


class _Model(BaseModel):
    model_config = ConfigDict(extra="forbid", frozen=True)


class Refutation(_Model):
    source: str  # the run directory
    target: str
    certificate: str


class Proof(_Model):
    source: str  # proved.json or review.json
    certificate: str
    uses_theorem: bool | None
    by: ProvedHow = Field(default="chain", exclude_if=is_chain)  # written only for a proof by hand or an agent


class SeparationEvidence(_Model):
    source: str  # separation.json
    sample: str
    edit: str
    sed: str
    gamma_modules: list[str]
    gamma_theorems: int
    gamma_listing: str
    target: str
    object: str | None  # the attempted assignment, not evidence of an instance failure; None for an agent
    certificate: str


class InterfaceMember(_Model):
    id: str
    statement: str
    source: statement_protect.MemberSource  # an upstream theorem with D abstracted, or a proposed law


class InterfaceVerdict(_Model):
    """A decided judgment of a protection run (`refuto protection`) on one scope and one query of the claim."""

    source: str  # protection.json
    interface: str
    scope: str
    members: list[InterfaceMember]
    query: str
    arguments: list[str]  # the query's arguments: R_q P is the reference template applied to P and these
    verdict: InterfaceVerdictKind
    judgments: list[str]  # the accepted judgment obligations
    candidates: list[str]  # for `separated`, the candidates Q of those judgments (`generated` for the host's)
    certificate: str  # the Lean file whose theorems are the judgments
    axioms: list[str]  # the union of the judgments' axiom reports
    vacuous: list[str] = []  # for `protected`, why it holds for a trivial reason (statement_protect.vacuity)


class ClaimOutcome(_Model):
    oracle: str  # the reference file's name, as its target set names it
    claim: str
    outcomes: list[Outcome]
    undetermined: list[Direction]
    refuted: list[Refutation]
    proved: Proof | None
    separations: list[SeparationEvidence]
    protections: list[InterfaceVerdict] = Field(default_factory=list)  # protected and separated, by scope and query


class OutcomeReport(_Model):
    claims: int
    counts: dict[Outcome, int]
    with_undetermined: int
    records: list[ClaimOutcome]


def claim_of(target_id: str) -> tuple[str, str]:
    """(reference name, claim) of a target id `Name/claim` or `Name/claim.reading`."""
    name, _, claim = target_id.partition("/")
    if not name or not claim:
        raise ValueError(f"not a reference target id: {target_id}")
    return name, claim.removesuffix(targets.READING_SUFFIX)


def _name(oracle: str) -> str:
    return Path(oracle).stem


type ClaimKey = tuple[str, str]  # (reference name, claim)
type BindingKey = tuple[str, str, str]  # (upstream, solution module, theorem)
type Origin = BindingKey | None  # the binding a record was made for; None where it is not resolved
DIRECTIONS: tuple[Direction, ...] = ("refute", "prove", "separate")
OUTCOMES: tuple[Outcome, ...] = ("reading-refuted", "reading-proved", "separation", "protected", "none")


@dataclass(frozen=True)
class RefutedBy:
    origin: Origin
    source: Path  # the input: separation.json or a research run directory
    base: Path  # the directory the certificate path is relative to
    certificate: str
    assignment: str | None  # the search input, as findings.tsv records it; None for an agent certificate
    refutation: Refutation
    by: str | None = None  # the agent arm whose certificate replayed; None for a mechanical search
    # for an agent certificate, the axioms its arm's replay recorded (replay.tsv); None if not recorded
    axioms: tuple[str, ...] | None = None


@dataclass(frozen=True)
class ProvedBy:
    origin: Origin
    source: Path  # proved.json or review.json
    base: Path  # the directory of that file
    certificate: str  # relative to `base`
    uses_theorem: bool | None
    axioms: list[str] | None  # the certificate's axiom report; None if the input does not hold it
    by: ProvedHow
    conjunct: dispatch.Conjunct | None  # for a conjunct claim, as the proof pass recorded it
    proof: Proof
    arm: str | None = None  # for `by: agent`, the arm whose proof replayed


@dataclass(frozen=True)
class AgreedBy:
    """A step 2 claim an agent arm proved as it stands: the definitions agree with the reference on it."""

    origin: Origin
    source: Path  # the audit.json that lists the arm
    certificate: str  # relative to its directory
    arm: str
    axioms: tuple[str, ...] | None  # as the arm's replay recorded them


@dataclass(frozen=True)
class SeparatedBy:
    origin: Origin
    source: Path  # separation.json
    base: Path  # the directory of separation.json
    edit: statement_separate.EditRecord
    found: statement_separate.Found
    gamma: statement_separate.Gamma
    control: statement_separate.ControlStatus  # the identity control of the separated target
    evidence: SeparationEvidence


@dataclass(frozen=True)
class InterfacedBy:
    """A protected or separated judgment of a protection run."""

    origin: Origin
    source: Path  # protection.json
    base: Path  # its directory
    certificate: str  # relative to `base`
    verdict: InterfaceVerdict


@dataclass(frozen=True)
class Searched:
    """One target a refutation search ran on, and how far it got (loop.TargetBound)."""

    origin: Origin
    source: Path  # the input: separation.json or a research run directory
    target: str
    complete: bool | None  # every candidate checked to a verdict; None where the run records no bound
    errors: int | None  # candidates that ended as `error`; None where the run does not say
    ended: loop.Ending | None
    checked_through: int | None
    decided: loop.Decision | None
    candidates: int | None


def _separation_bounds(path: Path, edit: str) -> dict[str, loop.TargetBound]:
    """The bounds a separation run's search of one edit wrote; none for a run older than them."""
    bounds = path.parent / "edits" / edit / "fuzz" / loop.BOUNDS
    if not bounds.is_file():
        return {}
    return {b.target: b for b in loop.Bounds.model_validate_json(bounds.read_text()).targets}


@dataclass
class Evidence:
    """What the three commands recorded, per claim, with the binding each record was made for.

    Lists keep the order in which the inputs were read."""

    keys: dict[ClaimKey, set[Origin]] = field(default_factory=dict)
    sources: dict[ClaimKey, set[tuple[Origin, Path]]] = field(default_factory=dict)  # the inputs that name the claim
    ran: dict[Direction, dict[ClaimKey, set[Origin]]] = field(
        default_factory=lambda: {d: {} for d in DIRECTIONS})
    refuted: dict[ClaimKey, list[RefutedBy]] = field(default_factory=dict)
    proved: dict[ClaimKey, list[ProvedBy]] = field(default_factory=dict)
    agreed: dict[ClaimKey, list[AgreedBy]] = field(default_factory=dict)
    separated: dict[ClaimKey, list[SeparatedBy]] = field(default_factory=dict)
    interface: dict[ClaimKey, list[InterfacedBy]] = field(default_factory=dict)  # protection runs' decided judgments
    # Claims whose reading was searched as a target of its own, and claims searched by a run that
    # searches the reading of every claim stating its declaration (separation; research with shapes.json).
    whole: dict[ClaimKey, set[Origin]] = field(default_factory=dict)
    dispatched: dict[ClaimKey, set[Origin]] = field(default_factory=dict)
    searched: dict[ClaimKey, list[Searched]] = field(default_factory=dict)  # refutation searches, by claim
    # Claims an agent arm of an agent-mode audit was given as goals, by direction (refute at the release's own
    # definitions, separate at a surviving edit); no certificate there is no verdict.
    attempted: dict[Direction, dict[ClaimKey, set[Origin]]] = field(
        default_factory=lambda: {d: {} for d in DIRECTIONS})
    # Claims with a goal on which every arm's session ended as `infra-error`: the goal was not worked.
    infra: dict[Direction, dict[ClaimKey, set[Origin]]] = field(
        default_factory=lambda: {d: {} for d in DIRECTIONS})

    def saw(self, key: ClaimKey, origin: Origin, source: Path) -> None:
        self.keys.setdefault(key, set()).add(origin)
        self.sources.setdefault(key, set()).add((origin, source))

    def mark(self, direction: Direction, key: ClaimKey, origin: Origin) -> None:
        self.ran[direction].setdefault(key, set()).add(origin)

    def attempt(self, target: str, origin: Origin, source: Path, direction: Direction = "refute") -> ClaimKey:
        """Note that an agent arm was given `target` as a goal of `direction`; the claim it belongs to."""
        key = claim_of(target)
        self.saw(key, origin, source)
        self.attempted[direction].setdefault(key, set()).add(origin)
        _note_dispatch(self, target, key, origin, True)
        return key

    def infra_error(self, target: str, origin: Origin, source: Path, direction: Direction = "refute") -> ClaimKey:
        """Note that agent arms were given `target` as a goal of `direction` and every arm's session on it ended
        as `infra-error`; the claim it belongs to."""
        key = claim_of(target)
        self.saw(key, origin, source)
        self.infra[direction].setdefault(key, set()).add(origin)
        _note_dispatch(self, target, key, origin, True)
        return key


def _note_dispatch(ev: Evidence, target: str, key: ClaimKey, origin: Origin, shaped: bool) -> None:
    if target.endswith(targets.READING_SUFFIX):
        ev.whole.setdefault(key, set()).add(origin)
    if shaped:
        ev.dispatched.setdefault(key, set()).add(origin)


def arm_axioms(base: Path, arms: Sequence[statement_separate.SeparationArm]) -> dict[str, tuple[str, ...]]:
    """The axioms each arm's replay recorded for the certificates it refuted, keyed by certificate path relative
    to `base`, the directory the arms' paths are relative to."""
    axioms: dict[str, tuple[str, ...]] = {}
    for arm in arms:
        ledger = base / arm.path / agent_stage.REPLAY
        if ledger.is_file():
            axioms.update({(Path(arm.path) / row.certificate).as_posix(): row.axioms
                           for row in agent_stage.read_replay(ledger)
                           if row.status == "refuted" and row.axioms is not None})
    return axioms


PROTECTION_CERTIFICATE: str = "work/obligations/Batch.lean"  # in a protection run, the file of the judgments


def protection_origin(record: statement_protect.ProtectionRecord) -> Origin:
    """The binding a protection run was made for; None when its spec names none."""
    if record.binding is None:
        return None
    return record.upstream, record.binding.solution_module, record.binding.theorem


def read_protection(path: Path, ev: Evidence) -> None:
    """Add the decided judgments of a protection run's record to `ev`. A record whose spec names no reference
    claim cannot be read as an outcome of one, and is refused."""
    record = statement_protect.ProtectionRecord.model_validate_json(path.read_bytes())
    if record.claim is None:
        raise ValueError(f"{path}: the protection spec names no reference claim ([reference] claim)")
    key = claim_of(record.claim)
    origin = protection_origin(record)
    ev.saw(key, origin, path)
    obligations = {r.obligation.id: r for r in record.obligations}
    members = {m.id: m for m in record.members}
    for judgment in record.judgments:
        if judgment.verdict == "unknown":
            continue
        used = [obligations[i] for i in judgment.evidence]
        verdict = InterfaceVerdict(
            source=str(path), interface=record.interface, scope=judgment.scope,
            members=[InterfaceMember(id=m, statement=members[m].statement, source=members[m].source)
                     for m in record.scopes[judgment.scope]],
            query=judgment.query, arguments=record.queries[judgment.query], verdict=judgment.verdict,
            judgments=judgment.evidence,
            candidates=sorted({r.obligation.candidate for r in used if r.obligation.candidate is not None})
            if judgment.verdict == "separated" else [],
            certificate=str(path.parent / PROTECTION_CERTIFICATE),
            axioms=sorted({a for r in used for a in r.axioms or ()}), vacuous=judgment.vacuous)
        ev.interface.setdefault(key, []).append(InterfacedBy(
            origin=origin, source=path, base=path.parent, certificate=PROTECTION_CERTIFICATE, verdict=verdict))


def collect(proofs: list[Path], separations: list[Path], refutations: list[Path], *,
            reviews: Sequence[Path] = (), protections: Sequence[Path] = (),
            sample_binding: Callable[[str], BindingKey] | None = None) -> Evidence:
    """Read the inputs. `sample_binding` gives the binding of a separation run's sample, if wanted.

    A review is read after the proof passes: a `reading-proved` entry is a verdict of the prove
    direction, and its certificate the claim's proof. A review with another verdict is refused,
    because the report does not read those verdicts."""
    ev = Evidence()
    for path in proofs:
        attempts = statement_prove.ProvedReport.model_validate_json(path.read_text())
        for r in attempts.records:
            key = (_name(r.oracle), r.claim)
            origin: Origin = (r.upstream, r.solution_module, r.theorem)
            ev.saw(key, origin, path)
            if r.outcome == "proved" and r.certificate is not None:
                ev.proved.setdefault(key, []).append(ProvedBy(
                    origin=origin, source=path, base=path.parent, certificate=r.certificate,
                    uses_theorem=r.uses_theorem, axioms=r.detail.split(), by="chain" if r.by is None else "agent",
                    arm=r.by, conjunct=r.conjunct,
                    proof=Proof(source=str(path), certificate=str(path.parent / r.certificate),
                                uses_theorem=r.uses_theorem, by="chain" if r.by is None else "agent")))
                ev.mark("prove", key, origin)
            elif r.outcome == "not-proved":
                ev.mark("prove", key, origin)

    for path in reviews:
        review = statement_review.ReviewRecord.model_validate_json(path.read_text())
        for e in review.entries:
            if e.verdict != "reading-proved" or e.certificate is None:
                raise ValueError(f"{path}: {e.oracle} {e.claim}: the report reads only reading-proved entries, "
                                 f"not {e.verdict}")
            key, origin = (_name(e.oracle), e.claim), (e.upstream, e.solution_module, e.theorem)
            ev.saw(key, origin, path)
            ev.proved.setdefault(key, []).append(ProvedBy(
                origin=origin, source=path, base=path.parent, certificate=e.certificate, uses_theorem=None,
                axioms=None, by="hand", conjunct=None,
                proof=Proof(source=str(path), certificate=str(path.parent / e.certificate), uses_theorem=None,
                            by="hand")))
            ev.mark("prove", key, origin)

    for path in separations:
        sep = statement_separate.SeparationReport.model_validate_json(path.read_text())
        origin = sep.binding
        if origin is None and sample_binding is not None:
            origin = sample_binding(sep.sample)
        identity, *rest = sep.records
        bounds = _separation_bounds(path, identity.id)
        for target in identity.searched:
            if identity.agents:
                # The arms worked the identity row's goals: only a certificate is a verdict.
                ev.attempt(target, origin, path)
                continue
            key = claim_of(target)
            ev.saw(key, origin, path)
            ev.mark("refute", key, origin)
            _note_dispatch(ev, target, key, origin, True)
            bound = bounds.get(target)
            ev.searched.setdefault(key, []).append(Searched(
                origin=origin, source=path, target=target, complete=bound.complete if bound else None,
                errors=identity.summary.errors if identity.summary is not None else None,
                ended=bound.ended if bound else None, checked_through=bound.checked_through if bound else None,
                decided=bound.decided if bound else None, candidates=bound.candidates if bound else None))
        for hit in identity.separations:
            if hit.by is not None:
                ev.mark("refute", claim_of(hit.claim), origin)
            ev.refuted.setdefault(claim_of(hit.claim), []).append(RefutedBy(
                origin=origin, source=path, base=path.parent, certificate=hit.certificate,
                assignment=hit.assignment, by=hit.by,
                axioms=arm_axioms(path.parent, identity.agents).get(hit.certificate) if hit.by else None,
                refutation=Refutation(
                    source=str(path.parent), target=hit.claim, certificate=str(path.parent / hit.certificate))))
        # A separation is an outcome only where the identity control of its own target is clear (`claim_outcome`);
        # elsewhere the separate direction gave no verdict on that target. Every separation stays evidence.
        controls = statement_separate.recorded_controls(sep, path.parent)

        def clear(target: str) -> bool:
            return statement_separate.control_of(controls, target) == "clear"

        for edit in rest:
            if edit.status != "survivor" or edit.gamma is None:
                continue
            for target in edit.searched:
                if not clear(target):
                    continue
                if edit.agents:
                    ev.attempt(target, origin, path, "separate")
                else:
                    ev.mark("separate", claim_of(target), origin)
            for hit in edit.separations:
                if hit.by is not None and clear(hit.claim):
                    ev.mark("separate", claim_of(hit.claim), origin)
                ev.separated.setdefault(claim_of(hit.claim), []).append(SeparatedBy(
                    origin=origin, source=path, base=path.parent, edit=edit, found=hit, gamma=edit.gamma,
                    control=statement_separate.control_of(controls, hit.claim),
                    evidence=SeparationEvidence(
                        source=str(path), sample=sep.sample, edit=edit.id, sed=edit.sed,
                        gamma_modules=edit.gamma.modules, gamma_theorems=edit.gamma.theorems,
                        gamma_listing=str(path.parent / edit.gamma.listing), target=hit.claim,
                        object=hit.assignment, certificate=str(path.parent / hit.certificate))))

    for run in refutations:
        search = run / "search"
        published = Declaration.model_validate_json((run / "published.json").read_text())
        origin = (published.upstream, published.solution_module, published.theorem)
        searched = [line.split("\t", 1)[0] for line in (search / "signatures.tsv").read_text().splitlines()]
        shaped = (run / "shapes.json").is_file()
        for target in searched:
            key = claim_of(target)
            ev.saw(key, origin, run)
            ev.mark("refute", key, origin)
            _note_dispatch(ev, target, key, origin, shaped)
        for record in coverage.target_records(search):
            if record.coverage in ("search", "single-check"):
                ev.searched.setdefault(claim_of(record.target), []).append(Searched(
                    origin=origin, source=run, target=record.target, complete=record.complete,
                    errors=record.errors, ended=record.ended, checked_through=record.checked_through,
                    decided=record.decided, candidates=record.checked))
        for row in loop.confirmed_findings(search):
            ev.refuted.setdefault(claim_of(row[0]), []).append(RefutedBy(
                origin=origin, source=run, base=run, certificate=f"search/findings/{row[1]}.lean",
                assignment=row[5], refutation=Refutation(
                    source=f"{run} ({published.theorem})", target=row[0],
                    certificate=str(search / "findings" / f"{row[1]}.lean"))))

    for path in protections:
        read_protection(path, ev)
    return ev


def claim_outcome(ev: Evidence, key: ClaimKey, keep: Callable[[Origin], bool]) -> ClaimOutcome:
    """The record of one claim, from the evidence whose origin `keep` accepts."""
    refuted = [r.refutation for r in ev.refuted.get(key, []) if keep(r.origin)]
    proofs = [p.proof for p in ev.proved.get(key, []) if keep(p.origin)]
    separated = [s.evidence for s in ev.separated.get(key, []) if keep(s.origin) and s.control == "clear"]
    interface = [i.verdict for i in ev.interface.get(key, []) if keep(i.origin)]
    proof = proofs[-1] if proofs else None
    found: list[Outcome] = []
    if refuted:
        found.append("reading-refuted")
    if proof is not None:
        found.append("reading-proved")
    if separated or any(i.verdict == "separated" for i in interface):
        found.append("separation")
    if any(i.verdict == "protected" for i in interface):
        found.append("protected")
    undetermined: list[Direction] = [d for d in DIRECTIONS if not any(keep(o) for o in ev.ran[d].get(key, ()))]
    if not found and not undetermined:
        found = ["none"]
    return ClaimOutcome(oracle=key[0], claim=key[1], outcomes=found, undetermined=undetermined,
                        refuted=refuted, proved=proof, separations=separated, protections=interface)


def combine(proofs: list[Path], separations: list[Path], refutations: list[Path],
            reviews: Sequence[Path] = (), protections: Sequence[Path] = ()) -> OutcomeReport:
    ev = collect(proofs, separations, refutations, reviews=reviews, protections=protections)
    records = [claim_outcome(ev, key, lambda _: True) for key in sorted(ev.keys)]
    return OutcomeReport(claims=len(records), counts={o: sum(o in r.outcomes for r in records) for o in OUTCOMES},
                         with_undetermined=sum(bool(r.undetermined) for r in records), records=records)
