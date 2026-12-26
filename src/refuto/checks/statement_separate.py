"""Step 3, statement, separation direction: separations from surviving mutants (docs/theory.md).

For each edit of one upstream definition (the edits of release/edits.py, plus any
control edits from a file), in this order:

  1. compile the edited chain into an overlay, as planted.py does;
  2. recompile the upstream proof under the edit (edits.ProofCheck);
  3. list the theorems of the recompiled modules and the axioms they use
     (gamma.py, Gamma.lean). The edit is a *survivor* only if every module
     compiled and every listed theorem uses the standard axioms alone. Each
     such theorem is an axiom of the development's theory Γ, and the edited
     definition is a model of Γ: the kernel accepted each statement at the
     edited definition. Each original theorem the edit retains is compared
     with its original statement, and the edit's Γ is *strict* when all of them
     are present and unchanged and only the three standard axioms occur. A
     project or published run reads the originals from the release's build. A
     run against a pinned Stage 0 upstream reads them from the upstream's build
     in import mode, and from the identity row's unedited build in copy mode;
     there the comparison is evidence only and changes no edit's status;
  4. on a survivor, search the reference's claims, and the reading of each of
     its statement claims, against the edited definitions. A refutation
     that replays alone is a *separation*: the edited interpretation satisfies
     Γ and the published statement, but the reference target fails there.
     No particular input to the proof attempt needs to be a witness.

What the reference is checked against. In copy mode (openai/ten-proofs) the
reference imports the edited challenge module itself. In import mode
(openai/math) the edit is in a module the solution imports; a reference that
imports none of the recompiled modules is read against the solution module,
which replaces the binding's challenge modules among its imports, as
statement_prove.py does.

The `identity` row has no edit. It must survive and must give no certificate:
a certificate there refutes the reading at the release's own definitions,
which is "reading refuted", not a separation. Each target given to it gets
its own control (`ControlStatus`, `controls_of`), read from the attempts on
that target alone; a separation counts only where the control of its own
reading is `clear`. The identity row is clean when it survived, reproduces
the original theorems and every control is `clear`. Otherwise the command
exits 2. A project or published run stops after an identity row that did not
survive or does not reproduce the originals. Otherwise the identity control
gates each target on its own (`ControlGate`): a target refuted at the original
definitions, a step 2 definition claim or a reading, is left out of every
edit's goals (`gated_out`), and the edits go on for the other targets; the run
stops only when the identity row refuted every target it was given. A control
that is only incomplete leaves its target in, and the edited certificates of
that target are kept and not counted. An edit whose targets are all left out
is `control-refuted` and is not searched.
An edit at which a claim of the reference no longer elaborates, in the shape
pass or the signature pass, is `reference-broken` and the run goes on to the
next edit; on `identity` that status fails the control.

separation.json records, per edit: its id, source and `sed` program, the
status, the modules recompiled and the theorems listed (Γ, in
`edits/<id>/gamma.tsv`; the exact comparison, when there is one, in
`edits/<id>/gamma.json`), and each separation with its claim, the attempted
assignment and the standalone certificate, which replays with the edit's
overlay in front of the search path.

A guarded edit changes a predicate at one value of a parameter: a natural
number, or a value of another domain (`release.edits.GuardChoice`); a boundary
edit (`release.edits.Boundary`) moves a threshold, a cardinality or a range.
`Found.guard_in_object` says only whether that value occurs in the attempted
assignment (for a published guard, at a binder that reaches it), and is None
for a boundary edit that changes the predicate at more than one value. The historical `Counts.informative` field counts survivors with
a separation from a guard-matching attempt or an unguarded edit. It does not
show that the proof used the guard value or that the assignment falsifies the
claim. Every replayed certificate counts regardless of this flag.

With `agents` (an agent-mode audit), step 4 hands each survivor's claims and
readings to the audit's agent arms in place of the search: the arms' replayed
certificates are its separations, recorded with the arm (`Found.by`) and no
search input, and the edit lists the arms it ran (`EditRecord.agents`), each
with how its session on every target ended (`SeparationArm.outcomes`). A
survivor whose arms certified nothing has no verdict.

`theory` chooses which original theorems an edit must keep (kernel/retain.py). `module`, the default, is step 3
above. Under `main` (the target alone) and `interface` (the target and the release theorems its original proof
reaches), a project or published run only: the members are selected once in the original build and saved as
`SeparationReport.members`; each edited file is built with Retain.lean, which keeps a file whose only errors are in
original theorems of the recompiled modules (an unrelated failed proof); and Γ is the members alone, each compared
with its original statement and held to the permitted axioms. A build that stopped or ran out of time is
`build-incomplete`, not a rejected edit.

`reuse` names an earlier run directory of the same sample, edits and Lean
options (a `planted` run with proof survival, or a separation run): an edit
whose record there says its module did not compile, or the proof did not,
takes that status without compiling again, and a surviving one reuses that
run's overlay. `proof_jobs` compiles the recompiled modules of import mode that
many at a time.
"""
from __future__ import annotations

import json
import shutil
import tomllib
import time
from collections.abc import Collection, Sequence
from dataclasses import replace
from pathlib import Path
from typing import Annotated, Literal, Protocol

from pydantic import BaseModel, ConfigDict, Field

from ..kernel import retain, runinfo, targets
from ..kernel.retain import Theory
from ..search import loop, refute
from ..search.agent import stage as agent_stage
from ..search.seen import SeenRecord
from . import (abstraction, dispatch, frozen_readings, gamma as exact_gamma, guard_generators, guard_plan,
               published_guards, subjects)
from ..kernel.lean import Lean, Package, Upstream
from ..kernel.targets import reference_broken
from ..release import bindings, published
from ..release.edits import (COMPILED_FILE, CompileRecord, CompileStatus, Edit, EditSelection, Guard,
                             ProofCheck, Recipe, duplicate_of, edits_of, import_closures, package_artifact,
                             package_source, read_imports, relative_file, reusable, sed, validate_edit_ids)
from ..kernel.axioms import ALLOWED


type Nonempty = Annotated[str, Field(min_length=1)]
type EditStatus = Literal[
    "invalid", "duplicate", "broken", "support-broken", "not-surviving", "not-checkable",
    "non-standard-axioms", "support-missing", "reference-broken", "search-incomplete", "survivor",
    "build-incomplete",  # under `main` or `interface`: Retain.lean stopped or ran out of time on an edited file
    "control-refuted",  # every target the edit reaches was refuted at the original definitions: nothing to search
]
# What a refutation at the identity row stops in a project or published run:
#   run      every edit (records written before per-target gating, which have no `control_gate`)
#   target   only the edits' search of the refuted target; the edits go on for the other targets
type ControlGate = Literal["run", "target"]
type Against = Literal["recompiled-modules", "solution"]
# The identity control of one selected reading (or claim), from every attempt on it at the original build:
#   refuted            some certificate replayed as a refutation: the reading is refuted, not separated
#   replay-unresolved  else some certificate's replay did not settle: a refutation is still possible
#   clear              else some attempt ran to an end without a finding (an agent's `no-finding`, or a Lean
#                      verdict of the mechanical search on it)
#   cut-off            else some attempt was stopped by a time or check limit, or reached no verdict
#   failed             else some attempt failed, broke isolation, or gave a certificate rejected on replay
#   no-response        else the model never answered on it
#   infra-error        else an infrastructure failure ended every session on it, each try
#   not-attempted      no attempt was made on it
#   unknown            a record written before per-reading controls whose evidence is no longer on disk
# Only `clear` supports a separation of that reading; completing another reading never covers it.
# Each status but `unknown` is the verdict `refute.classify` gives from those attempts.
type ControlStatus = refute.RefuteVerdict | Literal["unknown"]


class _Model(BaseModel):
    model_config = ConfigDict(extra="forbid", frozen=True)


class ControlEdit(_Model):
    """An edit that is not in the sample's manifest, such as a planted positive control."""

    id: Nonempty
    sed: Nonempty
    reason: Nonempty


class ControlEdits(_Model):
    sample: Nonempty
    edit: list[ControlEdit]


def control_edits(path: Path, sample: str) -> list[Edit]:
    doc = ControlEdits.model_validate(tomllib.loads(path.read_text()))
    if doc.sample != sample:
        raise ValueError(f"{path}: control edits for {doc.sample}, not {sample}")
    return [Edit(e.id, "control", "-", e.sed) for e in doc.edit]


class Gamma(_Model):
    modules: list[str]  # the recompiled modules whose theorems are the axioms
    theorems: int
    axioms: list[str]  # the union of the axioms the theorems use
    listing: str  # gamma.tsv: module, theorem; relative to the run directory
    # gamma.json (gamma.ExactGamma), relative to the run directory; None where the run has no original
    # theorems to compare with, and in records written before the comparison existed.
    exact: str | None = Field(default=None, exclude_if=lambda value: value is None)
    strict: bool | None = Field(default=None, exclude_if=lambda value: value is None)  # ExactGamma.strict
    # ExactGamma.single_symbol: Γ strict and the one-symbol model verified; None without a model check.
    model: bool | None = Field(default=None, exclude_if=lambda value: value is None)


class Found(_Model):
    claim: str  # the target id: a claim, or `<claim>.reading`
    key: str | None  # the candidate key; None for an agent certificate
    assignment: str | None  # the search input, as findings.tsv records it; None for an agent certificate
    certificate: str  # relative to the run directory
    # For a guarded edit: whether the attempted assignment includes the guard's value.
    guard_in_object: bool | None = None
    by: str | None = Field(default=None, exclude_if=lambda value: value is None)  # the agent arm, if any


class SeparationArm(_Model):
    """One agent arm's run on the goals of one edit, in an agent-mode audit; paths relative to the run
    directory."""

    name: str
    path: str
    targets: list[str]
    worked: bool  # some session ran to an end on its goal (agent_stage.StageSummary.worked)
    certified: list[str] = []  # the target ids whose certificate replayed as refuted
    certificates: list[str] = []  # those certificates
    # How the arm's session on each target ended (agent_stage.target_outcomes); None in records written before
    # per-reading controls, where `arm_outcomes` reads it back from the arm's directory.
    outcomes: dict[str, agent_stage.TargetOutcome] | None = Field(
        default=None, exclude_if=lambda value: value is None)


def arm_outcomes(base: Path, arm: SeparationArm) -> dict[str, agent_stage.TargetOutcome]:
    """The outcome of the arm's session on each of its targets, read from its summary and replay.tsv under `base`,
    the directory the arm's path is relative to."""
    directory = base / arm.path
    summary = agent_stage.StageSummary.model_validate_json((directory / agent_stage.SUMMARY).read_bytes())
    return agent_stage.target_outcomes(summary, agent_stage.read_replay(directory / agent_stage.REPLAY), arm.targets)


def control_status(outcomes: Sequence[agent_stage.TargetOutcome]) -> ControlStatus:
    """The control of one reading from the outcomes of every attempt on that reading alone (`refute.classify`)."""
    return refute.classify(outcomes)


def identity_attempts(identity: EditRecord) -> list[refute.RefuteAttempt] | None:
    """The attempts on the targets given to the `identity` row, from its record alone; None when an agent arm's
    record does not hold its outcomes (written before per-reading controls).

    Agent arms: each arm's outcome on each target. Mechanical search: a refutation for each confirmed finding, an
    attempt that ran to an end for a target it judged (`searched`), and one cut off for a target it reached no
    verdict on."""
    given = identity.search_targets if identity.search_targets is not None else identity.searched
    if identity.agents:
        if any(arm.outcomes is None for arm in identity.agents):
            return None
        return [attempt for arm in identity.agents if arm.outcomes is not None
                for attempt in refute.arm_attempts(arm.name, {target: arm.outcomes.get(target, "not-attempted")
                                                              for target in given},
                                                   arm.certified, arm.certificates)]
    found = [refute.RefuteAttempt(target=hit.claim, prover="search", outcome="refuted", key=hit.key,
                                  assignment=hit.assignment, certificate=hit.certificate)
             for hit in identity.separations]
    refuted = {attempt.target for attempt in found}
    return [*found, *(refute.RefuteAttempt(target=target, prover="search",
                                           outcome="no-finding" if target in identity.searched else "cut-off")
                      for target in dict.fromkeys(given) if target not in refuted)]


class SurvivorAgents(Protocol):
    """Run an agent-mode audit's arms, in order, on the goals `ts` of one surviving edit checked against
    `overlay`, each in `out/agent-<name>/`; their records, with paths relative to `out`."""

    def __call__(self, ts: targets.TargetSet, overlay: Path, out: Path) -> list[SeparationArm]: ...


class EditRecord(_Model):
    id: str
    source: str  # identity | hand | generated | guarded | control
    sed: str
    status: EditStatus
    detail: str
    gamma: Gamma | None
    searched: list[str]  # the target ids searched on a survivor
    separations: list[Found]
    summary: loop.Summary | None
    search_targets: list[str] | None = Field(default=None, exclude_if=lambda value: value is None)
    search_config: str | None = Field(default=None, exclude_if=lambda value: value is None)
    declaration: str | None = None  # the declaration a generated or guarded edit changes
    guard: Guard | None = None
    reused: str | None = None  # the earlier run whose compilation of this edit was reused
    file: str | None = None
    compile_seconds: float | None = None  # chain and published proof, excluding screening and search
    judged: str | None = Field(default=None, exclude_if=lambda value: value is None)
    agents: list[SeparationArm] = Field(default_factory=list, exclude_if=lambda value: not value)
    # Under `main` or `interface`: how Retain.lean built each edited file, in order.
    builds: list[retain.FileBuild] | None = Field(default=None, exclude_if=lambda value: value is None)


def controls_of(identity: EditRecord) -> dict[str, ControlStatus] | None:
    """The control of each target given to the `identity` row, from its record alone; None when an agent arm's
    record does not hold its outcomes (written before per-reading controls).

    Agent arms: `control_status` over every arm's outcome on that target. Mechanical search: `refuted` for a
    confirmed finding, `clear` for a target it judged (`searched`), `cut-off` for one it reached no verdict on."""
    attempts = identity_attempts(identity)
    if attempts is None:
        return None
    given = identity.search_targets if identity.search_targets is not None else identity.searched
    if identity.agents:
        return dict(refute.verdicts(attempts, given))
    refuted = [hit.claim for hit in identity.separations]
    return dict(refute.verdicts(attempts, list(dict.fromkeys([*given, *refuted]))))


def control_of(controls: dict[str, ControlStatus] | None, target: str) -> ControlStatus:
    """The control of `target`: `unknown` without per-reading controls, `not-attempted` if the identity row was
    never given it."""
    if controls is None:
        return "unknown"
    return controls.get(target, "not-attempted")


def refuted_at_identity(identity: EditRecord) -> frozenset[str]:
    """The targets the identity row refuted at the original definitions: claims (step 2 definition claims among
    them) and readings."""
    return frozenset(hit.claim for hit in identity.separations)


def stops_edits(identity: EditRecord, reproduced: bool, gate: ControlGate = "target") -> bool:
    """Whether a project or published run stops after its identity row: the row did not survive or does not
    reproduce the original theorems; under the `run` gate, it also refuted some target; under the `target` gate,
    it refuted every target it was given, so no edit has a target left. A target whose control is only incomplete
    stops nothing; its edited certificates are kept and do not count (`control_of`)."""
    if identity.status != "survivor" or not reproduced:
        return True
    refuted = refuted_at_identity(identity)
    if gate == "run":
        return bool(refuted)
    given = identity.search_targets if identity.search_targets is not None else identity.searched
    return set(given) <= refuted


def gated_out(report: SeparationReport) -> frozenset[str]:
    """The targets every edit after the identity row of `report` leaves out of its goals: those the identity row
    refuted, in a project or published run under the `target` gate; none otherwise (a Stage 0 run, or a record
    under the `run` gate, whose edits ran only after an identity row that refuted nothing)."""
    identity = report.records[0]
    if report.binding is None or report.control_gate != "target" or identity.id != "identity":
        return frozenset()
    return refuted_at_identity(identity)


def identity_reproduced(run_dir: Path, identity: EditRecord) -> bool:
    """Whether the identity row's recorded exact comparison gives every original theorem unchanged; True without
    one."""
    exact = exact_gamma.load(run_dir, identity.gamma) if identity.gamma is not None else None
    return exact is None or exact.matches_all()


class Counts(_Model):
    edits: int  # without identity
    compiled: int
    survivors: int
    with_separation: int
    informative: int | None = None  # legacy input diagnostic: guard match or unguarded edit
    # Survivors whose Γ is strict (gamma.ExactGamma.strict); None without the original theorems.
    strict: int | None = Field(default=None, exclude_if=lambda value: value is None)
    # Survivors whose edited build is a verified one-symbol model (gamma.ExactGamma.single_symbol); None without
    # a model check.
    model: int | None = Field(default=None, exclude_if=lambda value: value is None)


def guard_in_object(assignment: str, guard: Guard) -> bool:
    """Whether the attempted assignment includes a key matching the guard's value (`Guard.key`)."""
    return any(key == guard.key() for _, key in json.loads(assignment))


def guard_used(guard: Guard, reach: published_guards.Reach, assignment: str) -> bool:
    """Whether the attempted assignment gives the guard's object to a binder that reaches the guard: an
    unrelated binder with the same value does not count."""
    return any(name in reach.binders and key == guard.key() for name, key in json.loads(assignment))


def informative(record: EditRecord) -> bool:
    """The legacy input diagnostic; it does not classify separation evidence."""
    return any(f.guard_in_object is not False for f in record.separations)


class SeparationReport(_Model):
    sample: str
    oracle: str
    declaration: str
    mode: str  # edits.ProofCheck: import | copy
    against: Against
    identity_clean: bool  # the identity row survived, reproduces the originals, and every control is `clear`
    counts: Counts
    records: list[EditRecord]
    binding: tuple[str, str, str] | None = None  # automatic run; archived runs name a Stage 0 sample
    recipe_path: str | None = Field(default=None, exclude_if=lambda value: value is None)
    # The identity control of each target given to the identity row (`controls_of`); None in records written
    # before per-reading controls (`recorded_controls` reconstructs them where the evidence is on disk).
    controls: dict[str, ControlStatus] | None = Field(default=None, exclude_if=lambda value: value is None)
    # The retained theory (kernel/retain.py); None in records written before theories, which used `module`.
    theory: Theory | None = Field(default=None, exclude_if=lambda value: value is None)
    # Under `main` or `interface`: the original theorems every edit must keep, selected in the original build.
    members: list[str] | None = Field(default=None, exclude_if=lambda value: value is None)
    # What a refutation at the identity row stopped (`ControlGate`); `run` in records written before per-target
    # gating.
    control_gate: ControlGate = "run"


def recorded_controls(report: SeparationReport, run_dir: Path) -> dict[str, ControlStatus] | None:
    """The per-reading identity controls of a separation run in `run_dir`: as recorded, or rebuilt for an older
    record from its identity row and each arm's summary and replay.tsv. None (every control `unknown`) when
    neither is available."""
    if report.controls is not None:
        return report.controls
    identity = report.records[0]
    if identity.id != "identity":
        return None
    try:
        arms = [arm if arm.outcomes is not None else arm.model_copy(update={"outcomes": arm_outcomes(run_dir, arm)})
                for arm in identity.agents]
    except FileNotFoundError:
        return None
    return controls_of(identity.model_copy(update={"agents": arms}))


def gamma_modules(proof: ProofCheck) -> list[str]:
    """The development's modules recompiled under an edit, as module names.

    In copy mode the chain is a challenge file whose theorems are `sorry`; the
    development is the solution file alone."""
    files = proof.files if proof.mode == "copy" else [*proof.chain, *proof.files]
    return [f.removesuffix(".lean").replace("/", ".") for f in dict.fromkeys(files)]


class UnsupportedTheory(ValueError):
    """The selected theory cannot be read for this target: `interface` met a release value the build does not carry.
    The separation is not run; it never falls back to `main`."""


INTERFACE_FILE: str = "interface.json"  # the walk of an `interface` run, in the run directory


def select_members(lean: Lean, theory: Theory, theorem: str, solution: str, run_dir: Path) -> list[str]:
    """The original theorems an edit must keep under `main` or `interface`, read from the original build before any
    edit: the target, and for `interface` every theorem of the release (the solution's closure in the package) that
    its proof reaches (Interface.lean, whose walk goes to `interface.json`)."""
    if theory != "interface":
        return retain.selection(theory, theorem)
    release = lean.closure(run_dir / "release", solution)
    walk = retain.run_driver(retain.INTERFACE_DRIVER, retain.InterfaceInput(
        target=theorem, module=solution, release=release), retain.ProjectDriver(lean), run_dir / "interface")
    (run_dir / INTERFACE_FILE).write_text(walk.model_dump_json(indent=2) + "\n")
    if walk.unavailable:
        raise UnsupportedTheory(f"interface is unsupported for {theorem}: the build carries no value for "
                                f"{', '.join(item.name for item in walk.unavailable)}")
    return retain.selection(theory, theorem, walk)


def retain_compiler(lean: Lean, baseline: exact_gamma.Snapshot, modules: Collection[str]) -> retain.RetainCompiler:
    """The compiler of a `main` or `interface` run: an error in an original theorem of `modules`, private ones
    included, leaves the edit."""
    return retain.RetainCompiler(lean, frozenset([*(o.name for o in baseline.theorems if o.module in modules),
                                                  *(p.name for p in baseline.private if p.module in modules)]))


def edit_gamma(lean: Lean, modules: list[str], baseline: exact_gamma.Snapshot | None, members: Sequence[str] | None,
               overlay: Path, job: Path) -> tuple[exact_gamma.Comparison, list[tuple[str, str]]]:
    """Γ of one edited build and its (module, theorem) listing: the recompiled modules' theorems under `module`
    (`members` None), the selected members otherwise."""
    if members is None:
        comparison = exact_gamma.compare(lean, modules, baseline, overlay, job)
        return comparison, exact_gamma.listing(comparison, modules)
    if baseline is None:
        raise ValueError("a retained theory needs the original theorems")
    comparison = exact_gamma.compare_members(lean, members, baseline, overlay, job, modules)
    return comparison, [(r.module, r.name) for r in comparison.rows if r.status != "missing"]


def gamma_reference(base: targets.TargetSet) -> exact_gamma.Reference:
    """The reference whose claims the model check starts from, as the run reads it."""
    return exact_gamma.Reference(imports=list(base.imports), text="\n".join(base.blocks.values()),
                                 claims=[t.const for t in base.targets])


def recompiled_modules(proofs: Sequence[ProofCheck]) -> list[str]:
    """Every module an edit of these checks recompiles, the chain included: in copy mode the reference imports the
    edited challenge, which Γ leaves out (`gamma_modules`)."""
    return list(dict.fromkeys(f.removesuffix(".lean").replace("/", ".")
                              for proof in proofs for f in (*proof.chain, *proof.files)))


def original_gamma(lean: Lean, modules: list[str], target: str, run_dir: Path,
                   overlay: Path | None = None, members: Sequence[str] = ()) -> exact_gamma.Snapshot:
    """The original theorems of `modules`, the `target` and the selected `members`, read once before any edit (or,
    from the identity row's `overlay`, before the first edit): the snapshot in `original-gamma.json` and the
    theorems of the modules in `original-gamma.tsv`."""
    snapshot = exact_gamma.snapshot(lean, modules, target, run_dir / "original-gamma", overlay, members)
    (run_dir / exact_gamma.BASELINE).write_text(snapshot.model_dump_json() + "\n")
    _write_gamma(run_dir / "original-gamma.tsv", [(o.module, o.name) for o in snapshot.theorems if o.module in modules])
    return snapshot


def original_reference(lean: Lean, reference: exact_gamma.Reference, modules: list[str], run_dir: Path,
                       overlay: Path) -> exact_gamma.ReferenceSnapshot:
    """What the reference's claims reach in the identity row's unedited build `overlay`, following the constants of
    the recompiled `modules` it imports: `original-reference.json`. The identity build is the one where the copy-mode
    challenge is built, and the one the identity control searches."""
    snapshot = exact_gamma.reference_snapshot(lean, reference, modules, run_dir / "original-reference", overlay)
    (run_dir / exact_gamma.REFERENCE_BASELINE).write_text(snapshot.model_dump_json() + "\n")
    return snapshot


def upstream_built(proof: ProofCheck) -> bool:
    """Whether the pinned upstream has build output for every module Γ reads (import mode, openai/math). A
    copy-mode solution (openai/ten-proofs) never has: it is compiled only into an overlay."""
    return proof.mode == "import" and all(
        (proof.lib / f).with_suffix(".olean").is_file() for f in dict.fromkeys([*proof.chain, *proof.files]))


def reads_mutant(imports: list[str], modules: list[str], solution: str) -> bool:
    return bool(set(imports) & {*modules, solution})


def against_solution(imports: list[str], challenges: tuple[str, ...], solution: str) -> list[str]:
    """The reference's imports with the binding's challenge modules replaced by its solution module."""
    if not set(imports) & set(challenges):
        raise ValueError(f"the reference imports neither a recompiled module nor a challenge of {challenges}")
    return list(dict.fromkeys([solution, *(m for m in imports if m not in challenges)]))

def _checked_readings(ledger: Path) -> set[str]:
    """Only a Lean verdict counts; timeouts and unelaborated candidates do not."""
    with ledger.open() as stream:
        return {row.target for line in stream if (row := SeenRecord.model_validate_json(line)).status
                in ("refuted", "not-refuted")}



def _read_readings(ts: targets.TargetSet, lean: Lean, out: Path, overlay: Path, declaration: str) -> bool:
    """Add the statement readings of `ts` that Lean gives at the edited definitions; False when a claim of the
    reference does not elaborate there. That is the edit's outcome, as when its signature pass breaks: one
    edit's broken reference does not stop the other edits, and on `identity` it fails the control."""
    try:
        records, _ = dispatch.read_shapes(ts, lean, out / "shape", overlay, [declaration])
    except dispatch.ReferenceContentError:
        return False
    targets.add_readings(ts, dispatch.statement_of(records, ts, declaration))
    return True


def _search(ts: targets.TargetSet, lean: Lean, overlay: Path, out: Path, declaration: str,
            budget: loop.Budget, *, batch_size: int, jobs: int, seed: int, guard: Guard | None,
            readings: dict[str, published_guards.Reach] | None, identity: bool,
            heartbeats: int, random_arm: bool, strong_steps: bool, info: runinfo.RunInfo | None = None,
            plan: guard_plan.PlanOutput | None = None, excluded: Collection[str] = frozenset()
            ) -> tuple[EditStatus, list[str], list[Found], loop.Summary | None]:
    """Check the readings at the edited definitions, without the `excluded` targets (`gated_out`), reporting
    whether a search was usable; the `plan`'s points of each reading come first (guard_plan)."""
    if readings is None and not _read_readings(ts, lean, out, overlay, declaration):
        return "reference-broken", [], [], None
    if not without_targets(ts, excluded).targets:
        return "control-refuted", [], [], None
    fuzz_dir = out / "fuzz"
    sigs = loop.signatures(ts, lean, fuzz_dir, overlay)
    if reference_broken(sigs, ts, (fuzz_dir / "signature" / "lean.log").read_text()):
        return "reference-broken", [], [], None
    search_info = None
    if info is not None and not isinstance(lean.up, Upstream):
        search_info = info.model_copy(update={"config": loop.search_config(ts, heartbeats, random_arm, strong_steps)})
    summary = loop.run(ts, fuzz_dir, budget, batch_size=batch_size, jobs=jobs, seed=seed, overlay=overlay,
                       lean=lean, sigs=sigs, heartbeats=heartbeats, random_arm=random_arm, strong_steps=strong_steps,
                       info=search_info, hints=guard_plan.hints(plan, ts, sigs) if plan is not None else None)
    legacy_recipe = readings is None and isinstance(lean.up, Upstream)
    if legacy_recipe and summary.checked == summary.errors:
        raise ValueError(f"{fuzz_dir}: every candidate was an error; no usable search")
    loop.recheck(fuzz_dir, lean, overlay, jobs, target_set=ts, sigs=sigs)

    def used(claim: str, assignment: str) -> bool | None:
        if guard is None or guard.key() is None:
            return None
        if readings is None:
            return guard_in_object(assignment, guard)
        reach = readings[claim]
        if reach.literal:
            return None  # the reading itself supplies the value
        return guard_used(guard, reach, assignment)

    found = [Found(claim=row[0], key=row[1], assignment=row[5],
                   certificate=f"{out.parent.name}/{out.name}/fuzz/findings/{row[1]}.lean",
                   guard_in_object=used(row[0], row[5]))
             for row in loop.confirmed_findings(fuzz_dir)]
    searched = [t.id for t in ts.targets]
    if not legacy_recipe:
        judged = _checked_readings(fuzz_dir / "seen.jsonl")
        attempted = [target for target in searched if target in judged]
        require_all = identity if readings is None else guard is None
        if not attempted or (require_all and len(attempted) != len(searched)):
            return "search-incomplete", attempted, found, summary
        searched = attempted
    return "survivor", searched, found, summary


def _agent_search(ts: targets.TargetSet, lean: Lean, overlay: Path, out: Path, declaration: str,
                  readings: dict[str, published_guards.Reach] | None, agents: SurvivorAgents,
                  excluded: Collection[str] = frozenset()
                  ) -> tuple[EditStatus, list[str], list[Found], list[SeparationArm]]:
    """Hand the readings at the edited definitions, without the `excluded` targets (`gated_out`), to the agent
    arms; their certificates are separations."""
    if readings is None and not _read_readings(ts, lean, out, overlay, declaration):
        return "reference-broken", [], [], []
    if not without_targets(ts, excluded).targets:
        return "control-refuted", [], [], []
    goals = out / "goals"
    sigs = loop.signatures(ts, lean, goals, overlay)
    if reference_broken(sigs, ts, (goals / "signature" / "lean.log").read_text()):
        return "reference-broken", [], [], []
    edit = f"{out.parent.name}/{out.name}"
    arms = [arm.model_copy(update={"path": f"{edit}/{arm.path}",
                                   "certificates": [f"{edit}/{c}" for c in arm.certificates]})
            for arm in agents(ts, overlay, out)]
    found = [Found(claim=claim, key=None, assignment=None, certificate=certificate, by=arm.name)
             for arm in arms for claim, certificate in zip(arm.certified, arm.certificates, strict=True)]
    # As a search that reached no verdict: without a finished session the identity row is no control. A finished
    # session controls only its own target: `controls_of` reads each target's control from the arms' outcomes.
    status: EditStatus = "survivor" if any(arm.worked for arm in arms) else "search-incomplete"
    return status, [t.id for t in ts.targets], found, arms


def survivor_goals(base: targets.TargetSet, lean: Lean, run_dir: Path, edit: EditRecord, declaration: str,
                   work: Path, frozen: frozen_readings.FrozenReference | None, *,
                   overlay: Path | None = None, excluded: Collection[str] = frozenset()) -> targets.TargetSet:
    """Rebuild the goals an agent-mode run of `run_dir` gave the arms at `edit`, as `_run_rows` built them:
    the `frozen` readings of a published run (frozen_readings.verified), otherwise the claims of `base`
    (imports as the run read the reference) with the readings Lean gives at the edit's overlay: the one the run
    left, or `overlay`, the edit compiled again. An edit after the identity row is given them without the
    `excluded` targets (`gated_out`)."""
    if edit.id == "identity":
        excluded = frozenset()
    if frozen is not None:
        return without_targets(frozen.select(edit.search_targets or None), excluded)
    ts = replace(base, targets=base.targets.copy(), blocks=base.blocks.copy())
    at = overlay if overlay is not None else run_dir / "edits" / edit.id / "overlay"
    records, _ = dispatch.read_shapes(ts, lean, work, at, [declaration])
    targets.add_readings(ts, dispatch.statement_of(records, ts, declaration))
    return without_targets(ts, excluded)


def without_targets(ts: targets.TargetSet, excluded: Collection[str]) -> targets.TargetSet:
    """`ts` without the `excluded` targets, in place."""
    ts.targets = [t for t in ts.targets if t.id not in excluded]
    return ts


def run(recipe: Recipe, up: Package, oracle: Path, run_dir: Path, budget: loop.Budget, *,
        which: EditSelection = "all", declaration: published.Declaration | None = None,
        claims: tuple[str, ...] | None = None,
        control: Path | None = None, batch_size: int = 40, jobs: int = 8, seed: int = 0,
        lean_options: Sequence[str] = (), info: runinfo.RunInfo | None = None, reuse: Path | None = None,
        proof_jobs: int = 1, heartbeats: int = loop.DEFAULT_HEARTBEATS, random_arm: bool = True,
        strong_steps: bool = False, selected: Sequence[Edit] | None = None, oracle_record: Path | None = None,
        agents: SurvivorAgents | None = None,
        permitted_axioms: Collection[str] = ALLOWED, theory: Theory = "module") -> tuple[SeparationReport, int]:
    """Run the edits of `recipe` (module docstring). Under the `main` and `interface` theories, a project run only,
    each edited file is built with Retain.lean and Γ is the members selected in the original build; an `interface`
    walk that meets a value the build does not carry raises `UnsupportedTheory` after creating `run_dir`."""
    chain = recipe.chain
    solution, theorem = recipe.solution_module, recipe.solution_declaration
    if isinstance(up, Upstream):
        published.pinned(up)
        base = targets.oracle(oracle)
    else:
        if run_dir.resolve().is_relative_to(up.host_dir.resolve()):
            raise ValueError(f"{run_dir}: output must be outside the project")
        base = targets.oracle(oracle, upstream=up.name)
        # An earlier run's records do not establish that it used this build.
        reuse = None
    bindings.select_claims(base, claims)
    if base.upstream != up.name:
        raise ValueError(f"{oracle} is not a reference of {up.name}")
    rows = list(selected) if selected is not None else edits_of(recipe, which)
    if control is not None:
        rows.extend(control_edits(control, recipe.name))
    validate_edit_ids(rows)
    run_dir.mkdir(parents=True, exist_ok=False)
    if info is not None:
        runinfo.write(run_dir, info)
    (run_dir / "edits").mkdir()
    lean = Lean(up, run_dir / "cache")
    proof = ProofCheck(lean, up, solution, chain, run_dir, lean_options, jobs=proof_jobs)
    against: Against = "recompiled-modules"
    local_binding = None if isinstance(up, Upstream) else (up.name, solution, theorem)
    if not reads_mutant(base.imports, [m.removesuffix(".lean").replace("/", ".")
                                      for m in (*proof.chain, *proof.files)],
                        solution):
        against = "solution"
        base.imports = against_solution(base.imports, _challenge_modules(up, solution, theorem, declaration), solution)
    # A project run reads the original theorems from the project's build. A run against a pinned Stage 0
    # upstream reads them from the upstream's build when it has one for every module of Γ, and otherwise
    # from the identity row's unedited build (#231).
    members: list[str] | None = None
    if theory != "module":
        if local_binding is None:
            raise ValueError(f"the {theory} theory needs a project run")
        members = select_members(lean, theory, theorem, solution, run_dir)
    baseline: exact_gamma.Snapshot | None = None
    if local_binding is not None or upstream_built(proof):
        baseline = original_gamma(lean, gamma_modules(proof), theorem, run_dir, members=members or ())
        if members is not None:
            proof.compiler = retain_compiler(lean, baseline, gamma_modules(proof))
    return _run_rows(oracle if oracle_record is None else oracle_record, base, run_dir, budget, lean,
                     recipe.name, theorem, against,
                     [(e, proof, None) for e in rows], batch_size=batch_size, jobs=jobs, seed=seed, reuse=reuse,
                     binding=local_binding, baseline=baseline, gate=local_binding is not None,
                     identity_snapshot=baseline is None,
                     solution_support=solution if local_binding else None,
                     heartbeats=heartbeats, random_arm=random_arm, strong_steps=strong_steps,
                     recipe_path=str(recipe.path.resolve()) if local_binding is not None else None, info=info,
                     agents=agents, permitted_axioms=permitted_axioms, theory=theory, members=members)


def _challenge_modules(up: Package, solution: str, theorem: str,
                       declaration: published.Declaration | None) -> tuple[str, ...]:
    if declaration is None:
        if not isinstance(up, Upstream):
            raise ValueError(f"{up.name}: expected the classified declaration for {solution}:{theorem}")
        declaration = published.declaration_for(up, solution, theorem)
    if (declaration.upstream, declaration.solution_module, declaration.theorem) != (up.name, solution, theorem):
        raise ValueError(f"{up.name}: declaration does not match {solution}:{theorem}")
    return declaration.challenge_modules


def run_published(ref: bindings.Reference, up: Package, run_dir: Path, budget: loop.Budget, *,
                  declaration: published.Declaration | None = None,
                  statement_claims: Collection[str], batch_size: int = 40, jobs: int = 1, seed: int = 0,
                  info: runinfo.RunInfo | None = None, proof_jobs: int = 1,
                  heartbeats: int = loop.DEFAULT_HEARTBEATS, random_arm: bool = True,
                  strong_steps: bool = False, agents: SurvivorAgents | None = None,
                  permitted_axioms: Collection[str] = ALLOWED, theory: Theory = "module",
                  planner: bool = False, supplied: Sequence[guard_plan.Supplied] = ()
                  ) -> published_guards.Screening:
    """Try reachable guarded edits without a Stage 0 sample, on the binding's selected statement readings; `theory`
    as for `run`. With `planner`, the points of each frozen reading's difference from the theorem (guard_plan,
    `plan/plan.json`) are guard values tried first, and they come first in every edit's search. `supplied` is what
    a user gives the planner for some readings; a supplied guard confines their points to it."""
    if not isinstance(up, Upstream) and run_dir.resolve().is_relative_to(up.host_dir.resolve()):
        raise ValueError(f"{run_dir}: output must be outside the project")
    run_dir.mkdir(parents=True, exist_ok=False)
    if info is not None:
        runinfo.write(run_dir, info)
    if not statement_claims:
        return published_guards.Screening(status="no-statement-reading", detail="no selected statement claim").save(run_dir)

    if isinstance(up, Upstream):
        published.pinned(up)
    solution = ref.solution_module
    base = targets.oracle(ref.oracle, upstream=None if isinstance(up, Upstream) else up.name)
    bindings.select_claims(base, ref.claims)
    if base.upstream != up.name or ref.upstream != up.name:
        raise ValueError(f"{ref.oracle} is not a reference of {up.name}")
    lean = Lean(up, run_dir / "cache")
    if not lean.build_current(run_dir / "preflight", solution):
        return published_guards.Screening(status="no-current-build",
                                          detail=f"build {solution} at the pinned revision first").save(run_dir)
    # Lake's build directory, or the supplemental build of the modules Refuto compiled (--compile-stale).
    if package_artifact(lean, solution) is None:
        return published_guards.Screening(status="unsupported-release-layout",
            detail=f"the current Lake build for {solution} does not use the supported artifact directory").save(run_dir)
    graph = import_closures(read_imports(lean, run_dir / "closure", solution))
    modules = graph.get(solution)
    if not modules:
        return published_guards.Screening(status="unsupported-release-layout",
            detail=f"the resolved artifact for {solution} is outside the pinned build directory").save(run_dir)
    source_roots = lean.source_roots(run_dir / "preflight")
    sources, unsupported = published_guards.source_files(up.host_dir, source_roots, modules)
    if unsupported:
        return published_guards.Screening(status="unsupported-release-layout",
            detail=f"cannot verify the Lake source paths for {', '.join(unsupported)}").save(run_dir)
    base.imports = against_solution(base.imports, _challenge_modules(up, solution, ref.theorem, declaration), solution)
    extra = [m for m in base.imports if m not in graph and
             (any((root / f"{m.replace('.', '/')}.lean").is_file() for root in source_roots) or
              package_artifact(lean, m) is not None)]
    if extra:
        return published_guards.Screening(status="unsupported-reference-imports",
                                          detail=f"outside the solution's import closure: {', '.join(extra)}").save(run_dir)
    statement_of = {t.id: ref.theorem for t in base.targets if targets.claim_name(base, t) in statement_claims}
    if len(statement_of) != len(statement_claims):
        raise ValueError(f"{ref.key()}: statement claims do not match the reference")
    frozen = frozen_readings.freeze(base, statement_of.keys(), ref.theorem, lean, run_dir / "frozen")
    plan = guard_plan.plan(frozen.select(), lean, run_dir / "plan", ref.theorem, supplied=list(supplied)) \
        if planner else None
    if planner:
        # Supplied abstractions over a new symbol: recorded apart, not counted as separations (checks/abstraction.py).
        abstraction.run_supplied(frozen.select(), lean, run_dir / "abstraction", ref.theorem, list(supplied), budget,
                                 plan=plan, seed=seed)
    screened = published_guards.discover(frozen.select(), lean, run_dir / "discovery", ref.theorem, modules, sources,
                                         guard_generators.GENERATORS,
                                         guard_plan.planned_values(plan) if plan is not None else None,
                                         guard_plan.supplied_guards(plan), theory=theory)
    if screened.status != "eligible":
        return screened.save(run_dir)
    changed = {a.module for a in screened.attempts}
    affected = sorted(m for m in modules if changed.intersection(graph[m]))
    options: dict[str, tuple[str, ...]] = {}
    for module in affected:
        configured = published_guards.module_options(up.host_dir, module)
        if configured is None:
            return screened.model_copy(update={"status": "unsupported-release-layout",
                "detail": f"cannot reproduce Lake options or plugin setup for {module}"}).save(run_dir)
        options[module.replace(".", "/") + ".lean"] = configured
    screened.save(run_dir)
    source_paths = {module.replace(".", "/") + ".lean": path for module, path in sources.items()}
    (run_dir / published_guards.LAYOUT_FILE).write_text(published_guards.Layout(
        source_files=source_paths, lean_options=options).model_dump_json(indent=2) + "\n")

    (run_dir / "edits").mkdir()
    checks: dict[str, ProofCheck] = {}
    rows: list[tuple[Edit, ProofCheck, dict[str, published_guards.Reach] | None]] = []
    for item in screened.attempts:
        if item.file not in checks:
            job = run_dir / "chains" / relative_file(item.file)
            job.mkdir(parents=True)
            checks[item.file] = ProofCheck(lean, up, solution, [item.module.replace(".", "/") + ".lean"],
                                           job, (), jobs=proof_jobs, graph=graph, sources=source_paths,
                                           module_options=options)
        rows.append((item.edit(), checks[item.file], item.readings))
    rows.insert(0, (Edit("identity", "identity", "-", ""), rows[0][1], {}))
    modules = list(dict.fromkeys(m for proof in checks.values() for m in gamma_modules(proof)))
    members = select_members(lean, theory, ref.theorem, solution, run_dir) if theory != "module" else None
    baseline = original_gamma(lean, modules, ref.theorem, run_dir, members=members or ())
    if members is not None:
        for check in checks.values():
            check.compiler = retain_compiler(lean, baseline, gamma_modules(check))
    _run_rows(ref.oracle, base, run_dir, budget, lean, f"published:{':'.join(ref.key())}", ref.theorem,
              "solution", rows, batch_size=batch_size, jobs=jobs, seed=seed, binding=ref.key(), baseline=baseline,
              gate=True, frozen=frozen, heartbeats=heartbeats, random_arm=random_arm, strong_steps=strong_steps, info=info,
              agents=agents, permitted_axioms=permitted_axioms, theory=theory, members=members, plan=plan)
    return screened


def _write_gamma(path: Path, theorems: list[tuple[str, str]]) -> None:
    path.write_text("".join(f"{m}\t{t}\n" for m, t in theorems))


def _run_rows(oracle: Path, base: targets.TargetSet, run_dir: Path, budget: loop.Budget, lean: Lean,
              sample: str, declaration: str, against: Against,
              rows: list[tuple[Edit, ProofCheck, dict[str, published_guards.Reach] | None]], *,
              batch_size: int, jobs: int, seed: int, heartbeats: int, random_arm: bool, strong_steps: bool,
              info: runinfo.RunInfo | None = None,
              reuse: Path | None = None,
              binding: tuple[str, str, str] | None = None, baseline: exact_gamma.Snapshot | None = None,
              gate: bool = False, identity_snapshot: bool = False,
              solution_support: str | None = None,
              recipe_path: str | None = None,
              frozen: frozen_readings.FrozenReference | None = None,
              agents: SurvivorAgents | None = None,
              permitted_axioms: Collection[str] = ALLOWED, theory: Theory = "module",
              members: list[str] | None = None,
              plan: guard_plan.PlanOutput | None = None) -> tuple[SeparationReport, int]:
    """Run each row. `baseline` holds the original theorems Γ is compared with. With `gate` (a project or a
    published run) they also gate each edit's status, a missing original being `support-missing`, and the
    overlay is prepared before the chain compiles. Without it (a run against a pinned Stage 0 upstream) the
    comparison is evidence only and changes no status. With `identity_snapshot` the baseline is read from
    the identity row's build, which must come first. Under `main` and `interface`, `members` are the originals Γ
    keeps, and each row's ProofCheck builds with a `retain.RetainCompiler`."""
    allowed_gamma = set(permitted_axioms)
    if "sorryAx" in allowed_gamma:
        raise ValueError("sorryAx cannot be a permitted separation axiom")
    if gate and baseline is None:
        raise ValueError("a gating run needs the original theorems")
    if (members is None) != (theory == "module") or (members is not None and not gate):
        raise ValueError(f"the {theory} theory needs its members and a gating run")
    if identity_snapshot and (baseline is not None or rows[0][0].id != "identity"):
        raise ValueError("an identity snapshot needs the identity row first and no baseline")
    records: list[EditRecord] = []
    earlier: dict[str, dict[str, str]] = {}
    reference = gamma_reference(base)
    # What the reference's claims reach in the original build, read at the identity row once its search has shown
    # the reference elaborates there; without it no reference check runs, and no model is verified.
    reference_baseline: exact_gamma.ReferenceSnapshot | None = None
    original = {(o.module, o.name) for o in baseline.theorems} if gate and baseline is not None else None
    identity_reproduced = True  # the identity build gives every original theorem unchanged
    excluded: frozenset[str] = frozenset()  # the targets the identity row refuted, left out of later edits
    up = lean.up
    for e, proof, readings in rows:
        chain, lean_options = proof.chain, proof.options
        first = chain[0]
        mdir = run_dir / "edits" / e.id
        src, overlay = mdir / "src", mdir / "overlay"
        for f in dict.fromkeys([*chain, *proof.files]):
            original_source = package_source(up, proof.source(f))
            destination = src / relative_file(f)
            destination.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(original_source, destination)
        status: EditStatus | None = None
        detail = ""
        if e.prog:
            sed(e.prog, src / first)
            if (src / first).read_bytes() == package_source(up, proof.source(first)).read_bytes():
                status, detail = "invalid", "the edit leaves the file unchanged"
        if status is None:
            same = duplicate_of((src / first).read_bytes(), earlier.setdefault(first, {}), e.id)
            if same is not None:
                status, detail = "duplicate", f"={same}"
        before = reusable(reuse, e, lean_options) if status is None else None
        reused: str | None = None
        proved: str | None = None
        if before is not None and before.status in ("broken", "support-broken"):
            status, detail, reused = before.status, before.detail, str(reuse)
        elif before is not None and before.status == "compiled" and before.proof is not None:
            proved, reused = before.proof, str(reuse)
            if proved == "yes" and reuse is not None:
                overlay = reuse / "edits" / e.id / "overlay"
        compiled_status: CompileStatus | None = None
        compile_start: float | None = None
        if status is None and reused is None:
            compile_start = time.monotonic()
            if gate:
                proof.prepare(overlay)
            for f in chain:
                if not proof.compile(src, f, overlay, mdir):
                    status, detail = ("broken" if f == first else "support-broken"), f
                    break
        gamma: Gamma | None = None
        exact: exact_gamma.ExactGamma | None = None
        comparison: exact_gamma.Comparison | None = None
        if status is None and proved is None:
            proved = proof.check(e, src, overlay, mdir)
        compile_seconds = time.monotonic() - compile_start if compile_start is not None else None
        builder = proof.compiler if isinstance(proof.compiler, retain.RetainCompiler) else None
        if builder is not None and (stalled := builder.incomplete(mdir)) is not None:
            # Not a rejected edit: the build reached no outcome on this file.
            status, detail = "build-incomplete", f"{stalled.file}: {stalled.status}"
        if status in ("invalid", "duplicate", "broken", "support-broken"):
            compiled_status = status
        elif status is None:
            compiled_status = "compiled"
        if compiled_status is not None and reused is None:
            (mdir / COMPILED_FILE).write_text(CompileRecord(
                id=e.id, sed=e.prog, lean_options=list(lean_options), status=compiled_status, detail=detail,
                proof=proved).model_dump_json(indent=2) + "\n")
        if status is None:
            if proved == "n/a":
                status, detail = "not-checkable", "the edited line is not unique in the solution's copy"
            elif proved != "yes":
                status, detail = "not-surviving", (proved or "").removeprefix("no:")
        if status is None:
            modules = gamma_modules(proof)
            if identity_snapshot and e.id == "identity":
                # The upstream has no build of the solution: read the originals from the unedited build. The
                # identity comparison below then checks the two queries agree, not the snapshot's source.
                baseline = original_gamma(lean, modules, declaration, run_dir, overlay)
            comparison, theorems = edit_gamma(lean, modules, baseline, members, overlay, mdir / "gamma")
            axioms = comparison.axioms
            _write_gamma(mdir / "gamma.tsv", theorems)
            if baseline is not None:
                exact = exact_gamma.ExactGamma(baseline=exact_gamma.BASELINE, modules=modules, rows=comparison.rows,
                                               axioms=axioms, strict=exact_gamma.strict(comparison.rows, axioms),
                                               model=comparison.model)
                (mdir / exact_gamma.RECORD).write_text(exact.model_dump_json(indent=2) + "\n")
            gamma = Gamma(modules=modules, theorems=len(theorems), axioms=axioms,
                          listing=f"edits/{e.id}/gamma.tsv",
                          exact=f"edits/{e.id}/{exact_gamma.RECORD}" if exact is not None else None,
                          strict=exact.strict if exact is not None else None,
                          model=exact.single_symbol if exact is not None else None)
            if e.id == "identity" and exact is not None and not exact.matches_all():
                identity_reproduced = False
                detail = "the identity build does not reproduce the original theorems: " + ", ".join(
                    f"{r.name} {r.status}" for r in exact.rows if r.status != "unchanged")
            bad = sorted(set(axioms) - allowed_gamma)
            if bad:
                status, detail = "non-standard-axioms", " ".join(bad)
            if status is None and original is not None and members is not None:
                present = {t for _, t in theorems}
                if absent := [m for m in members if m not in present]:
                    status, detail = "support-missing", ", ".join(absent)
            elif status is None and original is not None:
                missing = {p for p in original if p[0] in modules} - set(theorems)
                if solution_support is None and not any(t == declaration for _, t in theorems):
                    status, detail = "support-missing", declaration
                elif missing:
                    status, detail = "support-missing", ", ".join(t for _, t in sorted(missing))
            if status is None and solution_support is not None:
                support = subjects.query_axioms(lean, mdir / "support", solution_support, [declaration],
                                                overlay=overlay, allow_ineligible=True)[declaration]
                if support is None:
                    status, detail = "support-missing", declaration
                elif unsupported := sorted(set(support) - allowed_gamma):
                    status, detail = "non-standard-axioms", " ".join(unsupported)
        searched: list[str] = []
        found: list[Found] = []
        summary: loop.Summary | None = None
        arms: list[SeparationArm] = []
        if status is None:
            ts = (frozen.select(readings or None) if frozen is not None
                  else replace(base, targets=base.targets.copy(), blocks=base.blocks.copy()))
        if status is None and agents is not None:
            status, searched, found, arms = _agent_search(ts, lean, overlay, mdir, declaration, readings, agents,
                                                          excluded)
        elif status is None:
            status, searched, found, summary = _search(ts, lean, overlay, mdir, declaration, budget,
                                                      batch_size=batch_size, jobs=jobs, seed=seed, guard=e.guard,
                                                      readings=readings, identity=e.id == "identity",
                                                      heartbeats=heartbeats, random_arm=random_arm,
                                                      strong_steps=strong_steps, info=info, plan=plan,
                                                      excluded=excluded)
            if status == "search-incomplete":
                detail = ("no agent session ran to an end" if arms
                          else "at least one required reading did not reach a verdict")
        if status == "control-refuted":
            detail = "the identity row refuted every target of this edit"
        # The reference's model check, once the search has shown that the claims it searched elaborate here.
        if (status in ("survivor", "search-incomplete") and gamma is not None and exact is not None
                and exact.model is not None and comparison is not None and baseline is not None):
            if e.id == "identity" and reference_baseline is None:
                reference_baseline = original_reference(lean, reference, recompiled_modules([r[1] for r in rows]),
                                                        run_dir, overlay)
            if reference_baseline is not None:
                # Reading the shapes (`_read_readings`) elaborates every claim of the reference at the edit; a search
                # of given or frozen readings (a published run) never elaborates the reference's own text.
                exact = exact.model_copy(update={"reference": exact_gamma.reference_check(
                    lean, reference, baseline, comparison, reference_baseline, overlay, mdir / "gamma-reference",
                    elaborated=frozen is None and readings is None)})
                (mdir / exact_gamma.RECORD).write_text(exact.model_dump_json(indent=2) + "\n")
                gamma = gamma.model_copy(update={"model": exact.single_symbol})
        records.append(EditRecord(id=e.id, source=e.source, sed=e.prog, status=status, detail=detail, gamma=gamma,
                                  searched=searched, separations=found, summary=summary, declaration=e.declaration,
                                  search_targets=[b.target for b in loop.Bounds.model_validate_json(
                                      (mdir / "fuzz" / loop.BOUNDS).read_bytes()).targets]
                                  if summary is not None and not isinstance(up, Upstream)
                                  else searched if arms else None,
                                  search_config=runinfo.load(mdir / "fuzz").config
                                  if summary is not None and info is not None and not isinstance(up, Upstream) else None,
                                  guard=e.guard, reused=reused, file=proof.source(first) if binding else None,
                                  compile_seconds=compile_seconds if binding else None,
                                  judged=e.judged if e.source == "hand" and not isinstance(up, Upstream) else None,
                                  agents=arms, builds=builder.builds.get(mdir, []) if builder is not None else None))
        (mdir / "record.json").write_text(records[-1].model_dump_json(indent=2) + "\n")
        if binding is not None and e.id == "identity":
            if stops_edits(records[-1], identity_reproduced):
                break  # A failed original control cannot support an edited separation.
            # A target refuted at the original definitions has no edited separation; the others go on.
            excluded = refuted_at_identity(records[-1])
    identity = records[0]
    controls = controls_of(identity)
    if controls is None:
        raise ValueError("an agent arm of the identity row records no outcomes")
    clean = (not stops_edits(identity, identity_reproduced)
             and all(status == "clear" for status in controls.values()))
    rest = records[1:]
    compiled = [r for r in rest if r.status not in ("invalid", "duplicate", "broken", "support-broken")]
    survivors = [r for r in rest if r.status == "survivor"]
    report = SeparationReport(
        sample=sample, oracle=str(oracle), declaration=declaration, mode=rows[0][1].mode, against=against,
        identity_clean=clean, controls=controls,
        counts=Counts(edits=len(rest), compiled=len(compiled), survivors=len(survivors),
                      # A separation counts only where the identity control of its own reading is clear.
                      with_separation=sum(any(control_of(controls, hit.claim) == "clear" for hit in r.separations)
                                          for r in survivors),
                      informative=sum(informative(r) for r in survivors if r.separations),
                      strict=None if baseline is None else sum(bool(r.gamma and r.gamma.strict) for r in survivors),
                      model=None if baseline is None or baseline.definitions is None
                      else sum(bool(r.gamma and r.gamma.model) for r in survivors)),
        records=records, binding=binding, recipe_path=recipe_path, theory=theory, members=members,
        control_gate="target")
    (run_dir / "separation.json").write_text(report.model_dump_json(indent=2) + "\n")
    return report, 0 if clean else 2
