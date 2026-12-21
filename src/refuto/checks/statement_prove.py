"""Step 3, statement, prove direction: try to prove the reading of a statement claim from the published proof.

A whole-statement claim states `(type_of% @Decl) ↔ R`. The search tries to
refute `R`. This module tries the other direction: a fixed tactic chain that
may use `Decl` tries to prove `R` itself,

    theorem Claim.proved : reading_of% (@Claim) (@Decl) := by first | … | fail

A conjunct claim states `C ↔ R`, where `C` is one conjunct of `Decl`'s
statement (dispatch.Conjunct). The chain is the same, with the projection of
`Decl` that proves `C`, such as `(@Decl).2.2.1`, in place of `@Decl`: it may
use the proved clause the claim compares, and no other.

The reference files import a published challenge module, where `Decl` is
closed by `sorry`. A proof from it would report `sorryAx`. So the file imports
the binding's solution module in place of its challenge modules: the solution
declares the same names, and there `Decl` is proved. The solution is loaded
from the release's prepared build (`.lake/build` of the pinned checkout); it
is not rebuilt from source. Before any claim runs, Lake checks, building
nothing, that the build output of every release-local module the files import
is current for the checkout (`Lean.build_current`); the answers are in the
report. A claim whose solution module, or another release-local import, has
no build output, or output that is not current, is `not-tried`.

Outcomes, per claim:
  proved        Lean proved `R` with the standard axioms and the kernel has
                it. `uses_theorem` says whether the proof refers to `Decl`
                (Uses.lean); a proof that does not proves `R` outright. For a
                conjunct claim the chain reaches `Decl` only through the
                projection, so `true` says that the proof uses the proved
                conjunct.
  not-proved    the chain ran and every step failed
  undetermined  no verdict: the reading did not elaborate against the
                solution, Lean stopped, or the report was not a single one
  not-tried     the solution module, or another release-local import, has
                no build output, or output that Lake does not find current

A proof of `R` shows that the transcribed claim is a theorem over the release's
definitions. It does not show that `R` and the published statement say the
same thing (docs/theory.md).

Each claim whose build allows it is a goal. A `Prover` attempts it: the fixed
chain (`FixedChain`) or an agent-mode audit's arms (`Arms`). `classify`, a pure
function of the claim and the attempt, gives its record.
"""
from __future__ import annotations

import hashlib
import json
from concurrent.futures import ThreadPoolExecutor
from collections import defaultdict
from collections.abc import Collection, Iterable, Mapping, Sequence
from pathlib import Path
from typing import Literal, Protocol

from pydantic import BaseModel, ConfigDict, Field

from ..kernel import targets
from ..release import bindings, published
from ..release.published import Declaration, Inventory
from . import dispatch
from ..kernel.axioms import KERNEL_REPORT, Status, kernel_query, verdict
from ..kernel.lean import Lean, Package, load_upstream, reached
from ..kernel.proof import GoalAgents, HostGoal, ProofJob
from ..kernel.project import Project, project_imports
from ..kernel.render import STEP


USES = Path(__file__).with_name("Uses.lean")
ENTAILMENT = Path(__file__).with_name("Entailment.lean")
PROVED_SUFFIX: str = ".proved"
USES_TAG: str = "refuto.uses"
NOT_PROVED: str = 'fail "refuto: not proved"'
HEARTBEATS: int = 100000  # budget of one tactic step, in the unit of `maxHeartbeats`
TIMEOUT: float = 900  # seconds for one claim's file
PROJECTED_EVIDENCE: str = "Refuto.Checker.designated"
# Pinned releases use both. Project runs select the compiled modules during planning.
OPTIONAL_TACTICS: dict[str, str] = {"Mathlib.Tactic.Tauto": "tauto", "Aesop": "aesop"}
TACTIC_IMPORTS: tuple[str, ...] = tuple(OPTIONAL_TACTICS)

type ProofOutcome = Literal["proved", "not-proved", "undetermined", "not-tried"]
type BindingKey = tuple[str, str, str]


def steps(decl: str, conjunct: dispatch.Conjunct | None = None, *,
          tactic_imports: tuple[str, ...] = TACTIC_IMPORTS) -> list[str]:
    """The fixed chain, cheapest first. Each step may use the published declaration, or for a
    conjunct claim the projection of it that proves the conjunct."""
    term = f"@{decl}" if conjunct is None else conjunct.proof(decl)
    lemma = decl if conjunct is None else term
    return [
        f"exact {term}",
        f"(intros; apply {term} <;> assumption)",
        f"(simpa using {term})",
        f"(intros; simpa using {term})",
        f"(simp [{lemma}])",
        f"(intros; simp_all [{lemma}])",
        f"(have h := {term}; intros; simp_all)",
        *[f"(have h := {term}; {tactic})" for tactic in optional_tactics(tactic_imports)],
    ]


def optional_tactics(imports: tuple[str, ...]) -> list[str]:
    return [tactic for module, tactic in OPTIONAL_TACTICS.items() if module in imports]


def entailment_steps(tactic_imports: tuple[str, ...] = TACTIC_IMPORTS) -> list[str]:
    """The fixed chain for `S → R` when `Decl` uses foreign axioms and its proof term may not be cited."""
    return [
        "(intro refuto_h; exact refuto_h)",
        "(intro refuto_h; intros; apply refuto_h <;> assumption)",
        "(intro refuto_h; simpa using refuto_h)",
        "(intro refuto_h; intros; simpa using refuto_h)",
        "(intro refuto_h; simp [refuto_h])",
        "(intro refuto_h; intros; simp_all)",
        *[f"(intro refuto_h; {tactic})" for tactic in optional_tactics(tactic_imports)],
    ]


class _Record(BaseModel):
    model_config = ConfigDict(extra="forbid", frozen=True)


class Job(_Record):
    """One statement claim and the binding whose solution should prove its reading."""

    oracle: str  # as the manifest names it
    path: Path  # the resolved reference file
    claim: str
    upstream: str
    solution_module: str
    theorem: str
    challenge_modules: tuple[str, ...]
    tactic_imports: tuple[str, ...] = TACTIC_IMPORTS
    conjunct: dispatch.Conjunct | None = None  # for a conjunct claim: the conjunct of `theorem` it compares
    # Other published challenge modules the reference imports, each with the solution module that replaces it.
    other_challenges: tuple[tuple[str, str], ...] = ()
    # Foreign axioms of a referenced unproved target: prove `S → R` without citing `theorem`'s proof term.
    foreign_axioms: tuple[str, ...] = Field(default=(), exclude_if=lambda axioms: not axioms)
    universes: int = Field(default=0, ge=0, exclude_if=lambda n: n == 0)

    def imports(self, ts: targets.TargetSet) -> list[str]:
        return imports_with_solution(ts.imports, self.challenge_modules, self.solution_module,
                                     dict(self.other_challenges), tactic_imports=self.tactic_imports)


class ProvedRecord(_Record):
    oracle: str
    claim: str
    upstream: str
    solution_module: str
    theorem: str
    outcome: ProofOutcome
    detail: str
    uses_theorem: bool | None  # set only for `proved`
    certificate: str | None  # the Lean file, relative to the run directory; set only for `proved`
    seconds: float | None
    conjunct: dispatch.Conjunct | None = None  # for a conjunct claim; records before #80 have no such field
    by: str | None = Field(default=None, exclude_if=lambda value: value is None)  # the agent arm that proved it


class BuildCheck(_Record):
    """Whether `lake build --no-build` found a release-local module's build output current for the checkout."""

    upstream: str
    module: str
    current: bool
    log: str  # relative to the run directory


class ProvedReport(_Record):
    manifest: str
    shapes: str
    shapes_sha256: str
    # None in a report written before the build check: such a run did not check its build output.
    release_commits: dict[str, str] | None = None  # the pinned commit of each checkout a claim ran against
    build_checks: list[BuildCheck] | None = None  # one per release-local module with build output a claim imports
    claims: int
    counts: dict[ProofOutcome, int]
    proved_without_theorem: int
    records: list[ProvedRecord]


def imports_with_solution(imports: list[str], challenges: tuple[str, ...], solution: str,
                          others: Mapping[str, str] | None = None, *,
                          tactic_imports: tuple[str, ...] = TACTIC_IMPORTS) -> list[str]:
    """The reference's imports with the binding's challenge modules replaced by its solution module,
    and each other challenge module in `others` by the solution module given for it.

    A reference may import a second challenge module of the release. Kept beside the solution, it
    can declare again a name the solution already imports, and the file stops at its imports."""
    if not set(imports) & set(challenges):
        raise ValueError(f"the reference imports none of the challenges {challenges}")
    replace = others or {}
    kept = [replace.get(module, module) for module in imports if module not in challenges]
    return list(dict.fromkeys([*tactic_imports, solution, *kept]))


def solutions_of(declarations: Iterable[Declaration], upstream: str) -> dict[str, str]:
    """Each published challenge module of the release with the one solution module published against it.

    A challenge module that more than one solution module answers is left out, and stays an import."""
    found: defaultdict[str, set[str]] = defaultdict(set)
    for d in declarations:
        if d.upstream == upstream:
            for challenge in d.challenge_modules:
                found[challenge].add(d.solution_module)
    return {challenge: next(iter(solutions)) for challenge, solutions in found.items() if len(solutions) == 1}


def other_challenges(imports: list[str], own: tuple[str, ...], solutions: Mapping[str, str]
                     ) -> tuple[tuple[str, str], ...]:
    """The challenge modules the reference imports besides the binding's own, with their solution modules."""
    return tuple((module, solutions[module]) for module in imports if module not in own and module in solutions)


def namespace(ts: targets.TargetSet, claim: str) -> str:
    by_name = {targets.claim_name(ts, t): t for t in ts.targets}
    if claim not in by_name:
        raise ValueError(f"{ts.name}: no claim {claim}")
    return by_name[claim].const.removesuffix(f".{claim}")


def theorem_name(ts: targets.TargetSet, claim: str) -> str:
    return f"{namespace(ts, claim)}.{claim}{PROVED_SUFFIX}"


def preamble(ts: targets.TargetSet, job: Job, reading: str | None = None) -> str:
    """The file up to the attempt: imports with the solution, the helpers, and the reference itself.

    `reading` is the text of Reading.lean, the current one unless given (an archived certificate
    inlines the one it was written with, archived.READINGS)."""
    imports = "".join(f"import {m}\n" for m in ["Lean", *job.imports(ts)])
    reading_text = targets.READING.read_text() if reading is None else reading
    parts = ([reading_text, ENTAILMENT.read_text(), STEP.read_text()] if job.foreign_axioms
             else [reading_text, STEP.read_text(), USES.read_text()])
    helpers = "\n".join(parts)
    return f"{imports}\n{helpers}\n{ts.blocks[ts.name]}\n"


def _reading_type(job: Job, applied: str = "") -> str:
    macro = "entailment_of%" if job.foreign_axioms else "reading_of%"
    return f"{macro} (@{job.claim}{applied}) (@{job.theorem})"


def proof_job(ts: targets.TargetSet, job: Job, *, unfold: tuple[str, ...] = (),
              forbidden_modules: tuple[str, ...] = ()) -> ProofJob:
    """A tagged check uses this job's existing reading and published proof context."""
    imports = job.imports(ts)
    levels = [f"refuto_u{n}" for n in range(job.universes)]
    declared = f"\nuniverse {' '.join(levels)}\n" if levels else ""
    applied = f".{{{', '.join(levels)}}}" if levels else ""
    source = preamble(ts, job) + declared
    evidence: str | None = None if job.foreign_axioms else job.theorem
    if not job.foreign_axioms and job.conjunct is not None:
        projection = job.conjunct.proof(job.theorem)
        evidence = PROJECTED_EVIDENCE
        source += f"\ntheorem {evidence} : type_of% ({projection}) := {projection}\n"

    def chain(heartbeats: int) -> list[str]:
        tactics = (entailment_steps(job.tactic_imports) if evidence is None
                   else steps(evidence, tactic_imports=job.tactic_imports))
        return [f"fuzz_step {heartbeats} ({tactic})" for tactic in tactics]

    target = next(t for t in ts.targets if targets.claim_name(ts, t) == job.claim)
    return ProofJob(kind="prove", target=target.id, upstream=job.upstream,
                    imports=tuple(dict.fromkeys(["Lean", *imports])), preamble=source,
                    expected=_reading_type(job, applied), fixed_chain=chain, opens=tuple(ts.opens),
                    namespace=namespace(ts, job.claim), unfold=unfold,
                    forbidden_modules=forbidden_modules, designated_evidence=evidence)


def render(ts: targets.TargetSet, job: Job) -> str:
    """One standalone file: the reference against the solution, the attempt, and its reports."""
    ns = namespace(ts, job.claim)
    name = theorem_name(ts, job.claim)
    tactics = (entailment_steps(job.tactic_imports) if job.foreign_axioms
               else steps(job.theorem, job.conjunct, tactic_imports=job.tactic_imports))
    chain = [f"fuzz_step {HEARTBEATS} ({tactic})" for tactic in tactics]
    alts = "".join(f"    | {alt}\n" for alt in [*chain, NOT_PROVED])
    total = HEARTBEATS * (1 + len(chain))
    opens = f"open {' '.join(ts.opens)} in\n" if ts.opens else ""
    attempt = (f"namespace {ns}\n\n"
               f"set_option maxHeartbeats {total} in\n{opens}"
               f"theorem {job.claim}{PROVED_SUFFIX} : {_reading_type(job)} := by\n"
               f"  first\n{alts}\nend {ns}\n")
    uses = "" if job.foreign_axioms else f"#fuzz_uses {name} {job.theorem}\n"
    return f"{preamble(ts, job)}{attempt}\n#print axioms {name}\n{uses}" + kernel_query([name])


def uses_of(output: str, name: str) -> bool | None:
    found: list[bool] = []
    for line in output.splitlines():
        tag, _, rest = line.partition("\t")
        const, _, value = rest.partition("\t")
        if tag == USES_TAG and const == name and value in ("true", "false"):
            found.append(value == "true")
    return found[0] if len(found) == 1 else None


def release_local(up: Package, imports: list[str]) -> list[str]:
    """The imports that are modules of a registry release itself."""
    return [module for module in imports if (up.host_dir / Path(*module.split("."))).with_suffix(".lean").is_file()]


def unbuilt_imports(up: Package, imports: list[str]) -> list[str]:
    """The imports that are modules of the release itself and have no build output in its workspace."""
    return _unbuilt(up, release_local(up, imports))


def _unbuilt(up: Package, local: list[str]) -> list[str]:
    lib = up.host_dir / ".lake" / "build" / "lib" / "lean"
    return [module for module in local
            if not (lib / Path(*module.split("."))).with_suffix(".olean").is_file()]


def file_imports(job: Job, *, label: str | None = None) -> list[str]:
    """The imports of the claim's file."""
    return job.imports(targets.oracle(job.path, upstream=label))


def _not_tried(job: Job, lean: Lean, out: Path, current: Mapping[str, bool],
               local_artifacts: Mapping[str, bool] | None) -> ProvedRecord | None:
    """The `not-tried` record of a claim whose release-local imports have no current build output, if any."""
    base = dict(oracle=job.oracle, claim=job.claim, upstream=job.upstream,
                solution_module=job.solution_module, theorem=job.theorem, conjunct=job.conjunct)
    label = lean.up.label if isinstance(lean.up, Project) else None
    ts = targets.oracle(job.path, upstream=label)
    imports = job.imports(ts)
    if label is not None:
        if local_artifacts is None:
            local_artifacts = project_imports(lean, out, imports)
        local = [module for module in imports if module in local_artifacts]
        unbuilt = [module for module in local if not local_artifacts[module]]
    else:
        local = release_local(lean.up, imports)
        unbuilt = _unbuilt(lean.up, local)
    if unbuilt:
        return ProvedRecord(**base, outcome="not-tried", detail=f"no build output for {', '.join(unbuilt)}",
                            uses_theorem=None, certificate=None, seconds=None)
    stale = [module for module in local if not current[module]]
    if stale:
        return ProvedRecord(**base, outcome="not-tried",
                            detail=f"build output not current for the checkout: {', '.join(stale)}",
                            uses_theorem=None, certificate=None, seconds=None)
    return None


def goal(job: Job, label: str | None) -> HostGoal:
    """The host goal of one claim: its reading, proved with the published proof in context."""
    return HostGoal.of(proof_job(targets.oracle(job.path, upstream=label), job))


# Who attempted a claim: the fixed chain, or an agent arm.
type ReadingProver = Literal["fixed-chain", "agent"]
# How an attempt ended: the kernel's verdict on the fixed chain's file (`axioms.verdict`, where `refuted` names a
# proof), `stopped` when Lean did not reach the kernel report, or `unproved` when no agent arm proved the claim.
type ReadingStatus = Status | Literal["stopped", "unproved"]
type Numbered = tuple[int, Job]  # a claim with its number: its files go to claims/NNNN


class ReadingAttempt(_Record):
    """One prover's attempt on one claim's reading. For a proof: whether it uses the theorem (`Uses.lean`, the fixed
    chain only), its certificate relative to the run directory, and the arm that proved it."""

    prover: ReadingProver
    status: ReadingStatus
    detail: str
    uses_theorem: bool | None = None
    certificate: str | None = None
    seconds: float | None = None
    by: str | None = None


class Prover(Protocol):
    """Attempts the claims' readings, one attempt per claim in their order, with Lean jobs or sessions under the run
    directory `out`."""

    def prove(self, claims: Sequence[Numbered], out: Path) -> list[ReadingAttempt]: ...


def _outcome(status: ReadingStatus) -> ProofOutcome:
    match status:
        case "refuted":
            return "proved"
        case "not-refuted":
            return "not-proved"
    return "undetermined"


def classify(job: Job, attempt: ReadingAttempt) -> ProvedRecord:
    """The record of a claim the build allowed, from one prover's attempt: `proved` for a kernel-checked proof with
    the standard axioms, `not-proved` when the chain ran and every step failed, and otherwise `undetermined`, since
    no proof is no verdict."""
    outcome = _outcome(attempt.status)
    proved = outcome == "proved"
    return ProvedRecord(oracle=job.oracle, claim=job.claim, upstream=job.upstream, solution_module=job.solution_module,
                        theorem=job.theorem, conjunct=job.conjunct, outcome=outcome, detail=attempt.detail,
                        uses_theorem=attempt.uses_theorem if proved else None,
                        certificate=attempt.certificate if proved else None, seconds=attempt.seconds,
                        by=attempt.by if proved else None)


def chain_attempt(job: Job, lean: Lean, out: Path, relative: str) -> ReadingAttempt:
    """Run the fixed chain on one claim's file in `out`; `relative` is `out` relative to the run directory."""
    label = lean.up.label if isinstance(lean.up, Project) else None
    ts = targets.oracle(job.path, upstream=label)
    name = theorem_name(ts, job.claim)
    res = lean.run(out, render(ts, job), timeout=TIMEOUT)
    seconds = round(res.seconds, 1)
    if not reached(res, f"{KERNEL_REPORT}{name}\t", out / "lean.log"):
        return ReadingAttempt(prover="fixed-chain", status="stopped",
                              detail=f"Lean stopped (exit status {res.returncode})", seconds=seconds)
    status, detail = verdict(res.output, name)
    if status == "refuted":  # the axioms are standard and the kernel has the theorem
        return ReadingAttempt(prover="fixed-chain", status=status, detail=detail,
                              uses_theorem=uses_of(res.output, name), certificate=f"{relative}/Batch.lean",
                              seconds=seconds)
    return ReadingAttempt(prover="fixed-chain", status=status, detail=detail, seconds=seconds)


def attempt(job: Job, lean: Lean, out: Path, relative: str, current: Mapping[str, bool], *,
            local_artifacts: Mapping[str, bool] | None = None) -> ProvedRecord:
    """Run one claim's file in `out`; `relative` is `out` relative to the run directory.

    `current` says, per release-local module with build output, whether Lake found that output current.
    """
    if (skipped := _not_tried(job, lean, out, current, local_artifacts)) is not None:
        return skipped
    return classify(job, chain_attempt(job, lean, out, relative))


class FixedChain:
    """The fixed chain, on each claim's file in claims/NNNN, `jobs` at once, with each upstream's Lean."""

    def __init__(self, leans: Mapping[str, Lean], jobs: int):
        self.leans, self.jobs = leans, jobs

    def prove(self, claims: Sequence[Numbered], out: Path) -> list[ReadingAttempt]:
        def one(numbered: Numbered) -> ReadingAttempt:
            number, job = numbered
            relative = f"claims/{number:04d}"
            return chain_attempt(job, self.leans[job.upstream], out / relative, relative)

        with ThreadPoolExecutor(self.jobs) as pool:
            return list(pool.map(one, claims))


class Arms:
    """An agent-mode audit's arms, on the goals of the claims (`goal`), in the project labelled `label`."""

    def __init__(self, agents: GoalAgents, label: str | None):
        self.agents, self.label = agents, label

    def prove(self, claims: Sequence[Numbered], out: Path) -> list[ReadingAttempt]:
        goals = [goal(job, self.label) for _, job in claims]
        proofs = self.agents(goals, out) if goals else {}
        return [ReadingAttempt(prover="agent", status="refuted", detail=" ".join(found.axioms) or "none",
                               certificate=found.certificate, by=found.by)
                if (found := proofs.get(g.id)) is not None else
                ReadingAttempt(prover="agent", status="unproved", detail="no agent arm proved it")
                for g in goals]


def _records(work: Sequence[Job], leans: Mapping[str, Lean], out: Path, current: Mapping[str, Mapping[str, bool]],
             local_artifacts: Mapping[str, bool] | None, prover: Prover) -> list[ProvedRecord]:
    """Each claim's record: `not-tried` where its build does not allow it, and otherwise what `classify` gives for
    `prover`'s attempt. Each record is also written to claims/NNNN/record.json."""
    gated: list[ProvedRecord | None] = []
    for number, job in enumerate(work, 1):
        directory = out / "claims" / f"{number:04d}"
        directory.mkdir(parents=True, exist_ok=True)
        gated.append(_not_tried(job, leans[job.upstream], directory, current[job.upstream], local_artifacts))
    claims = [(number, job) for number, (job, skipped) in enumerate(zip(work, gated, strict=True), 1)
              if skipped is None]
    attempts = iter(prover.prove(claims, out))
    records: list[ProvedRecord] = []
    for number, (job, skipped) in enumerate(zip(work, gated, strict=True), 1):
        record = skipped if skipped is not None else classify(job, next(attempts))
        (out / "claims" / f"{number:04d}" / "record.json").write_text(record.model_dump_json(indent=2) + "\n")
        records.append(record)
    return records


def _agent_records(work: list[Job], leans: dict[str, Lean], out: Path, current: dict[str, dict[str, bool]],
                   local_artifacts: Mapping[str, bool] | None, agents: GoalAgents,
                   label: str | None) -> list[ProvedRecord]:
    """The arms' proofs of each claim whose imports have current build output; see run_project."""
    return _records(work, leans, out, current, local_artifacts, Arms(agents, label))


def jobs_of(manifest: Path, shapes_file: Path, inventory: Inventory, subset: bool, *,
            label: str | None = None,
            tactic_imports: tuple[str, ...] = TACTIC_IMPORTS,
            foreign_axioms: Mapping[BindingKey, tuple[str, ...]] | None = None) -> list[Job]:
    """Every statement claim the manifest selects, once per (reference file, claim)."""
    references, sources = bindings.read_references(manifest, inventory, subset, label=label)
    published = {(d.upstream, d.solution_module, d.theorem): d for d in inventory.declarations}
    records = [dispatch.OracleRecord.model_validate(row) for row in json.loads(shapes_file.read_text())]
    by_oracle = {record.oracle: record for record in records}
    base = manifest.parent.resolve()
    jobs: dict[tuple[str, ...], Job] = {}
    solutions = {upstream: solutions_of(inventory.declarations, upstream) for upstream in inventory.release_commits}
    for ref in references:
        name = ref.oracle.relative_to(base).as_posix() if ref.oracle.is_relative_to(base) else str(ref.oracle)
        if name not in by_oracle:
            raise ValueError(f"{shapes_file}: no shape record for {name}; run research-shapes again")
        imports = targets.oracle(ref.oracle, text=sources[ref.oracle].decode(), upstream=label).imports
        selected = set(ref.claims) if ref.claims is not None else None
        for claim in by_oracle[name].claims:
            key = (name, claim.claim) if label is None else (name, claim.claim, *ref.key())
            if (claim.shape not in dispatch.STATEMENT_SHAPES or claim.statement_of != ref.theorem
                    or (selected is not None and claim.claim not in selected) or key in jobs):
                continue
            jobs[key] = Job(
                oracle=name, path=ref.oracle, claim=claim.claim, upstream=ref.upstream,
                solution_module=ref.solution_module, theorem=ref.theorem,
                challenge_modules=published[ref.key()].challenge_modules, conjunct=claim.conjunct,
                other_challenges=other_challenges(imports, published[ref.key()].challenge_modules,
                                                  solutions[ref.upstream]),
                foreign_axioms=(foreign_axioms or {}).get(ref.key(), ()),
                universes=claim.universes, tactic_imports=tactic_imports)
    return [jobs[key] for key in sorted(jobs)]


def run(manifest: Path, shapes_file: Path, out: Path, jobs: int, *, subset: bool = False,
        only: tuple[str, ...] = (), bindings_only: tuple[tuple[str, str, str], ...] = ()) -> ProvedReport:
    """Attempt every statement claim (or those of the reference files in `only`, and of the
    bindings (upstream, solution module, theorem) in `bindings_only`)."""
    inventory = published.inventory()
    work = jobs_of(manifest, shapes_file, inventory, subset)
    if only:
        unknown = set(only) - {job.oracle for job in work}
        if unknown:
            raise ValueError(f"no statement claim in {', '.join(sorted(unknown))}")
        work = [job for job in work if job.oracle in only]
    if bindings_only:
        work = [job for job in work if (job.upstream, job.solution_module, job.theorem) in bindings_only]
    out.mkdir(parents=True, exist_ok=False)
    upstreams = sorted({job.upstream for job in work})
    commits = {upstream: published.pinned(load_upstream(upstream)) for upstream in upstreams}
    leans = {upstream: Lean(load_upstream(upstream), out / "cache") for upstream in upstreams}
    return _run_jobs(manifest, shapes_file, out, jobs, work, leans, commits)


def project_jobs(references: Path, shapes: Path, *, label: str, declarations: Sequence[Declaration],
                 only: Collection[BindingKey],
                 tactic_imports: tuple[str, ...] = TACTIC_IMPORTS,
                 foreign_axioms: Mapping[BindingKey, tuple[str, ...]] | None = None) -> list[Job]:
    """The claims `run_project` attempts for the bindings `only`."""
    inventory = Inventory(release_commits={label: ""}, declarations=list(declarations))
    return [job for job in jobs_of(references, shapes, inventory, subset=True, label=label,
                                   foreign_axioms=foreign_axioms, tactic_imports=tactic_imports)
            if (job.upstream, job.solution_module, job.theorem) in only]


def run_project(references: Path, shapes: Path, out: Path, jobs: int, *, project: Project,
                declarations: Sequence[Declaration], only: Collection[BindingKey],
                tactic_imports: tuple[str, ...] = TACTIC_IMPORTS,
                agents: GoalAgents | None = None,
                foreign_axioms: Mapping[BindingKey, tuple[str, ...]] | None = None) -> None:
    """Attempt the requested bindings using one project's existing build; with `agents` (an agent-mode audit)
    the arms try each claim the build allows, and a claim no arm proved is `undetermined`."""
    label = project.label
    commits = {label: ""}
    work = project_jobs(references, shapes, label=label, declarations=declarations, only=only,
                        foreign_axioms=foreign_axioms, tactic_imports=tactic_imports)
    if out.resolve().is_relative_to(project.root.resolve()):
        raise ValueError(f"{out}: output must be outside the project")
    out.mkdir(parents=True, exist_ok=False)
    _run_jobs(references, shapes, out, jobs, work, {label: Lean(project, out / "cache")}, commits, label=label,
              agents=agents)


def _run_jobs(manifest: Path, shapes_file: Path, out: Path, jobs: int, work: list[Job],
              leans: dict[str, Lean], commits: dict[str, str], *, label: str | None = None,
              agents: GoalAgents | None = None) -> ProvedReport:
    if label is not None:
        imports = list(dict.fromkeys(module for job in work for module in file_imports(job, label=label)))
        local_artifacts = project_imports(leans[label], out / "builds", imports) if work else {}
        built = {(label, module) for module, present in local_artifacts.items() if present}
    else:
        local_artifacts = None
        built = set()
        for job in work:
            up = leans[job.upstream].up
            local = release_local(up, file_imports(job))
            unbuilt = set(_unbuilt(up, local))
            built.update((job.upstream, module) for module in local if module not in unbuilt)
    (out / "claims").mkdir()

    def check(key: tuple[str, str]) -> BuildCheck:
        upstream, module = key
        return BuildCheck(upstream=upstream, module=module,
                          current=leans[upstream].build_current(out / "builds", module),
                          log=f"builds/lake-no-build.{module}.log")

    current: dict[str, dict[str, bool]] = {upstream: {} for upstream in leans}
    with ThreadPoolExecutor(jobs) as pool:
        checks = list(pool.map(check, sorted(built)))
    for c in checks:
        current[c.upstream][c.module] = c.current
    prover: Prover = FixedChain(leans, jobs) if agents is None else Arms(agents, label)
    records = _records(work, leans, out, current, local_artifacts, prover)
    outcomes: tuple[ProofOutcome, ...] = ("proved", "not-proved", "undetermined", "not-tried")
    report = ProvedReport(
        manifest=str(manifest), shapes=str(shapes_file),
        shapes_sha256=hashlib.sha256(shapes_file.read_bytes()).hexdigest(), release_commits=commits,
        build_checks=checks, claims=len(records),
        counts={o: sum(r.outcome == o for r in records) for o in outcomes},
        proved_without_theorem=sum(r.outcome == "proved" and r.uses_theorem is False for r in records),
        records=records)
    (out / "proved.json").write_text(report.model_dump_json(indent=2) + "\n")
    return report
