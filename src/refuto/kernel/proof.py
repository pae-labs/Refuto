"""Host-selected proof jobs, an isolated tactic worker, and trusted replay."""
from __future__ import annotations

import hashlib
import json
import signal
import time
from collections.abc import Callable, Sequence
from dataclasses import dataclass
from functools import cached_property
from pathlib import Path
from textwrap import indent
from typing import Annotated, Literal, Protocol, TypedDict

from pydantic import BaseModel, ConfigDict, Field, JsonValue, TypeAdapter, ValidationError, field_validator

from . import render
from .axioms import ALLOWED
from .choice import Choice
from .compat import adapt, prelude
from .lean import LeanInvocationError, LeanResult, Package
from .proof_view import MAX_RESPONSE, ProofLimits, ProofView, clean_detail
from .targets import Binder, Signature, Target, TargetSet

EXPR: Path = Path(__file__).with_name("ProofExpr.lean")
WORKER: Path = Path(__file__).with_name("ProofWorker.lean")
VERIFIER: Path = Path(__file__).with_name("ProofVerify.lean")
STOPPED: frozenset[int] = frozenset({124, *(s for sig in (
    signal.SIGINT, signal.SIGKILL, signal.SIGTERM, signal.SIGXCPU, signal.SIGXFSZ,
) for s in (-sig, 128 + sig))})
type Nonempty = Annotated[str, Field(min_length=1)]
type ProofKind = Literal["refute", "prove", "hypotheses"]
type Accepted = Literal["refuted", "proved"]
type ProofStatus = Accepted | Literal["not-proved", "rejected", "interrupted"]
type ReplayStatus = Accepted | Literal["rejected", "interrupted"]


class _Record(BaseModel):
    model_config = ConfigDict(strict=True, frozen=True, extra="forbid")


class AssignmentKey(_Record):
    """An opaque catalog key, never a Lean term. The catalog validates the layer."""

    binder: Nonempty
    key: Nonempty
    layer: int | None = Field(default=None, ge=0)


class ProofPatch(_Record):
    unfold: tuple[Nonempty, ...] = Field(default=(), max_length=64)
    tactics: str | None = Field(default=None, min_length=1, max_length=16384)

    @field_validator("tactics")
    @classmethod
    def _not_blank(cls, value: str | None) -> str | None:
        if value is not None and not value.strip():
            raise ValueError("a tactic sequence must not be blank")
        return value


class RefuteRequest(_Record):
    kind: Literal["refute"] = "refute"
    target: Nonempty
    assignment: tuple[AssignmentKey, ...] | None = None
    patch: ProofPatch = ProofPatch()


class ProveRequest(_Record):
    kind: Literal["prove"] = "prove"
    target: Nonempty
    patch: ProofPatch = ProofPatch()


class HypothesesRequest(_Record):
    kind: Literal["hypotheses"] = "hypotheses"
    target: Nonempty
    obligation: Nonempty
    patch: ProofPatch = ProofPatch()


type ProofRequest = Annotated[RefuteRequest | ProveRequest | HypothesesRequest, Field(discriminator="kind")]
_REQUEST: TypeAdapter[ProofRequest] = TypeAdapter(ProofRequest)


def parse_request(payload: str | bytes) -> ProofRequest:
    return _REQUEST.validate_json(payload)


class InvalidAssignment(ValueError):
    """The submitted keys do not resolve to a well-typed catalog assignment."""


class AssignmentInterrupted(RuntimeError):
    """A time or resource limit stopped the validation of the submitted keys: no answer about them."""


type Assignment = Sequence[tuple[Binder, Choice]]
type NoteLeanRun = Callable[[LeanResult], None]
type AssignmentResolver = Callable[[tuple[AssignmentKey, ...], NoteLeanRun], Assignment]
type Setup = Callable[[Assignment | None, int, bool], tuple[tuple[str, ...], int]]
type Chain = Callable[[int], Sequence[str]]


@dataclass(frozen=True)
class RefuteInputs:
    signature: Signature
    catalog_context: str
    target_context: str
    resolve: AssignmentResolver | None
    setup: Setup


@dataclass(frozen=True)
class ProofJob:
    """Trusted host input. Build with refute_job or the relevant checks adapter."""

    kind: ProofKind
    target: str
    upstream: str
    imports: tuple[str, ...]
    preamble: str  # Includes imports, helper elaborators and host declaration blocks.
    expected: str  # Lean type of the evidence to check, built from the host template.
    fixed_chain: Chain
    opens: tuple[str, ...] = ()
    namespace: str | None = None
    unfold: tuple[str, ...] = ()
    forbidden_modules: tuple[str, ...] = ()
    designated_evidence: str | None = None
    obligation: str | None = None
    refute: RefuteInputs | None = None


def _key(*parts: JsonValue) -> str:
    data = json.dumps(parts, separators=(",", ":"), ensure_ascii=False, sort_keys=True)
    return hashlib.sha256(data.encode()).hexdigest()


def refute_job(ts: TargetSet, target: Target, signature: Signature, *, catalog_context: str,
               resolve: AssignmentResolver | None = None, forbidden_modules: Sequence[str] = (),
               strong: bool = False) -> ProofJob:
    """Refute the original claim; an assignment supplies only a specialization hint.

    A resolver must return the signature's own binders in order, with catalog
    choices already type-checked without the assumed claim. It raises only
    InvalidAssignment for invalid keys, and AssignmentInterrupted when a limit
    stops the validation; unexpected failures escape the checker.
    A resolver calls the observer once for every actual Lean validation run,
    including Lean rejections; a lookup or cached validation does not call it.
    """
    if target not in ts.targets:
        raise ValueError(f"{target.id}: not a target of {ts.name}")
    imports = tuple(dict.fromkeys(["Lean", *ts.imports]))
    blocks = list(target.blocks)

    def setup(assignment: Assignment | None, heartbeats: int, fixed: bool) -> tuple[tuple[str, ...], int]:
        if not assignment and not fixed:
            return ("intro h",), 0
        proved, prove_steps = render._proved(ts, heartbeats)
        objects, proofs = render._apply(signature, list(assignment or ()), proved, fixed, "h", "h")
        return ("intro h", f"have hc := {objects}", "revert hc"), proofs * prove_steps

    def chain(heartbeats: int) -> list[str]:
        return render._close(ts, signature, heartbeats, strong)

    target_context = _key(target.const, signature.model_dump(mode="json"), list(ts.opens),
                          [ts.blocks[name] for name in blocks])
    return ProofJob(kind="refute", target=target.id, upstream=ts.upstream, imports=imports,
                    preamble=render._head(ts, blocks, render.STEP.read_text()),
                    expected=render.refute_type(target, signature), fixed_chain=chain,
                    opens=tuple(ts.opens), unfold=signature.definitions, forbidden_modules=tuple(forbidden_modules),
                    refute=RefuteInputs(signature, catalog_context, target_context, resolve, setup))


class HostGoal(_Record):
    """A host-built proof job without its fixed chain, to hand to an agent session and rebuild there.

    Its checker has the same `job_key` as the job it was made from: the key covers everything here and
    nothing else. A patch without tactics proves nothing, since the goal carries no chain."""

    kind: Literal["prove", "hypotheses"]
    target: Nonempty
    obligation: Nonempty | None = None
    upstream: Nonempty
    imports: tuple[str, ...]
    preamble: str
    expected: str
    opens: tuple[str, ...] = ()
    namespace: str | None = None
    unfold: tuple[str, ...] = ()
    forbidden_modules: tuple[str, ...] = ()
    designated_evidence: str | None = None

    @property
    def id(self) -> str:
        """The obligation of a hypotheses goal, otherwise the target: unique among one run's goals."""
        return self.obligation or self.target

    @classmethod
    def of(cls, job: ProofJob) -> HostGoal:
        if job.kind == "refute":
            raise ValueError(f"{job.target}: a refute goal carries its target set and signature instead")
        return cls(kind=job.kind, target=job.target, obligation=job.obligation, upstream=job.upstream,
                   imports=job.imports, preamble=job.preamble, expected=job.expected, opens=job.opens,
                   namespace=job.namespace, unfold=job.unfold, forbidden_modules=job.forbidden_modules,
                   designated_evidence=job.designated_evidence)

    def job(self) -> ProofJob:
        return ProofJob(kind=self.kind, target=self.target, obligation=self.obligation, upstream=self.upstream,
                        imports=self.imports, preamble=self.preamble, expected=self.expected,
                        fixed_chain=lambda _heartbeats: [], opens=self.opens, namespace=self.namespace,
                        unfold=self.unfold, forbidden_modules=self.forbidden_modules,
                        designated_evidence=self.designated_evidence)

    def request(self, patch: ProofPatch) -> ProveRequest | HypothesesRequest:
        if self.kind == "prove":
            return ProveRequest(target=self.target, patch=patch)
        assert self.obligation is not None
        return HypothesesRequest(target=self.target, obligation=self.obligation, patch=patch)


class GoalProof(_Record):
    """A goal an agent arm proved: the arm, its certificate (relative to the directory the hook was given) and
    the axioms its fresh replay reported, in `#print axioms` order."""

    by: Nonempty
    certificate: Nonempty
    axioms: tuple[str, ...]


class GoalAgents(Protocol):
    """Run an agent-mode audit's arms, in order, on prove or hypotheses goals, each arm in `out/agent-<name>/`;
    per goal id (`HostGoal.id`), the first arm's replayed proof."""

    def __call__(self, goals: Sequence[HostGoal], out: Path) -> dict[str, GoalProof]: ...


class ProofExpression(_Record):
    """Postfix Lean Expr DAG; Lean decodes and validates each node independently."""

    nodes: tuple[tuple[JsonValue, ...], ...] = Field(min_length=1)


class ProofArtifact(_Record):
    """Portable proof data, scoped to one trusted job and its pinned inputs."""

    format: Literal["refuto.proof.v1"] = "refuto.proof.v1"
    job_key: Nonempty
    proof: ProofExpression


class LeanWork(_Record):
    checks: int = Field(default=0, ge=0)
    seconds: float = Field(default=0, ge=0)


class ProofWork(_Record):
    inputs: LeanWork = LeanWork()  # Preparing and verifying the closed input snapshot.
    validation: LeanWork = LeanWork()  # Lean work of the caller's assignment resolver.
    worker: LeanWork = LeanWork()
    replay: LeanWork = LeanWork()



class ReplayResult(_Record):
    status: ReplayStatus
    detail: str = ""
    axioms: tuple[str, ...] = ()
    uses_designated_evidence: bool | None = None
    work: ProofWork = ProofWork()


class ProofResult(_Record):
    status: ProofStatus
    detail: str = ""
    assignment_key: str | None = None
    attempt_key: str | None = None
    verified_assignment: None = None  # Statement certificates cannot attribute an instance.
    artifact: ProofArtifact | None = None
    axioms: tuple[str, ...] = ()
    uses_designated_evidence: bool | None = None
    work: ProofWork = ProofWork()


class _WorkerResponse(_Record):
    status: Literal["candidate", "not-proved", "rejected", "interrupted"]
    detail: str
    proof: ProofExpression | None = None


class _VerifierResponse(_Record):
    status: Literal["accepted", "rejected", "interrupted"]
    detail: str
    axioms: tuple[str, ...] = ()
    uses_designated_evidence: bool | None = None


@dataclass(frozen=True)
class PreparedProof:
    assignment_key: str | None
    attempt_key: str
    tactics: str
    body: str
    work: ProofWork
    heartbeats: int


class _AttemptMetrics(TypedDict):
    assignment_key: str | None
    attempt_key: str
    work: ProofWork


def _scope(job: ProofJob, source: str) -> str:
    if job.opens:
        source = f"open {' '.join(job.opens)} in\n{source}"
    if job.namespace is not None:
        source = f"namespace {job.namespace}\n{source}\nend {job.namespace}\n"
    return source


REPLAY_ATTEMPTS: int = 3
GOAL_STATEMENT: str = "Refuto.Checker.goal"  # the name `#fuzz_statement` reports for a goal's statement pass


def render_goal_statement(job: ProofJob) -> str:
    """The statement pass of one prove or hypotheses job: `expected` as the type of a declaration Lean never
    checks (its proof is `sorry`), the record of that type as Lean prints it, the project's own definitions it
    uses, and the completion marker."""
    source = _scope(job, f"def _root_.{GOAL_STATEMENT} : {job.expected} := sorry\n")
    return (f"{job.preamble}\n{render.STATEMENT.read_text()}{render.DEFINITIONS.read_text()}\n{source}"
            f"#fuzz_statement _root_.{GOAL_STATEMENT}\n#fuzz_definitions _root_.{GOAL_STATEMENT}\n"
            "#fuzz_statements_end\n")


def _stopped(result: LeanResult) -> bool:
    return result.returncode in STOPPED or "INTERNAL PANIC: out of memory" in result.output


def _responded(result: LeanResult, payload: bytes | None) -> bytes:
    if result.returncode != 0 or payload is None:
        raise LeanInvocationError(f"proof invocation did not report a result ({result.returncode}): {result.output}")
    return payload


class ProofChecker:
    """Bind a host job before accepting a proposal. Each Lean run is a new process."""

    def __init__(self, job: ProofJob, upstream: Package, cache: Path, *, overlay: Path | None = None,
                 limits: ProofLimits = ProofLimits()) -> None:
        if job.upstream != upstream.name:
            raise ValueError("the proof job and Lean upstream do not match")
        self.job = job
        self.upstream = upstream
        self.cache = cache
        self.overlay = None if overlay is None else overlay.resolve()
        self.limits = limits
        self._view: ProofView | None = None

    @cached_property
    def _input_key(self) -> str:
        view, _ = self._open_view()
        forbidden: list[JsonValue] = [name for name in sorted(set(self.job.forbidden_modules))]
        pinned = self.upstream.pin
        package: list[JsonValue] = list(pinned) if pinned is not None else ["project", self.upstream.toolchain]
        return _key("refuto.proof.inputs.v2", self.upstream.name, package,
                    view.identity, list(self.job.imports), forbidden)

    @cached_property
    def job_key(self) -> str:
        j = self.job
        allowed: list[JsonValue] = [name for name in sorted(ALLOWED)]
        return _key("refuto.proof.job.v2", self._input_key, j.kind, j.target, j.obligation, j.preamble, j.expected,
                    j.namespace, list(j.opens), j.designated_evidence, allowed)

    @cached_property
    def goal_key(self) -> str:
        """`job_key` without the theorem and obligation the job names: jobs with one goal key ask for a proof of
        one proposition in one build, so a search for one is a search for the other."""
        j = self.job
        allowed: list[JsonValue] = [name for name in sorted(ALLOWED)]
        return _key("refuto.proof.goal.v1", self._input_key, j.kind, j.preamble, j.expected, j.namespace,
                    list(j.opens), j.designated_evidence, allowed)

    def _open_view(self) -> tuple[ProofView, LeanWork]:
        if self._view is not None:
            return self._view, LeanWork()
        j = self.job
        started = time.monotonic()
        view = ProofView.prepare(self.upstream, self.cache, j.imports, j.forbidden_modules, self.overlay)
        self._view = view
        return view, LeanWork(checks=1, seconds=time.monotonic() - started)

    def prepare(self, request: ProofRequest) -> PreparedProof | ProofResult:
        """Validate the request and compute its identities before a proof attempt runs."""
        j = self.job
        obligation = request.obligation if isinstance(request, HypothesesRequest) else None
        if (request.kind, request.target, obligation) != (j.kind, j.target, j.obligation):
            return ProofResult(status="rejected", detail="request does not name the host proof job")
        if any(name not in j.unfold for name in request.patch.unfold):
            return ProofResult(status="rejected", detail="the unfold list names a definition outside the host job")
        assignment, assignment_key = None, None
        canonical: list[JsonValue] = []
        checks, seconds = 0, 0.0

        def note_lean(result: LeanResult) -> None:
            nonlocal checks, seconds
            checks += 1
            seconds += result.seconds

        if isinstance(request, RefuteRequest) and request.assignment is not None:
            if j.refute is None or j.refute.resolve is None:
                return ProofResult(status="rejected", detail="this job has no assignment resolver")
            try:
                assignment = tuple(j.refute.resolve(request.assignment, note_lean))
            except (InvalidAssignment, AssignmentInterrupted) as exc:
                return ProofResult(status="rejected" if isinstance(exc, InvalidAssignment) else "interrupted",
                                   detail=clean_detail(str(exc)),
                                   work=ProofWork(validation=LeanWork(checks=checks, seconds=seconds)))
            positions = render._positions(j.refute.signature, list(assignment))
            canonical = [[i, j.refute.signature.binders[i].name, c.key] for i, c in positions.items()]
        _, inputs = self._open_view()
        if isinstance(request, RefuteRequest) and request.assignment is not None:
            assert j.refute is not None
            assignment_key = _key("refuto.proof.assignment.v1", self._input_key, j.target, j.refute.target_context,
                                  j.refute.catalog_context, canonical)
        hb = self.limits.heartbeats
        patch = request.patch
        fixed = patch.tactics is None
        setup, prove_steps = j.refute.setup(assignment, hb, fixed) if j.refute is not None else ((), 0)
        prefix, hint = (setup, ()) if fixed else (setup[:1], setup[1:])
        if patch.unfold:
            # Render only the host's names, never the request's spelling as source.
            permitted = {name: f"_root_.{name}" for name in j.unfold}
            names = " ".join(permitted[name] for name in patch.unfold)
            prefix = (*prefix, f"try unfold {names} at *")
        if fixed:
            chain = tuple(j.fixed_chain(hb))
            suffix = "first\n" + "\n".join(f"  | {t}" for t in (*chain, render.NOT_PROVED))
            hb *= 1 + len(chain) + prove_steps
        elif hint:
            suffix = f"refuto_model_patch_with {hb}\n" + indent("\n".join(hint), "  ")
            hb *= 2
        else:
            suffix = "refuto_model_patch"
        body = "\n".join([*prefix, suffix])
        attempt_key = _key("refuto.proof.attempt.v1", self.job_key, assignment_key, body, patch.tactics,
                           self.limits.model_dump(mode="json"), EXPR.read_text(), WORKER.read_text(), VERIFIER.read_text(),
                           *filter(None, [prelude(self.upstream.toolchain)]))
        work = ProofWork(inputs=inputs, validation=LeanWork(checks=checks, seconds=seconds))
        return PreparedProof(assignment_key, attempt_key, patch.tactics or "", body, work, hb)

    def _expected(self) -> str:
        return _scope(self.job, f"abbrev _root_.Refuto.Checker.expected : Prop := {self.job.expected}\n")

    def check(self, request: ProofRequest, work: Path) -> ProofResult:
        prepared = self.prepare(request)
        return prepared if isinstance(prepared, ProofResult) else self.run(prepared, work)

    def run(self, prepared: PreparedProof, work: Path) -> ProofResult:
        # The raw patch stays separate from Lean source; only the worker reads it.
        candidate = (f"#refuto_capture\nset_option maxHeartbeats {prepared.heartbeats} in\n"
                     "theorem _root_.Refuto.Checker.candidate : @Refuto.Checker.expected := by\n"
                     f"  refuto_run\n{indent(prepared.body, '    ')}\n")
        source = (f"{self.job.preamble}\nset_option Elab.async false\n{EXPR.read_text()}\n{WORKER.read_text()}\n"
                  f"{self._expected()}\n{_scope(self.job, candidate)}\n")
        view, _ = self._open_view()
        # Only the untrusted worker is adapted to an old toolchain; `replay` verifies with the text as it is.
        source = adapt(source, self.upstream.toolchain)
        result, payload = view.run(work, source, self.limits, data=("tactics.txt", prepared.tactics))
        common: _AttemptMetrics = dict(assignment_key=prepared.assignment_key, attempt_key=prepared.attempt_key,
                                       work=prepared.work.model_copy(update={
                                           "worker": LeanWork(checks=1, seconds=result.seconds),
                                       }))
        if _stopped(result) or (payload is not None and len(payload) > MAX_RESPONSE):
            return ProofResult(status="interrupted", detail="patch worker exceeded its process or output limit", **common)
        payload = _responded(result, payload)
        try:
            candidate_result = _WorkerResponse.model_validate_json(payload)
        except ValidationError:
            return ProofResult(status="rejected", detail="worker did not return a structured proof response", **common)
        if candidate_result.status != "candidate":
            return ProofResult(status=candidate_result.status, detail=clean_detail(candidate_result.detail), **common)
        if candidate_result.proof is None:
            return ProofResult(status="rejected", detail="worker did not supply an expression", **common)
        artifact = ProofArtifact(job_key=self.job_key, proof=candidate_result.proof)
        replay = self.replay(artifact, work)
        common["work"] = common["work"].model_copy(update={"replay": replay.work.replay})
        return ProofResult(status=replay.status, detail=replay.detail, axioms=replay.axioms,
                           uses_designated_evidence=replay.uses_designated_evidence,
                           artifact=artifact if replay.status in ("proved", "refuted") else None, **common)

    def replay(self, artifact: ProofArtifact, work: Path) -> ReplayResult:
        """Check against a fresh host reconstruction, with no access to any patch or worker file."""
        view, inputs = self._open_view()
        effort = ProofWork(inputs=inputs)
        if artifact.job_key != self.job_key:
            return ReplayResult(status="rejected", detail="artifact does not match the pinned host proof job", work=effort)
        data = artifact.proof.model_dump_json()
        if len(data.encode()) > MAX_RESPONSE:
            return ReplayResult(status="rejected", detail="proof expression exceeds the input limit", work=effort)
        allowed = ", ".join(f"`{name}" for name in sorted(ALLOWED))
        evidence = self.job.designated_evidence
        uses = ("(fun _ _ => none)" if evidence is None else
                f"(fun env n => some (Refuto.Fuzz.Uses.usesConst env n `{evidence}))")
        limits = self.limits
        source = (f"{self.job.preamble}\nset_option Elab.async false\n{EXPR.read_text()}\n{VERIFIER.read_text()}\n"
                  f"{self._expected()}\nrun_cmd Refuto.Checker.verify [{allowed}] {uses} {limits.heartbeats} {limits.depth}\n")
        result, payload = view.run(work, source, limits, data=("proof.json", data))
        effort = effort.model_copy(update={"replay": LeanWork(checks=1, seconds=result.seconds)})
        if _stopped(result) or (payload is not None and len(payload) > MAX_RESPONSE):
            return ReplayResult(status="interrupted", detail="verifier exceeded its process or output limit",
                                work=effort)
        response = _VerifierResponse.model_validate_json(_responded(result, payload))
        if response.status != "accepted":
            return ReplayResult(status=response.status, detail=clean_detail(response.detail), work=effort)
        if not ALLOWED.issuperset(response.axioms) or (evidence is not None) != (response.uses_designated_evidence is not None):
            raise LeanInvocationError("trusted verifier returned an inconsistent proof result")
        return ReplayResult(status="refuted" if self.job.kind == "refute" else "proved",
                            axioms=response.axioms, uses_designated_evidence=response.uses_designated_evidence,
                            work=effort)


def replay_settled(checker: ProofChecker, artifact: ProofArtifact, work: Path) -> ReplayResult:
    """`checker.replay`, tried again when a resource limit interrupts it: that is no verdict on the certificate.

    Gives up after `REPLAY_ATTEMPTS` and returns the last result."""
    result = checker.replay(artifact, work)
    for attempt in range(2, REPLAY_ATTEMPTS + 1):
        if result.status != "interrupted":
            break
        result = checker.replay(artifact, work.with_name(f"{work.name}-attempt-{attempt}"))
    return result
