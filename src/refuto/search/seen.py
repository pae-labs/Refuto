"""The table of candidates already tried, keyed by a hash, one JSON object per line.

The file is written as candidates are checked, and it belongs to one run: a new
table never opens the file of an earlier one. Only completed verdicts remove
duplicates; no candidate is ever made from another one in the table."""
from __future__ import annotations

import hashlib
import json
import time
from contextlib import ExitStack
from pathlib import Path
from types import TracebackType
from typing import Literal, Self

from pydantic import BaseModel, ConfigDict, Field

from ..kernel.axioms import Status
from ..kernel.proof import Accepted, PreparedProof, ProofChecker, ProofKind, ProofRequest, ProofResult, ProofWork

# A candidate's verdict (axioms.verdict); `unelaborated`: the statement does not take its objects
# (Lean reports an error where they are passed), so nothing about the statement was checked;
# `rejected`: a hypothesis is false at its objects, as Python evaluates it (kernel.evaluate), so
# it is no counterexample and Lean never saw it.
type CandidateStatus = Status | Literal["unelaborated", "rejected"]


def candidate_key(config: str, const: str, assignment: list[tuple[str, str]]) -> str:
    payload = json.dumps([config, const, assignment], ensure_ascii=False, separators=(",", ":"))
    return hashlib.sha256(payload.encode()).hexdigest()


class SeenRecord(BaseModel):
    """One line of seen.jsonl; the fields are written in this order."""

    model_config = ConfigDict(extra="forbid", frozen=True)

    key: str
    target: str
    assignment: list[tuple[str, str]]  # (binder name, choice key), in binder order
    status: CandidateStatus
    detail: str  # for `unelaborated`, the first line of Lean's error; for `rejected`, the false hypothesis
    round: int
    seconds: float
    held: bool | None = None  # `decide` proved the statement at these objects (render_holds); None in older runs
    arm: Literal["enumeration", "random", "planner"] | None = None  # which arm drew it (loop.draw); None in older runs

    @property
    def reusable(self) -> bool:
        return self.status not in ("error", "unelaborated")


class Seen:
    def __init__(self, path: Path):
        self.path = path
        self.records: dict[str, SeenRecord] = {}
        path.parent.mkdir(parents=True, exist_ok=True)
        self._out = path.open("x", encoding="utf-8")

    def __contains__(self, key: object) -> bool:
        record = self.records.get(key) if isinstance(key, str) else None
        return record is not None and record.reusable

    def __len__(self) -> int:
        return len(self.records)

    def add(self, record: SeenRecord) -> None:
        if record.key in self:
            raise KeyError(f"candidate {record.key} recorded twice")
        self.records[record.key] = record
        # A record of an older run, without `held`, is written as that run wrote it.
        self._out.write(json.dumps(record.model_dump(mode="json", exclude_none=True), ensure_ascii=False) + "\n")
        self._out.flush()

    def close(self) -> None:
        self._out.close()


class _ProofRecord(BaseModel):
    model_config = ConfigDict(strict=True, frozen=True, extra="forbid")


class CompletedProofRecord(_ProofRecord):
    """One finished proof check, without proposal source or mechanical coverage."""

    kind: ProofKind
    target: str
    attempt_key: str
    assignment_key: str | None = None
    status: Accepted
    detail: str
    certificate: str | None = None
    axioms: tuple[str, ...]
    uses_designated_evidence: bool | None = None
    work: ProofWork


class ProposalUsage(_ProofRecord):
    input_tokens: int | None = Field(default=None, ge=0)
    output_tokens: int | None = Field(default=None, ge=0)
    cost_usd: float | None = Field(default=None, ge=0)


class ProposalRecord(_ProofRecord):
    """Provenance for one proposal, including refusals, rejections and reuse."""

    source: str = Field(min_length=1)
    status: Literal["completed", "reused", "not-proved", "rejected", "interrupted", "refused"]
    request: ProofRequest | None = None
    attempt_key: str | None = None
    assignment_key: str | None = None
    detail: str = ""
    seconds: float = Field(ge=0)
    usage: ProposalUsage | None = None
    work: ProofWork = ProofWork()


class ProofLedger:
    """The tagged proof logs of one run. Mechanical draws keep their own ledger."""

    def __init__(self, directory: Path) -> None:
        self.directory = directory
        self.completed: dict[str, ProofResult] = {}
        self._stack = ExitStack()

    def __enter__(self) -> Self:
        self.directory.mkdir(parents=True, exist_ok=True)
        with ExitStack() as stack:
            self._checks = stack.enter_context((self.directory / "seen.jsonl").open("x", encoding="utf-8"))
            self._proposals = stack.enter_context((self.directory / "proposals.jsonl").open("x", encoding="utf-8"))
            self._stack = stack.pop_all()
        return self

    def __exit__(self, exc_type: type[BaseException] | None, exc: BaseException | None,
                 traceback: TracebackType | None) -> None:
        self._stack.__exit__(exc_type, exc, traceback)

    def record(self, proposal: ProposalRecord) -> None:
        """Record a proposal when there is no typed check, e.g. a refusal or malformed payload."""
        self._proposals.write(proposal.model_dump_json(exclude_none=True) + "\n")
        self._proposals.flush()

    def check(self, checker: ProofChecker, request: ProofRequest, *, source: str, work: Path,
              usage: ProposalUsage | None = None, deadline: float | None = None) -> ProofResult:
        start = time.monotonic()
        prepared = checker.prepare(request)
        earlier = self.completed.get(prepared.attempt_key) if isinstance(prepared, PreparedProof) else None
        status: Literal["completed", "reused", "not-proved", "rejected", "interrupted"]
        if earlier is not None and isinstance(prepared, PreparedProof):
            result, status = earlier.model_copy(update={"work": prepared.work}), "reused"
        else:
            result = checker.run(prepared, work) if isinstance(prepared, PreparedProof) else prepared
            outcome = result.status
            if deadline is not None and time.monotonic() >= deadline:
                result = result.model_copy(update={"status": "interrupted", "detail": "proof deadline passed",
                                                   "artifact": None})
                status = "interrupted"
            elif outcome == "proved" or outcome == "refuted":
                self._complete(request, result, outcome)
                status = "completed"
            else:
                status = outcome
        self.record(ProposalRecord(source=source, request=request, status=status, attempt_key=result.attempt_key,
                                   assignment_key=result.assignment_key, detail=result.detail, usage=usage,
                                   seconds=time.monotonic() - start, work=result.work))
        return result

    def _complete(self, request: ProofRequest, result: ProofResult, status: Accepted) -> None:
        if result.attempt_key is None:
            raise ValueError("finished proof check has no attempt key")
        certificate = None
        if result.artifact is not None:
            certificate = f"certificates/{result.attempt_key}.json"
            path = self.directory / certificate
            path.parent.mkdir(exist_ok=True)
            with path.open("x", encoding="utf-8") as f:
                f.write(result.artifact.model_dump_json() + "\n")
        row = CompletedProofRecord(kind=request.kind, target=request.target, attempt_key=result.attempt_key,
                                   assignment_key=result.assignment_key, status=status, detail=result.detail,
                                   certificate=certificate, axioms=result.axioms,
                                   uses_designated_evidence=result.uses_designated_evidence,
                                   work=result.work)
        self._checks.write(row.model_dump_json(exclude_none=True) + "\n")
        self._checks.flush()
        self.completed[row.attempt_key] = result
