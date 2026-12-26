"""Refute goals: the targets of a target set, each attempted by the mechanical search or by agent arms.

A `Prover` attempts every target of a target set: `Search` runs the mechanical search (`loop.run`) and replays its
certificates alone (`loop.recheck`); an agent-mode audit's arms (`audit.subject.Arms`) run one session per target.
Each attempt says how it ended, as `agent_stage.TargetOutcome` names it. `classify`, a pure function of the attempts
on one target, gives the verdict on it: the most decisive outcome, `refuted` first.

What "ran to an end" means is the prover's: for the search, a target whose bound is complete (`search_attempts`),
or, at an edit of a separation run, a target the search judged at least one candidate of; for an arm, a session
that ended without a certificate.
"""
from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from pathlib import Path
from typing import Literal, Protocol

from pydantic import BaseModel, ConfigDict

from ..kernel import runinfo
from ..kernel.targets import TargetSet
from . import loop
from .agent.stage import TargetOutcome

# Who attempted a refute goal: the mechanical search, or an agent arm.
type RefuteProver = Literal["search", "agent"]
# The verdict on one refute goal, from every attempt on it. `clear`: an attempt ran to an end without a certificate.
type RefuteVerdict = Literal["refuted", "replay-unresolved", "clear", "cut-off", "failed", "no-response",
                             "infra-error", "not-attempted"]
# The attempts' outcomes, most decisive first, and the verdict each gives; a goal no attempt reached is
# `not-attempted`.
ORDER: tuple[tuple[TargetOutcome, RefuteVerdict], ...] = (
    ("refuted", "refuted"), ("replay-unresolved", "replay-unresolved"), ("no-finding", "clear"),
    ("cut-off", "cut-off"), ("failed", "failed"), ("no-response", "no-response"), ("infra-error", "infra-error"))


class RefuteAttempt(BaseModel):
    """One prover's attempt on one target. A certificate (relative to the prover's directory) only with `refuted`;
    a search finding also has its candidate key and assignment, as findings.tsv records them."""

    model_config = ConfigDict(frozen=True, extra="forbid")
    target: str
    prover: RefuteProver
    outcome: TargetOutcome
    arm: str | None = None
    certificate: str | None = None
    key: str | None = None
    assignment: str | None = None


class Prover(Protocol):
    """Attempts every target of `ts`, with its Lean jobs or sessions under `out`. A prover holds its own budget."""

    def prove(self, ts: TargetSet, out: Path) -> list[RefuteAttempt]: ...


def classify(outcomes: Sequence[TargetOutcome]) -> RefuteVerdict:
    """The verdict on one target from the outcomes of every attempt on it (`ORDER`)."""
    for outcome, verdict in ORDER:
        if outcome in outcomes:
            return verdict
    return "not-attempted"


def verdicts(attempts: Sequence[RefuteAttempt], targets: Sequence[str]) -> dict[str, RefuteVerdict]:
    """The verdict on each of `targets` from the attempts on it."""
    by_target: dict[str, list[TargetOutcome]] = {target: [] for target in targets}
    for attempt in attempts:
        if attempt.target in by_target:
            by_target[attempt.target].append(attempt.outcome)
    return {target: classify(outcomes) for target, outcomes in by_target.items()}


def search_attempts(run_dir: Path) -> list[RefuteAttempt]:
    """The search's attempts, from its records in `run_dir`: each confirmed finding refutes its target, in the order
    of findings.tsv; every other target ran to an end if its bound is complete, and was cut off if not."""
    found = [RefuteAttempt(target=row[0], prover="search", outcome="refuted", key=row[1], assignment=row[5],
                           certificate=f"findings/{row[1]}.lean") for row in loop.confirmed_findings(run_dir)]
    refuted = {attempt.target for attempt in found}
    bounds = loop.Bounds.model_validate_json((run_dir / loop.BOUNDS).read_text()).targets
    return [*found, *(RefuteAttempt(target=bound.target, prover="search",
                                    outcome="no-finding" if bound.complete else "cut-off")
                      for bound in bounds if bound.target not in refuted)]


def arm_attempts(arm: str, outcomes: Mapping[str, TargetOutcome], certified: Sequence[str],
                 certificates: Sequence[str]) -> list[RefuteAttempt]:
    """An arm's attempts: how its session on each target ended (`agent_stage.target_outcomes`), with the
    certificate of each target it certified."""
    cited = dict(zip(certified, certificates, strict=True))
    return [RefuteAttempt(target=target, prover="agent", outcome=outcome, arm=arm,
                          certificate=cited.get(target) if outcome == "refuted" else None)
            for target, outcome in outcomes.items()]


@dataclass(frozen=True)
class Search:
    """The mechanical search with `loop.run`'s settings, its certificates replayed alone afterwards."""

    lean: loop.Runner
    budget: loop.Budget
    jobs: int
    batch_size: int
    seed: int
    heartbeats: int
    random_arm: bool
    strong_steps: bool
    stop_at_first: bool = True
    info: runinfo.RunInfo | None = None

    def prove(self, ts: TargetSet, out: Path) -> list[RefuteAttempt]:
        loop.run(ts, out, self.budget, jobs=self.jobs, batch_size=self.batch_size, seed=self.seed, lean=self.lean,
                 stop_at_first=self.stop_at_first, heartbeats=self.heartbeats, random_arm=self.random_arm,
                 strong_steps=self.strong_steps, info=self.info)
        loop.recheck(out, self.lean, jobs=self.jobs, target_set=ts)
        return search_attempts(out)
