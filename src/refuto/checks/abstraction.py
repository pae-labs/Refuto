"""Supplied abstractions over a new symbol: an opt-in separation of a reading from its theorem in an abstracted theory.

Some readings follow from their theorem only through what the release's definitions say about an operation the
theorem does not name. Goldbach T07 is one: the theorem assumes `0 < p`, the reading `p ≠ 0`, and both state a
fact about `p * u`. The guard planner finds the point `p = -1`, but the reading holds there, and no guarded edit can
change multiplication. A user can supply an abstraction (`guard_plan.Abstraction`, in a `[[guard_plan]]` entry):
a symbol `f : τ`, the term it stands for, the theorem's and the reading's statements written over `f`, a model of
`f`, and a tactic proving the theorem's statement at the model.

Lean decides every step (`Abstraction.lean`): both statements over `f` are, at the original term, definitionally the
published theorem and the reading; the theorem's statement at the model has a proof the kernel accepts, with the
standard axioms only; and the search target states the reading at the model. The ordinary refute search, with the
planner's points first, then looks for a kernel-checked refutation of the reading at the model, replayed as any
other. Both together prove `∃ f, T f ∧ ¬ R f`: no argument that uses only what the theorem says about the symbol
proves the reading.

This is a separation in the abstracted theory, recorded as supplied (`AbstractionRecord.supplied`). It is neither a
refutation of the reading at the release's definitions nor a separation under an edit of the release, and the report
does not count it as either.
"""
from __future__ import annotations

from dataclasses import replace
from pathlib import Path
from typing import Literal

from pydantic import BaseModel, ConfigDict, NonNegativeInt

from ..kernel import targets
from ..kernel.axioms import ALLOWED
from ..kernel.lean_query import LeanQuery, Runner, run_query
from ..search import loop
from . import guard_plan

HELPER: Path = Path(__file__).with_name("Abstraction.lean")
RECORD_FILE: str = "abstraction.json"
BLOCK: str = "refuto.abstraction"
NAMESPACE: str = "Refuto.Abstraction"
# Tried after the supplied proof of the theorem's statement at the model.
TACTICS: tuple[str, ...] = ("(intros; simp_all)", "(intros; omega)")

type AbstractionStatus = Literal["separated", "not-an-abstraction", "theorem-not-kept", "nonstandard-axioms",
                                 "not-refuted"]


class _Record(BaseModel):
    model_config = ConfigDict(extra="forbid", frozen=True)


class CheckInput(_Record):
    theorem: str
    reading: str
    target: str  # the declaration the search refutes: the reading at the model
    symbol: str
    type: str
    original: str
    model: str
    theorem_statement: str
    reading_statement: str
    tactics: list[str]


class CheckOutput(_Record):
    theorem_instance: bool  # the theorem's statement at the original term is the published theorem's
    reading_instance: bool  # the reading's statement at the original term is the reading's
    target_instance: bool  # the search target states the reading at the model
    kept_by: str | None  # the tactic whose proof of the theorem's statement at the model the kernel accepted
    axioms: list[str]  # that proof's axioms


class AbstractionRecord(_Record):
    claim: str
    reading: str
    theorem: str
    supplied: guard_plan.Abstraction  # every part of the abstraction is the user's, never the planner's
    check: CheckOutput
    status: AbstractionStatus
    target: str
    draws: NonNegativeInt | None = None  # candidates the search drew; None when it did not run
    certificate: str | None = None  # the replayed refutation's key
    assignment: str | None = None


def block(a: guard_plan.Abstraction) -> str:
    """The model as a reducible definition and the reading over it, as the search refutes it."""
    return (f"namespace {NAMESPACE}\n\nabbrev {a.symbol} : {a.type} := {a.model}\n\n"
            f"theorem reading : {a.reading} := sorry\n\nend {NAMESPACE}\n")


def target_of(reading: targets.Target) -> targets.Target:
    """The abstracted reading's target: after the reading's own blocks, so it may use their notation."""
    return targets.Target(f"{reading.id.removesuffix(targets.READING_SUFFIX)}.abstraction{targets.READING_SUFFIX}",
                          f"{NAMESPACE}.reading", reading.block, (*reading.support, BLOCK))


def _query(ts: targets.TargetSet, target: targets.Target, job: Path) -> LeanQuery[CheckInput, CheckOutput]:
    blocks = job / "Reference.lean.in"
    blocks.parent.mkdir(parents=True, exist_ok=True)
    blocks.write_text("\n".join(ts.blocks[b] for b in dict.fromkeys(target.blocks)) + "\n")
    imports = list(ts.imports)
    return LeanQuery("#refuto_abstraction", (blocks, HELPER), CheckInput, CheckOutput, lambda _: imports)


def _status(check: CheckOutput) -> AbstractionStatus | None:
    if not (check.theorem_instance and check.reading_instance and check.target_instance):
        return "not-an-abstraction"
    if check.kept_by is None:
        return "theorem-not-kept"
    if not set(check.axioms) <= ALLOWED:
        return "nonstandard-axioms"
    return None


def run(ts: targets.TargetSet, lean: Runner, job: Path, theorem: str, reading: targets.Target, claim: str,
        a: guard_plan.Abstraction, budget: loop.Budget, *, plan: guard_plan.PlanOutput | None = None,
        overlay: Path | None = None, seed: int = 0) -> AbstractionRecord:
    """Check the abstraction `a` of `theorem` and `reading` in Lean, then search for a refutation of the reading at
    the model, the planner's points first; written to `job/abstraction.json`."""
    target = target_of(reading)
    view = replace(ts, blocks={**ts.blocks, BLOCK: block(a)}, targets=[target])
    tactics = ([a.proof] if a.proof is not None else []) + list(TACTICS)
    check = run_query(_query(view, target, job / "check"), CheckInput(
        theorem=theorem, reading=reading.const, target=target.const, symbol=a.symbol, type=a.type,
        original=a.original, model=a.model, theorem_statement=a.theorem, reading_statement=a.reading,
        tactics=tactics), lean, job / "check", overlay)
    record = AbstractionRecord(claim=claim, reading=reading.const, theorem=theorem, supplied=a, check=check,
                               status=_status(check) or "not-refuted", target=target.const)
    if _status(check) is None:
        run_dir = job / "search"
        sigs = loop.signatures(view, lean, run_dir, overlay)
        points = [p.model_copy(update={"reading": target.const}) for p in (plan.pairs if plan is not None else [])
                  if p.reading == reading.const]
        hints = guard_plan.hints(guard_plan.PlanOutput(pairs=points), view, sigs) if points else None
        summary = loop.run(view, run_dir, budget, jobs=1, batch_size=8, seed=seed, overlay=overlay, lean=lean,
                           sigs=sigs, stop_after_certificate=True, hints=hints)
        rows = loop.confirmed_findings(run_dir) if (run_dir / "findings.tsv").read_text() else []
        first = rows[0] if rows else None
        record = record.model_copy(update={
            "status": "separated" if first is not None else "not-refuted", "draws": summary.iterations,
            "certificate": first[1] if first else None, "assignment": first[5] if first else None})
    job.mkdir(parents=True, exist_ok=True)
    (job / RECORD_FILE).write_text(record.model_dump_json(indent=2) + "\n")
    return record


def run_supplied(ts: targets.TargetSet, lean: Runner, job: Path, theorem: str, supplied: list[guard_plan.Supplied],
                 budget: loop.Budget, *, plan: guard_plan.PlanOutput | None = None, overlay: Path | None = None,
                 seed: int = 0) -> list[AbstractionRecord]:
    """Each supplied abstraction of `theorem`'s readings in `ts`, in `job/<n>/`."""
    by_const = {t.const: t for t in guard_plan.readings(ts)}
    given = guard_plan.supplied_by_reading(ts, [e for e in supplied if e.theorem == theorem])
    return [run(ts, lean, job / f"{n:02d}", theorem, by_const[const], entry.claim, entry.abstraction, budget,
                plan=plan, overlay=overlay, seed=seed)
            for n, (const, entry) in enumerate(given.items(), 1) if entry.abstraction is not None]
