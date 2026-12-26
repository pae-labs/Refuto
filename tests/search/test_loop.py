import itertools
import json
import os
from collections import deque
from collections.abc import Callable, Iterator
from pathlib import Path
from types import SimpleNamespace

import pytest
from typer import BadParameter

from refuto.cli import common
from refuto.kernel import render, runinfo
from refuto.search import loop
from refuto.search.catalog import Drawn
from refuto.search.seen import Seen, SeenRecord
from refuto.kernel.choice import PROVE, Choice
from conftest import mathlib_project, FIXTURES
from refuto.kernel.lean import Lean, LeanInvocationError, LeanResult, LocalLean
from refuto.kernel.targets import (
    Binder, FinType, FixedType, LiteralSize, Signature, Target, TargetSet, oracle,
)


def asked(text: str) -> list[str]:
    """The declarations a file asks the axioms of: candidates and their companions."""
    prefix = "#print axioms "
    return [line.removeprefix(prefix) for line in text.splitlines() if line.startswith(prefix)]


def candidates(text: str) -> list[str]:
    return [name for name in asked(text) if not name.endswith(".holds")]


def reports(names: list[str], axioms: str) -> str:
    """What Lean prints for these declarations: each one's axioms, then the kernel's rows."""
    return "".join(f"'{n}' depends on axioms: [{axioms}]\n" for n in names) + "".join(
        f"refuto.kernel\t{n}\ttrue\n" for n in names)


class FakeLean:
    """Stands in for Lean. A file with several candidates never finishes; alone, none is refuted."""

    def __init__(self) -> None:
        self.sizes: list[int] = []

    def run(self, job: Path, text: str, overlay: Path | None = None, timeout: float = 900) -> LeanResult:
        self.sizes.append(len(candidates(text)))
        if len(candidates(text)) > 1:
            return LeanResult("", 124, 0.0)
        return LeanResult(reports(asked(text), "sorryAx"), 1, 0.0)


def repeating() -> Iterator[Drawn]:
    """A stream that gives the same empty candidate for ever, as a random policy may."""
    return itertools.repeat(Drawn([], None))


def one_numeral_target() -> tuple[TargetSet, dict[str, Signature]]:
    ts = oracle(FIXTURES / "Claims.lean")
    ts.targets = [t for t in ts.targets if t.id == "Claims/add_zero'"]
    binder = Binder(name="n", info="explicit", is_prop=False, type="ℕ", type_spec=FixedType(name="Nat"))
    return ts, {ts.targets[0].const: Signature(universes=0, binders=(binder,))}


def test_a_candidate_whose_hypothesis_is_false_is_recorded_without_lean_and_counts_for_the_bound(
        tmp_path: Path) -> None:
    from refuto.kernel.targets import LitTerm, RelFormula, UnknownType, VarTerm

    ts, sigs = one_numeral_target()
    [n] = sigs[ts.targets[0].const].binders
    two_le_n = Binder(name="hn", info="explicit", is_prop=True, type="2 ≤ n", type_spec=UnknownType(), deps=(0,),
                      formula=RelFormula(rel="le", lhs=LitTerm(type="Nat", value=2), rhs=VarTerm(type="Nat", index=0)))
    sigs = {ts.targets[0].const: Signature(universes=0, binders=(n, two_le_n))}
    fake = FakeLean()
    summary = loop.run(ts, tmp_path, loop.Budget(iterations=6), batch_size=1, jobs=1, seed=1, lean=fake, sigs=sigs,
                       random_arm=False)
    records = [json.loads(line) for line in (tmp_path / "seen.jsonl").read_text().splitlines()]
    assert [(r["assignment"][0][1], r["status"]) for r in records] == [
        ("0:ℕ", "rejected"), ("1:ℕ", "rejected"), *((f"{k}:ℕ", "not-refuted") for k in range(2, 6))]
    assert records[0]["detail"] == "hn: false at these objects" and "held" not in records[0]
    assert (summary.iterations, summary.checked, summary.rejected) == (6, 4, 2)
    assert len(fake.sizes) == 4  # Lean never saw the two rejected candidates
    [bound] = loop.Bounds.model_validate_json((tmp_path / loop.BOUNDS).read_text()).targets
    assert (bound.candidates, bound.rejected, bound.checked_through) == (4, 2, 4)


def test_a_batch_lean_did_not_finish_is_checked_one_by_one(tmp_path: Path) -> None:
    ts, sigs = one_numeral_target()
    fake = FakeLean()
    summary = loop.run(ts, tmp_path, loop.Budget(iterations=30), batch_size=10, jobs=1, seed=1, lean=fake, sigs=sigs,
                       random_arm=False)
    assert fake.sizes[0] > 1 and fake.sizes.count(1) == 30  # each of the 30 numerals drawn ends up checked alone
    assert (summary.checked, summary.errors, summary.unfinished) == (30, 0, 0)


class ClockLean:
    """Every Lean run times out after `step` seconds of a fake clock, which it advances."""

    def __init__(self, step: float) -> None:
        self.now, self.step = 0.0, step
        self.lone_ends: list[float] = []

    def monotonic(self) -> float:
        return self.now

    def run(self, job: Path, text: str, overlay: Path | None = None, timeout: float = 900) -> LeanResult:
        self.now += min(self.step, timeout)
        if len(candidates(text)) == 1:
            self.lone_ends.append(self.now)
        return LeanResult("", 124, self.step)


def test_lone_runs_that_time_out_before_the_deadline_are_errors(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    ts, sigs = one_numeral_target()
    fake = ClockLean(step=3.0)
    monkeypatch.setattr(loop, "time", SimpleNamespace(monotonic=fake.monotonic))
    # The batch ends at 3; the lone runs at 6 and 9, and the third is cut off at the deadline, 10.
    summary = loop.run(ts, tmp_path, loop.Budget(seconds=10, iterations=10), batch_size=10, jobs=1, seed=1,
                       lean=fake, sigs=sigs)
    assert fake.lone_ends == [6.0, 9.0, 10.0]
    assert (summary.checked, summary.errors) == (2, 2)
    records = [json.loads(line) for line in (tmp_path / "seen.jsonl").read_text().splitlines()]
    assert [(r["status"], r["seconds"]) for r in records] == [("error", 6.0), ("error", 9.0)]
    assert summary.unfinished >= 1


def test_new_run_dir_names_the_seed_and_never_reuses_a_directory(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setattr(common, "default_work", lambda: tmp_path)
    monkeypatch.setattr(common, "time", SimpleNamespace(strftime=lambda *_: "STAMP", gmtime=lambda: None))
    run_dir = common.new_run_dir("Claims", "x", 2)
    assert run_dir == tmp_path / "fuzz-runs" / "STAMP-Claims-s2-x" and run_dir.is_dir()
    assert common.new_run_dir("Claims", "x", 0).name == "STAMP-Claims-s0-x"
    with pytest.raises(FileExistsError):
        common.new_run_dir("Claims", "x", 2)


def test_candidates_cut_off_by_the_deadline_stay_untried(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    ts, sigs = one_numeral_target()
    runner = ClockLean(step=1.0)
    monkeypatch.setattr(loop, "time", SimpleNamespace(monotonic=runner.monotonic))
    summary = loop.run(ts, tmp_path, loop.Budget(seconds=0.2), batch_size=10, jobs=1, seed=1,
                       lean=runner, sigs=sigs)
    assert summary.checked == 0 and summary.errors == 0 and summary.unfinished > 0
    assert (tmp_path / "seen.jsonl").read_text() == ""


def test_duration_input() -> None:
    for text, seconds in (("30s", 30), ("15m", 900), ("6h", 21600), ("2d", 172800), ("1w", 604800)):
        assert common.duration_seconds(text) == seconds
    for text in ("", "900", "0s", "-1h", "1.5h", "1h30m", "2x"):
        with pytest.raises(BadParameter):
            common.duration_seconds(text)


@pytest.mark.lean
def test_loop_refutes_the_false_claims_only(tmp_path: Path) -> None:
    ts = oracle(FIXTURES / "Claims.lean")
    run_dir = tmp_path / "run"
    lean = Lean(mathlib_project(), run_dir / "cache")
    summary = loop.run(ts, run_dir, loop.Budget(seconds=900, iterations=300), lean=lean, batch_size=20, jobs=4, seed=1)
    found = {line.split("\t")[0] for line in (run_dir / "findings.tsv").read_text().splitlines()}
    assert found == {"Claims/small", "Claims/rel_symm"}
    assert summary.found == 2
    assert {status for _, status, _ in loop.recheck(run_dir, lean, target_set=ts)} == {"refuted"}


@pytest.mark.lean
def test_derived_generators_help_refute_false_claims_and_every_certificate_replays(tmp_path: Path) -> None:
    ts = oracle(FIXTURES / "Derived.lean")
    run_dir = tmp_path / "run"
    lean = Lean(mathlib_project(), run_dir / "cache")
    summary = loop.run(ts, run_dir, loop.Budget(seconds=1200, iterations=400), lean=lean, batch_size=10, jobs=4, seed=1)
    found = {line.split("\t")[0] for line in (run_dir / "findings.tsv").read_text().splitlines()}
    assert found == {"Derived/subtype_small", "Derived/finset_small", "Derived/monotone_at_zero",
                     "Derived/option_some", "Derived/list_short"}
    # At `o := some b` the last close step decides the whole statement, false at `none`, but logs an
    # error on the way: no certificate that replays, so an error, not a finding.
    records = [json.loads(line) for line in (run_dir / "seen.jsonl").read_text().splitlines()]
    assert {r["detail"] for r in records if r["status"] == "error"} <= {
        "Lean reported an error inside the refuting candidate"}
    assert summary.errors == sum(r["status"] == "error" for r in records)
    assert {status for _, status, _ in loop.recheck(run_dir, lean, target_set=ts)} == {"refuted"}
    bounds = {b.target: b for b in loop.Bounds.model_validate_json((run_dir / loop.BOUNDS).read_text()).targets}
    # `ok` has 4 × 2 candidates; `decide` proves the statement at each, so its bound is a fact.
    assert (bounds["Derived/ok"].ended, bounds["Derived/ok"].complete, bounds["Derived/ok"].decided) == (
        "exhausted", True, "decide")


@pytest.mark.lean
def test_a_statement_with_a_repeated_binder_name_is_refuted(tmp_path: Path) -> None:
    ts = oracle(FIXTURES / "RepeatedNames.lean")
    run_dir = tmp_path / "run"
    lean = Lean(mathlib_project(), run_dir / "cache")
    summary = loop.run(ts, run_dir, loop.Budget(seconds=900, iterations=200), lean=lean, batch_size=10, jobs=4, seed=1)
    found = {line.split("\t")[0] for line in (run_dir / "findings.tsv").read_text().splitlines()}
    assert found == {"RepeatedNames/shadowed", "RepeatedNames/shadowed_type", "RepeatedNames/repeated_hypothesis",
                     "RepeatedNames/repeated_type"}
    # Every candidate elaborates: the objects reach both binders of a name. One whose hypothesis (`s < 2`) is
    # false at its objects is rejected before Lean.
    records = [json.loads(line) for line in (run_dir / "seen.jsonl").read_text().splitlines()]
    assert summary.unelaborated == 0 and {r["status"] for r in records} <= {"refuted", "not-refuted", "rejected"}
    assert {status for _, status, _ in loop.recheck(run_dir, lean, target_set=ts)} == {"refuted"}
    bounds = {b.target: b for b in loop.Bounds.model_validate_json((run_dir / loop.BOUNDS).read_text()).targets}
    assert bounds["RepeatedNames/repeated_true"].decided == "decide"


@pytest.mark.lean
def test_candidates_that_used_to_fail_to_elaborate_or_to_be_settled_are_judged(tmp_path: Path) -> None:
    # A pair of types with no joint instance, an instance binder about a generated object, a binder
    # after the assignment that Lean could not fill, a class-valued hypothesis, a function property,
    # and a definition of the file that the conclusion needs unfolded.
    ts = oracle(FIXTURES / "Elaboration.lean")
    run_dir = tmp_path / "run"
    lean = Lean(mathlib_project(), run_dir / "cache")
    summary = loop.run(ts, run_dir, loop.Budget(seconds=1200, iterations=300), lean=lean, batch_size=10, jobs=4, seed=1)
    found = {line.split("\t")[0] for line in (run_dir / "findings.tsv").read_text().splitlines()}
    assert found == {f"Elaboration/{n}" for n in ("two_variables", "instance_about_an_object", "trailing_implicit",
                                                  "class_hypothesis", "function_property", "unfold_needed")}
    records = [json.loads(line) for line in (run_dir / "seen.jsonl").read_text().splitlines()]
    assert summary.unelaborated == 0 and {r["status"] for r in records} <= {"refuted", "not-refuted"}
    assert {status for _, status, _ in loop.recheck(run_dir, lean, target_set=ts)} == {"refuted"}


@pytest.mark.lean
def test_a_binder_a_hypothesis_defines_takes_its_value_and_the_hypothesis_is_proved(tmp_path: Path) -> None:
    ts = oracle(FIXTURES / "Defined.lean")
    run_dir = tmp_path / "run"
    lean = Lean(mathlib_project(), run_dir / "cache")
    summary = loop.run(ts, run_dir, loop.Budget(seconds=900, iterations=120), lean=lean, batch_size=10, jobs=4, seed=1)
    found = {line.split("\t")[0] for line in (run_dir / "findings.tsv").read_text().splitlines()}
    assert found == {"Defined/later", "Defined/term", "Defined/function"}
    records = [json.loads(line) for line in (run_dir / "seen.jsonl").read_text().splitlines()]
    assert summary.unelaborated == 0 and {r["status"] for r in records} <= {"refuted", "not-refuted"}
    # The defining hypothesis holds at every candidate, so the prove chain never fails on it.
    errors = [m for p in (run_dir / "jobs").glob("*/lean.log")
              for messages in loop.error_messages(p.read_text()).values() for m in messages]
    assert not [m for m in errors if m.startswith(render.NOT_PROVED_MESSAGE)]
    assert {status for _, status, _ in loop.recheck(run_dir, lean, target_set=ts)} == {"refuted"}


@pytest.mark.lean
def test_lean_tells_objects_that_do_not_elaborate_from_a_hypothesis_left_unproved(tmp_path: Path) -> None:
    ts = oracle(FIXTURES / "Claims.lean")
    ts.targets = [t for t in ts.targets if t.id == "Claims/small"]
    lean = Lean(mathlib_project(), tmp_path / "cache")
    sigs = loop.signatures(ts, lean, tmp_path)
    n, hn = sigs[ts.targets[0].const].binders

    def given(sig: Signature, rng: object) -> Iterator[Drawn]:
        # `true` is no natural number; at `n = 1` the prove chain cannot prove `2 ≤ n`.
        yield Drawn([(n, Choice("true", "true")), (hn, PROVE)], None)
        yield Drawn([(n, Choice("(1 : ℕ)", "1:ℕ")), (hn, PROVE)], None)

    summary = loop.run(ts, tmp_path / "run", loop.Budget(seconds=600, iterations=2), lean=lean, batch_size=2, jobs=1,
                       strategy=given, sigs=sigs, random_arm=False)
    records = {r["assignment"][0][1]: r for r in map(json.loads, (tmp_path / "run" / "seen.jsonl").read_text().splitlines())}
    # The detail is the first line of Lean's message.
    assert (records["true"]["status"], records["true"]["detail"]) == ("unelaborated", "Application type mismatch: The argument")
    assert (records["1:ℕ"]["status"], records["1:ℕ"]["detail"]) == ("not-refuted", "closed with sorry")
    assert (summary.unelaborated, summary.errors) == (1, 0)


@pytest.mark.lean
def test_a_run_checks_each_candidate_once(tmp_path: Path) -> None:
    ts = oracle(FIXTURES / "Claims.lean")
    ts.targets = [t for t in ts.targets if t.id == "Claims/add_zero'"]
    run_dir = tmp_path / "run"
    lean = Lean(mathlib_project(), run_dir / "cache")
    summary = loop.run(ts, run_dir, loop.Budget(seconds=600, iterations=50), lean=lean, batch_size=10, jobs=2, seed=1,
                       random_arm=False)  # the random arm may draw a numeral twice
    assert summary.iterations == 50 and summary.checked == 50 and summary.stalled == 0
    records = [json.loads(line) for line in (run_dir / "seen.jsonl").read_text().splitlines()]
    assert len(records) == len({r["key"] for r in records}) == 50
    # `n + 0 = n` is decided at every n: `decide` proves each instance, so the bound is a fact.
    [bound] = loop.Bounds.model_validate_json((run_dir / loop.BOUNDS).read_text()).targets
    # The 50th numeral, 49, is drawn; that it is the last of its size is known only from the next one.
    assert (bound.ended, bound.checked_through, bound.complete, bound.decided) == ("budget", 48, False, "decide")


def test_duplicate_draws_consume_iterations_and_stall_only_one_target() -> None:
    a, b = [loop.State(Target(n, n, n), Signature(universes=0, binders=()), repeating()) for n in ("A", "B")]
    active = deque([a, b])
    seen = {loop.candidate_key("cfg", "A", [])}
    draws, pending = loop.draw(active, seen, "cfg", 3, float("inf"), True, 2)
    assert draws == 3 and [p.state.target.id for p in pending] == ["B"]
    assert a.stalled and not b.stalled and list(active) == [b]


@pytest.mark.parametrize(("options", "expected"), [({}, 50), ({"stall_after": 0}, 80)])
def test_repeated_draws_stop_at_threshold_or_budget(options: dict[str, int], expected: int) -> None:
    budget = loop.Budget(iterations=80, **options)
    state = loop.State(Target("A", "A", "A"), Signature(universes=0, binders=()), repeating())
    assert budget.iterations is not None
    seen = {loop.candidate_key("cfg", "A", [])}
    draws, pending = loop.draw(deque([state]), seen, "cfg", budget.iterations,
                               float("inf"), True, budget.stall_after)
    assert draws == expected and not pending
    assert state.stalled == (expected < budget.iterations)


def test_deadline_stops_duplicate_only_draws(monkeypatch: pytest.MonkeyPatch) -> None:
    state = loop.State(Target("A", "A", "A"), Signature(universes=0, binders=()), repeating())
    ticks = iter([0., 1., 2.])
    monkeypatch.setattr(loop.time, "monotonic", lambda: next(ticks))
    seen = {loop.candidate_key("cfg", "A", [])}
    assert loop.draw(deque([state]), seen, "cfg", 100, 2., True, 0) == (2, [])
    assert not state.stalled


def test_an_enumeration_ends_exhausted_not_stalled() -> None:
    state = loop.State(Target("A", "A", "A"), Signature(universes=0, binders=()),
                       iter([Drawn([], 0)]))
    active = deque([state])
    draws, pending = loop.draw(active, set(), "cfg", 10, float("inf"), True, 50)
    assert (draws, len(pending)) == (1, 1) and state.exhausted and not state.stalled and not active
    assert state.drawn_through == 0 and state.checked_through() is None  # drawn, not yet checked


def finite_target() -> tuple[TargetSet, dict[str, Signature]]:
    """`add_zero'` read as a claim about `Fin 3`: three candidates, then the enumeration ends."""
    ts, _ = one_numeral_target()
    binder = Binder(name="n", info="explicit", is_prop=False, type="Fin 3",
                    type_spec=FinType(size=LiteralSize(value=3)))
    return ts, {ts.targets[0].const: Signature(universes=0, binders=(binder,))}


class HoldingLean:
    """Nothing is refuted; `decide` proves every companion but those `held` leaves out."""

    def __init__(self, unheld: int = 0) -> None:
        self.unheld = unheld

    def run(self, job: Path, text: str, overlay: Path | None = None, timeout: float = 900) -> LeanResult:
        out = ""
        for name in asked(text):
            proved = name.endswith(".holds") and self.unheld <= 0
            self.unheld -= name.endswith(".holds")
            out += f"'{name}' depends on axioms: [{'propext' if proved else 'sorryAx'}]\n"
        return LeanResult(out + "".join(f"refuto.kernel\t{n}\ttrue\n" for n in asked(text)), 1, 0.0)


@pytest.mark.parametrize(("unheld", "decided"), [(0, "decide"), (1, "tactic-chain")])
def test_an_exhausted_search_records_its_bound_and_how_it_was_decided(
    tmp_path: Path, unheld: int, decided: str,
) -> None:
    ts, sigs = finite_target()
    summary = loop.run(ts, tmp_path, loop.Budget(iterations=30), batch_size=1, jobs=1, seed=1,
                       lean=HoldingLean(unheld), sigs=sigs)
    assert (summary.checked, summary.exhausted, summary.stalled, summary.iterations) == (3, 1, 0, 3)
    [bound] = loop.Bounds.model_validate_json((tmp_path / loop.BOUNDS).read_text()).targets
    assert bound == loop.TargetBound(target="Claims/add_zero'", ended="exhausted", candidates=3, checked_through=2,
                                     complete=True, decided=decided)
    records = [json.loads(line) for line in (tmp_path / "seen.jsonl").read_text().splitlines()]
    assert [r["held"] for r in records].count(False) == unheld


def test_generators_that_give_up_end_the_target_unproductive_not_exhausted(tmp_path: Path) -> None:
    def giving_up(sig: Signature, rng: object) -> Iterator[Drawn]:
        yield from ()
        raise loop.catalog.Unproductive("no assignment within the limit")

    ts, sigs = one_numeral_target()
    summary = loop.run(ts, tmp_path, loop.Budget(iterations=30), batch_size=1, jobs=1, seed=1,
                       lean=FakeLean(), sigs=sigs, strategy=giving_up)
    assert (summary.checked, summary.exhausted) == (0, 0)
    [bound] = loop.Bounds.model_validate_json((tmp_path / loop.BOUNDS).read_text()).targets
    assert (bound.ended, bound.complete) == ("unproductive", False)


def test_error_lines_read_lean_positions() -> None:
    output = ("/job/Batch.lean:60:139: error: refuto: this step did not close the goal\n"
              "/job/Batch.lean:61:2: warning: declaration uses `sorry`\n"
              "/job/Batch.lean:70:1: error(lean.unknownIdentifier): unknown identifier 'x'\n"
              "an error: in prose\n")
    assert loop.error_lines(output) == {60, 70}
    assert loop.error_messages(output) == {60: ["refuto: this step did not close the goal"],
                                           70: ["unknown identifier 'x'"]}
    assert loop.theorem_lines("a\nb\ntheorem T\n  proof\nc\n", "theorem T\n  proof\n") == range(3, 6)


class ObjectsLineError:
    """Lean that reports `message` on the line that passes the objects, and every proof closed with sorry."""

    def __init__(self, message: str) -> None:
        self.message = message

    def run(self, job: Path, text: str, overlay: Path | None = None, timeout: float = 900) -> LeanResult:
        lines = [i for i, line in enumerate(text.splitlines(), 1) if line.startswith(render.OBJECTS)]
        return LeanResult("".join(f"/job/Batch.lean:{line}:24: error: {self.message}\n" for line in lines)
                          + reports(asked(text), "sorryAx"), 1, 0.0)


def test_a_candidate_whose_objects_do_not_elaborate_is_told_from_one_left_open(tmp_path: Path) -> None:
    ts, sigs = one_numeral_target()
    summary = loop.run(ts, tmp_path / "a", loop.Budget(iterations=3), batch_size=3, jobs=1, seed=1,
                       lean=ObjectsLineError("Argument `s` was already set"), sigs=sigs, random_arm=False)
    assert (summary.checked, summary.unelaborated, summary.errors) == (3, 3, 0)
    records = [json.loads(line) for line in (tmp_path / "a" / "seen.jsonl").read_text().splitlines()]
    assert {(r["status"], r["detail"]) for r in records} == {("unelaborated", "Argument `s` was already set")}
    # No verdict: the bound does not cover them.
    [bound] = loop.Bounds.model_validate_json((tmp_path / "a" / loop.BOUNDS).read_text()).targets
    assert bound.checked_through is None
    # The prove chain failing on a hypothesis is the chain leaving the candidate open.
    summary = loop.run(ts, tmp_path / "b", loop.Budget(iterations=3), batch_size=3, jobs=1, seed=1,
                       lean=ObjectsLineError(render.NOT_PROVED_MESSAGE), sigs=sigs, random_arm=False)
    assert (summary.checked, summary.unelaborated) == (3, 0)
    records = [json.loads(line) for line in (tmp_path / "b" / "seen.jsonl").read_text().splitlines()]
    assert {(r["status"], r["detail"]) for r in records} == {("not-refuted", "closed with sorry")}


def test_a_refutation_with_an_error_inside_it_is_not_a_finding(tmp_path: Path) -> None:
    class ErrorInside:
        def run(self, job: Path, text: str, overlay: Path | None = None, timeout: float = 900) -> LeanResult:
            line = text.splitlines().index("  revert hc") + 1
            return LeanResult(f"/job/Batch.lean:{line}:3: error: too many variable names provided\n"
                              + reports(asked(text), "propext"), 1, 0.0)

    ts, sigs = one_numeral_target()
    summary = loop.run(ts, tmp_path, loop.Budget(iterations=1), batch_size=1, jobs=1, seed=1,
                       lean=ErrorInside(), sigs=sigs)
    assert (summary.found, summary.errors) == (0, 1)
    [record] = [json.loads(line) for line in (tmp_path / "seen.jsonl").read_text().splitlines()]
    assert record["detail"] == "Lean reported an error inside the refuting candidate"


def test_an_error_keeps_its_size_from_the_bound(tmp_path: Path) -> None:
    class FailingAtOne(HoldingLean):
        def run(self, job: Path, text: str, overlay: Path | None = None, timeout: float = 900) -> LeanResult:
            if "(n := (1 : Fin 3))" in text:
                return LeanResult("", 124, 0.0)
            return super().run(job, text, overlay, timeout)

    ts, sigs = finite_target()
    summary = loop.run(ts, tmp_path, loop.Budget(iterations=30), batch_size=1, jobs=1, seed=1,
                       lean=FailingAtOne(), sigs=sigs)
    assert (summary.checked, summary.errors, summary.exhausted) == (3, 1, 0)
    [bound] = loop.Bounds.model_validate_json((tmp_path / loop.BOUNDS).read_text()).targets
    assert (bound.ended, bound.checked_through, bound.complete) == ("exhausted", 0, False)


def test_a_search_cut_off_by_its_budget_is_not_complete(tmp_path: Path) -> None:
    ts, sigs = finite_target()
    loop.run(ts, tmp_path, loop.Budget(iterations=2), batch_size=1, jobs=1, seed=1, lean=HoldingLean(), sigs=sigs)
    [bound] = loop.Bounds.model_validate_json((tmp_path / loop.BOUNDS).read_text()).targets
    assert (bound.ended, bound.checked_through, bound.complete) == ("budget", 0, False)  # size 1 may hold more


def test_the_random_arm_draws_above_the_frontier_and_never_raises_the_bound(tmp_path: Path) -> None:
    ts, sigs = one_numeral_target()
    loop.run(ts, tmp_path, loop.Budget(iterations=40), batch_size=1, jobs=1, seed=1, lean=HoldingLean(), sigs=sigs)
    records = [json.loads(line) for line in (tmp_path / "seen.jsonl").read_text().splitlines()]
    enumerated = [int(r["assignment"][0][1].split(":")[0]) for r in records if r["arm"] == "enumeration"]
    drawn = [int(r["assignment"][0][1].split(":")[0]) for r in records if r["arm"] == "random"]
    # One turn in four goes to the random arm; an enumerated numeral it drew already costs no check.
    assert drawn and len(drawn) <= len(records) // 3 + 1
    assert enumerated == sorted(enumerated)
    # Each random numeral is larger than every numeral enumerated when it was drawn.
    for r in records:
        if r["arm"] == "random":
            n = int(r["assignment"][0][1].split(":")[0])
            before = [int(e["assignment"][0][1].split(":")[0]) for e in records[:records.index(r)]
                      if e["arm"] == "enumeration"]
            assert n > max(before, default=-1)
    [bound] = loop.Bounds.model_validate_json((tmp_path / loop.BOUNDS).read_text()).targets
    assert bound.checked_through is not None and bound.checked_through < max(enumerated)


def test_a_numeral_the_random_arm_checked_counts_once_the_enumeration_reaches_it(tmp_path: Path) -> None:
    ts, sigs = finite_target()  # Fin 3: the random arm may draw 2 before the enumeration does
    summary = loop.run(ts, tmp_path, loop.Budget(iterations=30), batch_size=1, jobs=1, seed=1, lean=HoldingLean(),
                       sigs=sigs)
    [bound] = loop.Bounds.model_validate_json((tmp_path / loop.BOUNDS).read_text()).targets
    assert (bound.ended, bound.checked_through, bound.complete, summary.exhausted) == ("exhausted", 2, True, 1)


def test_enumeration_checks_a_draw_whose_random_attempt_was_interrupted(tmp_path: Path) -> None:
    _, sigs = finite_target()
    [signature] = sigs.values()
    choice = Choice(term="(2 : Fin 3)", key="2:Fin 3", size=2)
    assignment = [(signature.binders[0], choice)]
    target = Target("finite", "Fixture.finite", "fixture")
    state = loop.State(target, signature, iter([Drawn(assignment, 2)]), above=iter([Drawn(assignment, None)]),
                       turns=loop.catalog.CATALOG.exploration.every - 1)
    active = deque([state])
    seen = Seen(tmp_path / "seen.jsonl")
    try:
        _, [first] = loop.draw(active, seen, "fixed", 1, float("inf"), True, 50, seen.records.get)
        assert first.arm == "random"
        seen.add(SeenRecord(key=first.key, target=target.id, assignment=[("n", choice.key)], arm="random",
                            status="error", detail="Lean did not finish", round=0, seconds=1))
        _, [retry] = loop.draw(active, seen, "fixed", 1, float("inf"), True, 50, seen.records.get)
        assert retry.arm == "enumeration" and retry.key == first.key
    finally:
        seen.close()


def test_turning_the_random_arm_off_changes_the_configuration(tmp_path: Path) -> None:
    ts, sigs = one_numeral_target()
    assert loop.search_config(ts, 1000) != loop.search_config(ts, 1000, random_arm=False)
    assert loop.search_config(ts, 1000) != loop.search_config(ts, 1000, strong_steps=True)
    loop.run(ts, tmp_path, loop.Budget(iterations=12), batch_size=1, jobs=1, seed=1, lean=HoldingLean(), sigs=sigs,
             random_arm=False)
    arms = {json.loads(line)["arm"] for line in (tmp_path / "seen.jsonl").read_text().splitlines()}
    assert arms == {"enumeration"}


def test_campaign_stops_only_after_standalone_replay(tmp_path: Path) -> None:
    class ReplayLean:
        def __init__(self) -> None:
            self.calls: list[bool] = []

        def run(self, job: Path, text: str, overlay: Path | None = None, timeout: float = 900) -> LeanResult:
            replaying = job.parent.name == "recheck"
            self.calls.append(replaying)
            name, = candidates(text)
            if self.calls == [False, True]:
                return LeanResult("", 124, 0.0)
            return LeanResult(reports(asked(text), "propext"), 0, 0.0)

    ts, sigs = one_numeral_target()
    runner = ReplayLean()
    summary = loop.run(ts, tmp_path, loop.Budget(iterations=30), batch_size=1, jobs=1,
                       lean=runner, sigs=sigs, stop_after_certificate=True)
    assert runner.calls == [False, True, False, True]
    assert (summary.checked, summary.found, summary.errors) == (2, 1, 1)
    finding, = loop.confirmed_findings(tmp_path)
    assert (tmp_path / "findings" / f"{finding[1]}.lean").exists()
    assert [json.loads(line)["status"] for line in (tmp_path / "seen.jsonl").read_text().splitlines()] == [
        "error", "refuted",
    ]


@pytest.mark.local_lean
def test_refutation_replays_even_when_the_trial_assignment_satisfies_the_claim(tmp_path: Path) -> None:
    ts = oracle(tmp_path / "Trial.lean", text="""\
-- fuzz-upstream: openai-math
-- fuzz-close: (intro _; exact (by decide : (1 : Nat) ≠ 0) (h 1))
notation "ℕ" => Nat
namespace Trial
theorem all_zero (n : Nat) : n = 0 := sorry
end Trial
""")
    runner = LocalLean(Path(os.environ["REFUTO_LEAN"]))
    out = tmp_path / "run"

    def trials(sig: Signature, rng: object) -> Iterator[Drawn]:
        n, = sig.binders
        yield Drawn([(n, Choice("(0 : Nat)", "0:ℕ"))], None)
        yield Drawn([(n, Choice("(1 : Nat)", "1:ℕ"))], None)

    summary = loop.run(ts, out, loop.Budget(seconds=10, iterations=2), batch_size=1, jobs=1,
                       lean=runner, strategy=trials, random_arm=False, stop_after_certificate=True)

    assert (summary.checked, summary.found) == (1, 1)
    [finding] = loop.confirmed_findings(out)
    assert finding[0] == "Trial/all_zero"
    record = loop.SeenRecord.model_validate_json((out / "seen.jsonl").read_text())
    assert record.held is True  # Lean separately proved the claim at the recorded assignment.


@pytest.mark.parametrize("replay_exit", [0, 124])
def test_a_final_replay_at_the_deadline_is_unfinished(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, replay_exit: int,
) -> None:
    class DeadlineLean:
        now = 0.0

        def run(self, job: Path, text: str, overlay: Path | None = None, timeout: float = 900) -> LeanResult:
            output = reports(asked(text), "propext")
            if job.parent.name == "recheck":
                assert timeout == 2.0
                self.now += timeout
                return LeanResult(output if replay_exit == 0 else "", replay_exit, timeout)
            self.now += 1
            return LeanResult(output, 0, 1)

    runner = DeadlineLean()
    monkeypatch.setattr(loop, "time", SimpleNamespace(monotonic=lambda: runner.now))
    ts, sigs = one_numeral_target()
    result = loop.run(ts, tmp_path, loop.Budget(seconds=3), batch_size=1, jobs=1,
                      lean=runner, sigs=sigs, stop_after_certificate=True)
    assert (result.errors, result.found, result.unfinished) == (0, 0, 1)
    assert loop.confirmed_findings(tmp_path) == []


class FixedLean:
    def __init__(self, returncode: int, output: str = "") -> None:
        self.returncode, self.output = returncode, output

    def run(self, job: Path, text: str, overlay: Path | None = None, timeout: float = 900) -> LeanResult:
        return LeanResult(self.output, self.returncode, 0.0)


def test_signature_pass_needs_a_lean_that_read_the_whole_file(tmp_path: Path) -> None:
    ts, expected = one_numeral_target()
    const = ts.targets[0].const
    header = json.dumps({"const": const, "universes": 0})
    binder = json.dumps({"const": const, "index": 0, "binder": expected[const].binders[0].model_dump()})
    rows = f"refuto.univ\t{header}\nrefuto.sig\t{binder}\n"
    end = f"{render.SIGNATURES_END}\n"
    assert loop.signatures(ts, FixedLean(1, rows + end), tmp_path) == expected
    assert loop.signatures(ts, FixedLean(1, end), tmp_path) == {}
    for runner in (FixedLean(127), FixedLean(1, rows), FixedLean(124)):
        with pytest.raises(LeanInvocationError) as failed:
            loop.signatures(ts, runner, tmp_path)
        assert "lean.log" in str(failed.value)


def test_a_lean_that_was_not_run_fails_the_search_and_records_nothing(tmp_path: Path) -> None:
    ts, sigs = one_numeral_target()
    with pytest.raises(LeanInvocationError, match="was not run"):
        loop.run(ts, tmp_path, loop.Budget(iterations=30), batch_size=10, jobs=1, seed=1,
                 lean=FixedLean(127), sigs=sigs)
    assert (tmp_path / "seen.jsonl").read_text() == ""
    assert not (tmp_path / "summary.json").exists()


def test_a_batch_lean_finished_gives_every_candidate_its_verdict(tmp_path: Path) -> None:
    ts, sigs = one_numeral_target()
    summary = loop.run(ts, tmp_path, loop.Budget(iterations=30), batch_size=1, jobs=1, seed=1,
                       lean=FakeLean(), sigs=sigs)
    records = [json.loads(line) for line in (tmp_path / "seen.jsonl").read_text().splitlines()]
    assert {r["status"] for r in records} == {"not-refuted"}  # Lean exits 1 on such a batch
    assert (summary.checked, summary.errors) == (30, 0)


def test_an_incomplete_kernel_report_does_not_record_a_batch(tmp_path: Path) -> None:
    class PartialReport:
        def run(self, job: Path, text: str, overlay: Path | None = None, timeout: float = 900) -> LeanResult:
            first, *_ = asked(text)
            return LeanResult(f"refuto.kernel\t{first}\ttrue\n", 1, 0.0)

    ts, sigs = one_numeral_target()
    with pytest.raises(LeanInvocationError, match="before the end"):
        loop.run(ts, tmp_path, loop.Budget(iterations=30), batch_size=10, jobs=1, seed=1,
                 lean=PartialReport(), sigs=sigs)
    assert not (tmp_path / "summary.json").exists()
    assert (tmp_path / "seen.jsonl").read_text() == ""


class CertificateLean:
    """Stands in for the two steps of a certificate check: `extract` leaves `proof`, `verify` writes the verdict it
    was asked for with the nonce of its command. A step in `results` ends as given there instead."""

    def __init__(self, results: dict[str, LeanResult] | None = None, *, status: str = "accepted",
                 axioms: tuple[str, ...] = ("propext",), nonce: str | None = None,
                 leave: Callable[[Path], None] = lambda job: None) -> None:
        self.results, self.status, self.axioms, self.nonce, self.leave = results or {}, status, axioms, nonce, leave
        self.jobs: list[tuple[Path, str]] = []

    def run(self, job: Path, text: str, overlay: Path | None = None, timeout: float = 900) -> LeanResult:
        self.jobs.append((job, text))
        job.mkdir(parents=True, exist_ok=True)
        if job.name == "extract":
            (job / "proof.json").write_text('{"nodes":[["nat",0]]}')
            self.leave(job)
            return self.results.get("extract", LeanResult("", 0, 0.0))
        assert job.name == "verify" and (job / "proof.json").read_text() == '{"nodes":[["nat",0]]}'
        [command] = [line for line in text.splitlines() if line.startswith("#refuto_replay_verify ")]
        *_, nonce = command.split(" ")
        (job / "verified.json").write_text(json.dumps({
            "nonce": self.nonce if self.nonce is not None else json.loads(nonce), "status": self.status,
            "detail": "the kernel says no" if self.status == "rejected" else "", "axioms": list(self.axioms)}))
        return self.results.get("verify", LeanResult(reports(candidates(text), "propext"), 0, 0.0))


def recorded_run(run_dir: Path) -> tuple[TargetSet, dict[str, Signature], str]:
    """A run directory with one certificate, at the numeral 3, as a search writes it; its targets, signatures and
    the certificate's key."""
    ts, sigs = one_numeral_target()
    [target] = ts.targets
    sig = sigs[target.const]
    key = "ab" * 32
    name = render.candidate_name(key)
    text = render.render_candidate(ts, target, sig, [(sig.binders[0], Choice("(3 : ℕ)", "3:ℕ"))], key, 1000, False)
    (run_dir / "findings").mkdir()
    (run_dir / "findings" / f"{key}.lean").write_text(render.render_batch(ts, [(target, name, text)]))
    (run_dir / "findings.tsv").write_text(f'{target.id}\t{key}\t0.1\t1\tfirst\t[["n", "3:ℕ"]]\n')
    return ts, sigs, key


@pytest.mark.parametrize("step", ["extract", "verify"])
def test_recheck_raises_when_lean_did_not_run_and_reports_a_timeout(tmp_path: Path, step: str) -> None:
    ts, sigs, key = recorded_run(tmp_path)
    for code in (125, 127):
        with pytest.raises(LeanInvocationError, match="lean.log"):
            loop.recheck(tmp_path, CertificateLean({step: LeanResult("runtime failed", code, 0.0)}), jobs=1,
                         target_set=ts, sigs=sigs)
        assert not (tmp_path / "recheck.tsv").exists()
    [(_, status, detail)] = loop.recheck(tmp_path, CertificateLean({step: LeanResult("", 124, 0.0)}), jobs=1,
                                         target_set=ts, sigs=sigs)
    assert status == "error" and "timed out after" in detail and "(exit 124)" in detail
    [(_, status, detail)] = loop.recheck(tmp_path, CertificateLean({step: LeanResult("", 137, 0.0)}), jobs=1,
                                         target_set=ts, sigs=sigs)
    assert status == "error" and "was killed (exit 137)" in detail


def test_recheck_names_the_first_error_of_a_rejection(tmp_path: Path) -> None:
    ts, sigs, _ = recorded_run(tmp_path)
    failed = CertificateLean({"extract": LeanResult("/job/Batch.lean:9:2: error: unknown tactic\n", 1, 0.0)})
    [(_, status, detail)] = loop.recheck(tmp_path, failed, jobs=1, target_set=ts, sigs=sigs)
    assert status == "error" and "unknown tactic" in detail and "\n" not in detail
    [(_, status, detail)] = loop.recheck(tmp_path, CertificateLean(status="rejected"), jobs=1, target_set=ts,
                                         sigs=sigs)
    assert (status, detail) == ("error", "certificate verification failed: the kernel says no")


def test_recheck_needs_the_verdict_of_its_own_invocation(tmp_path: Path) -> None:
    ts, sigs, _ = recorded_run(tmp_path)
    for lean, reason in ((CertificateLean(nonce="00" * 16), "not of this invocation"),
                         (CertificateLean(axioms=()), "differs from the verdict")):
        [(_, status, detail)] = loop.recheck(tmp_path, lean, jobs=1, target_set=ts, sigs=sigs)
        assert status == "error" and reason in detail


def test_recheck_follows_no_link_a_certificate_leaves(tmp_path: Path) -> None:
    """Neither a link for `proof.json` out of the job, nor a pipe there, is read; and nothing the first step leaves is
    in the directory of the second."""
    run_dir = tmp_path / "run"
    run_dir.mkdir()
    ts, sigs, _ = recorded_run(run_dir)
    secret = tmp_path / "secret.json"
    secret.write_text('{"nodes":[["nat",0]]}')

    def link(job: Path) -> None:
        (job / "proof.json").unlink()
        (job / "proof.json").symlink_to(secret)

    def pipe(job: Path) -> None:
        (job / "proof.json").unlink()
        os.mkfifo(job / "proof.json")

    for leave in (link, pipe):
        lean = CertificateLean(leave=leave)
        [(_, status, detail)] = loop.recheck(run_dir, lean, jobs=1, target_set=ts, sigs=sigs)
        assert status == "error" and "not a regular file" in detail
        assert [job.name for job, _ in lean.jobs] == ["extract"]
    # Links left in OUT by an earlier replay, or shipped with the run, are not written through.
    for step in ("extract", "verify"):
        old = run_dir / "recheck" / render.candidate_name("ab" * 32) / step
        old.mkdir(parents=True)
        for name in ("proof.json", "lean.log", "Batch.lean"):
            (old / name).symlink_to(secret)
    (run_dir / "recheck.tsv").unlink()
    (run_dir / "recheck.tsv").symlink_to(secret)
    lean = CertificateLean()
    assert [row[1] for row in loop.recheck(run_dir, lean, jobs=1, target_set=ts, sigs=sigs)] == ["refuted"]
    assert secret.read_text() == '{"nodes":[["nat",0]]}'
    assert all(not job.is_relative_to(run_dir) and not job.exists() for job, _ in lean.jobs)
    assert (run_dir / "recheck.tsv").is_file() and not (run_dir / "recheck.tsv").is_symlink()


def test_recheck_checks_the_recorded_assignment(tmp_path: Path) -> None:
    ts, sigs, key = recorded_run(tmp_path)
    assert loop.recheck(tmp_path, CertificateLean(), jobs=1, target_set=ts, sigs=sigs) == [(key, "refuted", "propext")]
    assert loop.assignment_checks(tmp_path) == {key: "rebuilt"}
    ledger = tmp_path / "findings.tsv"
    ledger.write_text(ledger.read_text().replace("3:ℕ", "4:ℕ"))
    [(_, status, detail)] = loop.recheck(tmp_path, CertificateLean(), jobs=1, target_set=ts, sigs=sigs)
    assert status == "error" and "not the candidate of its recorded assignment" in detail
    # The candidates of another version's search cannot be rendered: the refutation is checked, and the row says so.
    assert [row[1] for row in loop.recheck(tmp_path, CertificateLean(), jobs=1, target_set=ts, sigs=sigs,
                                           same_version=False)] == ["refuted"]
    assert loop.assignment_checks(tmp_path) == {key: "other-version"}


def test_a_run_directory_holds_one_run(tmp_path: Path) -> None:
    ts, sigs = one_numeral_target()
    loop.run(ts, tmp_path, loop.Budget(iterations=30), batch_size=10, jobs=1, seed=1, lean=FakeLean(), sigs=sigs)
    before = {path.name: path.read_bytes() for path in tmp_path.iterdir() if path.is_file()}
    with pytest.raises(ValueError, match="already holds a run"):
        loop.run(ts, tmp_path, loop.Budget(iterations=30), batch_size=10, jobs=1, seed=2, lean=FakeLean(), sigs=sigs)
    assert {path.name: path.read_bytes() for path in tmp_path.iterdir() if path.is_file()} == before


def test_run_claims_the_directory_before_the_signature_pass(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    ts, sigs = one_numeral_target()
    info = runinfo.RunInfo(argv=["fuzz"], parameters={"seed": 1}, config=loop.search_config(ts, loop.DEFAULT_HEARTBEATS),
                           refuto_commit="test", dirty=False, started="test")
    other = info.model_copy(update={"parameters": {"seed": 2}})
    budget = loop.Budget(iterations=1)

    def signatures(
        ts: TargetSet, lean: loop.Runner, run_dir: Path, overlay: Path | None = None,
    ) -> dict[str, Signature]:
        # A second invocation starts while the first is still reading signatures.
        with pytest.raises(ValueError, match="already holds a run"):
            loop.run(ts, run_dir, budget, lean=FakeLean(), sigs=sigs, seed=2, info=other)
        return sigs

    monkeypatch.setattr(loop, "signatures", signatures)
    result = loop.run(ts, tmp_path, budget, jobs=1, lean=FakeLean(), seed=1, info=info)
    assert runinfo.load(tmp_path) == info
    assert result.checked == 1


class RefutingLean:
    def run(self, job: Path, text: str, overlay: Path | None = None, timeout: float = 900) -> LeanResult:
        return LeanResult("".join(f"'{n}' depends on axioms: [propext]\nrefuto.kernel\t{n}\ttrue\n"
                                  for n in asked(text)), 0, 0.0)


def test_an_interrupted_run_is_not_reused(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    ts, sigs = one_numeral_target()
    original = render.render_batch
    calls = 0

    def interrupted(ts: TargetSet, items: list[tuple[Target, str, str]]) -> str:
        nonlocal calls
        calls += 1
        if calls == 1:  # the batch is rendered by render_check; this call renders the certificate
            raise KeyboardInterrupt
        return original(ts, items)

    monkeypatch.setattr(render, "render_batch", interrupted)
    with pytest.raises(KeyboardInterrupt):
        loop.run(ts, tmp_path, loop.Budget(iterations=1), batch_size=1, jobs=1, seed=1,
                 lean=RefutingLean(), sigs=sigs)
    [record] = [json.loads(line) for line in (tmp_path / "seen.jsonl").read_text().splitlines()]
    assert record["status"] == "refuted"
    assert (tmp_path / "findings.tsv").read_text() == "" and not list((tmp_path / "findings").iterdir())
    assert not (tmp_path / "summary.json").exists()

    with pytest.raises(ValueError, match="already holds a run"):
        loop.run(ts, tmp_path, loop.Budget(iterations=30), batch_size=10, jobs=1, seed=2, lean=FakeLean(), sigs=sigs)
def test_a_finished_run_has_every_record_of_its_finding(tmp_path: Path) -> None:
    ts, sigs = one_numeral_target()
    summary = loop.run(ts, tmp_path, loop.Budget(iterations=1), batch_size=1, jobs=1, seed=1,
                       lean=RefutingLean(), sigs=sigs)
    on_disk = json.loads((tmp_path / "summary.json").read_text())
    assert summary.found == on_disk["found"] == 1
    [record] = [json.loads(line) for line in (tmp_path / "seen.jsonl").read_text().splitlines()]
    assert record["status"] == "refuted"
    assert [path.stem for path in (tmp_path / "findings").iterdir()] == [record["key"]]
    loop.recheck(tmp_path, CertificateLean(), jobs=1, target_set=ts, sigs=sigs)
    [row] = loop.confirmed_findings(tmp_path)
    assert row[:2] == ["Claims/add_zero'", record["key"]] and row[4] == "first"


def test_no_stall_rule_needs_no_iteration_budget() -> None:
    # An enumeration ends when it is exhausted, so a time budget alone ends every target.
    assert loop.Budget(seconds=60, stall_after=0).stall_after == 0
    assert loop.Budget(seconds=60, iterations=100, stall_after=0).stall_after == 0


def test_summary_file_keeps_its_fields(tmp_path: Path) -> None:
    ts, sigs = one_numeral_target()
    summary = loop.run(ts, tmp_path, loop.Budget(iterations=30), batch_size=1, jobs=1, seed=1,
                       lean=FakeLean(), sigs=sigs)
    on_disk = json.loads((tmp_path / "summary.json").read_text())
    assert list(on_disk) == ["target_set", "iterations", "checked", "rounds", "errors", "unfinished", "seconds",
                             "targets", "with_signature", "found", "stalled", "exhausted", "unelaborated", "rejected"]
    assert on_disk == summary.model_dump() and on_disk["checked"] == 30


def test_a_summary_written_before_bounds_still_reads() -> None:
    old = {"target_set": "T", "iterations": 1, "checked": 1, "rounds": 1, "errors": 0, "unfinished": 0,
           "seconds": 1.0, "targets": 1, "with_signature": 1, "found": 0, "stalled": 1}
    summary = loop.Summary.model_validate_json(json.dumps(old))
    assert summary.exhausted == summary.unelaborated == summary.rejected == 0


# The versions and configurations the code gives today. Moving or reformatting modules must not
# change them; a deliberate change to a term, a parameter or the rendered Lean text fails here,
# and then every candidate key changes with it. #127 made the signature pass print the types of
# structure literals; before it the render version was
# 1b0d0aacabb60f8a90bed8cbb2b9729b595ff7982270a757bb54c4bddf2ddee7.
RENDER_VERSION: str = "6aa6217a01823c19a0a10026d308d3c32d0204c1ed0593e7f73e53c9aee5058c"
CATALOG_VERSION: str = "7be7e74b27ddb6bf1cac67e84980ffaa915616846eeba82e3bd808fcf2e66068"
def test_the_render_and_catalog_versions_are_pinned() -> None:
    from refuto.search import catalog

    assert (render.version(), catalog.version()) == (RENDER_VERSION, CATALOG_VERSION)


@pytest.mark.parametrize(("stops", "found"), [("run", 1), ("target", 2)])
def test_a_certificate_stops_the_run_or_only_its_own_target(
    tmp_path: Path, stops: loop.CertificateStop, found: int,
) -> None:
    class RefutingLean:
        def run(self, job: Path, text: str, overlay: Path | None = None, timeout: float = 900) -> LeanResult:
            return LeanResult(reports(asked(text), "propext"), 0, 0.0)

    ts = oracle(FIXTURES / "Claims.lean")
    ts.targets = ts.targets[:2]
    binder = Binder(name="n", info="explicit", is_prop=False, type="ℕ", type_spec=FixedType(name="Nat"))
    sigs = {t.const: Signature(universes=0, binders=(binder,)) for t in ts.targets}
    summary = loop.run(ts, tmp_path, loop.Budget(iterations=30), batch_size=4, jobs=1, lean=RefutingLean(),
                       sigs=sigs, stop_after_certificate=True, certificate_stops=stops, random_arm=False)
    hits = loop.confirmed_findings(tmp_path)
    assert summary.found == len(hits) == found
    # Each target is certified once: a later candidate of a certified target in the same batch is not checked.
    assert len({row[0] for row in hits}) == found
    if stops == "target":
        assert {row[0] for row in hits} == {t.id for t in ts.targets}


def test_a_certificate_stops_only_its_target_in_stop_after_certificate_mode_alone(tmp_path: Path) -> None:
    ts, sigs = one_numeral_target()
    with pytest.raises(ValueError, match="stop-after-certificate"):
        loop.run(ts, tmp_path, loop.Budget(iterations=1), jobs=1, lean=FakeLean(), sigs=sigs,
                 certificate_stops="target")


def test_recheck_checks_the_frame_and_verifies_in_two_steps(tmp_path: Path) -> None:
    ts, sigs, key = recorded_run(tmp_path)
    [target] = ts.targets
    name = render.candidate_name(key)
    certificate = tmp_path / "findings" / f"{key}.lean"
    body = render.candidate_text(ts, target, name, certificate.read_text())
    lean = CertificateLean()
    assert loop.recheck(tmp_path, lean, jobs=1, target_set=ts, sigs=sigs) == [(key, "refuted", "propext")]
    [(extract, first), (verify, second)] = lean.jobs
    assert (extract.name, verify.name) == ("extract", "verify")
    assert f"#refuto_replay_capture {name}" in first
    assert f"#refuto_replay_verify {name} {target.source} " in second and body not in second

    # A tampered frame, and a certificate missing from findings.tsv, fail before Lean runs.
    lean = CertificateLean()
    certificate.write_text(f"import Lean\ntheorem {name} : True := trivial\n")
    [(bad, status, detail)] = loop.recheck(tmp_path, lean, jobs=1, target_set=ts, sigs=sigs)
    assert (bad, status) == (key, "error") and "not the certificate" in detail
    (tmp_path / "findings.tsv").write_text("")
    [(_, status, detail)] = loop.recheck(tmp_path, lean, jobs=1, target_set=ts, sigs=sigs)
    assert status == "error" and "not recorded in findings.tsv" in detail
    assert not lean.jobs
