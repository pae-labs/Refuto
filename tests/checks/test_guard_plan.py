"""The guard planner (#263, #327): points of a reading's difference from the proved theorem, as search hints, guard
values and lines of an agent arm's prompt."""
import json
import random
import shutil
from dataclasses import replace
from fractions import Fraction
from pathlib import Path

import pytest

import scripted_agent
from conftest import FIXTURES, STAGE0_ELAN, lake_build
from refuto.checks import abstraction, guard_plan, published_guards, statement_separate
from refuto.kernel import targets
from refuto.kernel.choice import Choice
from refuto.kernel.lean import Lean, LeanResult
from refuto.kernel.project import ProjectRef, open_project
from refuto.release import bindings, published
from refuto.kernel.targets import (
    Binder, FixedType, LitTerm, RelFormula, Signature, Target, TargetSet, UnknownType, VarTerm, oracle,
)
from refuto.search import catalog, loop
from refuto.search.agent import stage
from refuto.search.agent.adapters import AgentConfig

INT = FixedType(name="Int")


def _int_binder(name: str = "p") -> Binder:
    return Binder(name=name, info="explicit", is_prop=False, type="ℤ", type_spec=INT, deps=())


def _at_least(value: int, index: int = 0) -> Binder:
    return Binder(name="h", info="explicit", is_prop=True, type=f"{value} ≤ p", type_spec=UnknownType(), deps=(index,),
                  formula=RelFormula(rel="le", lhs=LitTerm(type="Int", value=value), rhs=VarTerm(type="Int", index=index)))


def _point(binder: int, name: str, value: int, *more: tuple[int, str, int]) -> guard_plan.Point:
    values = [guard_plan.Coordinate(binder=b, name=n, domain="Int", numerator=v, denominator=1, value=str(v))
              for b, n, v in ((binder, name, value), *more)]
    return guard_plan.Point(values=values, excludes="17 < p", proved_by="decide")


def _pair(reading: str, *points: guard_plan.Point) -> guard_plan.PairPlan:
    return guard_plan.PairPlan(reading=reading, theorem="Fixture.thm", status="points" if points else "no-point",
                               points=list(points))


def test_a_pin_fixes_its_binder_and_the_enumeration_fills_the_rest() -> None:
    seventeen = catalog.CATALOG.numbers_of("Int").numeral(Fraction(17))
    assert seventeen is not None and seventeen.key == "17:ℤ"
    sig = Signature(universes=0, binders=(_int_binder("p"), _int_binder("q"), _at_least(17)))
    drawn = list(loop.pinned(sig, {0: seventeen}, random.Random(0), 5))
    assert len(drawn) == 5 and all(d.layer is None for d in drawn)
    assert {d.assignment[0][1].key for d in drawn} == {"17:ℤ"}
    assert len({d.assignment[1][1].key for d in drawn}) == 5
    # A binder the enumeration leaves quantified never takes its pin: a bounded look gives nothing.
    hidden = Binder(name="_", info="explicit", is_prop=False, type="ℤ", type_spec=INT, deps=())
    unnamed = Signature(universes=0, binders=(hidden, _int_binder("q")))
    assert list(loop.pinned(unnamed, {0: seventeen}, random.Random(0), 5)) == []


def test_the_plan_maps_to_the_signature_s_binders() -> None:
    reading = Target("Ref/claim.reading", "Ref.claim.reading", "Ref")
    ts = TargetSet("Ref", "fixture", [], {"Ref": ""}, [Target("Ref/claim", "Ref.claim", "Ref"), reading])
    sig = Signature(universes=0, binders=(_int_binder("p"), _at_least(17)))
    plan = guard_plan.PlanOutput(pairs=[_pair(reading.const, _point(0, "p", 17), _point(0, "p", 17))])
    hints = guard_plan.hints(plan, ts, {reading.const: sig})
    assert [{i: c.key for i, c in pin.items()} for pin in hints[reading.id]] == [{0: "17:ℤ"}]
    assert guard_plan.planned_values(plan) == {reading.const: {0: [Fraction(17)]}}
    wrong = guard_plan.PlanOutput(pairs=[_pair(reading.const, _point(0, "q", 17))])
    with pytest.raises(ValueError, match="not the signature's"):
        guard_plan.hints(wrong, ts, {reading.const: sig})


def test_a_point_on_two_binders_pins_both_and_guards_each() -> None:
    reading = Target("Ref/claim.reading", "Ref.claim.reading", "Ref")
    ts = TargetSet("Ref", "fixture", [], {"Ref": ""}, [Target("Ref/claim", "Ref.claim", "Ref"), reading])
    sig = Signature(universes=0, binders=(_int_binder("p"), _int_binder("q")))
    plan = guard_plan.PlanOutput(pairs=[_pair(reading.const, _point(0, "p", 0, (1, "q", 0)),
                                              _point(0, "p", 0, (1, "q", 0)), _point(0, "p", 1, (1, "q", 0)))])
    hints = guard_plan.hints(plan, ts, {reading.const: sig})
    assert [{i: c.key for i, c in pin.items()} for pin in hints[reading.id]] == [{0: "0:ℤ", 1: "0:ℤ"},
                                                                                {0: "1:ℤ", 1: "0:ℤ"}]
    assert guard_plan.planned_values(plan) == {reading.const: {0: [Fraction(0), Fraction(1)], 1: [Fraction(0)]}}


def test_a_supplied_input_names_a_reading_and_is_recorded_as_supplied() -> None:
    reading = Target("Ref/claim.reading", "Ref.claim.reading", "Ref")
    ts = TargetSet("Ref", "fixture", [], {"Ref": ""}, [Target("Ref/claim", "Ref.claim", "Ref"), reading])
    guard = published_guards.SuppliedGuard(declaration="P", parameter="p", replacement="reject")
    entry = guard_plan.Supplied(theorem="T", claim="claim", alignment=["p"], guard=guard)
    assert guard_plan.supplied_by_reading(ts, [entry]) == {reading.const: entry}
    with pytest.raises(ValueError, match="no reading here"):
        guard_plan.supplied_by_reading(ts, [entry.model_copy(update={"claim": "other"})])
    recorded = _pair(reading.const, _point(0, "p", 17)).model_copy(update={"guard": guard})
    assert guard_plan.supplied_guards(guard_plan.PlanOutput(pairs=[recorded])) == {reading.const: guard}
    # A supplied guard confines that reading's points to its parameter and replacement; other readings keep theirs.
    planned = {reading.const: {0: [Fraction(17)]}, "Other.reading": {0: [Fraction(3)]}}
    assert published_guards._here(planned, {reading.const: guard}, "P", "p") == (planned, ("reject",))
    assert published_guards._here(planned, {reading.const: guard}, "Q", "p") == (
        {"Other.reading": {0: [Fraction(3)]}}, None)
    assert published_guards._here(planned, None, "Q", "p") == (planned, None)


def test_an_abstraction_s_target_and_verdict_are_lean_s() -> None:
    reading = Target("Ref/claim.reading", "Ref.claim.reading", "Ref", ("refuto.kernel.Reading", "readings"))
    target = abstraction.target_of(reading)
    assert (target.id, target.const) == ("Ref/claim.abstraction.reading", "Refuto.Abstraction.reading")
    # After the reading's own blocks, so the statement may use their notation.
    assert target.blocks == ("Ref", "refuto.kernel.Reading", "readings", abstraction.BLOCK)
    text = abstraction.block(SCALE)
    assert "abbrev scale : Int → Int → Int := fun p u => if p = -1 then 0 else p * u" in text
    assert f"theorem reading : {SCALE.reading} := sorry" in text
    check = abstraction.CheckOutput(theorem_instance=True, reading_instance=True, target_instance=True,
                                    kept_by="t", axioms=["propext"])
    assert abstraction._status(check) is None
    assert abstraction._status(check.model_copy(update={"reading_instance": False})) == "not-an-abstraction"
    assert abstraction._status(check.model_copy(update={"kept_by": None})) == "theorem-not-kept"
    assert abstraction._status(check.model_copy(update={"axioms": ["sorryAx"]})) == "nonstandard-axioms"


def test_an_unaligned_pair_is_data_not_an_error() -> None:
    unsupported = guard_plan.PairPlan.model_validate_json(json.dumps(
        {"reading": "R", "theorem": "T", "status": "unsupported", "reason": "the conclusions differ"}))
    assert unsupported.points == [] and guard_plan.planned_values(guard_plan.PlanOutput(pairs=[unsupported])) == {}


class _NothingRefuted:
    """Stands in for Lean: every candidate checked, none refuted."""

    def run(self, job: Path, text: str, overlay: Path | None = None, timeout: float = 900) -> LeanResult:
        names = [line.removeprefix("#print axioms ") for line in text.splitlines()
                 if line.startswith("#print axioms ")]
        return LeanResult("".join(f"'{n}' depends on axioms: [sorryAx]\n" for n in names)
                          + "".join(f"refuto.kernel\t{n}\ttrue\n" for n in names), 1, 0.0)


def test_the_planner_arm_draws_the_points_first_and_the_enumeration_does_not_draw_them_again(
        tmp_path: Path) -> None:
    ts = oracle(FIXTURES / "Claims.lean")
    ts.targets = [t for t in ts.targets if t.id == "Claims/add_zero'"]
    const = ts.targets[0].const
    n = Binder(name="n", info="explicit", is_prop=False, type="ℕ", type_spec=FixedType(name="Nat"), deps=())
    two_le_n = Binder(name="hn", info="explicit", is_prop=True, type="2 ≤ n", type_spec=UnknownType(), deps=(0,),
                      formula=RelFormula(rel="le", lhs=LitTerm(type="Nat", value=2), rhs=VarTerm(type="Nat", index=0)))
    sigs = {const: Signature(universes=0, binders=(n, two_le_n))}
    three = catalog.CATALOG.numbers_of("Nat").numeral(Fraction(3))
    assert three is not None
    hints: dict[str, list[dict[int, Choice]]] = {ts.targets[0].id: [{0: three}]}
    loop.run(ts, tmp_path, loop.Budget(iterations=5), batch_size=1, jobs=1, seed=1, lean=_NothingRefuted(),
             sigs=sigs, random_arm=False, hints=hints)
    records = [json.loads(line) for line in (tmp_path / "seen.jsonl").read_text().splitlines()]
    assert (records[0]["assignment"][0][1], records[0]["arm"]) == ("3:ℕ", "planner")
    later = [(r["assignment"][0][1], r["arm"]) for r in records[1:]]
    assert ("3:ℕ", "enumeration") not in later and ("4:ℕ", "enumeration") in later
    [bound] = loop.Bounds.model_validate_json((tmp_path / loop.BOUNDS).read_text()).targets
    # The planned candidate counts for the bound when the enumeration reaches it, without a draw: five draws
    # check sizes 0 to 4, and 4 is known to be the last of its size only from the next one.
    assert bound.checked_through == 3


def test_a_planned_value_is_a_guard_value_beyond_the_table() -> None:
    reading = "Ref.claim.reading"
    sig = Signature(universes=0, binders=(_int_binder("p"), _at_least(17)))
    site = published_guards.Site(root=reading, module="M", declaration="Fixture.P", parameter="p", parameter_index=0,
                                 ambiguous=False, span=None, binder=0, value=None, domain="Int", type="ℤ")
    readings = {reading: "Ref/claim.reading"}
    sampled = {reading: {0}}
    # The premise `17 ≤ p` rules out every value of the table: the site is not reachable.
    assert published_guards._reachable_choices("Int", [site], readings, {reading: sig}, sampled) == {}
    planned = {reading: {0: [Fraction(17)]}}
    values = published_guards._reachable_choices("Int", [site], readings, {reading: sig}, sampled, planned)
    assert list(values) == [Fraction(17)]
    record, reach = values[Fraction(17)]
    assert (record.slot, record.key, reach["Ref/claim.reading"].binders) == ("17", "17:ℤ", ["p"])


PREDICATES: str = """notation "ℤ" => Int
namespace Fixture
def Strict (p : Int) : Prop := 17 < p
def Above (p : Int) : Prop := 40 < p
def Always (_p : Int) : Prop := True
def Below (p q : Int) : Prop := p < q
def Sum (p q : Int) : Prop := 17 < p + q
def Big : Prop := (17 : Int) < 18
end Fixture
"""
# The proof of `alwaysMain` survives an edit of `Always` that keeps it true above 17.
MAIN: str = """theorem Fixture.strictMain : ∀ p : Int, 17 < p → Fixture.Strict p := fun _ h => h
theorem Fixture.aboveMain : ∀ p : Int, 40 < p → Fixture.Above p := fun _ h => h
theorem Fixture.alwaysMain : ∀ p : Int, 17 < p → Fixture.Always p := by
  intro p h; unfold Fixture.Always; (try constructor) <;> (first | trivial | omega)
theorem Fixture.belowMain : ∀ p q : Int, p < q → Fixture.Below p q := fun _ _ h => h
theorem Fixture.sumMain : ∀ p q : Int, 17 < p + q → Fixture.Sum p q := fun _ _ h => h
theorem Fixture.swappedMain : ∀ q p : Int, p < q → Fixture.Below p q := fun _ _ h => h
theorem Fixture.bigMain : Fixture.Big := by unfold Fixture.Big; decide
theorem Fixture.scaleMain : ∀ p u : Int, 0 < p → (p * u = 0 ↔ u = 0) := by
  intro p u h; rw [Int.mul_eq_zero]; omega
"""
CHALLENGE: str = """import Fixture.Predicates
theorem Fixture.strictMain : ∀ p : Int, 17 < p → Fixture.Strict p := sorry
theorem Fixture.aboveMain : ∀ p : Int, 40 < p → Fixture.Above p := sorry
theorem Fixture.alwaysMain : ∀ p : Int, 17 < p → Fixture.Always p := sorry
theorem Fixture.weakMain : ∀ p : Int, 17 ≤ p → Fixture.Strict p := sorry
theorem Fixture.belowMain : ∀ p q : Int, p < q → Fixture.Below p q := sorry
theorem Fixture.sumMain : ∀ p q : Int, 17 < p + q → Fixture.Sum p q := sorry
theorem Fixture.swappedMain : ∀ q p : Int, p < q → Fixture.Below p q := sorry
theorem Fixture.bigMain : Fixture.Big := sorry
theorem Fixture.scaleMain : ∀ p u : Int, 0 < p → (p * u = 0 ↔ u = 0) := sorry
"""
CLOSE: str = ("-- fuzz-close: (simp [Fixture.Strict, Fixture.Above, Fixture.Always, Fixture.Below, Fixture.Sum] "
              "at *; done)\n")
READINGS: str = """-- fuzz-upstream: fixture
""" + CLOSE + """import Fixture.Challenge
namespace Reading
theorem strict : (type_of% @Fixture.strictMain) ↔ ∀ p : Int, 17 ≤ p → Fixture.Strict p := sorry
theorem above : (type_of% @Fixture.aboveMain) ↔ ∀ p : Int, 40 ≤ p → Fixture.Above p := sorry
theorem reversed : (type_of% @Fixture.weakMain) ↔ ∀ p : Int, 17 < p → Fixture.Strict p := sorry
theorem equivalent : (type_of% @Fixture.strictMain) ↔ ∀ p : Int, 18 ≤ p → Fixture.Strict p := sorry
theorem mismatched : (type_of% @Fixture.strictMain) ↔ ∀ p : Int, 17 ≤ p → Fixture.Always p := sorry
theorem always : (type_of% @Fixture.alwaysMain) ↔ ∀ p : Int, 17 ≤ p → Fixture.Always p := sorry
theorem below : (type_of% @Fixture.belowMain) ↔ ∀ p q : Int, p ≤ q → Fixture.Below p q := sorry
theorem sum : (type_of% @Fixture.sumMain) ↔ ∀ p q : Int, 17 ≤ p + q → Fixture.Sum p q := sorry
theorem swapped : (type_of% @Fixture.swappedMain) ↔ ∀ p q : Int, p ≤ q → Fixture.Below p q := sorry
theorem big : (type_of% @Fixture.bigMain) ↔ (17 : Int) < 18 := sorry
end Reading
"""
# The published run reads the reference against the solution, which does not declare `weakMain`.
ALWAYS: str = ("-- fuzz-upstream: fixture\n" + CLOSE + "import Fixture.Challenge\nnamespace Reading\n"
               + next(line for line in READINGS.splitlines() if line.startswith("theorem always "))
               + "\nend Reading\n")
DECLARATIONS: dict[str, str] = {"strict": "Fixture.strictMain", "above": "Fixture.aboveMain",
                                "reversed": "Fixture.weakMain", "equivalent": "Fixture.strictMain",
                                "mismatched": "Fixture.strictMain", "always": "Fixture.alwaysMain",
                                "below": "Fixture.belowMain", "sum": "Fixture.sumMain",
                                "swapped": "Fixture.swappedMain", "big": "Fixture.bigMain"}


def _fixture(tmp_path: Path, retained: bool) -> Path:
    root = tmp_path / ("retained" if retained else "project")
    shutil.copytree(FIXTURES / "project", root)
    source = root / "Fixture"
    # With `retained`, the module also proves `P 17`, which the reject guard at 17 breaks.
    lemma = ("theorem Fixture.alwaysAt17 : Fixture.Always 17 := by\n"
             "  unfold Fixture.Always; (try constructor) <;> (first | trivial | omega)\n")
    (source / "Predicates.lean").write_text(PREDICATES + (lemma if retained else ""))
    (source / "Solution.lean").write_text("import Fixture.Predicates\n" + MAIN)
    (source / "Challenge.lean").write_text(CHALLENGE)
    lake_build(root)
    return root


@pytest.mark.lean
def test_the_plan_finds_the_boundary_and_the_search_refutes_there_first(tmp_path: Path) -> None:
    """Acceptance examples 1 (a direct refutation, two thresholds) and 2 (reversed, equivalent, mismatched)."""
    up = open_project(_fixture(tmp_path, retained=False), "fixture", elan=STAGE0_ELAN)
    lean = Lean(up, tmp_path / "cache")
    reference = tmp_path / "Reference.lean"
    reference.write_text(READINGS)
    ts = oracle(reference, upstream="fixture")
    targets.add_readings(ts, {f"Reference/{claim}": decl for claim, decl in DECLARATIONS.items()})
    pairs = [guard_plan.PairInput(reading=f"Reading.{claim}.reading", theorem=decl)
             for claim, decl in DECLARATIONS.items()]
    # The same reading again with the alignment supplied: the theorem's `p` is the reading's first binder.
    supplied = guard_plan.PairInput(reading="Reading.swapped.reading", theorem="Fixture.swappedMain",
                                    alignment=["p", "q"])
    out = guard_plan.plan_pairs(ts, lean, tmp_path / "plan", [*pairs, supplied])
    *planned, aligned = out.pairs
    by_claim = {p.reading.split(".")[1]: p for p in planned}
    assert {c: p.status for c, p in by_claim.items()} == {
        "strict": "points", "above": "points", "reversed": "empty", "equivalent": "empty",
        "mismatched": "unsupported", "always": "points", "below": "points", "sum": "points",
        "swapped": "unsupported", "big": "empty"}
    assert {p.alignment for p in planned if p.status != "unsupported"} == {"automatic"}
    # Two binders: the point sets both, at the boundary `p = q`.
    [first, *_] = by_claim["below"].points
    assert [(c.name, c.number()) for c in first.values] == [("p", Fraction(0)), ("q", Fraction(0))]
    # An arithmetic term: the candidates start at the numeral the premises name.
    assert all(sum(c.number() for c in point.values) == 17 for point in by_claim["sum"].points)
    assert by_claim["sum"].theorem_only[0].binders == [0, 1] and by_claim["sum"].theorem_only[0].numerator is None
    # In order, the theorem's `q` meets the reading's `p`, and the conclusions differ; supplied, they align.
    assert by_claim["swapped"].reason == "the conclusions differ"
    assert (aligned.status, aligned.alignment) == ("points", "supplied")
    assert [b.theorem_name for b in aligned.binders] == ["p", "q"]
    # `Big` is not reducible: only default unfolding shows the closed reading states the theorem.
    assert (by_claim["big"].conclusion, by_claim["strict"].conclusion) == ("default", "reducible")
    # The boundary comes from the two statements alone: no catalog entry, no application `P 17`.
    assert [p.values[0].number() for p in by_claim["strict"].points] == [Fraction(17)]
    assert [p.values[0].number() for p in by_claim["above"].points] == [Fraction(40)]
    assert all(i.proved_by is not None for i in by_claim["reversed"].implied + by_claim["equivalent"].implied)
    assert by_claim["mismatched"].reason == "the conclusions differ" and not by_claim["mismatched"].points

    # The original definitions refute the strict reading at 17. With the plan, 17 is the first candidate drawn;
    # without it the enumeration draws (and the premise filter rejects) every smaller integer first.
    strict = next(t for t in ts.targets if t.id == "Reference/strict.reading")
    draws: dict[bool, int] = {}
    for planner in (False, True):
        one = replace(ts, targets=[strict])
        run_dir = tmp_path / f"search-{planner}"
        sigs = loop.signatures(one, lean, run_dir)
        hints = guard_plan.hints(out, one, sigs) if planner else None
        # One candidate per round: the draws before the certificate are the candidates drawn before it.
        summary = loop.run(one, run_dir, loop.Budget(iterations=200), jobs=1, batch_size=1, lean=lean, sigs=sigs,
                           stop_after_certificate=True, random_arm=False, hints=hints)
        [found] = loop.confirmed_findings(run_dir)
        assert dict(json.loads(found[5]))["p"] == "17:ℤ"
        draws[planner] = summary.iterations
    # Without the plan, the premise filter rejects every integer drawn before 17 (0, 1, -1, …, 16, -16).
    assert draws[True] == 1 and draws[False] == 34


@pytest.mark.lean
def test_an_agent_arm_is_shown_the_points(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """The plumbing to agent arms, with a scripted agent: the strict reading's prompt lists the point 17, and the
    scripted refutation there is certified and replayed as any other."""
    up = open_project(_fixture(tmp_path, retained=False), "fixture", elan=STAGE0_ELAN)
    lean = Lean(up, tmp_path / "cache")
    reference = tmp_path / "Reference.lean"
    reference.write_text(READINGS)
    ts = oracle(reference, upstream="fixture")
    targets.add_readings(ts, {"Reference/strict": "Fixture.strictMain"})
    ts.targets = [t for t in ts.targets if t.id == "Reference/strict.reading"]
    points = guard_plan.describe(guard_plan.plan(ts, lean, tmp_path / "plan", "Fixture.strictMain"), ts)
    assert points == {"Reference/strict.reading": ("p = 17, where the theorem's premise `17 < p` fails",)}
    scripted_agent.install(monkeypatch, ["have := h 17 (by decide); simp [Fixture.Strict] at this"])
    out = tmp_path / "agent"
    summary = stage.run_stage(ts, AgentConfig(adapter="codex"), out, package=up,
                              project=ProjectRef.of(up, STAGE0_ELAN), shared_blocks=True, points=points)
    assert summary.certified == ("Reference/strict.reading",)
    [transcript] = out.glob(f"session-*/{scripted_agent.TRANSCRIPT}")
    prompt = json.loads(transcript.read_text().splitlines()[0])["prompt"]
    assert "\n- p = 17, where the theorem's premise `17 < p` fails\n" in prompt


def _scale_reference(module: str) -> str:
    return ("-- fuzz-upstream: fixture\n" + CLOSE + f"import {module}\nnamespace Reading\n"
            "theorem scale : (type_of% @Fixture.scaleMain) ↔ ∀ p u : Int, p ≠ 0 → (p * u = 0 ↔ u = 0) := sorry\n"
            "end Reading\n")


# Goldbach T07 in miniature: `0 < p` against `p ≠ 0`, about `p * u`. The reading holds at the release's definitions;
# with multiplication by `p` abstracted, a model that is multiplication only where `p ≠ -1` keeps the theorem and
# breaks the reading.
SCALE: guard_plan.Abstraction = guard_plan.Abstraction(
    symbol="scale", type="Int → Int → Int", original="fun p u => p * u",
    model="fun p u => if p = -1 then 0 else p * u",
    theorem="∀ p u : Int, 0 < p → (scale p u = 0 ↔ u = 0)",
    reading="∀ p u : Int, p ≠ 0 → (scale p u = 0 ↔ u = 0)",
    proof="(intro p u h; rw [if_neg (by omega : p ≠ -1)]; exact Fixture.scaleMain p u h)")


@pytest.mark.lean
def test_a_supplied_abstraction_separates_the_reading_in_the_abstracted_theory(tmp_path: Path) -> None:
    """#349: Lean checks the abstraction and keeps the theorem at the model; the search refutes the reading there, at
    the planner's point, with a replayed certificate. A wrong original or an unproved theorem stops it."""
    up = open_project(_fixture(tmp_path, retained=False), "fixture", elan=STAGE0_ELAN)
    lean = Lean(up, tmp_path / "cache")
    budget = loop.Budget(iterations=40)
    records: dict[str, abstraction.AbstractionRecord] = {}
    for module, case, given in (("Fixture.Solution", "kept", SCALE),
                                ("Fixture.Solution", "wrong", SCALE.model_copy(update={"original": "fun p u => u * p"})),
                                ("Fixture.Challenge", "sorry", SCALE)):
        reference = tmp_path / f"{case}.lean"
        reference.write_text(_scale_reference(module))
        ts = oracle(reference, upstream="fixture")
        [reading] = targets.add_readings(ts, {f"{case}/scale": "Fixture.scaleMain"})
        plan = guard_plan.plan(ts, lean, tmp_path / case / "plan", "Fixture.scaleMain")
        assert [[c.number() for c in point.values] for point in plan.pairs[0].points] == [[Fraction(-1)]]
        records[case] = abstraction.run(ts, lean, tmp_path / case / "abstraction", "Fixture.scaleMain", reading,
                                        "scale", given, budget, plan=plan)
    kept = records["kept"]
    assert kept.status == "separated", kept
    assert kept.check.kept_by == SCALE.proof and set(kept.check.axioms) <= {"propext", "Quot.sound",
                                                                             "Classical.choice"}
    assert dict(json.loads(kept.assignment or "[]"))["p"] == "-1:ℤ" and kept.supplied == SCALE
    assert kept.draws is not None and kept.draws <= 8
    assert records["wrong"].status == "not-an-abstraction" and not records["wrong"].check.theorem_instance
    assert records["wrong"].draws is None
    assert records["sorry"].status == "nonstandard-axioms" and "sorryAx" in records["sorry"].check.axioms


def _always(tmp_path: Path) -> tuple[bindings.Reference, published.Declaration]:
    reference = tmp_path / "Reference.lean"
    reference.write_text(ALWAYS)
    ref = bindings.Reference(upstream="fixture", solution_module="Fixture.Solution", theorem="Fixture.alwaysMain",
                             oracle=reference, claims=("always",))
    release = published.Declaration(upstream=ref.upstream, solution_module=ref.solution_module, theorem=ref.theorem,
                                    challenge_modules=("Fixture.Challenge",), comparator_configs=("comparator.json",))
    return ref, release


def _reject(out: Path) -> statement_separate.EditRecord:
    report = statement_separate.SeparationReport.model_validate_json((out / "separation.json").read_text())
    assert report.identity_clean
    return next(r for r in report.records if r.guard is not None and r.guard.replacement == "reject")


@pytest.mark.lean
def test_a_planned_point_separates_a_true_reading_unless_a_retained_lemma_forbids_it(tmp_path: Path) -> None:
    """Acceptance example 1 (separation): `P p := True` guarded at the planned 17; a retained `P 17` rejects that."""
    ref, release = _always(tmp_path)
    up = open_project(_fixture(tmp_path, retained=False), "fixture", elan=STAGE0_ELAN)
    budget = loop.Budget(iterations=40)
    # Without the planner every value of the table violates `17 ≤ p`: no guard is reachable.
    plain = statement_separate.run_published(ref, up, tmp_path / "plain", budget, declaration=release,
                                             statement_claims=("always",))
    assert plain.status == "no-reachable-guard", plain.detail
    planned = statement_separate.run_published(ref, up, tmp_path / "planned", budget, declaration=release,
                                               statement_claims=("always",), planner=True)
    assert planned.status == "eligible", planned.detail
    assert {(a.guard.choice.slot if a.guard.choice else None, a.guard.replacement, a.planned)
            for a in planned.attempts} == {("17", "accept", True), ("17", "reject", True)}
    reject = _reject(tmp_path / "planned")
    assert reject.status == "survivor", reject.detail
    assert reject.separations and all(dict(json.loads(f.assignment or "[]"))["p"] == "17:ℤ" and f.guard_in_object
                                      for f in reject.separations)
    edit = tmp_path / "planned" / "edits" / reject.id
    rows = loop.recheck(edit / "fuzz", Lean(up, tmp_path / "replay"), edit / "overlay", 1)
    assert {r[1] for r in rows} == {"refuted"}

    retained = open_project(_fixture(tmp_path, retained=True), "fixture", elan=STAGE0_ELAN)
    # The mutable symbol and the replacement supplied: the point guards only `Always` with `reject`, and the
    # attempt and the plan say so.
    guard = published_guards.SuppliedGuard(declaration="Fixture.Always", parameter="_p", replacement="reject")
    given = guard_plan.Supplied(theorem=ref.theorem, claim="always", guard=guard)
    kept = statement_separate.run_published(ref, retained, tmp_path / "kept", budget, declaration=release,
                                            statement_claims=("always",), planner=True, supplied=[given])
    assert kept.status == "eligible", kept.detail
    assert {(a.guard.replacement, a.planned, a.supplied) for a in kept.attempts} == {("reject", True, True)}
    [recorded] = guard_plan.PlanOutput.model_validate_json(
        (tmp_path / "kept" / "plan" / guard_plan.PLAN_FILE).read_text()).pairs
    assert (recorded.guard, recorded.alignment) == (guard, "automatic")
    reject = _reject(tmp_path / "kept")
    assert reject.status in ("broken", "not-surviving") and not reject.separations, reject.status
