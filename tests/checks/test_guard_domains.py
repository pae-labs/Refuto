"""Guards beyond `Nat`: negative, fractional and empty values through screening, compilation, search and replay."""
import json
import random
import shutil
from fractions import Fraction
from itertools import islice
from pathlib import Path

import pytest

from conftest import FIXTURES, STAGE0_ELAN, lake_build
from refuto.checks import published_guards, statement_separate
from refuto.kernel.lean import Lean
from refuto.kernel.project import open_project
from refuto.release import bindings, published
from refuto.release.edits import Guard, GuardChoice, GuardDomain
from refuto.search import catalog, loop
from refuto.kernel import targets

PREDICATES: str = """notation "ℕ" => Nat
notation "ℤ" => Int
notation "ℚ" => Rat
namespace Fixture
abbrev zmarker (_tag : Bool) (z : Int) : Prop := True
abbrev qmarker (_tag : Bool) (q : Rat) : Prop :=
  True ∧
    True -- a body over two lines
abbrev lmarker (_tag : Bool) (l : List Nat) : Prop := True
def implicitly {k : Int} (w : Int) : Prop := k = k ∧ w = w
end Fixture
"""

READINGS: str = """-- fuzz-upstream: fixture
-- fuzz-close: (simp [Reading.zRead, Reading.qRead, Reading.lRead, Fixture.zmarker, Fixture.qmarker, Fixture.lmarker, Fixture.implicitly] at *; done)
import Fixture.Challenge
namespace Reading
def zRead (z : Int) : Prop := Fixture.zmarker false z
def qRead (q : Rat) : Prop := Fixture.qmarker false q
def lRead (l : List Nat) : Prop := Fixture.lmarker false l
theorem zclaim : True ↔ ∀ z : Int, zRead z := sorry
theorem qclaim : True ↔ ∀ q : Rat, qRead q := sorry
theorem lclaim : True ↔ ∀ l : List Nat, lRead l := sorry
theorem pair : True ↔ ∀ (a : Int) (z : Int), a = a → zRead z := sorry
theorem literal : True ↔ Fixture.zmarker false (-1) := sorry
theorem nonneg : True ↔ ∀ z : Int, 0 ≤ z → zRead z := sorry
theorem hidden : True ↔ ∀ w : Int, @Fixture.implicitly 0 w := sorry
end Reading
"""
CLAIMS: tuple[str, ...] = ("zclaim", "qclaim", "lclaim", "pair", "literal", "nonneg", "hidden")


def test_the_empty_objects_are_the_catalogs() -> None:
    """The guard's object for an empty collection is the one the search enumerates, key for key."""
    nat = targets.FixedType(name="Nat")
    cons = targets.Constructor(name="List.cons", fields=(
        targets.ConstructorField(name="head", info="explicit", is_prop=False, type_spec=nat),
        targets.ConstructorField(name="tail", info="explicit", is_prop=False, type_spec=targets.SelfType())))
    lists = targets.InductiveType(name="List", constructors=(targets.Constructor(name="List.nil", fields=()), cons))
    domains: tuple[tuple[targets.BinderType, GuardDomain], ...] = (
        (targets.FinsetType(element=nat), "Finset"), (targets.SetType(element=nat), "Set"), (lists, "List"))
    for spec, domain in domains:
        binder = targets.Binder(name="x", info="explicit", is_prop=False, type="T", type_spec=spec)
        sig = targets.Signature(universes=0, binders=(binder,))
        drawn = islice(catalog.enumerate_assignments(sig, random.Random(0), catalog.CATALOG), 20)
        keys = {c.key for d in drawn for _, c in d.assignment}
        assert published_guards.binder_domain(spec) == domain
        made = published_guards.guard_choice(domain, None)
        assert made is not None and made[0].key in keys and made[1].key == made[0].key


def test_numeric_choices_are_the_catalogs_numerals() -> None:

    record, choice = published_guards.guard_choice("Real", Fraction(1, 2)) or pytest.fail("no choice")
    assert (record.term, record.key, record.slot, record.number) == ("1/2", "1/2:ℝ", "half", (1, 2))
    assert choice.number == (1, 2)
    record, _ = published_guards.guard_choice("Int", Fraction(-1)) or pytest.fail("no choice")
    assert (record.term, record.key, record.slot) == ("-1", "-1:ℤ", "neg-one")
    assert published_guards.guard_choice("Int", Fraction(1, 2)) is None
    assert published_guards.slot(Fraction(-3, 4)) == "neg-3-over-4"


def test_legacy_integer_guards_read_as_nat() -> None:
    legacy = Guard.model_validate_json('{"declaration": "D", "parameter": "n", "value": 2, "replacement": "accept"}')
    assert legacy.domain == "Nat" and legacy.key() == "2:ℕ"
    assert legacy.model_dump_json() == '{"declaration":"D","parameter":"n","value":2,"replacement":"accept"}'
    choice = GuardChoice(domain="Rat", slot="half", term="1/2", key="1/2:ℚ", number=(1, 2))
    beyond = Guard(declaration="D", parameter="q", value=None, replacement="reject", choice=choice)
    assert Guard.model_validate_json(beyond.model_dump_json()) == beyond and beyond.key() == "1/2:ℚ"
    with pytest.raises(ValueError):
        Guard(declaration="D", parameter="q", value=1, replacement="reject", choice=choice)
    legacy_site = published_guards.Site.model_validate_json(
        '{"root": "R", "module": "M", "declaration": "D", "parameter": "n", "parameter_index": 0,'
        ' "ambiguous": false, "span": null, "binder": 0, "value": null}')
    assert legacy_site.domain == "Nat"


def test_an_unrelated_binder_with_the_same_value_is_not_the_guard() -> None:
    choice = GuardChoice(domain="Int", slot="neg-one", term="-1", key="-1:ℤ", number=(-1, 1))
    guard = Guard(declaration="D", parameter="z", value=None, replacement="reject", choice=choice)
    reach = published_guards.Reach(binders=["z"], literal=False)
    assert not statement_separate.guard_used(guard, reach, '[["a", "-1:ℤ"], ["z", "0:ℤ"]]')
    assert statement_separate.guard_used(guard, reach, '[["a", "0:ℤ"], ["z", "-1:ℤ"]]')
    nat = Guard(declaration="D", parameter="n", value=1, replacement="reject")
    assert not statement_separate.guard_used(nat, reach, '[["z", "1:ℤ"]]')


def test_the_guard_wraps_exactly_the_body_span(tmp_path: Path) -> None:
    lines = ["def P (q : Rat) : Prop :=", "  0 < q ∧", "    q < 1 -- trailing", "end"]
    body = published_guards.BodySpan(start=published_guards.Position(line=2, column=2),
                                     end=published_guards.Position(line=3, column=9))
    changed = published_guards.guarded_lines(lines, body, "q", "1/2", accept=False)
    assert changed == {1: "  q ≠ 1/2 ∧ (0 < q ∧", 2: "    q < 1) -- trailing"}
    path = tmp_path / "P.lean"
    path.write_text("\n".join(lines))
    program = published_guards.line_program(path, lines, changed)
    assert program is not None and "\\\\" not in program
    one = published_guards.BodySpan(start=published_guards.Position(line=2, column=2),
                                    end=published_guards.Position(line=2, column=9))
    assert published_guards.guarded_lines(lines, one, "q", "-1", accept=True) == {1: "  q = -1 ∨ (0 < q ∧)"}


def test_the_sites_document_round_trips() -> None:
    output = ("noise\n" + published_guards.SITES_TAG + "\t" + json.dumps({"sites": [{
        "root": "R", "module": "M", "declaration": "D", "parameter": "q", "parameter_index": 1, "ambiguous": False,
        "span": None, "binder": 0, "value": None, "domain": "Rat", "type": "ℚ", "element": None,
        "literal": {"kind": "number", "numerator": 1, "denominator": 2},
        "body": {"start": {"line": 2, "column": 2}, "end": {"line": 3, "column": 9}}}],
        "binders": [{"root": "R", "index": 0, "name": "q", "domain": "Rat"}]}) + "\n")
    doc = published_guards.parse_sites(output)
    [site] = doc.sites
    assert site.literal is not None and site.literal.value() == Fraction(1, 2)
    assert isinstance(site.body, published_guards.BodySpan)
    assert published_guards.lean_string('a"b\\c') == '"a\\"b\\\\c"'


@pytest.mark.lean
def test_guards_beyond_nat_compile_search_and_replay(tmp_path: Path) -> None:
    root = tmp_path / "project"
    shutil.copytree(FIXTURES / "project", root)
    source = root / "Fixture"
    (source / "Predicates.lean").write_text(PREDICATES)
    (source / "Support.lean").write_text(
        "import Fixture.Predicates\n"
        "theorem Fixture.supporting : Fixture.zmarker false 0 ∧ Fixture.lmarker false [1]"
        " := by decide\n")
    (source / "Solution.lean").write_text(
        "import Fixture.Support\ntheorem Fixture.publishedFact : True := by have := Fixture.supporting; trivial\n")
    (source / "Challenge.lean").write_text("import Fixture.Predicates\ntheorem Fixture.publishedFact : True := sorry\n")
    lake_build(root)
    up = open_project(root, "fixture", elan=STAGE0_ELAN)
    oracle = tmp_path / "Reference.lean"
    oracle.write_text(READINGS)
    ref = bindings.Reference(upstream="fixture", solution_module="Fixture.Solution", theorem="Fixture.publishedFact",
                             oracle=oracle, claims=CLAIMS)
    release = published.Declaration(upstream=ref.upstream, solution_module=ref.solution_module, theorem=ref.theorem,
                                    challenge_modules=("Fixture.Challenge",), comparator_configs=("comparator.json",))
    out = tmp_path / "separate"
    screened = statement_separate.run_published(ref, up, out, loop.Budget(iterations=60), declaration=release,
                                                statement_claims=CLAIMS)
    assert screened.status == "eligible", screened.detail
    sites = {(s.declaration, s.parameter): s for s in screened.sites}
    assert ("Fixture.implicitly", "k") not in sites and sites["Fixture.implicitly", "w"].domain == "Int"
    by_id = {a.id: a for a in screened.attempts}
    chosen = {(a.guard.declaration, a.guard.choice.slot if a.guard.choice else None, a.guard.replacement)
              for a in screened.attempts}
    assert {("Fixture.zmarker", "neg-one", "reject"), ("Fixture.zmarker", "zero", "reject"),
            ("Fixture.qmarker", "neg-one", "reject"), ("Fixture.qmarker", "half", "reject"),
            ("Fixture.lmarker", "empty", "reject")} <= chosen
    # An identifier names the slot, not the printed term.
    assert all("/" not in i and "∅" not in i for i in by_id)
    # The premise `0 ≤ z` rules -1 out for that reading, not for the others.
    negative = next(a for a in screened.attempts if a.guard.declaration == "Fixture.zmarker"
                    and a.guard.choice is not None and a.guard.choice.slot == "neg-one" and a.guard.replacement == "reject")
    assert "Reference/nonneg.reading" not in negative.readings
    assert negative.readings["Reference/literal.reading"].literal
    multiline = next(a for a in screened.attempts if a.guard.declaration == "Fixture.qmarker")
    assert multiline.sed.count("c\\") == 2

    result = statement_separate.SeparationReport.model_validate_json((out / "separation.json").read_text())
    assert result.identity_clean
    records = {r.id: r for r in result.records}
    zero = next(r for r in result.records if r.guard and r.guard.choice and r.guard.declaration == "Fixture.zmarker"
                and r.guard.choice.slot == "zero" and r.guard.replacement == "reject")
    assert zero.status == "not-surviving"
    found: dict[str, set[tuple[str, str | None]]] = {}
    for rid, record in records.items():
        if record.guard is None or record.guard.replacement != "reject" or record.guard.choice is None:
            continue
        if record.guard.choice.slot == "zero":
            continue
        assert record.status == "survivor", (rid, record.status, record.detail)
        found[f"{record.guard.declaration}:{record.guard.choice.slot}"] = {
            (f.claim, f.assignment) for f in record.separations if f.guard_in_object is not False}
    # The search reaches the negative, fractional and empty values and refutes the reading there.
    assert ("Reference/zclaim.reading", '[["z", "-1:ℤ"]]') in found["Fixture.zmarker:neg-one"]
    assert ("Reference/qclaim.reading", '[["q", "-1:ℚ"]]') in found["Fixture.qmarker:neg-one"]
    assert ("Reference/qclaim.reading", '[["q", "1/2:ℚ"]]') in found["Fixture.qmarker:half"]
    assert ("Reference/lclaim.reading", '[["l", "List.nil()"]]') in found["Fixture.lmarker:empty"]
    assert any(claim == "Reference/literal.reading" for claim, _ in found["Fixture.zmarker:neg-one"])
    # Each certificate replays against the edit's overlay alone.
    for rid, record in records.items():
        if record.separations:
            edit_dir = out / "edits" / rid
            rows = loop.recheck(edit_dir / "fuzz", Lean(up, out / "replay-cache"), edit_dir / "overlay", 1)
            assert {r[1] for r in rows} == {"refuted"}, rid
    print("attempts:", sorted(by_id))
    print("statuses:", sorted((r.id, r.status, len(r.separations)) for r in result.records))
