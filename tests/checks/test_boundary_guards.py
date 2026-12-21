"""Boundary edits (06b): threshold flips, signs, empty ranges and cardinality boundaries, from Lean's slots
through the edit, compilation, search and replay."""
import json
import os
import shutil
import subprocess
from pathlib import Path

import pytest

from conftest import FIXTURES, STAGE0_ELAN, lake_build
from refuto.checks import boundary_guards, guard_generators, published_guards, statement_separate
from refuto.kernel.lean import Lean, LocalLean
from refuto.kernel.project import open_project
from refuto.release import bindings, published
from refuto.release.edits import Boundary, Guard, GuardChoice
from refuto.search import loop

PREDICATES: str = """notation "ℕ" => Nat
notation "ℤ" => Int
namespace Fixture
def below (n : Nat) : Prop := n ≤ 3
def nonneg (z : Int) : Prop := 0 ≤ z
def upto (n : Nat) : Prop := ∀ i ∈ List.range n, i < n
def pair (l : List Nat) : Prop := l.length = 2
def shadow (n : Nat) : Prop := (fun n => n < 3) n
end Fixture
"""

READINGS: str = """-- fuzz-upstream: fixture
-- fuzz-close: (simp [Fixture.below, Fixture.nonneg, Fixture.upto, Fixture.pair, Fixture.shadow] at *; done)
import Fixture.Challenge
namespace Reading
theorem below : True ↔ ∀ n : Nat, n ≤ 3 → Fixture.below n := sorry
theorem nonneg : True ↔ ∀ z : Int, 0 ≤ z → Fixture.nonneg z := sorry
theorem negative : True ↔ ∀ z : Int, z < 0 → ¬ Fixture.nonneg z := sorry
theorem upto : True ↔ ∀ n : Nat, Fixture.upto n := sorry
theorem pair : True ↔ ∀ l : List Nat, l.length = 2 → Fixture.pair l := sorry
theorem shadow : True ↔ ∀ n : Nat, Fixture.shadow n ∨ 3 ≤ n := sorry
end Reading
"""
CLAIMS: tuple[str, ...] = ("below", "nonneg", "negative", "upto", "pair", "shadow")

MATHLIB_PREDICATES: str = """import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat

open Finset

namespace MathPred
def triple (s : Finset Nat) : Prop := s.card = 3
def pairHash (s : Finset Nat) : Prop := #s = 2
def small (s : Finset Nat) (k : Nat) : Prop := Finset.card s ≤ 4 ∧ s.card < k
def sums (n : Nat) : Prop := ∀ i ∈ range n, i < 10
def window (a b : Nat) : Prop := ∀ i ∈ Finset.Icc a b, a ≤ i
def window2 (a : Nat) : Prop := (Finset.Ico 1 a).card = 2
theorem root (s : Finset Nat) (k n a b : Nat) :
    triple s ∧ pairHash s ∧ small s k ∧ sums n ∧ window a b ∧ window2 a := sorry
end MathPred
"""


def _slot(kind: str, line: int, column: int, end: int, **extra: object) -> published_guards.BoundarySlot:
    span = {"start": {"line": line, "column": column}, "end": {"line": line, "column": end}}
    return published_guards.BoundarySlot.model_validate(
        {"slot": f"l{line}c{column}", "kind": kind, "span": span, "parameters": ["n"], "shadowed": [], **extra})


def test_the_sites_document_carries_boundary_slots() -> None:
    output = published_guards.SITES_TAG + "\t" + json.dumps({"sites": [], "binders": [], "boundaries": [
        {"module": "M", "declaration": "D", "body": {"start": {"line": 2, "column": 2}, "end": {"line": 2, "column": 9}},
         "slots": [{"slot": "l2c4", "kind": "threshold", "span": {"start": {"line": 2, "column": 4},
                                                                  "end": {"line": 2, "column": 5}},
                    "parameters": ["n"], "shadowed": [], "relation": "lt", "parameter": "n", "literal": 3}]},
        {"module": "M", "declaration": "E", "reason": "not a def or abbrev"}]}) + "\n"
    doc = published_guards.parse_sites(output)
    [first, second] = doc.boundaries
    assert first.slots[0].literal == 3 and second.reason == "not a def or abbrev" and not second.slots
    # A document from before boundary slots still reads.
    assert published_guards.parse_sites(published_guards.SITES_TAG + '\t{"sites": [], "binders": []}\n').boundaries == []


def test_each_slot_kind_edits_only_its_span() -> None:
    lines = ["def P (n : Nat) (l : List Nat) : Prop :=", "  n < 3 ∧ l.length = 0 ∧ ∀ i ∈ List.range n, i < 9"]
    body = published_guards.BodySpan.model_validate({"start": {"line": 2, "column": 2}, "end": {"line": 2, "column": 50}})
    flip = boundary_guards._mutations(_slot("threshold", 2, 4, 5, relation="lt", parameter="n", literal=3), body, lines)
    assert flip == [("nonstrict", {1: "  n ≤ 3 ∧ l.length = 0 ∧ ∀ i ∈ List.range n, i < 9"})]
    card = boundary_guards._mutations(_slot("cardinality", 2, 21, 22, relation="eq", literal=0), body, lines)
    assert card == [("plus-one", {1: "  n < 3 ∧ l.length = 1 ∧ ∀ i ∈ List.range n, i < 9"})]  # no -1
    empty = {"relation": "eq", "negated": False, "left": {"parameter": "n"}, "right": {"number": 0}}
    ranged = dict(boundary_guards._mutations(_slot("range", 2, 31, 43, form="List.range", empty=empty), body, lines))
    assert ranged["accept"] == {1: "  (n = 0) ∨ (n < 3 ∧ l.length = 0 ∧ ∀ i ∈ List.range n, i < 9)"}
    assert ranged["reject"] == {1: "  (n ≠ 0) ∧ (n < 3 ∧ l.length = 0 ∧ ∀ i ∈ List.range n, i < 9)"}
    interval = published_guards.EmptyRange.model_validate(
        {"relation": "le", "negated": True, "left": {"number": -1}, "right": {"parameter": "b"}})
    assert boundary_guards.emptiness(interval) == ("¬((-1) ≤ b)", "(-1) ≤ b")
    with pytest.raises(ValueError):
        boundary_guards._mutations(_slot("threshold", 2, 4, 5), body, lines)


def test_a_boundary_guard_has_no_value_and_reads_back() -> None:
    boundary = Boundary(kind="threshold", slot="l3c30", mutation="strict", parameters=("n",))
    choice = GuardChoice(domain="Nat", slot="3", term="3", key="3:ℕ", number=(3, 1))
    guard = Guard(declaration="D", parameter="n", value=None, replacement=None, choice=choice, boundary=boundary)
    assert Guard.model_validate_json(guard.model_dump_json()) == guard and guard.key() == "3:ℕ"
    wide = Guard(declaration="D", parameter="l", value=None, replacement=None,
                 boundary=Boundary(kind="cardinality", slot="l4c40", mutation="plus-one", parameters=("l",)))
    assert wide.key() is None and wide.domain is None
    with pytest.raises(ValueError):
        Guard(declaration="D", parameter="n", value=3, replacement=None, boundary=boundary)
    with pytest.raises(ValueError):
        Guard(declaration="D", parameter="n", value=3, replacement=None)
    assert guard_generators.GENERATORS[2] is boundary_guards.generate


@pytest.mark.lean
def test_boundary_edits_compile_search_and_replay(tmp_path: Path) -> None:
    root = tmp_path / "project"
    shutil.copytree(FIXTURES / "project", root)
    source = root / "Fixture"
    (source / "Predicates.lean").write_text(PREDICATES)
    (source / "Support.lean").write_text("import Fixture.Predicates\ntheorem Fixture.supporting : True := trivial\n")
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
    boundary = {(a.guard.declaration, a.guard.boundary.kind, a.guard.boundary.mutation): a
                for a in screened.attempts if a.guard.boundary is not None}
    assert set(boundary) == {
        ("Fixture.below", "threshold", "strict"),
        ("Fixture.nonneg", "sign", "strict"), ("Fixture.nonneg", "sign", "accept"), ("Fixture.nonneg", "sign", "reject"),
        ("Fixture.upto", "range", "accept"), ("Fixture.upto", "range", "reject"),
        ("Fixture.pair", "cardinality", "minus-one"), ("Fixture.pair", "cardinality", "plus-one")}
    # Every boundary edit is numbered after the value guards, and its identifier names Lean's slot.
    first = min(int(a.id[1:4]) for a in boundary.values())
    assert all(int(a.id[1:4]) < first for a in screened.attempts if a.guard.boundary is None)
    threshold = boundary["Fixture.below", "threshold", "strict"]
    assert threshold.guard.boundary is not None and threshold.id.endswith(
        f"-threshold-{threshold.guard.boundary.slot}-strict")
    assert threshold.guard.choice is not None and threshold.guard.key() == "3:ℕ"
    # The body of `shadow` binds `n` again: Lean names the slot, and it gives no edit.
    assert [(s.declaration, s.kind) for s in screened.skipped] == [("Fixture.shadow", "threshold")]

    result = statement_separate.SeparationReport.model_validate_json((out / "separation.json").read_text())
    assert result.identity_clean
    records = {r.id: r for r in result.records}
    found: dict[tuple[str, str, str], set[tuple[str, str]]] = {}
    for key, attempt in boundary.items():
        record = records[attempt.id]
        assert record.status in ("survivor", "not-surviving"), (attempt.id, record.status, record.detail)
        found[key] = {(f.claim, f.assignment) for f in record.separations}
    # Each kind separates its reading exactly at the boundary it moves.
    assert ("Reference/below.reading", '[["n", "3:ℕ"]]') in found["Fixture.below", "threshold", "strict"]
    assert ("Reference/nonneg.reading", '[["z", "0:ℤ"]]') in found["Fixture.nonneg", "sign", "strict"]
    assert any(claim == "Reference/negative.reading" for claim, _ in found["Fixture.nonneg", "sign", "accept"])
    assert ("Reference/upto.reading", '[["n", "0:ℕ"]]') in found["Fixture.upto", "range", "reject"]
    assert any(claim == "Reference/pair.reading" for claim, _ in found["Fixture.pair", "cardinality", "plus-one"])
    assert any(claim == "Reference/pair.reading" for claim, _ in found["Fixture.pair", "cardinality", "minus-one"])
    for rid, record in records.items():
        if record.separations and record.guard is not None and record.guard.boundary is not None:
            edit_dir = out / "edits" / rid
            rows = loop.recheck(edit_dir / "fuzz", Lean(up, out / "replay-cache"), edit_dir / "overlay", 1)
            assert {r[1] for r in rows} == {"refuted"}, rid
    print("attempts:", sorted(a.id for a in screened.attempts))
    print("statuses:", sorted((r.id, r.status, len(r.separations)) for r in result.records))


@pytest.mark.local_lean
@pytest.mark.skipif(not os.environ.get("REFUTO_MATHLIB"), reason="set REFUTO_MATHLIB=<Lake package with Mathlib>")
def test_mathlib_cardinality_and_range_slots_compile(tmp_path: Path) -> None:
    """On Mathlib's `Finset`: `s.card`, `#s`, `Finset.card s`, `(t).card`, `range` under `open Finset`, `Icc` and
    `Ico` are slots, and every edit of each slot compiles."""
    runner = LocalLean(Path(os.environ["REFUTO_LEAN"]), Path(os.environ["REFUTO_MATHLIB"]))
    assert runner.env is not None
    job, lib = tmp_path / "job", tmp_path / "job" / "lib"
    lib.mkdir(parents=True)
    runner.env = {**runner.env, "LEAN_PATH": f"{lib}:{runner.env['LEAN_PATH']}"}

    def compiles(text: str, out: Path | None) -> subprocess.CompletedProcess[str]:
        (job / "MathPred.lean").write_text(text)
        flags = ["-o", str(out)] if out is not None else []
        return subprocess.run([str(runner.executable), *flags, "MathPred.lean"], cwd=job, env=runner.env,
                              capture_output=True, text=True, timeout=900)

    assert compiles(MATHLIB_PREDICATES, lib / "MathPred.olean").returncode == 0
    result = runner.run(job, "import Lean\nimport MathPred\n" + published_guards.SITES.read_text() + "\n"
                        + published_guards.sites_command(["MathPred.root"], ["MathPred"], {"MathPred": "MathPred.lean"}))
    assert result.returncode == 0, result.output
    doc = published_guards.parse_sites(result.output)
    found = {(d.declaration, s.kind, s.form, s.literal) for d in doc.boundaries for s in d.slots}
    assert found == {
        ("MathPred.triple", "cardinality", "Finset.card", 3), ("MathPred.pairHash", "cardinality", "Finset.card", 2),
        ("MathPred.small", "threshold", None, None), ("MathPred.small", "cardinality", "Finset.card", 4),
        ("MathPred.sums", "range", "Finset.range", None), ("MathPred.window", "range", "Finset.Icc", None),
        ("MathPred.window2", "range", "Finset.Ico", None), ("MathPred.window2", "cardinality", "Finset.card", 2)}
    lines = MATHLIB_PREDICATES.split("\n")
    for decl in doc.boundaries:
        assert decl.body is not None
        for slot in decl.slots:
            for mutation, changed in boundary_guards._mutations(slot, decl.body, lines):
                edited = "\n".join(changed.get(i, line) for i, line in enumerate(lines))
                got = compiles(edited, None)
                assert got.returncode == 0, (decl.declaration, slot.slot, mutation, got.stdout + got.stderr)
