"""Drop and witness edits (06c): premise, conjunct and structure-field drops, and specialization witnesses for type
variables, function spaces and structures, from Lean's slots through the edit, compilation, search and replay."""
import json
import os
import shutil
import subprocess
from pathlib import Path

import pytest

from conftest import FIXTURES, STAGE0_ELAN, lake_build, recheck_published
from refuto.checks import drop_guards, guard_generators, published_guards, statement_separate, witness_guards
from refuto.kernel import targets
from refuto.kernel.choice import Choice
from refuto.kernel.lean import LocalLean
from refuto.kernel.project import Project, open_project
from refuto.kernel.retain import Theory
from refuto.release import bindings, published
from refuto.release.edits import Drop, Guard, GuardChoice
from refuto.search import catalog, loop

PREDICATES: str = """notation "ℕ" => Nat
namespace Fixture
structure Pos where
  n : Nat
  /-- A positive number. -/
  pos : 0 < n
structure Box where
  v : Nat
  ok : v < 10
def big (p : Pos) : Prop := 1 ≤ p.n
def boxed (b : Box) : Prop := b.v < 10
def both (n : Nat) : Prop := n < 5 ∧ 2 ≤ n
def guarded (n : Nat) : Prop := n ≠ 0 → 1 ≤ n
def unfolded (n : Nat) : Prop := n < 3 ∧ n < 4
def never (α : Type) : Prop := False
def poly (α : Type u) : Prop := False
def same (f : Nat → Nat) : Prop := f 0 = f 0
def lonely (α : Type) [Inhabited α] : Prop := False
end Fixture
"""

SUPPORT: str = """import Fixture.Predicates
def Fixture.someBox : Fixture.Box := ⟨1, by decide⟩
theorem Fixture.useUnfold : Fixture.unfolded 0 := by rw [Fixture.unfolded]; decide
theorem Fixture.supporting : True := trivial
"""

UNFOLD: str = ", ".join(f"Fixture.{p}" for p in ("big", "boxed", "both", "guarded", "unfolded", "never", "poly", "same", "lonely"))
READINGS: str = f"""-- fuzz-upstream: fixture
-- fuzz-close: (simp [{UNFOLD}] at *; done)
import Fixture.Challenge
namespace Reading
theorem big : True ↔ ∀ p : Fixture.Pos, Fixture.big p := sorry
theorem boxed : True ↔ ∀ b : Fixture.Box, Fixture.boxed b := sorry
theorem both : True ↔ ∀ n : Nat, Fixture.both n → n < 5 := sorry
theorem guarded : True ↔ ∀ n : Nat, Fixture.guarded n := sorry
theorem unfolded : True ↔ ∀ n : Nat, Fixture.unfolded n → n < 4 := sorry
theorem never : True ↔ ∀ α : Type, ¬ Fixture.never α := sorry
theorem poly : True ↔ ∀ α : Type, ¬ Fixture.poly α := sorry
theorem same : True ↔ ∀ f : Nat → Nat, Fixture.same f := sorry
theorem lonely : True ↔ ∀ α : Type, [Inhabited α] → ¬ Fixture.lonely α := sorry
end Reading
"""
CLAIMS: tuple[str, ...] = ("big", "boxed", "both", "guarded", "unfolded", "never", "poly", "same", "lonely")


MATHLIB_PREDICATES: str = """import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.ZMod.Defs

namespace MathPred
structure Square (G : Type) [Group G] where
  g : G
  /-- `g` is an involution. -/
  sq : g * g = 1
def central (G : Type) [Group G] : Prop := ∀ a b : G, a * b = b * a
def unit (G : Type) [Group G] (s : Square G) : Prop := s.g = 1 → s.g * s.g = 1
def doubling (f : ℕ → ℕ) : Prop := f 0 = 0 ∧ f 1 = 2
theorem root (G : Type) [Group G] (s : Square G) (f : ℕ → ℕ) : central G ∧ unit G s ∧ doubling f := sorry
end MathPred
"""


def _span(line: int, start: int, end_line: int, end: int) -> published_guards.BodySpan:
    return published_guards.BodySpan.model_validate(
        {"start": {"line": line, "column": start}, "end": {"line": end_line, "column": end}})


def test_a_deletion_keeps_every_line_and_column() -> None:
    lines = ["def P (n : Nat) : Prop := n < 5 ∧ 2 ≤ n", "structure S where", "  /-- doc -/", "  ok : True", "  m : Nat"]
    assert published_guards.deleted_lines(lines, _span(1, 26, 1, 34)) == {0: "def P (n : Nat) : Prop := 2 ≤ n"}
    assert published_guards.deleted_lines(lines, _span(1, 31, 1, 39)) == {0: "def P (n : Nat) : Prop := n < 5"}
    # A field binder with its doc comment: the lines stay, blank.
    assert published_guards.deleted_lines(lines, _span(3, 2, 4, 11)) == {2: "  ", 3: "           "}


def test_the_sites_document_carries_drops_and_structures() -> None:
    output = published_guards.SITES_TAG + "\t" + json.dumps({"sites": [], "binders": [], "boundaries": [
        {"module": "M", "declaration": "D", "body": {"start": {"line": 2, "column": 2}, "end": {"line": 2, "column": 9}},
         "unfolded_by": "M.lemma", "drops": [{"slot": "l2c2", "kind": "conjunct", "parameters": ["n"],
                                               "span": {"start": {"line": 2, "column": 2}, "end": {"line": 2, "column": 6}}}]}],
        "structures": [{"module": "M", "structure": "S", "fields": [
            {"field": "ok", "used_by": "M.mk", "use": "builds", "slot": "l3c2",
             "span": {"start": {"line": 3, "column": 2}, "end": {"line": 3, "column": 9}}},
            {"field": "le", "reason": "the field shares its binder with other fields"}]}]}) + "\n"
    doc = published_guards.parse_sites(output)
    assert doc.boundaries[0].drops[0].kind == "conjunct" and doc.boundaries[0].unfolded_by == "M.lemma"
    assert [f.field for f in doc.structures[0].fields] == ["ok", "le"] and doc.structures[0].fields[0].use == "builds"
    # A document from before drops still reads.
    assert published_guards.parse_sites(published_guards.SITES_TAG + '\t{"sites": [], "binders": []}\n').structures == []


def test_drop_and_witness_guards_read_back() -> None:
    drop = Guard(declaration="S", parameter="ok", value=None, replacement=None,
                 drop=Drop(kind="field", slot="l3c2", parameters=("p",), predicate="P"))
    assert Guard.model_validate_json(drop.model_dump_json()) == drop and drop.key() is None and drop.domain is None
    with pytest.raises(ValueError):
        Guard(declaration="S", parameter="ok", value=None, replacement="accept",
              drop=Drop(kind="field", slot="l3c2", parameters=()))
    choice = GuardChoice(domain="type", slot="w0", term="Fin 1", key="Fin 1", number=None)
    witness = Guard(declaration="P", parameter="α", value=None, replacement="accept", choice=choice)
    assert Guard.model_validate_json(witness.model_dump_json()) == witness and witness.key() == "Fin 1"
    assert witness_guards.guard_prefix("α", "Fin 1", "reject") == "α ≠ (Fin 1) ∧ ("
    assert Choice("(P.mk 0 ⦃⊢⦄)", "k", fields=(("x", "0"),)) == Choice("(P.mk 0 ⦃⊢⦄)", "k")
    assert guard_generators.GENERATORS[-2:] == (drop_guards.generate, witness_guards.generate)


def test_witnesses_are_the_catalogs_first_writable_objects() -> None:
    nat = targets.FixedType(name="Nat")
    types = witness_guards.witnesses("α", targets.SortType(is_prop=False, fits=(2, 5, 8)))
    assert [(w.choice.key, w.slot, w.accept) for w in types] == [("Fin 1", "w0", "α = (Fin 1) ∨ ("),
                                                                ("Fin 2", "w1", "α = (Fin 2) ∨ (")]
    assert len(witness_guards.witnesses("f", targets.ArrowType(domain=nat, codomain=nat))) == 2
    # `α : Type u`: the first sizes n ≥ 1 of the pool types, past `Empty`.
    sizes = witness_guards.size_witnesses("α", targets.SortType(is_prop=False))
    assert [(w.choice.key, w.slot, w.accept, w.reject) for w in sizes] == [
        ("ZMod 1", "card-1", "Nat.card α = 1 ∨ (", "Nat.card α ≠ 1 ∧ ("),
        ("ZMod 2", "card-2", "Nat.card α = 2 ∨ (", "Nat.card α ≠ 2 ∧ (")]

    def field(name: str, prop: bool) -> targets.ConstructorField:
        return targets.ConstructorField(name=name, info="explicit", is_prop=prop, type_spec=None if prop else nat)

    def structure(*fields: targets.ConstructorField) -> targets.InductiveType:
        return targets.InductiveType(name="P", constructors=(targets.Constructor(name="P.mk", fields=fields),))

    [first, _] = witness_guards.witnesses("p", structure(field("x", False), field("y", False)))
    assert first.choice.term == "(P.mk (0 : ℕ) (0 : ℕ))" and first.accept == "p = ((P.mk (0 : ℕ) (0 : ℕ))) ∨ ("
    # An object with a proof field is named by its data fields, equal by proof irrelevance.
    [proved, _] = witness_guards.witnesses("p", structure(field("x", False), field("h", True)))
    assert proved.choice.key == "P.mk(0:ℕ,⊢)" and proved.slot == "w0"
    assert (proved.accept, proved.reject) == ("(p.x = ((0 : ℕ))) ∨ (", "¬(p.x = ((0 : ℕ))) ∧ (")
    # An instance field is data the catalog leaves to Lean: such an object gives no witness.
    inst = targets.ConstructorField(name="inst", info="inst", is_prop=False, type_spec=nat)
    assert witness_guards.witnesses("p", structure(field("x", False), inst, field("h", True))) == []


def _binding(oracle: Path, claims: tuple[str, ...]) -> tuple[bindings.Reference, published.Declaration]:
    ref = bindings.Reference(upstream="fixture", solution_module="Fixture.Solution", theorem="Fixture.publishedFact",
                             oracle=oracle, claims=claims)
    return ref, published.Declaration(
        upstream=ref.upstream, solution_module=ref.solution_module, theorem=ref.theorem,
        challenge_modules=("Fixture.Challenge",), comparator_configs=("comparator.json",))


def _separate(tmp_path: Path, claims: tuple[str, ...], theory: Theory, root: Path | None = None,
              predicates: str = PREDICATES, readings: str = READINGS
              ) -> tuple[Path, Project, published_guards.Screening, statement_separate.SeparationReport]:
    """Build the fixture (the core-only one, or the project at `root`), screen it on `claims` and run the separation
    under `theory`."""
    if root is None:
        root = tmp_path / "project"
        shutil.copytree(FIXTURES / "project", root)
    source = root / "Fixture"
    source.mkdir(exist_ok=True)
    (source / "Predicates.lean").write_text(predicates)
    (source / "Support.lean").write_text(SUPPORT if predicates == PREDICATES else
                                         "import Fixture.Predicates\ntheorem Fixture.supporting : True := trivial\n")
    (source / "Solution.lean").write_text(
        "import Fixture.Support\ntheorem Fixture.publishedFact : True := by have := Fixture.supporting; trivial\n")
    (source / "Challenge.lean").write_text("import Fixture.Predicates\ntheorem Fixture.publishedFact : True := sorry\n")
    lake_build(root)
    up = open_project(root, "fixture", elan=STAGE0_ELAN)
    oracle = tmp_path / "Reference.lean"
    oracle.write_text(readings)
    ref, release = _binding(oracle, claims)
    out = tmp_path / "separate"
    screened = statement_separate.run_published(ref, up, out, loop.Budget(iterations=60), declaration=release,
                                                statement_claims=claims, theory=theory)
    assert screened.status == "eligible", screened.detail
    result = statement_separate.SeparationReport.model_validate_json((out / "separation.json").read_text())
    assert result.identity_clean
    return out, up, screened, result


def _replays(out: Path, up: Project, claims: tuple[str, ...], rid: str) -> None:
    """The certificates of the edit `rid` of the run `_separate` made check again."""
    ref, release = _binding(out.parent / "Reference.lean", claims)
    rows = recheck_published(ref, release, up, out, rid)
    assert {r[1] for r in rows} == {"refuted"}, rid


@pytest.mark.lean
def test_drop_and_witness_edits_compile_search_and_replay(tmp_path: Path) -> None:
    out, up, screened, result = _separate(tmp_path, CLAIMS, "module")
    drops = {(a.guard.declaration, a.guard.drop.kind, a.guard.drop.slot): a
             for a in screened.attempts if a.guard.drop is not None}
    assert set(drops) == {("Fixture.both", "conjunct", "l12c29"), ("Fixture.both", "conjunct", "l12c37"),
                          ("Fixture.guarded", "premise", "l13c32")}
    witnesses = {(a.guard.declaration, a.guard.replacement, a.guard.choice.slot): a for a in screened.attempts
                 if a.guard.choice is not None and a.guard.choice.domain in witness_guards.SHAPES}
    assert set(witnesses) == {(d, r, w) for d in ("Fixture.never", "Fixture.same", "Fixture.lonely", "Fixture.big",
                                                  "Fixture.boxed")
                              for r in ("accept", "reject") for w in ("w0", "w1")}
    # A class-polymorphic type variable takes only the pool types Lean finds the instance for.
    assert witnesses["Fixture.never", "accept", "w0"].guard.key() == "Empty"
    assert witnesses["Fixture.lonely", "accept", "w0"].guard.key() != "Empty"
    assert {a.guard.choice.domain for a in witnesses.values() if a.guard.choice is not None} == \
        {"type", "function", "structure"}
    # Drops come after the boundary edits, and witnesses after the drops.
    numbers = {kind: [int(a.id[1:4]) for a in group] for kind, group in
               (("drop", drops.values()), ("witness", witnesses.values()),
                ("other", [a for a in screened.attempts if a not in drops.values() and a not in witnesses.values()]))}
    assert max(numbers["other"]) < min(numbers["drop"]) and max(numbers["drop"]) < min(numbers["witness"])
    skipped = {(s.declaration, s.kind): s.reason for s in screened.skipped}
    assert skipped["Fixture.Box", "field"] == "Fixture.someBox builds it"
    assert skipped["Fixture.Pos", "field"].startswith("the module theory keeps every original theorem")
    assert skipped["Fixture.unfolded", "conjunct"] == "Fixture.useUnfold names an equation lemma of it"
    assert skipped["Fixture.poly", "witness"] == \
        "the type variable is universe-polymorphic and its module does not import Nat.card"

    records = {r.id: r for r in result.records}
    found: dict[str, set[tuple[str, str]]] = {}
    for attempt in [*drops.values(), *witnesses.values()]:
        record = records[attempt.id]
        assert record.status in ("survivor", "not-surviving"), (attempt.id, record.status, record.detail)
        found[attempt.id] = {(f.claim, f.assignment) for f in record.separations}
    # Each edit separates the reading it was made for.
    assert ("Reference/guarded.reading", '[["n", "0:ℕ"]]') in found[drops["Fixture.guarded", "premise", "l13c32"].id]
    assert ("Reference/both.reading", '[["n", "5:ℕ"]]') in found[drops["Fixture.both", "conjunct", "l12c29"].id]
    assert any(c == "Reference/never.reading" for c, _ in found[witnesses["Fixture.never", "accept", "w0"].id])
    assert any(c == "Reference/same.reading" for c, _ in found[witnesses["Fixture.same", "reject", "w0"].id])
    assert any(c == "Reference/lonely.reading" for c, _ in found[witnesses["Fixture.lonely", "accept", "w0"].id])
    # A structure with a proof field, guarded on its data fields: `Pos.mk 1` and `Box.mk 0` refute.
    assert any(c == "Reference/big.reading" for c, _ in found[witnesses["Fixture.big", "reject", "w1"].id])
    assert any(c == "Reference/boxed.reading" for c, _ in found[witnesses["Fixture.boxed", "reject", "w0"].id])
    for rid, record in records.items():
        if record.separations and record.guard is not None and (
                record.guard.drop is not None or (record.guard.choice is not None
                                                  and record.guard.choice.domain in witness_guards.SHAPES)):
            _replays(out, up, CLAIMS, rid)
    print("attempts:", sorted(a.id for a in screened.attempts))
    print("statuses:", sorted((r.id, r.status, len(r.separations)) for r in result.records))


@pytest.mark.lean
def test_a_field_drop_separates_under_the_main_theory(tmp_path: Path) -> None:
    """Under `main` the edit keeps only the target, so dropping `Pos.pos` (and its projection theorem) is kept, and
    the search refutes `∀ p : Pos, 1 ≤ p.n` at `Pos.mk 0`."""
    out, up, screened, result = _separate(tmp_path, ("big",), "main")
    [field] = [a for a in screened.attempts if a.guard.drop is not None]
    assert field.id.endswith("-field-l5c2-drop") and field.guard.declaration == "Fixture.Pos"
    assert field.guard.parameter == "pos" and field.module == "Fixture.Predicates"
    assert field.guard.drop is not None and field.guard.drop.predicate == "Fixture.big"
    record = next(r for r in result.records if r.id == field.id)
    assert record.status == "survivor", (record.status, record.detail)
    assert any(f.claim == "Reference/big.reading" for f in record.separations)
    _replays(out, up, ("big",), field.id)


@pytest.mark.local_lean
@pytest.mark.skipif(not os.environ.get("REFUTO_MATHLIB"), reason="set REFUTO_MATHLIB=<Lake package with Mathlib>")
def test_mathlib_drops_and_witnesses_compile(tmp_path: Path) -> None:
    """On Mathlib: a field of a structure over a class-polymorphic type, a premise and conjuncts are drops; a type
    variable with a `Group` instance and a function space take catalog witnesses; every edit compiles."""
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
    drops = {(d.declaration, s.kind, s.slot) for d in doc.boundaries for s in d.drops}
    assert drops == {("MathPred.unit", "premise", "l11c55"), ("MathPred.doubling", "conjunct", "l12c35"),
                     ("MathPred.doubling", "conjunct", "l12c45")}
    [square] = doc.structures
    assert [(f.field, f.slot, f.used_by) for f in square.fields] == [("sq", "l8c2", None)]
    shapes = {(s.declaration, s.parameter): (s.shape, s.closed, s.structure) for s in doc.sites if s.domain == "other"}
    assert shapes == {("MathPred.central", "G"): ("type", True, None), ("MathPred.unit", "G"): ("type", True, None),
                      ("MathPred.unit", "s"): ("structure", False, "MathPred.Square"),
                      ("MathPred.doubling", "f"): ("function", True, None)}
    lines = MATHLIB_PREDICATES.split("\n")
    edits = [published_guards.deleted_lines(lines, s.span) for d in doc.boundaries for s in d.drops]
    edits += [published_guards.deleted_lines(lines, f.span) for f in square.fields if f.span is not None]
    nat = targets.FixedType(name="Nat")
    groups = tuple(i for i, t in enumerate(catalog.CATALOG.pool) if t.term.startswith("Multiplicative (ZMod"))
    group = witness_guards.witnesses("G", targets.SortType(is_prop=False, fits=groups))
    functions = witness_guards.witnesses("f", targets.ArrowType(domain=nat, codomain=nat))
    assert [w.choice.term for w in group] == ["Multiplicative (ZMod 1)", "Multiplicative (ZMod 2)"]
    assert len(functions) == 2
    for site in doc.sites:
        if site.shape in ("type", "function") and isinstance(site.body, published_guards.BodySpan):
            for witness in group if site.shape == "type" else functions:
                for replacement in published_guards.REPLACEMENTS:
                    edits.append(published_guards.wrapped_lines(lines, site.body, witness.prefix(replacement)))
    assert len(edits) == 4 + 3 * 4
    for changed in edits:
        edited = "\n".join(changed.get(i, line) for i, line in enumerate(lines))
        got = compiles(edited, None)
        assert got.returncode == 0, (changed, got.stdout + got.stderr)


MATHLIB_SIZED: str = """import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.ZMod.Defs
universe u
namespace Fixture
def poly (α : Type u) : Prop := False
end Fixture
"""
MATHLIB_SIZED_READINGS: str = """-- fuzz-upstream: fixture
-- fuzz-close: (simp [Fixture.poly] at *; done)
import Fixture.Challenge
namespace Reading
theorem poly : True ↔ ∀ α : Type, ¬ Fixture.poly α := sorry
end Reading
"""


def _mathlib_project(tmp_path: Path, package: Path) -> Path:
    """A Lake project with the Mathlib of `package`: its packages copied (by reference where the file system allows,
    so its builds are reused), its manifest and toolchain, and a `Fixture` library."""
    root = tmp_path / "project"
    (root / ".lake").mkdir(parents=True)
    subprocess.run(["cp", "-a", "--reflink=auto", str(package / ".lake" / "packages"), str(root / ".lake")], check=True)
    for name in ("lake-manifest.json", "lean-toolchain"):
        shutil.copy(package / name, root / name)
    shutil.copy(FIXTURES / "project" / "comparator.json", root / "comparator.json")
    manifest = json.loads((package / "lake-manifest.json").read_text())
    mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
    (root / "lakefile.toml").write_text(
        f'name = "{manifest["name"]}"\n\n[[require]]\nname = "mathlib"\ngit = "{mathlib["url"]}"\n'
        f'rev = "{mathlib["rev"]}"\n\n[[lean_lib]]\nname = "Fixture"\n')
    return root


@pytest.mark.lean
@pytest.mark.skipif(not os.environ.get("REFUTO_MATHLIB"), reason="set REFUTO_MATHLIB=<Lake package with Mathlib>")
def test_a_universe_polymorphic_type_variable_is_guarded_on_its_size(tmp_path: Path) -> None:
    """`α : Type u` with `Nat.card` imported: the guards `Nat.card α = n ∨ body` compile, the search refutes the
    reading at the pool type of that size, and the certificate replays."""
    root = _mathlib_project(tmp_path, Path(os.environ["REFUTO_MATHLIB"]))
    out, up, screened, result = _separate(tmp_path, ("poly",), "module", root, MATHLIB_SIZED, MATHLIB_SIZED_READINGS)
    sized = {(a.guard.replacement, a.guard.choice.slot): a for a in screened.attempts if a.guard.choice is not None}
    assert set(sized) == {(r, s) for r in ("accept", "reject") for s in ("card-1", "card-2")}
    accept = sized["accept", "card-1"]
    assert accept.id.endswith("-witness-l5p0-accept-type-card-1") and accept.guard.key() is not None
    record = next(r for r in result.records if r.id == accept.id)
    assert record.status == "survivor", (record.status, record.detail)
    assert any(f.claim == "Reference/poly.reading" for f in record.separations)
    _replays(out, up, ("poly",), accept.id)
    print("statuses:", sorted((r.id, r.status, len(r.separations)) for r in result.records))
