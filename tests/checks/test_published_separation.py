"""The unsampled path discovers, compiles and independently replays a published edit."""
from pathlib import Path

import pytest

from conftest import FIXTURES, STAGE0_ELAN, lake_build
from refuto.audit import report
from refuto.checks import gamma, statement_separate
from refuto.kernel.lean import Lean
from refuto.kernel.project import open_project
from refuto.release import bindings, published
from refuto.search import loop

# The `Nat` guards this fixture gives, as the release before guards beyond `Nat` gave them: identifiers and
# line edits stay the same.
NAT_ATTEMPTS: list[tuple[str, str]] = [
    (f"q00{i}-guard-l5-{replacement}-{value}",
     f"s/) (_n : Nat) : Prop := True/) (_n : Nat) : Prop := if _n = {value} then {word} else True/")
    for i, (value, replacement, word) in enumerate(
        [(0, "accept", "True"), (0, "reject", "False"), (1, "accept", "True"), (1, "reject", "False")], start=1)]
# The records the same release gave: edit, status, and the refuted assignments with their guard diagnostic.
NAT_RECORDS: list[tuple[str, str, list[tuple[str, bool | None]]]] = [
    ("identity", "survivor", []),
    ("q001-guard-l5-accept-0", "survivor", []),
    ("q002-guard-l5-reject-0", "not-surviving", []),
    ("q003-guard-l5-accept-1", "survivor", []),
    ("q004-guard-l5-reject-1", "survivor", [('[["n", "0:ℕ"]]', False), ('[["n", "1:ℕ"]]', True),
                                            ('[["n", "2:ℕ"]]', False), ('[["n", "3:ℕ"]]', False)]),
]


@pytest.mark.lean
def test_unsampled_published_separation(tmp_path: Path) -> None:
    root = tmp_path / "project"
    root.mkdir()
    for name in ("lean-toolchain", "lake-manifest.json"):
        (root / name).write_bytes((FIXTURES / "project" / name).read_bytes())
    (root / "lakefile.toml").write_text(
        'name = "fixture"\nleanOptions = {autoImplicit = false}\n[[lean_lib]]\nname = "Fixture"\nsrcDir = "src"\n'
        '[[lean_lib]]\nname = "Unused"\nsrcDir = "other"\n')
    source = root / "src" / "Fixture"
    source.mkdir(parents=True)
    (source / "Predicates.lean").write_text(
        "notation \"ℕ\" => Nat\n"
        "namespace Fixture.Inner\n"
        "def dummy : Prop := True\n"
        "end Inner\n"
        "abbrev marker (_tag : Bool) (_n : Nat) : Prop := True\n"
        "def irrelevant (_n : Nat) : Prop := True\n"
        "def other (n : Nat) : Prop := n = n\n"
        "end Fixture\n")
    (source / "Support.lean").write_text(
        "import Fixture.Predicates\n"
        "theorem Fixture.supporting : Fixture.marker false 0 := trivial\n"
        "theorem Fixture.otherSupporting : Fixture.marker true 0 := trivial\n")
    (source / "Solution.lean").write_text(
        "import Fixture.Support\n"
        "theorem Fixture.publishedFact : True := Fixture.supporting\n")
    (source / "Challenge.lean").write_text(
        "import Fixture.Predicates\n"
        "theorem Fixture.publishedFact : True := sorry\n")
    (root / "src" / "Fixture.lean").write_text("import Fixture.Solution\n")
    lake_build(root)
    up = open_project(root, "fixture", elan=STAGE0_ELAN)

    oracle = tmp_path / "Reference.lean"
    oracle.write_text(
        "-- fuzz-upstream: fixture\n"
        "-- fuzz-close: (simp [Reading.asRead, Fixture.marker] at *; done)\n"
        "import Fixture.Challenge\n"
        "namespace Reading\n"
        "def asRead (n : Nat) : Prop := Fixture.marker false n\n"
        "theorem claim : Fixture.marker false 1 ↔ ∀ n : Nat, asRead n := sorry\n"
        "theorem unrelated : @Eq (Fixture.marker false 1) (by exact True.intro) (by exact True.intro) := sorry\n"
        "theorem computed : True ↔ ∀ n : Nat, Fixture.other (n + 1) := sorry\n"
        "theorem infeasible : True ↔ ∀ n : Nat, 3 < n → asRead n := sorry\n"
        "end Reading\n")
    ref = bindings.Reference(upstream="fixture", solution_module="Fixture.Solution", theorem="Fixture.publishedFact",
                             oracle=oracle, claims=("claim",))
    release = published.Declaration(upstream=ref.upstream, solution_module=ref.solution_module, theorem=ref.theorem,
                                    challenge_modules=("Fixture.Challenge",), comparator_configs=("fixture.json",))

    unsupported = tmp_path / "unsupported"
    skipped = statement_separate.run_published(ref.model_copy(update={"claims": ("computed",)}), up, unsupported,
                                               loop.Budget(iterations=4), declaration=release,
                                               statement_claims=("computed",))
    assert skipped.status == "no-reachable-guard"
    assert not (unsupported / "edits").exists()
    infeasible = statement_separate.run_published(ref.model_copy(update={"claims": ("infeasible",)}), up,
        tmp_path / "infeasible", loop.Budget(iterations=4), declaration=release,
                                               statement_claims=("infeasible",))
    assert infeasible.status == "no-reachable-guard"

    out = tmp_path / "separate"
    screened = statement_separate.run_published(ref, up, out, loop.Budget(iterations=4), declaration=release,
                                               statement_claims=("claim",))
    assert screened.status == "eligible"
    assert [(a.id, a.sed) for a in screened.attempts] == NAT_ATTEMPTS
    result = statement_separate.SeparationReport.model_validate_json((out / "separation.json").read_text())
    assert [(r.id, r.status, sorted((f.assignment or "", f.guard_in_object) for f in r.separations))
            for r in result.records] == NAT_RECORDS
    assert all(r.guard is None or (r.guard.domain == "Nat" and r.guard.choice is None) for r in result.records)
    assert result.binding == ref.key()
    assert result.identity_clean
    assert {r.guard.declaration for r in result.records if r.guard} == {"Fixture.marker"}
    assert {r.guard.parameter for r in result.records if r.guard} == {"_n"}
    failed = next(r for r in result.records if r.guard and r.guard.value == 0 and r.guard.replacement == "reject")
    assert (failed.status, failed.detail) == ("not-surviving", "Fixture/Support.lean")
    assert any(r.status == "survivor" and r.guard and r.guard.replacement == "accept" and not r.separations
               for r in result.records)
    edit = next(r for r in result.records if r.guard and r.guard.value == 1 and r.guard.replacement == "reject")
    assert edit.status == "survivor"
    assert edit.file == "src/Fixture/Predicates.lean"
    assert next(a for a in screened.attempts if a.id == edit.id).parameter_index == 1
    assert "autoImplicit=false" in (out / "layout.json").read_text()
    assert edit.gamma is not None
    assert set((out / edit.gamma.listing).read_text().splitlines()) >= {
        "Fixture.Support\tFixture.supporting", "Fixture.Support\tFixture.otherSupporting",
        "Fixture.Solution\tFixture.publishedFact"}
    # The search of frozen readings never elaborates the reference at the edit, and its `unrelated` does not
    # elaborate there. So the reference's model check reads the claims as the original build stated them, its own
    # `asRead` never matches, and the model is withheld (#331).
    exact = gamma.load(out, edit.gamma)
    assert exact is not None and exact.reference is not None and not exact.reference.elaborated
    assert [path[-1] for path in exact.reference.model.drift] == ["Reading.asRead"]
    assert not exact.reference.verified and edit.gamma.model is False
    assert {f.claim for f in edit.separations} == {"Reference/claim.reading"}
    [informative] = [f for f in edit.separations if f.guard_in_object]
    assert informative.assignment == '[["n", "1:ℕ"]]'
    edit_dir = out / "edits" / edit.id
    rows = loop.recheck(edit_dir / "fuzz", Lean(up, out / "replay-cache"), edit_dir / "overlay", 1)
    replay = next(r for r in rows if r[0] == informative.key)
    assert replay[1] == "refuted"
    assert {r[1] for r in rows} == {"refuted"}
    references = tmp_path / "references.json"
    references.write_text(bindings.References(references=[ref]).model_dump_json())
    rows_for_report = report.planted_edits([out / "separation.json"], references)
    hit = next(row for row in rows_for_report if row.edit == edit.id)
    assert hit.upstream == "fixture"
    assert len(hit.separations[0].separations) == len(edit.separations)

    (source / "Solution.lean").write_text((source / "Solution.lean").read_text() + "\n-- stale\n")
    stale = statement_separate.run_published(ref, up, tmp_path / "stale", loop.Budget(iterations=4),
                                             declaration=release,
                                             statement_claims=("claim",))
    assert stale.status == "no-current-build"

    original = (source / "Solution.lean").read_text().removesuffix("\n-- stale\n")
    (source / "Solution.lean").write_text(original)
    shadow = up.host_dir / "other" / "Fixture" / "Solution.lean"
    shadow.parent.mkdir(parents=True)
    shadow.write_text(original)
    ambiguous = statement_separate.run_published(ref, up, tmp_path / "ambiguous", loop.Budget(iterations=4),
                                                 declaration=release,
                                                 statement_claims=("claim",))
    assert ambiguous.status == "unsupported-release-layout"
    assert not (tmp_path / "ambiguous" / "edits").exists()
    print(f"eligible={screened.status}; computed argument={skipped.status}; premises={infeasible.status}; "
          f"stale={stale.status}; ambiguous layout={ambiguous.status}; identity={result.identity_clean}; "
          f"gamma={edit.gamma.theorems}; independent replay={replay}")
    print("compile seconds:", [(r.id, r.status, round(r.compile_seconds, 3) if r.compile_seconds else None)
                               for r in result.records])
