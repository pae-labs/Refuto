from pathlib import Path

import pytest

from conftest import mathlib_project, FIXTURES, STAGE0_ELAN, built_fixture
from refuto.release import bindings
from refuto.checks import dispatch, reference
from refuto.kernel import render, targets
from refuto.search import loop
from refuto.kernel.lean import Lean, LeanResult
from refuto.kernel.project import open_project
from refuto.kernel.targets import Binder, BinderInfo, BinderType, FixedType, Signature, SortType, UnknownType
from refuto.release.published import Declaration


def sig(*binders: tuple[str, BinderInfo, bool, BinderType]) -> Signature:
    return Signature(universes=0, binders=tuple(
        Binder(name=name, info=info, is_prop=is_prop, type="T", type_spec=type_spec)
        for name, info, is_prop, type_spec in binders
    ))


PUBLISHED = "Refuto.Fuzz.WholeFixture.published"


def test_classify_by_what_the_catalog_can_fill() -> None:
    nat = sig(("n", "explicit", False, FixedType(name="Nat")))
    hypothesis_first = sig(("h", "explicit", True, UnknownType()), ("n", "explicit", False, FixedType(name="Nat")))
    unknown = sig(("x", "explicit", False, UnknownType()), ("n", "explicit", False, FixedType(name="Nat")))
    only_hypothesis = sig(("h", "explicit", True, UnknownType()))
    assert dispatch.classify(nat, None) == "instantiable"
    assert dispatch.classify(hypothesis_first, None) == "instantiable"
    assert dispatch.classify(unknown, None) == "uninstantiable"  # sampling stops at the first binder
    assert dispatch.classify(only_hypothesis, None) == "uninstantiable"
    assert dispatch.classify(sig(), PUBLISHED) == "whole-statement"
    assert dispatch.classify(sig(), None) == "closed"
    # Lean reports `statement_of` only for a statement with no binders, but the variables decide first.
    assert dispatch.classify(nat, PUBLISHED) == "instantiable"


def test_instantiable_does_not_depend_on_the_draw() -> None:
    universe = sig(("G", "implicit", False, SortType(is_prop=False)))
    assert all(dispatch.instantiable(universe) for _ in range(3))


def test_parse_shapes_reads_records_and_rejects_duplicates() -> None:
    line = 'refuto.shape\t{"const":"A.c","statement_of":"D","unknown":["E"]}'
    rows = dispatch.parse_shapes(f"noise\n{line}\nrefuto.univ\t{{}}\n")
    assert rows["A.c"].statement_of == "D" and rows["A.c"].unknown == ["E"]
    with pytest.raises(ValueError, match="duplicate shape record"):
        dispatch.parse_shapes(f"{line}\n{line}")


def test_shape_pass_names_every_declaration_and_refuses_readings() -> None:
    ts = targets.oracle(FIXTURES / "WholeStatement.lean")
    text = render.render_shapes(ts, [PUBLISHED, "No.such"])
    assert text.count('elab "reading_of% "') == 1 and text.count('elab "#fuzz_shape "') == 1
    assert f"#fuzz_shape Refuto.Fuzz.WholeFixture.flipped {PUBLISHED} No.such\n" in text
    assert text.endswith("#fuzz_signatures_end\n")
    targets.add_readings(ts, {"WholeStatement/flipped": PUBLISHED})

    class NoLean:
        def run(self, job: Path, text: str, overlay: Path | None = None, timeout: float = 900) -> LeanResult:
            raise AssertionError("the pass must not run")

    with pytest.raises(ValueError, match="before adding readings"):
        dispatch.read_shapes(ts, NoLean(), Path("unused"), None, [PUBLISHED])


def _claim(name: str, kind: dispatch.ClaimShape, statement_of: str | None = None,
           reading: bool | None = None) -> dispatch.ClaimRecord:
    return dispatch.ClaimRecord(
        claim=name, shape=kind, statement_of=statement_of,
        signature=dispatch.Binders(binders=[], instantiable=kind == "instantiable"),
        reading=None if reading is None else dispatch.Binders(binders=["n : ℕ"], instantiable=reading),
        conjunct=dispatch.Conjunct(path=[2, 1], statement="P") if kind == "conjunct" else None)


def test_oracle_record_uses_the_prepared_release(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    ts = targets.oracle(FIXTURES / "WholeStatement.lean", upstream="proj")
    decl = Declaration(upstream=ts.upstream, solution_module="Solution", theorem=PUBLISHED,
                       challenge_modules=tuple(ts.imports), comparator_configs=("fixture.json",))
    release = reference.Release(Lean.__new__(Lean), None, decl)
    claim = _claim("closed_fact", "closed")

    def read_shapes(targets_: targets.TargetSet, lean: loop.Runner, job: Path, overlay: Path | None,
                    declarations: list[str]) -> tuple[list[dispatch.ClaimRecord], list[str]]:
        assert (targets_, lean, job, overlay, declarations) == (ts, release.lean, tmp_path / "shape", None, [PUBLISHED])
        return [claim], ["Unknown.decl"]

    monkeypatch.setattr(dispatch, "read_shapes", read_shapes)
    assert dispatch.oracle_record(ts, release, tmp_path, [PUBLISHED], "Reference.lean") == dispatch.OracleRecord(
        oracle="Reference.lean", upstream="proj", declarations=[PUBLISHED], unknown=["Unknown.decl"], claims=[claim])


def test_report_counts_claims_once_and_bindings_per_declaration(tmp_path: Path) -> None:
    shared = tmp_path / "Shared.lean"
    whole = tmp_path / "Whole.lean"
    oracles = {
        shared: dispatch.OracleRecord(oracle="Shared.lean", upstream="u", declarations=["A", "B"], unknown=[],
                                      claims=[_claim("agree", "instantiable"), _claim("value", "closed")]),
        whole: dispatch.OracleRecord(oracle="Whole.lean", upstream="u", declarations=["C", "D"], unknown=[],
                                     claims=[_claim("contract", "whole-statement", "C", True),
                                             _claim("closed_contract", "whole-statement", "D", False),
                                             _claim("clause", "conjunct", "E", True)]),
    }

    def ref(theorem: str, oracle: Path, *claims: str) -> bindings.Reference:
        return bindings.Reference(upstream="u", solution_module="S", theorem=theorem, oracle=oracle,
                                  manuscript_locator="p. 1", claims=claims)

    refs = [ref("A", shared, "agree", "value"), ref("B", shared, "value"),
            ref("C", whole, "contract"), ref("D", whole, "closed_contract"), ref("E", whole, "clause")]
    result = dispatch.report(tmp_path / "references.json", refs, oracles)
    assert (result.oracles, result.claims, result.bindings) == (2, 5, 5)
    assert result.counts.claims == {"instantiable": 1, "uninstantiable": 0, "whole-statement": 2, "conjunct": 1,
                                    "closed": 1}
    assert result.counts.readings_instantiable == 2
    assert result.counts.bindings == {"search": 1, "single-checks": 4}
    # C's and E's readings have a variable the catalog fills, each only for the declaration it states.
    assert result.counts.bindings_with_readings == {"search": 3, "single-checks": 2}
    assert result.counts.bindings_by_claim_shapes == {"closed": 1, "closed + instantiable": 1, "conjunct": 1,
                                                      "whole-statement": 2}


@pytest.mark.lean
def test_shape_dispatch_preserves_the_configured_export_and_quoted_declaration(tmp_path: Path) -> None:
    project = open_project(built_fixture(tmp_path), elan=STAGE0_ELAN)
    ts = targets.oracle(tmp_path / "Ref.lean", upstream=project.label, text=(
        "import Fixture.Challenge\nnamespace AliasReference\n"
        "theorem byAlias : (type_of% @false_claim) ↔ False := sorry\n"
        "theorem byQuoted : (type_of% @«ℕ») ↔ False := sorry\nend AliasReference\n"))
    declarations = ["«false_claim»", "«ℕ»", "_root_.No.such"]
    records, unknown = dispatch.read_shapes(ts, Lean(project, tmp_path / "cache"),
                                            tmp_path / "shape", None, declarations)
    assert unknown == ["_root_.No.such"]
    assert [(r.claim, r.shape, r.statement_of) for r in records] == [
        ("byAlias", "whole-statement", declarations[0]), ("byQuoted", "whole-statement", declarations[1])]
    assert dispatch.statement_of(records, ts, declarations[0]) == {"Ref/byAlias": declarations[0]}


@pytest.mark.lean
def test_readings_of_whole_statement_claims_are_searched_and_replay(tmp_path: Path) -> None:
    from refuto.kernel.lean import Lean

    ts = targets.oracle(FIXTURES / "WholeStatement.lean")
    lean = Lean(mathlib_project(), tmp_path / "cache")
    records, unknown = dispatch.read_shapes(ts, lean, tmp_path / "shape", None, [PUBLISHED, "No.such"])
    assert unknown == ["No.such"]
    by_claim = {r.claim: r for r in records}
    assert {name: r.shape for name, r in by_claim.items()} == {
        "published": "instantiable", "wrong_reading": "whole-statement", "right_reading": "whole-statement",
        "flipped": "whole-statement", "closed_fact": "closed"}
    assert by_claim["wrong_reading"].reading == dispatch.Binders(binders=["n : ℕ", "hn : 2 ≤ n"], instantiable=True)
    added = targets.add_readings(ts, dispatch.statement_of(records, ts, PUBLISHED))
    assert [t.id for t in added] == ["WholeStatement/wrong_reading.reading", "WholeStatement/right_reading.reading",
                                     "WholeStatement/flipped.reading"]
    run = tmp_path / "run"
    summary = loop.run(ts, run, loop.Budget(seconds=600, iterations=400), lean=lean, batch_size=40, jobs=2, seed=0)
    assert summary.with_signature == len(ts.targets)
    found = {line.split("\t")[0] for line in (run / "findings.tsv").read_text().splitlines()}
    # The claims themselves are one check each and none is refuted; two readings fail at a numeral.
    assert found == {"WholeStatement/wrong_reading.reading", "WholeStatement/flipped.reading"}
    assert {status for _, status, _ in loop.recheck(run, lean, target_set=ts)} == {"refuted"}
