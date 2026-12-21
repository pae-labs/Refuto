"""The exact comparison of Γ: its records without Lean, and Gamma.lean on a small project in the sandbox."""
import shutil
import subprocess
from collections.abc import Sequence
from pathlib import Path

import pytest
from pydantic import ValidationError

from conftest import FIXTURES, STAGE0_ELAN, lake_build
from refuto import manifest
from refuto.audit import report
from refuto.checks import gamma, statement_separate
from refuto.kernel import lean_query
from refuto.kernel.lean import Lean, LeanInvocationError, LeanResult, Upstream, load_upstream
from refuto.kernel.project import open_project
from refuto.release.edits import Edit, Recipe
from refuto.search import loop

TRUE: dict[str, list[list[object]]] = {"nodes": [["const", ["True"], []]]}


def _row(name: str, status: gamma.GammaStatus, axioms: list[str] | None = None,
         generated: list[str] | None = None) -> gamma.GammaRow:
    return gamma.GammaRow(module="M", name=name, status=status,
                          axioms=None if status == "missing" else (axioms or []), generated=generated or [])


def test_the_snapshot_and_the_comparison_read_the_documents_lean_writes() -> None:
    snapshot = gamma.Snapshot.model_validate_json(
        '{"theorems": [{"module": "A.B", "name": "A.«t 1»", "parts": ["A", "t 1"], "levels": [["u"]],'
        ' "type": {"nodes": [["sort", ["param", ["u"]]]]}, "target": false},'
        ' {"module": "S", "name": "S.fact", "parts": ["S", "fact", 2], "levels": [], "type": {"nodes": []},'
        ' "target": true}]}')
    assert snapshot.theorems[1].parts == ["S", "fact", 2]
    assert [o.name for o in snapshot.retained(["A.B"])] == ["A.«t 1»", "S.fact"]
    assert [o.name for o in snapshot.retained(["C"])] == ["S.fact"]
    comparison = gamma.Comparison.model_validate_json(
        '{"rows": [{"module": "A.B", "name": "A.t", "status": "changed", "axioms": ["propext"],'
        ' "generated": ["A.f.match_1", "A.f.match_2"]},'
        ' {"module": "A.B", "name": "A.u", "status": "missing", "axioms": null, "generated": []}],'
        ' "axioms": ["propext"]}')
    assert [r.status for r in comparison.rows] == ["changed", "missing"]
    assert gamma.listing(comparison, ["A.B"]) == [("A.B", "A.t")]
    for bad in ('{"rows": [{"module": "M", "name": "t", "status": "missing", "axioms": [], "generated": []}], "axioms": []}',
                '{"rows": [{"module": "M", "name": "t", "status": "unchanged", "axioms": null, "generated": []}], "axioms": []}',
                '{"rows": [{"module": "M", "name": "t", "status": "same", "axioms": [], "generated": []}], "axioms": []}',
                '{"rows": [{"module": "M", "name": "t", "status": "new", "axioms": [], "generated": ["g"]}], "axioms": []}',
                '{"rows": [], "axioms": [], "extra": 1}'):
        with pytest.raises(ValidationError):
            gamma.Comparison.model_validate_json(bad)
    with pytest.raises(ValidationError):
        gamma.Snapshot.model_validate_json('{"theorems": [{"module": "M", "name": "t", "parts": [-1], "levels": [],'
                                           ' "type": {}, "target": false}]}')


def test_a_snapshot_carries_generated_constants_and_an_older_one_reads_without_them(tmp_path: Path) -> None:
    # A snapshot written before generated constants or auto-named instances were compared by content:
    # every constant by name.
    older = gamma.Snapshot.model_validate_json('{"theorems": []}')
    assert (older.generated, older.instances) == ([], [])
    snapshot = gamma.Snapshot.model_validate_json(
        '{"theorems": [], "generated": ['
        '{"name": "A.f.match_1", "parts": ["A", "f", "match_1"], "levels": [["u_1"]], "kind": "definition",'
        ' "type": {"nodes": [["sort", ["zero"]]]}, "value": {"nodes": [["const", ["True"], []]]}},'
        ' {"name": "A.t._proof_1", "parts": ["A", "t", "_proof_1"], "levels": [], "kind": "theorem",'
        ' "type": {"nodes": [["const", ["True"], []]]}, "value": null}], "instances": ['
        '{"name": "A.instCNat", "parts": ["A", "instCNat"], "levels": [], "kind": "definition",'
        ' "type": {"nodes": [["sort", ["zero"]]]}, "value": {"nodes": [["const", ["True"], []]]}}]}')
    assert [g.name for g in snapshot.instances] == ["A.instCNat"]
    assert [(g.name, g.kind) for g in snapshot.generated] == [("A.f.match_1", "definition"),
                                                              ("A.t._proof_1", "theorem")]
    for kind, value in (("definition", "null"), ("theorem", '{"nodes": []}'), ("axiom", "null")):
        with pytest.raises(ValidationError):
            gamma.GeneratedConstant.model_validate_json(
                f'{{"name": "g", "parts": ["g"], "levels": [], "kind": "{kind}", "type": {{"nodes": []}},'
                f' "value": {value}}}')
    # The comparison gets every generated constant of the snapshot, with the originals an edit retains.
    original = gamma.Original(module="M", name="t", parts=["t"], levels=[], type=TRUE, target=False)
    seen: list[gamma.CompareInput] = []

    class Answers:
        def run(self, job: Path, text: str, overlay: Path | None = None, timeout: float = 900) -> LeanResult:
            seen.append(gamma.CompareInput.model_validate_json((job / lean_query.INPUT).read_text()))
            (job / "lean.log").write_text("")
            (job / lean_query.OUTPUT).write_text('{"rows": [], "axioms": []}')
            return LeanResult("", 0, 0.1)

    baseline = snapshot.model_copy(update={"theorems": [original]})
    assert gamma.compare(Answers(), ["M"], baseline, None, tmp_path) == gamma.Comparison(rows=[], axioms=[])
    assert seen == [gamma.CompareInput(modules=["M"], originals=[original], generated=snapshot.generated,
                                       instances=snapshot.instances)]
    gamma.compare(Answers(), ["M"], None, None, tmp_path / "none")
    assert seen[1] == gamma.CompareInput(modules=["M"], originals=[], generated=[], instances=[])


def test_the_retain_compiler_keeps_errors_in_the_private_theorems_of_the_recompiled_modules() -> None:
    """#315: a private theorem is no member of Γ, but a failed proof of it is an unrelated failed proof."""
    snapshot = gamma.Snapshot.model_validate_json(
        '{"theorems": [{"module": "M", "name": "M.t", "parts": ["M", "t"], "levels": [], "type": {"nodes": []},'
        ' "target": false}], "private": [{"module": "M", "name": "_private.M.0.M.p"},'
        ' {"module": "N", "name": "_private.N.0.N.p"}]}')
    compiler = statement_separate.retain_compiler(None, snapshot, ["M"])  # type: ignore[arg-type]
    assert compiler.theorems == frozenset({"M.t", "_private.M.0.M.p"})
    # A snapshot written before private theorems were recorded has none.
    assert gamma.Snapshot.model_validate_json('{"theorems": []}').private == []


def test_strict_needs_every_retained_theorem_unchanged_and_the_standard_axioms() -> None:
    assert gamma.strict([_row("a", "unchanged", ["propext"]), _row("b", "new", ["sorryAx"])], ["Quot.sound"])
    assert not gamma.strict([_row("a", "changed")], [])
    assert not gamma.strict([_row("a", "missing")], [])
    assert not gamma.strict([_row("a", "unchanged")], ["sorryAx"])
    assert not gamma.strict([_row("a", "unchanged", ["Fixture.ax"])], [])  # a target outside the modules
    record = gamma.ExactGamma(baseline=gamma.BASELINE, modules=["M"], rows=[_row("a", "unchanged"), _row("b", "new")],
                              axioms=[], strict=True)
    assert record.counts() == {"unchanged": 1, "new": 1} and not record.matches_all()
    assert gamma.describe(record) == "1 unchanged, 0 changed, 0 missing, 1 new; strict"
    with pytest.raises(ValidationError, match="strict flag"):
        gamma.ExactGamma(baseline=gamma.BASELINE, modules=["M"], rows=[_row("a", "changed")], axioms=[], strict=True)


def test_the_one_symbol_model_needs_a_strict_gamma_no_drift_and_the_reference(tmp_path: Path) -> None:
    """A record written before the model check has none and never gains it; one with a drift, without the
    reference's check or with a conflict between the two checks is withheld, with the reason for a reader (#293,
    #331)."""
    older = gamma.Snapshot.model_validate_json('{"theorems": []}')
    assert (older.definitions, older.references) == (None, None)
    for kind, value in (("definition", "null"), ("opaque", "null"), ("theorem", '{"nodes": []}')):
        with pytest.raises(ValidationError):
            gamma.Helper.model_validate_json(
                f'{{"name": "h", "parts": ["h"], "levels": [], "kind": "{kind}", "role": "named",'
                f' "type": {{"nodes": []}}, "value": {value}, "params": 0, "indices": 0, "constructors": []}}')
    # A record of #293, whose statements' check had the claims among its roots.
    together = gamma.ModelCheck(symbol="M.s", drift=[], reference=True)
    drift = gamma.ModelCheck(symbol="M.s", drift=[["M.t", "M.aux"]], reference=False)
    alone = gamma.ModelCheck(symbol="M.s", drift=[], reference=False)
    record = gamma.ExactGamma(baseline=gamma.BASELINE, modules=["M"], rows=[_row("M.t", "unchanged")], axioms=[],
                              strict=True)
    assert record.single_symbol is None and "model" not in record.model_dump_json()
    assert gamma.describe(record) == "1 unchanged, 0 changed, 0 missing, 0 new; strict"
    assert record.model_copy(update={"model": together}).single_symbol is True
    assert record.model_copy(update={"model": drift}).single_symbol is False
    assert gamma.describe(record.model_copy(update={"model": drift})) == (
        "1 unchanged, 0 changed, 0 missing, 0 new; strict; one-symbol model withheld for M.s: M.t → M.aux differs")
    assert gamma.model_summary(together) == "one-symbol model verified for M.s"
    unread = record.model_copy(update={"model": alone})
    assert unread.single_symbol is False
    assert gamma.model_summary(alone) == "one-symbol model withheld: the reference was not checked"
    # The reference's own check (#331): verified, drifting, or in conflict with Γ's.
    quiet = gamma.ReferenceCheck(model=gamma.ModelCheck(symbol=None, drift=[], reference=True), conflicts=[],
                                 elaborated=True)
    moved = gamma.ReferenceCheck(model=gamma.ModelCheck(symbol="M.s", drift=[["Ref.claim", "Ref.local"]],
                                                        reference=True), conflicts=[], elaborated=True)
    clash = quiet.model_copy(update={"conflicts": ["M.u differs between Γ's and the reference's edited builds"]})
    assert unread.model_copy(update={"reference": quiet}).single_symbol is True
    assert gamma.describe(unread.model_copy(update={"reference": quiet})).endswith("one-symbol model verified for M.s")
    assert unread.model_copy(update={"reference": moved}).single_symbol is False
    assert gamma.model_summary(alone, moved) == "one-symbol model withheld for M.s: Ref.claim → Ref.local differs"
    assert unread.model_copy(update={"reference": clash}).single_symbol is False
    assert gamma.model_summary(alone, clash) == (
        "one-symbol model withheld: M.u differs between Γ's and the reference's edited builds")
    assert record.model_copy(update={"model": drift, "reference": quiet}).single_symbol is False
    assert record.model_copy(update={"model": alone, "reference": quiet, "strict": False}).single_symbol is False
    # The edit record's flag must follow from the comparison it links to.
    (tmp_path / "gamma.json").write_text(record.model_copy(update={"model": drift}).model_dump_json())
    linked = statement_separate.Gamma(modules=["M"], theorems=1, axioms=[], listing="gamma.tsv", exact="gamma.json",
                                      strict=True, model=False)
    assert gamma.load(tmp_path, linked) is not None
    with pytest.raises(ValueError, match="does not match"):
        gamma.load(tmp_path, linked.model_copy(update={"model": True}))


def _helper(name: str, value: str, role: gamma.HelperRole = "named") -> gamma.Helper:
    return gamma.Helper(name=name, parts=name.split("."), levels=[], kind="definition", role=role, type=TRUE,
                        value={"nodes": [["const", [value], []]]}, params=0, indices=0, constructors=[])


def test_the_two_checks_give_one_model_only_where_their_builds_agree() -> None:
    """Γ's check and the reference's describe one model when every constant both reach has one record, before and
    after the edit, whatever its role, and they do not change two different symbols (#331)."""
    model = gamma.ModelCheck(symbol="M.s", drift=[], reference=False)
    baseline = gamma.Snapshot(theorems=[], definitions=[_helper("M.s", "A"), _helper("M.u", "A")])
    comparison = gamma.Comparison(rows=[], axioms=[], model=model,
                                  reached=[_helper("M.s", "B"), _helper("M.u", "A"), _helper("M.v", "A")])
    original = gamma.ReferenceSnapshot(modules=["M"], references=[],
                                       definitions=[_helper("M.s", "A", "local"), _helper("Ref.r", "C", "local")])
    edited = gamma.ReferenceComparison(model=gamma.ModelCheck(symbol="M.s", drift=[], reference=True),
                                       reached=[_helper("M.s", "B"), _helper("M.v", "A")])
    assert gamma.conflicts(baseline, comparison, original, edited) == []
    copied = original.model_copy(update={"definitions": [_helper("M.s", "Z")]})
    other = edited.model_copy(update={"reached": [_helper("M.s", "B"), _helper("M.v", "Z")]})
    elsewhere = edited.model_copy(update={"model": gamma.ModelCheck(symbol="M.w", drift=[], reference=True)})
    assert gamma.conflicts(baseline, comparison, copied, other) == [
        "M.s differs between Γ's and the reference's original builds",
        "M.v differs between Γ's and the reference's edited builds"]
    assert gamma.conflicts(baseline, comparison, original, elsewhere) == ["Γ changes M.s and the reference M.w"]
    # A symbol on one side alone is no conflict by itself: the edited records decide.
    unchanged = edited.model_copy(update={"model": gamma.ModelCheck(symbol=None, drift=[], reference=True)})
    assert gamma.conflicts(baseline, comparison, original, unchanged) == []


def test_a_legacy_listing_reads_as_unavailable_and_a_malformed_record_is_rejected(tmp_path: Path) -> None:
    legacy = statement_separate.Gamma.model_validate_json(
        '{"modules": ["S"], "theorems": 3, "axioms": ["propext"], "listing": "edits/e/gamma.tsv"}')
    assert gamma.load(tmp_path, legacy) is None and gamma.describe(None) == gamma.UNAVAILABLE
    assert "exact" not in legacy.model_dump_json()
    with pytest.raises(ValueError, match="without an exact comparison"):
        gamma.load(tmp_path, legacy.model_copy(update={"strict": True}))
    record = gamma.ExactGamma(baseline=gamma.BASELINE, modules=["S"], rows=[_row("a", "unchanged")],
                              axioms=["propext"], strict=True)
    (tmp_path / "gamma.json").write_text(record.model_dump_json())
    current = legacy.model_copy(update={"exact": "gamma.json", "strict": True})
    assert gamma.load(tmp_path, current) == record
    with pytest.raises(ValueError, match="does not match"):
        gamma.load(tmp_path, current.model_copy(update={"axioms": []}))
    (tmp_path / "gamma.json").write_text(record.model_dump_json().replace('"strict":true', '"strict":false'))
    with pytest.raises(ValidationError):
        gamma.load(tmp_path, current)
    view = report.Gamma(edit="e", source="hand", sed="", modules=["S"], theorems=3, axioms=[],
                        listing=report.FileRef(input="i", path="p"))
    assert view.comparison == gamma.UNAVAILABLE and "exact" not in view.model_dump_json()


class _Writes:
    """A runner that answers a query the way a helper does, or fails to."""

    def __init__(self, document: str | None, returncode: int = 0) -> None:
        self.document, self.returncode, self.texts = document, returncode, list[str]()

    def run(self, job: Path, text: str, overlay: Path | None = None, timeout: float = 900) -> LeanResult:
        self.texts.append(text)
        assert (job / lean_query.INPUT).read_text() == '{"modules":["A","B"],"targets":["t"]}'
        (job / "lean.log").write_text("")
        if self.document is not None:
            (job / lean_query.OUTPUT).write_text(self.document)
        return LeanResult("", self.returncode, 0.1)


def test_a_query_writes_its_input_and_validates_the_one_document_it_gets_back(tmp_path: Path) -> None:
    value = gamma.SnapshotInput(modules=["A", "B"], targets=["t"])
    runner = _Writes('{"theorems": []}')
    assert lean_query.run_query(gamma.SNAPSHOT, value, runner, tmp_path / "ok") == gamma.Snapshot(theorems=[])
    [text] = runner.texts
    assert text.startswith("import Lean\nimport A\nimport B\n\n") and text.endswith("\n#refuto_gamma_baseline\n")
    # A stale answer from an earlier run is not read as this one's.
    with pytest.raises(LeanInvocationError, match="did not finish"):
        lean_query.run_query(gamma.SNAPSHOT, value, _Writes(None), tmp_path / "ok")
    with pytest.raises(LeanInvocationError, match="exit status 1"):
        lean_query.run_query(gamma.SNAPSHOT, value, _Writes('{"theorems": []}', 1), tmp_path / "error")
    with pytest.raises(ValidationError):
        lean_query.run_query(gamma.SNAPSHOT, value, _Writes('{"theorem": []}'), tmp_path / "malformed")
    compare = gamma.CompareInput(modules=["A"], originals=[gamma.Original(
        module="C", name="t", parts=["t"], levels=[], type=TRUE, target=True)], generated=[], instances=[])
    assert gamma.COMPARE.text(compare).startswith("import Lean\nimport A\nimport C\n\n")


class _Records:
    """A runner that records each query input and answers with a fixed document."""

    def __init__(self, document: str) -> None:
        self.document, self.inputs = document, list[str]()

    def run(self, job: Path, text: str, overlay: Path | None = None, timeout: float = 900) -> LeanResult:
        self.inputs.append((job / lean_query.INPUT).read_text())
        (job / "lean.log").write_text("")
        (job / lean_query.OUTPUT).write_text(self.document)
        return LeanResult("", 0, 0.1)


def test_a_retained_theory_snapshots_its_members_and_compares_them_alone(tmp_path: Path) -> None:
    runner = _Records('{"theorems": []}')
    gamma.snapshot(runner, ["A"], "t", tmp_path / "plain")
    gamma.snapshot(runner, ["A"], "t", tmp_path / "members", members=["t", "u", "v"])
    gamma.snapshot(runner, ["A"], None, tmp_path / "none")
    assert runner.inputs == ['{"modules":["A"],"targets":["t"]}', '{"modules":["A"],"targets":["t","u","v"]}',
                             '{"modules":["A"],"targets":[]}']
    t, u = (gamma.Original(module="M", name=n, parts=[n], levels=[], type=TRUE, target=False) for n in "tu")
    baseline = gamma.Snapshot(theorems=[t, u])
    answer = gamma.Comparison(rows=[_row("t", "unchanged", ["propext"]), _row("u", "missing")],
                              axioms=["propext", "sorryAx"])
    compares = _Records(answer.model_dump_json())
    got = gamma.compare_members(compares, ["u", "t"], baseline, tmp_path, tmp_path / "compare")
    assert got == gamma.Comparison(rows=answer.rows, axioms=["propext"])  # the union over the members' rows
    assert [gamma.CompareInput.model_validate_json(i) for i in compares.inputs] == [
        gamma.CompareInput(modules=[], originals=[t, u], generated=[], instances=[])]
    # The model check follows the recompiled modules, which a members' comparison names apart from its rows.
    checked = baseline.model_copy(update={"definitions": []})
    gamma.compare_members(compares, ["t"], checked, tmp_path, tmp_path / "named", ["A"])
    assert gamma.CompareInput.model_validate_json(compares.inputs[-1]).named == ["A"]
    assert gamma.COMPARE.text(gamma.CompareInput.model_validate_json(compares.inputs[-1])).startswith(
        "import Lean\nimport A\nimport M\n\n")
    with pytest.raises(ValueError, match="lacks w"):
        gamma.compare_members(compares, ["t", "w"], baseline, tmp_path, tmp_path / "lacks")


# ---- Gamma.lean in the sandbox, through statement_separate.run on the project of fixtures/gamma.

DEFS: str = "Fixture/Defs.lean"
SAME: str = ("s/^def P (n : Nat) : Prop := n = n$/def P (n : Nat) : Prop := n + 0 = n/;"
             "s/^theorem renamed (n : Nat) : n + 0 = n/theorem renamed (k : Nat) : k + 0 = k/;"
             "s/^theorem univ.{u} (α : Sort u)/theorem univ.{v} (α : Sort v)/;"
             # An auto-named instance whose body changed keeps its name, and matches by it.
             "s/^instance : D Nat := ⟨3⟩$/instance : D Nat := ⟨1 + 2⟩/")
CHANGES: str = ("s/^theorem binder {n : Nat}/theorem binder (n : Nat)/;"
                "s/^theorem similar (n : Nat) : P n → P n/theorem similar (n : Nat) : Alt.P n → Alt.P n/;"
                "s/^instance instA : C Nat := ⟨1⟩$/& instance (priority := high) instB : C Nat := ⟨2⟩/;"
                "$a theorem Fixture.extra : True := trivial")
MATCH: str = "s/^def Q (n : Nat) : Bool := match/def Q (n : Nat) : Bool := (match n with | 1 => false | _ => true) \\&\\& match/"
# The statement keeps its shape, but its matcher now tests `1`: another matcher, with another body.
REMATCH: str = "/^theorem withMatch/s/| 0 => true/| 1 => true/g"
# An earlier instance of the same shape takes the name `instDNat`, so the original one becomes `instDNat_1`
# (#259), and likewise for the documented `noncomputable` `instDBool` (#273); the user-named `instDInt` is
# renamed by hand.
RENAME: str = ("s/^instance instDInt : D Int/instance instDIntB : D Int/;"
               "/noncomputable instance : D Bool/i instance : D Bool := ⟨4⟩\n"
               "/^instance : D Nat := ⟨3⟩$/i instance : D Nat := ⟨4⟩")


def _project(tmp_path: Path) -> Path:
    root = tmp_path / "project"
    shutil.copytree(FIXTURES / "gamma", root)
    lake_build(root, "Fixture.Copy")
    return root


def _separate(tmp_path: Path, monkeypatch: pytest.MonkeyPatch, root: Path, name: str, chain: str, solution: str,
              declaration: str, reference: str, edits: list[Edit],
              claim: str = "True", local: str = "") -> statement_separate.SeparationReport:
    """Run the identity row and `edits` without a search, against a reference that imports `reference` and states
    `Ref.claim : claim` after its own declarations `local`."""
    def search(ts: object, *args: object, **kwargs: object) -> tuple[str, list[str], list[object], None]:
        return ("survivor", ["Reference/claim"], [], None)

    monkeypatch.setattr(statement_separate, "_search", search)
    oracle = tmp_path / f"{name}-Reference.lean"
    oracle.write_text(f"import {reference}\nnamespace Ref\n{local}\ntheorem claim : {claim} := sorry\nend Ref\n")
    spec = Recipe(path=tmp_path / f"{name}.toml", name=name, upstream="gamma", chain=(chain,),
                  solution_module=solution, solution_declaration=declaration)
    project = open_project(root, "gamma", elan=STAGE0_ELAN)
    result, _ = statement_separate.run(spec, project, oracle, tmp_path / name, loop.Budget(iterations=1),
                                       selected=[Edit("identity", "identity", "-", ""), *edits])
    return result


def _rows(run: Path, record: statement_separate.EditRecord) -> dict[str, tuple[str, list[str] | None, list[str]]]:
    assert record.gamma is not None
    exact = gamma.load(run, record.gamma)
    assert exact is not None
    return {r.name: (r.status, r.axioms, r.generated) for r in exact.rows}


@pytest.mark.lean
def test_import_mode_compares_each_retained_theorem(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    root = _project(tmp_path)
    edits = [Edit("same", "hand", "-", SAME), Edit("changes", "hand", "-", CHANGES),
             Edit("gone", "hand", "-", "/^theorem gone/d"),
             Edit("sorry", "hand", "-", "s/^def helper : True := trivial$/def helper : True := sorry/"),
             Edit("match", "hand", "-", MATCH), Edit("rematch", "hand", "-", REMATCH),
             Edit("rename", "hand", "-", RENAME)]
    # The target is declared in a module of the solution that the edit does not recompile.
    result = _separate(tmp_path, monkeypatch, root, "import", DEFS, "Fixture.Solution", "Fixture.side",
                       "Fixture.Defs", edits)
    run = tmp_path / "import"
    by = {r.id: r for r in result.records}
    members = {"Fixture.usesP", "Fixture.similar", "Fixture.binder", "Fixture.renamed", "Fixture.univ",
               "Fixture.shared", "Fixture.viaInstance", "Fixture.viaAuto", "Fixture.viaNamed",
               "Fixture.viaModified", "Fixture.viaQuoted",
               "Fixture.withMatch", "Fixture.gone", "Fixture.viaEq",
               "Fixture.retained", "Fixture.aliased", "Fixture.wrapped",
               "Fixture.downstream", "Fixture.target", "Fixture.side"}
    baseline = gamma.Snapshot.model_validate_json((run / gamma.BASELINE).read_text())
    assert {o.name for o in baseline.theorems} == members
    assert [o.name for o in baseline.theorems if o.target] == ["Fixture.side"]
    assert {o.module for o in baseline.theorems if o.name == "Fixture.side"} == {"Fixture.Side"}

    # The identity control reproduces the entire original set, including binders that differ only in
    # their information inside one statement (`shared`), which the encoding must keep apart.
    assert result.identity_clean
    assert by["identity"].gamma is not None and by["identity"].gamma.modules == [
        "Fixture.Defs", "Fixture.Thms", "Fixture.Solution"]
    identity = _rows(run, by["identity"])
    assert set(identity) == members and {s for s, _, _ in identity.values()} == {"unchanged"}
    assert by["identity"].gamma.strict

    # A changed body, renamed binders and a renamed universe parameter leave every statement as it was.
    assert by["same"].status == "survivor" and by["same"].gamma is not None and by["same"].gamma.strict
    assert {s for s, _, _ in _rows(run, by["same"]).values()} == {"unchanged"}

    changes = _rows(run, by["changes"])
    assert by["changes"].status == "survivor" and by["changes"].gamma is not None
    assert not by["changes"].gamma.strict
    assert {name for name, (s, _, _) in changes.items() if s != "unchanged"} == {
        "Fixture.binder", "Fixture.similar", "Fixture.viaInstance", "Fixture.extra"}
    assert changes["Fixture.binder"][0] == "changed"  # binder information
    # Another user-named constant that prints as `P` and has the same type and value: a user-named
    # constant matches by name only.
    assert changes["Fixture.similar"][0] == "changed"
    assert changes["Fixture.viaInstance"][0] == "changed"  # elaboration picked another instance
    assert changes["Fixture.extra"] == ("new", [], [])

    assert (by["gone"].status, by["gone"].detail) == ("support-missing", "Fixture.gone")
    assert _rows(run, by["gone"])["Fixture.gone"] == ("missing", None, [])

    assert (by["sorry"].status, by["sorry"].detail) == ("non-standard-axioms", "sorryAx")
    assert _rows(run, by["sorry"])["Fixture.gone"] == ("unchanged", ["sorryAx"], [])
    assert by["sorry"].gamma is not None and not by["sorry"].gamma.strict

    # An earlier `match` renumbers the generated matcher the retained statement names. The two matchers
    # have the same type and value, so the statement is unchanged (#230).
    with_match = baseline.theorems[[o.name for o in baseline.theorems].index("Fixture.withMatch")]
    assert any(g.name.startswith("Fixture.Q.match_") and g.kind == "definition" for g in baseline.generated)
    assert '"Fixture","Q","match_' in with_match.model_dump_json()
    assert {s for s, _, _ in _rows(run, by["match"]).values()} == {"unchanged"}
    assert by["match"].status == "survivor" and by["match"].gamma is not None and by["match"].gamma.strict

    # A matcher whose body changed changes the statement that names it, with the generated constants in
    # the row.
    rematch = _rows(run, by["rematch"])
    assert {name for name, (s, _, _) in rematch.items() if s != "unchanged"} == {"Fixture.withMatch"}
    status, _, generated = rematch["Fixture.withMatch"]
    assert status == "changed" and len(generated) == 2 and all(".match_" in name for name in generated)
    assert by["rematch"].gamma is not None and not by["rematch"].gamma.strict

    # Lean's declaration ranges tell the auto-named instance from the user-named one, though the user gave
    # `instDInt` the name Lean would have given it. An edit that renames the auto-named instance leaves the
    # statement that names it unchanged, since the instances are the same; the renamed user-named instance
    # changes its statement (#259). A doc comment and a modifier before the keyword do not hide an auto-named
    # instance (#273), and a user-named one as wide as the keyword stays user-named.
    assert sorted(g.name for g in baseline.instances) == ["Fixture.instDBool", "Fixture.instDNat"]
    rename = _rows(run, by["rename"])
    assert {name for name, (s, _, _) in rename.items() if s != "unchanged"} == {"Fixture.viaNamed"}
    assert rename["Fixture.viaNamed"] == ("changed", [], [])
    assert by["rename"].status == "survivor" and by["rename"].gamma is not None and not by["rename"].gamma.strict

    assert (result.counts.survivors, result.counts.strict) == (5, 2)
    assert (run / "edits" / "same" / "gamma.tsv").read_text().splitlines() == [
        line for line in (run / "original-gamma.tsv").read_text().splitlines()]


# The proof of `viaEq` no longer rewrites with `W`, so no module realizes `W`'s equation lemma, and the proof of
# `usesP` now rewrites with `P`, which realizes `P`'s in Defs (#313).
EQUATIONS: str = ("s/^theorem viaEq (n : Nat) : W n = W n := by rw \\[W\\]$/theorem viaEq (n : Nat) : W n = W n := rfl/;"
                  "s/^theorem usesP (n : Nat) : P n → P n := id$/"
                  "theorem usesP (n : Nat) : P n → P n := fun _ => by rw [P]/")
# Another body of `W`: its equation lemma states another equation.
REBODY: str = "s/^def W (n : Nat) : Nat := n + 1$/def W (n : Nat) : Nat := 1 + n/"


@pytest.mark.lean
def test_equation_lemmas_compare_by_content_wherever_lean_realizes_them(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Lean creates `f.eq_1`, `f.eq_def` or `S.mk.congr_simp` in whichever module first asks for it, so such a
    constant is no theorem of a module: Γ of a module leaves it out, and a selected member that is one compares by
    content in the edited build, realized there when no module did (#313)."""
    root = _project(tmp_path)
    edits = [Edit("equations", "hand", "-", EQUATIONS), Edit("rebody", "hand", "-", REBODY)]
    result = _separate(tmp_path, monkeypatch, root, "equations", DEFS, "Fixture.Solution", "Fixture.side",
                       "Fixture.Defs", edits)
    run = tmp_path / "equations"
    baseline = gamma.Snapshot.model_validate_json((run / gamma.BASELINE).read_text())
    by = {r.id: r for r in result.records}
    # The original build realized `W.eq_1` in Defs; Γ of the modules leaves it out, so an edit that realizes it
    # nowhere and `P.eq_1` in Defs is not `support-missing`, and one that changes `W`'s body keeps Γ.
    assert result.identity_clean
    assert "Fixture.viaEq" in {o.name for o in baseline.theorems}
    assert not any(".eq_" in o.name for o in baseline.theorems)
    for edit in ("identity", "equations", "rebody"):
        assert by[edit].status == "survivor" and by[edit].gamma is not None and by[edit].gamma.strict
        assert {s for s, _, _ in _rows(run, by[edit]).values()} == {"unchanged"}

    # A retained theory whose member is an equation lemma: realized again in the edited build, wherever, and compared.
    lean = Lean(open_project(root, "gamma", elan=STAGE0_ELAN), tmp_path / "cache")
    member = "Fixture.W.eq_1"
    selected = gamma.snapshot(lean, ["Fixture.Defs"], None, tmp_path / "members", members=[member])
    assert [o.name for o in selected.theorems if o.target] == [member]
    got = {edit: gamma.compare_members(lean, [member], selected, run / "edits" / edit / "overlay",
                                       tmp_path / f"members-{edit}")
           for edit in ("identity", "equations", "rebody")}
    assert {edit: [(r.name, r.status) for r in c.rows] for edit, c in got.items()} == {
        "identity": [(member, "unchanged")], "equations": [(member, "unchanged")], "rebody": [(member, "changed")]}


# `s` changes, and with it the value of `aux`, which no statement names directly (#293).
S_DRIFT: str = "s/^def s : Nat := 0$/def s : Nat := 1/"
# `t` changes: the wrapper `wrapT` keeps its value `t`, and `unrelated` follows `t` but is outside the closure.
T_WRAPPED: str = "s/^def t : Nat := 0$/def t : Nat := 1/"


def _model(run: Path, record: statement_separate.EditRecord) -> gamma.ModelCheck:
    """Γ's model check of `record`."""
    return _checks(run, record)[0]


def _checks(run: Path, record: statement_separate.EditRecord) -> tuple[gamma.ModelCheck, gamma.ReferenceCheck | None]:
    """Γ's model check of `record` and the reference's, as its gamma.json records them."""
    assert record.gamma is not None
    exact = gamma.load(run, record.gamma)
    assert exact is not None and exact.model is not None and record.gamma.model == exact.single_symbol
    return exact.model, exact.reference


@pytest.mark.lean
def test_a_helper_whose_body_follows_the_symbol_withholds_the_one_symbol_model(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Every statement keeps its type when `s` changes, so Γ is strict; but `aux`, which `retained` and, behind
    `viaAux`, `aliased` reach, has another value. The edited build is no model of the original Γ with `s` alone
    changed, and the record says so with each path. A wrapper whose value names the symbol stays, and a definition
    that follows the symbol outside what Γ and the reference reach does not count; one the reference reaches
    does (#293)."""
    root = _project(tmp_path)
    edits = [Edit("s-drift", "hand", "-", S_DRIFT), Edit("t-wrapped", "hand", "-", T_WRAPPED)]
    result = _separate(tmp_path, monkeypatch, root, "model", DEFS, "Fixture.Solution", "Fixture.side",
                       "Fixture.Defs", edits)
    run = tmp_path / "model"
    baseline = gamma.Snapshot.model_validate_json((run / gamma.BASELINE).read_text())
    assert baseline.references is None
    referenced = gamma.ReferenceSnapshot.model_validate_json((run / gamma.REFERENCE_BASELINE).read_text())
    assert [r.name for r in referenced.references] == ["Ref.claim"] and referenced.modules == ["Fixture.Defs"]
    roles = {h.name: (h.kind, h.role) for h in baseline.definitions or ()}
    assert roles["Fixture.aux"] == roles["Fixture.wrapT"] == ("definition", "named")
    assert "Fixture.unrelated" not in roles
    by = {r.id: r for r in result.records}
    assert result.identity_clean
    quiet = gamma.ReferenceCheck(model=gamma.ModelCheck(symbol=None, drift=[], reference=True), conflicts=[],
                                 elaborated=True)
    assert _checks(run, by["identity"]) == (gamma.ModelCheck(symbol=None, drift=[], reference=False), quiet)

    drift = by["s-drift"]
    assert drift.status == "survivor" and drift.gamma is not None and drift.gamma.strict
    assert drift.gamma.model is False
    # No single symbol fits. The first candidate depends on which root Lean lists first: with `s` free, `aux`
    # still differs, from `retained` and behind the alias; with `aux` free, `s` does.
    found = _model(run, drift)
    assert not found.reference and found.drift and found.symbol is not None
    assert sorted(found.drift) == {
        "Fixture.s": [["Fixture.aliased", "Fixture.viaAux", "Fixture.aux"], ["Fixture.retained", "Fixture.aux"]],
        "Fixture.aux": [["Fixture.retained", "Fixture.s"]]}[found.symbol]

    wrapped = by["t-wrapped"]
    assert wrapped.gamma is not None and wrapped.gamma.strict and wrapped.gamma.model is True
    assert _checks(run, wrapped) == (gamma.ModelCheck(symbol="Fixture.t", drift=[], reference=False), quiet)
    assert result.counts.model == 1  # `t-wrapped` alone

    # A reference that reaches `unrelated` withholds the model of the same edit: it changes another symbol.
    reached = _separate(tmp_path, monkeypatch, root, "reached", DEFS, "Fixture.Solution", "Fixture.side",
                        "Fixture.Defs", [Edit("t-wrapped", "hand", "-", T_WRAPPED)],
                        claim="Fixture.unrelated = Fixture.unrelated")
    record = {r.id: r for r in reached.records}["t-wrapped"]
    assert record.gamma is not None and record.gamma.strict and record.gamma.model is False
    assert _checks(tmp_path / "reached", record) == (
        gamma.ModelCheck(symbol="Fixture.t", drift=[], reference=False),
        gamma.ReferenceCheck(model=gamma.ModelCheck(symbol="Fixture.unrelated", drift=[], reference=True),
                             conflicts=["Γ changes Fixture.t and the reference Fixture.unrelated"], elaborated=True))


# The reference's own definitions: a wrapper of `t`, and one whose value follows `t` as `aux` follows `s`.
REFERENCE_WRAPPER: str = "def wrap : Nat := Fixture.t"
REFERENCE_FOLLOWER: str = ("def follow : Nat := by\n  first\n  | fail_if_success change (if Fixture.t = 1 then Nat else Bool)\n"
                           "    exact Nat.zero\n  | exact Nat.succ Nat.zero")


@pytest.mark.lean
def test_the_reference_s_own_definitions_are_compared_where_it_is_elaborated_again(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The reference declares definitions of its own, which it elaborates again at each edit. A wrapper of the
    symbol keeps its value and the model is verified; one whose value follows the symbol withholds it, with the
    path from the claim (#331)."""
    root = _project(tmp_path)
    edit = [Edit("t-wrapped", "hand", "-", T_WRAPPED)]
    quiet = gamma.ReferenceCheck(model=gamma.ModelCheck(symbol=None, drift=[], reference=True), conflicts=[],
                                 elaborated=True)
    statements = gamma.ModelCheck(symbol="Fixture.t", drift=[], reference=False)

    wrapper = _separate(tmp_path, monkeypatch, root, "wrapper", DEFS, "Fixture.Solution", "Fixture.side",
                        "Fixture.Defs", edit, claim="wrap = Fixture.t", local=REFERENCE_WRAPPER)
    run = tmp_path / "wrapper"
    roles = {h.name: h.role for h in gamma.ReferenceSnapshot.model_validate_json(
        (run / gamma.REFERENCE_BASELINE).read_text()).definitions}
    assert roles["Ref.wrap"] == "local" and roles["Fixture.t"] == "named"
    by = {r.id: r for r in wrapper.records}
    assert wrapper.identity_clean and _checks(run, by["identity"])[1] == quiet
    assert _checks(run, by["t-wrapped"]) == (statements, gamma.ReferenceCheck(
        model=gamma.ModelCheck(symbol="Fixture.t", drift=[], reference=True), conflicts=[], elaborated=True))
    assert wrapper.counts.model == 1

    follower = _separate(tmp_path, monkeypatch, root, "follower", DEFS, "Fixture.Solution", "Fixture.side",
                         "Fixture.Defs", edit, claim="follow = follow", local=REFERENCE_FOLLOWER)
    run = tmp_path / "follower"
    by = {r.id: r for r in follower.records}
    assert follower.identity_clean and _checks(run, by["identity"])[1] == quiet
    _, checked = _checks(run, by["t-wrapped"])
    assert by["t-wrapped"].gamma is not None and by["t-wrapped"].gamma.model is False
    assert checked is not None and checked.model.drift == [["Ref.claim", "Ref.follow"]] and not checked.verified
    assert follower.counts.model == 0


@pytest.mark.lean
def test_copy_mode_compares_the_solution_alone(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    root = _project(tmp_path)
    edit = Edit("body", "hand", "-", "s/^def R (n : Nat) : Prop := n = n$/def R (n : Nat) : Prop := n + 0 = n/")
    result = _separate(tmp_path, monkeypatch, root, "copy", "Fixture/Challenge.lean", "Fixture.Copy",
                       "Fixture.Copy.copyTarget", "Fixture.Copy", [edit])
    assert result.mode == "copy" and result.identity_clean
    run = tmp_path / "copy"
    for record in result.records:
        assert record.status == "survivor" and record.gamma is not None and record.gamma.modules == ["Fixture.Copy"]
        assert _rows(run, record) == {"Fixture.Copy.copyTarget": ("unchanged", [], []),
                                      "Fixture.Copy.copyOther": ("unchanged", [], [])}
    assert (result.counts.survivors, result.counts.strict) == (1, 1)


# The same edit of `R`, through the challenge's `zero` for the reference and the solution's own for Γ.
COPY_BODY: str = "s/^def R (n : Nat) : Prop := n = n$/def R (n : Nat) : Prop := n + 0 = n/"
COPY_APART: str = "s/^def R (n : Nat) : Prop := n = n$/def R (n : Nat) : Prop := n + zero = n/"


@pytest.mark.lean
def test_a_copy_mode_reference_is_checked_in_its_own_build(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """As on openai/ten-proofs: the reference imports the challenge's own copy of `R`, which cannot be elaborated
    beside the solution's. Its claims are checked in their own build, where the challenge is the recompiled module.
    The model is verified where both copies of `R` change alike, and withheld where the edited copies differ, as
    they do when the edit names a constant that the two files define apart (#331)."""
    root = _project(tmp_path)
    result = _separate(tmp_path, monkeypatch, root, "copied", "Fixture/Challenge.lean", "Fixture.Copy",
                       "Fixture.Copy.copyTarget", "Fixture.Challenge",
                       [Edit("body", "hand", "-", COPY_BODY), Edit("apart", "hand", "-", COPY_APART)],
                       claim="Fixture.Copy.R 0")
    assert result.mode == "copy" and result.identity_clean
    run = tmp_path / "copied"
    referenced = gamma.ReferenceSnapshot.model_validate_json((run / gamma.REFERENCE_BASELINE).read_text())
    assert referenced.modules == ["Fixture.Challenge"]
    assert {h.name: h.role for h in referenced.definitions} == {"Fixture.Copy.R": "named"}
    by = {r.id: r for r in result.records}
    assert all(r.status == "survivor" and r.gamma is not None and r.gamma.strict for r in result.records)
    quiet = gamma.ModelCheck(symbol=None, drift=[], reference=True)
    changed = gamma.ModelCheck(symbol="Fixture.Copy.R", drift=[], reference=True)
    assert _checks(run, by["identity"])[1] == gamma.ReferenceCheck(model=quiet, conflicts=[], elaborated=True)
    assert _checks(run, by["body"]) == (changed.model_copy(update={"reference": False}),
                                        gamma.ReferenceCheck(model=changed, conflicts=[], elaborated=True))
    assert _checks(run, by["apart"]) == (changed.model_copy(update={"reference": False}), gamma.ReferenceCheck(
        model=changed, conflicts=["Fixture.Copy.zero differs between Γ's and the reference's edited builds"],
        elaborated=True))
    assert {i: r.gamma.model for i, r in by.items() if r.gamma is not None} == {
        "identity": True, "body": True, "apart": False}
    assert (result.counts.survivors, result.counts.strict, result.counts.model) == (2, 2, 1)


@pytest.mark.lean
def test_a_module_system_overlay_carries_the_ir_of_the_modules_no_edit_reaches(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    """#312: `Overlay.Side` exports a specialization of `List.elem` in its `.ir`, which Gamma.lean's own code
    reuses. With the overlay first on the search path, Γ reads `Side` from the overlay, so its `.ir` must be
    there beside the `.olean`."""
    root = tmp_path / "project"
    shutil.copytree(FIXTURES / "module-overlay", root)
    lake_build(root, base=("Overlay.Solution",))
    edit = Edit("body", "hand", "-", "s/^def P (n : Nat) : Prop := n = n$/def P (n : Nat) : Prop := n + 0 = n/")
    result = _separate(tmp_path, monkeypatch, root, "overlay", "Overlay/Defs.lean", "Overlay.Solution",
                       "Overlay.target", "Overlay.Solution", [edit])
    run = tmp_path / "overlay"
    overlay = run / "edits" / "identity" / "overlay" / "Overlay"
    assert sorted(path.name for path in overlay.glob("Side.*")) == [
        "Side.ir", "Side.ir.sig", "Side.olean", "Side.olean.private", "Side.olean.server"]
    assert result.mode == "import" and result.identity_clean
    by = {r.id: r for r in result.records}
    assert {s for s, _, _ in _rows(run, by["identity"]).values()} == {"unchanged"}
    assert by["body"].status == "survivor" and by["body"].gamma is not None and by["body"].gamma.strict


# ---- The same on a pinned Stage 0 upstream (#231): fixtures/gamma as a Git checkout in a work directory.

def _pinned(tmp_path: Path, monkeypatch: pytest.MonkeyPatch, *modules: str) -> Upstream:
    """fixtures/gamma as the pinned upstream `gamma`, built in place with `modules` only, its toolchain
    taken from the Stage 0 work directory."""
    work = tmp_path / "work"
    checkout = work / "upstream" / "gamma"
    shutil.copytree(FIXTURES / "gamma", checkout, ignore=shutil.ignore_patterns(".lake"))
    git = ["git", "-C", str(checkout), "-c", "user.name=refuto", "-c", "user.email=refuto@example.invalid"]
    subprocess.run(["git", "init", "-q", str(checkout)], check=True)
    subprocess.run([*git, "add", "-A"], check=True)
    subprocess.run([*git, "commit", "-q", "-m", "fixture"], check=True)
    commit = subprocess.check_output([*git, "rev-parse", "HEAD"], text=True).strip()
    (work / "home").symlink_to(STAGE0_ELAN.parent, target_is_directory=True)
    lake_build(checkout, base=modules, inside="/work/upstream/gamma")
    toolchain = (checkout / "lean-toolchain").read_text().strip()
    monkeypatch.setattr(manifest, "upstreams", lambda: {"gamma": {
        "repository": "https://example.invalid/gamma.git", "commit": commit, "workspace": "gamma",
        "lean_dir": ".", "toolchain": toolchain}})
    return load_upstream("gamma", work)


def _separate_pinned(tmp_path: Path, monkeypatch: pytest.MonkeyPatch, up: Upstream, name: str, chain: str,
                     solution: str, declaration: str, edits: list[Edit]
                     ) -> tuple[statement_separate.SeparationReport, list[Path | None]]:
    """Run the identity row and `edits` against `up` without a search; also return the overlay of each
    snapshot of the originals (None: the upstream's own build)."""
    monkeypatch.setattr(statement_separate, "_search",
                        lambda *args, **kwargs: ("survivor", ["Reference/claim"], [], None))
    sources: list[Path | None] = []
    snapshot = gamma.snapshot

    def spy(lean: Lean, modules: list[str], target: str | None, job: Path,
            overlay: Path | None = None, members: Sequence[str] = ()) -> gamma.Snapshot:
        sources.append(overlay)
        return snapshot(lean, modules, target, job, overlay, members)

    monkeypatch.setattr(gamma, "snapshot", spy)
    oracle = tmp_path / f"{name}-Reference.lean"
    oracle.write_text(f"-- fuzz-upstream: gamma\nimport {solution}\n"
                      "namespace Ref\ntheorem claim : True := sorry\nend Ref\n")
    spec = Recipe(path=tmp_path / f"{name}.toml", name=name, upstream="gamma", chain=(chain,),
                  solution_module=solution, solution_declaration=declaration)
    result, _ = statement_separate.run(spec, up, oracle, tmp_path / name, loop.Budget(iterations=1),
                                       selected=[Edit("identity", "identity", "-", ""), *edits])
    return result, sources


@pytest.mark.lean
def test_a_copy_mode_upstream_reads_its_originals_from_the_identity_build(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    """As on openai/ten-proofs: the solution has no build output, so the identity row's overlay gives the
    originals, and a changed statement is evidence only."""
    up = _pinned(tmp_path, monkeypatch, "Fixture.Challenge")
    assert not (up.host_dir / ".lake" / "build" / "lib" / "lean" / "Fixture" / "Copy.olean").exists()
    edits = [Edit("body", "hand", "-", "s/^def R (n : Nat) : Prop := n = n$/def R (n : Nat) : Prop := n + 0 = n/"),
             # A default argument: every statement that names `R` now applies it to one more argument.
             Edit("arity", "hand", "-",
                  "s/^def R (n : Nat) : Prop := n = n$/def R (n : Nat) (_ : Nat := 0) : Prop := n = n/")]
    result, sources = _separate_pinned(tmp_path, monkeypatch, up, "copy", "Fixture/Challenge.lean",
                                       "Fixture.Copy", "Fixture.Copy.copyTarget", edits)
    run = tmp_path / "copy"
    assert sources == [run / "edits" / "identity" / "overlay"]
    baseline = gamma.Snapshot.model_validate_json((run / gamma.BASELINE).read_text())
    assert [(o.name, o.target) for o in baseline.theorems] == [
        ("Fixture.Copy.copyTarget", True), ("Fixture.Copy.copyOther", False)]

    assert result.mode == "copy" and result.identity_clean
    by = {r.id: r for r in result.records}
    assert all(r.status == "survivor" for r in result.records)
    unchanged = {"Fixture.Copy.copyTarget": ("unchanged", [], []), "Fixture.Copy.copyOther": ("unchanged", [], [])}
    assert _rows(run, by["identity"]) == _rows(run, by["body"]) == unchanged
    assert {name: status for name, (status, _, _) in _rows(run, by["arity"]).items()} == {
        "Fixture.Copy.copyTarget": "changed", "Fixture.Copy.copyOther": "changed"}
    assert {i: r.gamma.strict for i, r in by.items() if r.gamma is not None} == {
        "identity": True, "body": True, "arity": False}
    assert (result.counts.survivors, result.counts.strict) == (2, 1)


@pytest.mark.lean
def test_an_import_mode_upstream_reads_its_own_build_and_gates_nothing(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    """As on openai/math: the upstream has build output for every module of Γ, which gives the originals.
    A missing original is evidence only, where a project run would make the edit `support-missing`."""
    up = _pinned(tmp_path, monkeypatch, "Fixture.Challenge", "Fixture.Solution")
    edits = [Edit("same", "hand", "-", SAME), Edit("gone", "hand", "-", "/^theorem gone/d")]
    result, sources = _separate_pinned(tmp_path, monkeypatch, up, "import", DEFS, "Fixture.Solution",
                                       "Fixture.side", edits)
    run = tmp_path / "import"
    assert sources == [None]
    assert result.mode == "import" and result.identity_clean
    by = {r.id: r for r in result.records}
    assert {s for s, _, _ in _rows(run, by["identity"]).values()} == {"unchanged"}
    assert by["same"].status == "survivor" and by["same"].gamma is not None and by["same"].gamma.strict
    assert by["gone"].status == "survivor" and by["gone"].gamma is not None and not by["gone"].gamma.strict
    assert _rows(run, by["gone"])["Fixture.gone"] == ("missing", None, [])
    assert (result.counts.survivors, result.counts.strict) == (2, 1)
