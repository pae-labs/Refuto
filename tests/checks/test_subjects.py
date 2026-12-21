import json
from pathlib import Path

import pytest

from conftest import STAGE0_ELAN, built_fixture, lake_build
from refuto.checks.statement_refute import open_target_set
from refuto.checks.subjects import SubjectError, classify, discover
from refuto.kernel.lean import Lean, LeanInvocationError, LeanResult
from refuto.kernel.project import open_project
from refuto.release.published import Declaration

FIXTURE = Path(__file__).resolve().parents[1] / "fixtures" / "project"


class Axioms:
    def __init__(self, results: dict[str, LeanResult]) -> None:
        self.results = results
        self.calls: list[list[str]] = []

    def run(self, job: Path, text: str, overlay: Path | None = None, timeout: float = 900) -> LeanResult:
        commands = text.splitlines()
        start = commands.index("#refuto_subjects [") + 1
        self.calls.append([commands[0], *(line.strip().removesuffix(",")
                                         for line in commands[start:commands.index("]", start)])])
        return self.results[commands[0].removeprefix("import ")]


def reports(**axioms: list[str]) -> LeanResult:
    output = "".join(f"refuto.subject.query.{index} {json.dumps(['axioms', name, name, *deps])}\n"
                     for index, (name, deps) in enumerate(sorted(axioms.items())))
    return LeanResult(f"{output}refuto.subject.query.end\n", 0, 0.1)


def test_comparator_theorems_are_open_or_proved_by_their_axioms(tmp_path: Path) -> None:
    found = discover(FIXTURE, "proj", ["comparator.json"], [], [])
    lean = Axioms({
        "Fixture.Challenge": reports(**{"Fixture.false_claim": ["sorryAx"], "Fixture.add_zero'": ["sorryAx"]}),
        "Fixture.Solution": reports(**{"Fixture.false_claim": ["sorryAx"], "Fixture.add_zero'": []}),
    })
    subjects = classify(lean, tmp_path, found)  # type: ignore[arg-type]
    assert {s.declaration.theorem: (s.kind, s.axioms) for s in subjects} == {
        "Fixture.false_claim": ("open", ("sorryAx",)), "Fixture.add_zero'": ("proved", ()),
    }
    assert len(lean.calls) == 2
    assert all(call[1:] == ["Fixture.add_zero'", "Fixture.false_claim"]
               for call in lean.calls)


def test_a_theorem_proved_with_a_foreign_axiom_is_open_and_names_it(tmp_path: Path) -> None:
    found = discover(FIXTURE, "proj", [], ["Fixture.Solution:Fixture.add_zero'"], [])
    lean = Axioms({"Fixture.Solution": reports(**{"Fixture.add_zero'": ["Fixture.cheat", "propext"]})})
    [subject] = classify(lean, tmp_path, found)  # type: ignore[arg-type]
    assert (subject.kind, subject.foreign_axioms, subject.challenge_module, subject.unfinished) == (
        "open", ("Fixture.cheat",), "Fixture.Solution", False)
    assert lean.calls == [["import Fixture.Solution", "Fixture.add_zero'"]]


def test_only_filters_and_rejects_unknown_names() -> None:
    assert [d.theorem for d in discover(FIXTURE, "proj", ["comparator.json"], [], ["Fixture.add_zero'"])] == [
        "Fixture.add_zero'"]
    with pytest.raises(SubjectError, match="Nope"):
        discover(FIXTURE, "proj", ["comparator.json"], [], ["Nope"])


def test_reuses_module_output_across_challenge_and_solution_roles(tmp_path: Path) -> None:
    found = [
        Declaration(upstream="proj", theorem="One", challenge_modules=("A",), solution_module="B",
                    comparator_configs=()),
        Declaration(upstream="proj", theorem="Two", challenge_modules=("B",), solution_module="C",
                    comparator_configs=()),
    ]
    lean = Axioms({"A": reports(One=["sorryAx"]), "B": reports(One=[], Two=["sorryAx"]),
                   "C": LeanResult('refuto.subject.query.0 ["missing"]\nrefuto.subject.query.end\n', 0, 0.1)})
    subjects = classify(lean, tmp_path, found)  # type: ignore[arg-type]
    assert [s.kind for s in subjects] == ["proved", "open"]
    assert subjects[1].challenge_module == "B"
    assert [call for call in lean.calls if call[0] == "import B"] == [
        ["import B", "One", "Two"]]


def test_axiom_policy_uses_sets_including_explicitly_permitted_sorry(tmp_path: Path) -> None:
    config = {"challenge_module": "A", "solution_module": "B", "theorem_names": ["T"],
              "permitted_axioms": ["custom", "sorryAx", "custom"]}
    (tmp_path / "a.json").write_text(json.dumps(config))
    (tmp_path / "b.json").write_text(json.dumps(config | {"permitted_axioms": ["sorryAx", "custom"]}))
    found = discover(tmp_path, "proj", ["*.json"], [], [])
    lean = Axioms({"A": reports(T=["sorryAx"]), "B": reports(T=["sorryAx"])})
    assert classify(lean, tmp_path, found)[0].kind == "proved"  # type: ignore[arg-type]
    lean.results["B"] = reports(T=["custom"])
    assert classify(lean, tmp_path, found)[0].kind == "proved"  # type: ignore[arg-type]


@pytest.mark.parametrize("status", [124, 127, 137])
def test_runner_failure_is_not_a_missing_solution(tmp_path: Path, status: int) -> None:
    found = discover(FIXTURE, "proj", ["comparator.json"], [], ["Fixture.false_claim"])
    lean = Axioms({"Fixture.Challenge": reports(**{"Fixture.false_claim": ["sorryAx"]}),
                   "Fixture.Solution": LeanResult("", status, 0.1)})
    with pytest.raises(LeanInvocationError):
        classify(lean, tmp_path, found)  # type: ignore[arg-type]


def test_missing_solution_import_is_not_open(tmp_path: Path) -> None:
    found = discover(FIXTURE, "proj", ["comparator.json"], [], ["Fixture.false_claim"])
    lean = Axioms({"Fixture.Challenge": reports(**{"Fixture.false_claim": ["sorryAx"]}),
                   "Fixture.Solution": LeanResult("error: unknown module prefix 'Fixture'\n", 1, 0.1)})
    with pytest.raises(LeanInvocationError):
        classify(lean, tmp_path, found)  # type: ignore[arg-type]


def test_explicit_declaration_works_without_comparator_matches(tmp_path: Path) -> None:
    [row] = discover(tmp_path, "proj", ["*.json"], ["«A:B»:℘.«some.name»"], [])
    assert (row.solution_module, row.theorem) == ("«A:B»", "℘.«some.name»")
    with pytest.raises(SubjectError, match="no audit subjects"):
        discover(tmp_path, "proj", ["*.json"], [], [])


def test_accepts_a_structured_report_without_echoing_the_input_name(tmp_path: Path) -> None:
    found = discover(FIXTURE, "proj", [], ["Fixture.Solution:Fixture.«add_zero?'»"], [])
    lean = Axioms({"Fixture.Solution": reports(**{"Fixture.add_zero?'": []})})
    [subject] = classify(lean, tmp_path, found)  # type: ignore[arg-type]
    assert subject.kind == "proved"
    assert subject.constant == "Fixture.add_zero?'"
    assert subject.declaration.theorem == "Fixture.«add_zero?'»"
    assert lean.calls == [["import Fixture.Solution", "Fixture.«add_zero?'»"]]
    assert discover(FIXTURE, "proj", [], ["Fixture.Solution:Fixture.add_zero?'"], [])


def test_a_statement_that_contains_sorry_is_open_and_unfinished(tmp_path: Path) -> None:
    found = discover(FIXTURE, "proj", [], ["Fixture.Challenge:Fixture.value"], [])
    output = reports(**{"Fixture.value": ["sorryAx"]})
    for tag, unfinished in (("axioms", False), ("unfinished", True)):
        lean = Axioms({"Fixture.Challenge": LeanResult(output.output.replace('"axioms"', f'"{tag}"'), 0, 0.1)})
        [subject] = classify(lean, tmp_path, found)  # type: ignore[arg-type]
        assert (subject.kind, subject.unfinished, subject.challenge_module) == ("open", unfinished, "Fixture.Challenge")


def test_search_rejects_theorem_tsv_delimiters_without_rejecting_classification(tmp_path: Path) -> None:
    theorem = "Fixture.«with\ttab»"
    found = discover(FIXTURE, "proj", [], [f"Fixture.Challenge:{theorem}"], [])
    lean = Axioms({"Fixture.Challenge": reports(**{theorem: ["sorryAx"]})})
    [subject] = classify(lean, tmp_path, found)  # type: ignore[arg-type]
    assert subject.kind == "open" and subject.constant == theorem
    with pytest.raises(SubjectError, match="cannot be represented in search records"):
        open_target_set("proj", subject.declaration, mathlib=False, spelling=subject.spelling)


def test_discovery_only_reads_resolved_files_inside_project(tmp_path: Path) -> None:
    root = tmp_path / "project"
    root.mkdir()
    outside = tmp_path / "outside.json"
    outside.write_text("not JSON")
    (root / "escape.json").symlink_to(outside)
    (root / "directory.json").mkdir()
    (root / "comparator.json").write_bytes((FIXTURE / "comparator.json").read_bytes())
    found = discover(root, "proj", ["*.json", "../*.json", "comparator.json"], [], [])
    assert len(found) == 2
    assert all(d.comparator_configs == ("comparator.json",) for d in found)


def test_invalid_config_is_a_subject_error(tmp_path: Path) -> None:
    (tmp_path / "bad.json").write_text("{}")
    with pytest.raises(SubjectError):
        discover(tmp_path, "proj", ["bad.json"], [], [])


@pytest.mark.parametrize("pattern", ["", "/absolute/*.json", "bad\0.json"])
def test_invalid_glob_is_a_subject_error(tmp_path: Path, pattern: str) -> None:
    with pytest.raises(SubjectError):
        discover(tmp_path, "proj", [pattern], [], [])


@pytest.mark.parametrize("entry", ["missing_separator", ":T", "A:", "A\n#check X:T", "A:T\n#check X",
                                   "«A»Next:T", "A:→", "A:A..T", "A:Tλx"])
def test_invalid_explicit_declaration_is_a_subject_error(tmp_path: Path, entry: str) -> None:
    with pytest.raises(SubjectError):
        discover(tmp_path, "proj", [], [entry], [])


def test_line_break_in_comparator_theorem_is_rejected(tmp_path: Path) -> None:
    (tmp_path / "bad.json").write_text(json.dumps({"challenge_module": "A", "solution_module": "B",
                                                  "theorem_names": ["T\n#check X"]}))
    with pytest.raises(SubjectError):
        discover(tmp_path, "proj", ["bad.json"], [], [])


def test_classification_rejects_line_breaks_before_running_lean(tmp_path: Path) -> None:
    found = [Declaration(upstream="proj", theorem="T", challenge_modules=("A\n#check X",),
                         solution_module="B", comparator_configs=())]
    lean = Axioms({})
    with pytest.raises(SubjectError):
        classify(lean, tmp_path, found)  # type: ignore[arg-type]
    assert lean.calls == []


def test_config_read_failure_propagates(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    config = tmp_path / "comparator.json"
    config.touch()

    def fail(path: Path) -> str:
        assert path == config
        raise PermissionError("cannot read config")

    monkeypatch.setattr(Path, "read_text", fail)
    with pytest.raises(PermissionError, match="cannot read config"):
        discover(tmp_path, "proj", ["comparator.json"], [], [])


@pytest.mark.parametrize(("status", "error"), [("ambiguous", "ambiguous"), ("not-prop", "proposition type")])
def test_invalid_resolved_target_is_a_subject_error(tmp_path: Path, status: str, error: str) -> None:
    found = discover(FIXTURE, "proj", [], ["Fixture.Solution:Nat.zero"], [])
    lean = Axioms({"Fixture.Solution": LeanResult(
        f"refuto.subject.query.0 {json.dumps([status])}\nrefuto.subject.query.end\n", 0, 0.1)})
    with pytest.raises(SubjectError, match=error):
        classify(lean, tmp_path, found)  # type: ignore[arg-type]


@pytest.mark.parametrize(("second_record", "status"), [
    ("", 1),
    ("", 0),
    ("refuto.subject.query.0 [\"axioms\"]\nrefuto.subject.query.1 [\"axioms\"]\n", 0),
    ("refuto.subject.query.1 [\"missing\", 1]\n", 0),
])
def test_mixed_batch_refuses_incomplete_duplicate_or_malformed_records(
    tmp_path: Path, second_record: str, status: int,
) -> None:
    found = discover(FIXTURE, "proj", ["comparator.json"], [], [])
    lean = Axioms({
        "Fixture.Challenge": reports(**{"Fixture.false_claim": ["sorryAx"], "Fixture.add_zero'": ["sorryAx"]}),
        "Fixture.Solution": LeanResult(
            f'refuto.subject.query.0 ["missing"]\n{second_record}refuto.subject.query.end\n', status, 0.1),
    })
    with pytest.raises(LeanInvocationError):
        classify(lean, tmp_path, found)  # type: ignore[arg-type]


def test_preserves_commas_in_axiom_names(tmp_path: Path) -> None:
    row = Declaration(upstream="proj", theorem="T", challenge_modules=("A",), solution_module="A",
                      comparator_configs=(), permitted_axioms=("«odd,axiom»",))
    lean = Axioms({"A": reports(T=["«odd,axiom»"])})
    [subject] = classify(lean, tmp_path, [row])  # type: ignore[arg-type]
    assert (subject.kind, subject.axioms) == ("proved", ("«odd,axiom»",))


@pytest.mark.lean
def test_realizes_equation_lemmas_without_exposing_probe_imports(tmp_path: Path) -> None:
    root = built_fixture(tmp_path)
    lean = Lean(open_project(root, elan=STAGE0_ELAN), tmp_path / "cache")
    theorems = ("Fixture.add_zero'", "List.reverse.eq_def", "Nat.add_zero")
    found = discover(root, "fixture", [], [f"Fixture.Solution:{name}" for name in theorems], [])
    assert [subject.kind for subject in classify(lean, tmp_path / "proved", found)] == ["proved"] * 3

    outside = discover(root, "fixture", [], ["Fixture.Solution:Lean.Meta.isProp"], [])
    with pytest.raises(SubjectError, match="Lean.Meta.isProp.*unavailable"):
        classify(lean, tmp_path / "outside", outside)

    solution = root / "Fixture" / "Solution.lean"
    with solution.open("a") as source:
        source.write("\ntheorem Fixture.isProp : True := trivial\n"
                     "namespace Lean.Meta\nexport Fixture (isProp)\nend Lean.Meta\n")
    lake_build(root)
    [alias] = classify(lean, tmp_path / "alias", outside)
    assert alias.kind == "proved"
