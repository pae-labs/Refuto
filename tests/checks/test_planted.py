"""The planted run of one recipe, without Lean."""
from pathlib import Path

import pytest

from refuto.checks import planted, statement_separate
from refuto.kernel.lean import Lean, LeanResult
from refuto.kernel.project import Project
from refuto.kernel.targets import TargetSet
from refuto.release.edits import Edit, Guard, Recipe
from refuto.search import catalog, loop


def test_combined_edit_id_collisions_fail_before_either_run_creates_output(tmp_path: Path) -> None:
    project = Project(tmp_path / "project", "proj", "v", tmp_path / "toolchain")
    oracle = tmp_path / "Reference.lean"
    oracle.write_text("import Model\nnamespace Ref\ntheorem claim : True := sorry\nend Ref\n")
    spec = Recipe(path=tmp_path / "recipe.toml", name="recipe", upstream="not-registered",
                  chain=("Model.lean",), solution_module="Solution", solution_declaration="fact")
    control = tmp_path / "control.toml"
    control.write_text('sample = "recipe"\n[[edit]]\nid = "identity"\nsed = "s/a/b/"\nreason = "control"\n')
    budget = loop.Budget(iterations=1)
    out = tmp_path / "out"
    with pytest.raises(ValueError, match="edit id 'identity' is repeated"):
        statement_separate.run(spec, project, oracle, out, budget, which="none", control=control)
    assert not out.exists()
    with pytest.raises(ValueError, match="edit id 'identity' is repeated"):
        planted.run(spec, project, oracle, out, budget, which="none", extra=[Edit("identity", "hand", "-", "s/a/b/")])
    assert not out.exists()


def test_project_planted_without_proof_compiles_the_lake_module_path(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    root = tmp_path / "project"
    source = root / "src" / "Model.lean"
    source.parent.mkdir(parents=True)
    source.write_text("def model := True\n")
    oracle = tmp_path / "Reference.lean"
    oracle.write_text("import Model\nnamespace Ref\ntheorem claim : True := sorry\nend Ref\n")
    project = Project(root, "proj", "v", tmp_path / "toolchain")
    spec = Recipe(path=tmp_path / "recipe.toml", name="recipe", upstream="not-registered",
                  chain=("src/Model.lean",), solution_module="Solution", solution_declaration="fact")
    monkeypatch.setattr(Lean, "_timed", lambda *a, **kw: LeanResult("/work/project/lib", 0, 0))
    monkeypatch.setattr(Lean, "source_roots", lambda *a: [source.parent])

    def compile_module(lean: Lean, copied: Path, rel: str, overlay: Path, log: Path, options: object) -> bool:
        assert rel == "Model.lean"
        assert (copied / rel).read_text() == source.read_text()
        return False  # Exercise actual row recording without launching Lean.

    monkeypatch.setattr(Lean, "compile", compile_module)
    out = tmp_path / "out"
    assert planted.run(spec, project, oracle, out, loop.Budget(iterations=1), which="none") == 2
    assert not (out / "edits" / "identity" / "src" / "src").exists()


def test_project_planted_proof_check_cannot_change_the_search_overlay(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    root = tmp_path / "project"
    root.mkdir()
    (root / "Model.lean").write_text("def model := True\n")
    (root / "Solution.lean").write_text("theorem fact : True := trivial\n")
    oracle = tmp_path / "Reference.lean"
    oracle.write_text("import Solution\nnamespace Ref\ntheorem claim : True := sorry\nend Ref\n")
    project = Project(root, "proj", "v", tmp_path / "toolchain")
    spec = Recipe(path=tmp_path / "recipe.toml", name="recipe", upstream="not-registered",
                  chain=("Model.lean",), solution_module="Solution", solution_declaration="fact")
    monkeypatch.setattr(Lean, "_timed", lambda *a, **kw: LeanResult("/work/project/lib", 0, 0))
    monkeypatch.setattr(Lean, "source_roots", lambda *a: [root])
    monkeypatch.setattr(planted, "reference_broken", lambda *_: False)

    def compile_module(_lean: Lean, _src: Path, rel: str, overlay: Path, _job: Path, _options: object) -> bool:
        overlay.mkdir(parents=True, exist_ok=True)
        (overlay / Path(rel).with_suffix(".olean")).touch()
        return True

    def signatures(_ts: TargetSet, _lean: Lean, fuzz: Path, overlay: Path) -> dict[str, object]:
        assert (overlay / "Model.olean").exists() and not (overlay / "Solution.olean").exists()
        log = fuzz / "signature" / "lean.log"
        log.parent.mkdir(parents=True)
        log.touch()
        return {}

    monkeypatch.setattr(Lean, "compile", compile_module)
    monkeypatch.setattr(loop, "signatures", signatures)
    summary = loop.Summary(target_set="Reference", iterations=1, checked=1, rounds=1, errors=0, unfinished=0,
                           seconds=0, targets=1, with_signature=1, found=0, stalled=0)
    monkeypatch.setattr(loop, "run", lambda *a, **kw: summary)
    monkeypatch.setattr(loop, "recheck", lambda *_, **__: None)
    monkeypatch.setattr(loop, "confirmed_findings", lambda *_: [])
    out = tmp_path / "out"
    assert planted.run(spec, project, oracle, out, loop.Budget(iterations=1), which="none",
                       proof_survival=True) == 0
    identity = out / "edits" / "identity"
    assert (identity / "proof-overlay" / "Solution.olean").is_file()
    assert not (identity / "overlay" / "Solution.olean").exists()


@pytest.mark.parametrize("guided", [False, True])
def test_only_a_guarded_edit_of_a_guided_run_gets_the_guided_strategy(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, guided: bool,
) -> None:
    root = tmp_path / "project"
    root.mkdir()
    (root / "Model.lean").write_text("def model := True\n")
    oracle = tmp_path / "Reference.lean"
    oracle.write_text("import Model\nnamespace Ref\ntheorem claim : True := sorry\nend Ref\n")
    project = Project(root, "proj", "v", tmp_path / "toolchain")
    spec = Recipe(path=tmp_path / "recipe.toml", name="recipe", upstream="not-registered",
                  chain=("Model.lean",), solution_module="Solution", solution_declaration="fact")
    guard = Guard(declaration="model", parameter="n", value=4, replacement="reject")
    edits = [Edit("identity", "identity", "-", ""), Edit("plain", "hand", "-", "plain"),
             Edit("guarded", "guarded", "-", "guarded", guard=guard)]
    monkeypatch.setattr(Lean, "_timed", lambda *a, **kw: LeanResult("/work/project/lib", 0, 0))
    monkeypatch.setattr(Lean, "source_roots", lambda *a: [root])
    monkeypatch.setattr(Lean, "compile", lambda *_: True)
    monkeypatch.setattr(planted, "sed", lambda prog, path: path.write_text(prog))
    monkeypatch.setattr(planted, "reference_broken", lambda *_: False)

    def signatures(_ts: TargetSet, _lean: Lean, fuzz: Path, _overlay: Path) -> dict[str, object]:
        log = fuzz / "signature" / "lean.log"
        log.parent.mkdir(parents=True)
        log.touch()
        return {}

    strategies: list[object] = []

    def search(*_: object, strategy: object, **__: object) -> loop.Summary:
        strategies.append(strategy)
        return loop.Summary(target_set="Reference", iterations=1, checked=1, rounds=1, errors=0, unfinished=0,
                            seconds=0, targets=1, with_signature=1, found=0, stalled=0)

    monkeypatch.setattr(planted.guided_search, "guided", lambda guard, seed: (guard, seed))
    monkeypatch.setattr(loop, "signatures", signatures)
    monkeypatch.setattr(loop, "run", search)
    monkeypatch.setattr(loop, "recheck", lambda *_, **__: None)
    monkeypatch.setattr(loop, "confirmed_findings", lambda *_: [])
    assert planted.run(spec, project, oracle, tmp_path / "out", loop.Budget(iterations=1), selected=edits,
                       guided=guided, seed=7) == 0
    assert strategies == [catalog.assignments, catalog.assignments, (guard, 7) if guided else catalog.assignments]
