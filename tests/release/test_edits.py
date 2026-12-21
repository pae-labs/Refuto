from pathlib import Path

import pytest

from refuto.kernel.lean import Lean, LeanResult
from refuto.kernel.project import Project
from refuto.release.edits import (Edit, ProofCheck, chain_layout, changed_lines, duplicate_of, package_source,
                                  pinned, recipe, topological)


@pytest.mark.parametrize("file", ["../Outside.lean", "/Outside.lean", "Source/../Outside.lean"])
def test_recipe_rejects_an_escaping_chain(tmp_path: Path, file: str) -> None:
    path = tmp_path / "recipe.toml"
    path.write_text(f'upstream = "not-registered"\n[mutation]\nchain = ["{file}"]\n'
                    '[solution]\nmodule = "Solution"\ndeclaration = "fact"\n')
    with pytest.raises(ValueError, match="package-relative file"):
        recipe(path)


@pytest.mark.parametrize("id", [".", "..", "/escape", "a/b", "a\\b", "a\tb", *(
    f"edit{boundary}" for boundary in "\n\r\v\f\x1c\x1d\x1e\x85\u2028\u2029"
)])
def test_edit_ids_cannot_name_paths(id: str) -> None:
    with pytest.raises(ValueError, match="unsafe edit id"):
        Edit(id, "hand", "-", "s/a/b/")


def test_recipe_is_registry_independent_but_project_source_must_remain_inside(tmp_path: Path) -> None:
    path = tmp_path / "recipe.toml"
    path.write_text('upstream = "not-registered"\n[mutation]\nchain = ["Source.lean"]\n'
                    '[solution]\nmodule = "Solution"\ndeclaration = "fact"\n')
    spec = recipe(path)
    assert spec.upstream == "not-registered" and spec.chain == ("Source.lean",)
    root = tmp_path / "project"
    root.mkdir()
    (root / "Source.lean").symlink_to(path)
    project = Project(root, "proj", "v", tmp_path / "toolchain")
    with pytest.raises(ValueError, match="source is outside"):
        package_source(project, spec.chain[0])


@pytest.mark.parametrize("artifacts", [(), ("Model.olean",), ("Model.olean", "src/Model.olean")])
def test_overlapping_project_source_roots_require_one_built_module_name(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, artifacts: tuple[str, ...],
) -> None:
    root = tmp_path / "project"
    src = root / "src"
    src.mkdir(parents=True)
    (src / "Model.lean").touch()
    lib = root / ".lake" / "build" / "lib" / "lean"
    for artifact in artifacts:
        path = lib / artifact
        path.parent.mkdir(parents=True, exist_ok=True)
        path.touch()
    project = Project(root, "proj", "v", tmp_path / "toolchain")
    monkeypatch.setattr(Lean, "_timed", lambda *a, **kw: LeanResult("/work/project/lib", 0, 0))
    monkeypatch.setattr(Lean, "source_roots", lambda *a: [root, src])
    lean = Lean(project, tmp_path / "cache")
    if len(artifacts) == 1:
        assert chain_layout(lean, tmp_path / "layout", ("src/Model.lean",)) == (
            ("Model.lean",), {"Model.lean": "src/Model.lean"})
    else:
        with pytest.raises(ValueError, match="expected one Lake module path"):
            chain_layout(lean, tmp_path / "layout", ("src/Model.lean",))


def test_project_proof_check_names_overlay_files_relative_to_lake_source_root(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    root = tmp_path / "project"
    src = root / "src"
    src.mkdir(parents=True)
    for name in ("Model.lean", "Solution.lean"):
        (src / name).touch()
    project = Project(root, "proj", "v", tmp_path / "toolchain")
    monkeypatch.setattr(Lean, "_timed", lambda *a, **kw: LeanResult("/work/project/lib", 0, 0))
    monkeypatch.setattr(Lean, "source_roots", lambda *a: [src])
    lean = Lean(project, tmp_path / "cache")
    proof = ProofCheck(lean, project, "Solution", ("src/Model.lean",), tmp_path, (),
                       graph={"Model": ["Model"], "Solution": ["Solution", "Model"]})
    assert (proof.mode, proof.chain, proof.files) == ("import", ("Model.lean",), ["Solution.lean"])
    assert proof.source("Model.lean") == "src/Model.lean"
    assert proof.source("Solution.lean") == "src/Solution.lean"


def test_duplicate_of_names_the_first_row_with_the_same_file():
    earlier = {}
    assert duplicate_of(b"a", earlier, "identity") is None
    assert duplicate_of(b"b", earlier, "hand-1") is None
    assert duplicate_of(b"b", earlier, "g001") == "hand-1"
    assert duplicate_of(b"b", earlier, "g002") == "hand-1"
    assert duplicate_of(b"c", earlier, "g003") is None


def test_topological_order_by_closure_size():
    closures = {"A": {"A"}, "B": {"A", "B"}, "C": {"A", "B", "C"}, "D": {"D"}}
    assert topological(["C", "D", "B"], closures, "A") == ["B", "C"]


def test_changed_lines_and_pinning():
    assert changed_lines(["a", "b", "c"], ["a", "B", "c"]) == [1]
    with pytest.raises(ValueError):
        changed_lines(["a"], ["a", "b"])
    assert pinned("s/x/y/", ["a x", "b", "c x"], "c x") == "3s/x/y/"
    assert pinned("s/x/y/", ["a x", "b", "a x"], "a x") is None
    assert pinned("s/x/y/", ["b"], "a x") is None
