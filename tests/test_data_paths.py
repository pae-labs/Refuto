"""Stage 0 inputs can live outside both the running package and its work directory."""
from pathlib import Path

import pytest

from refuto import data_paths, manifest
from refuto.audit.report import sample_binding
from refuto.kernel.lean import load_upstream
from refuto.release.edits import recipe_named


def _tree(root: Path, digit: str) -> Path:
    samples = root / "samples"
    samples.mkdir(parents=True)
    (samples / "upstreams.toml").write_text(
        f'[demo]\nrepository = "local"\ncommit = "{digit * 40}"\nworkspace = "ws-{digit}"\n'
        f'lean_dir = "."\ntoolchain = "leanprover/lean4:v4.34.{digit}"\n')
    (root / "Example.lean").touch()
    (samples / "example.toml").write_text(
        'upstream = "demo"\n[claim]\nsource = "fixture"\n[solution]\nmodule = "Example"\n'
        f'declaration = "example{digit}"\ncomparator_config = "example.json"\n'
        '[evidence]\nfile = "Example.lean"\nnamespace = "Example"\nimports = ["Example"]\n'
        'match = ["evidence"]\n[mutation]\nchain = ["Example.lean"]\nedit = []\n')
    return root


def test_named_inputs_follow_the_selected_tree_at_use_time(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    first = _tree(tmp_path / "first", "1")
    second = _tree(tmp_path / "second", "2")
    monkeypatch.chdir(tmp_path)
    monkeypatch.delenv("REFUTO_STAGE0_SAMPLES", raising=False)
    monkeypatch.setenv("REFUTO_DATA_ROOT", str(first))
    upstream = load_upstream("demo", tmp_path / "work")
    assert sample_binding("example") == ("demo", "Example", "example1")
    monkeypatch.setenv("REFUTO_DATA_ROOT", str(second))
    assert sample_binding("example") == ("demo", "Example", "example2")
    assert upstream.pin == ("1" * 40, "leanprover/lean4:v4.34.1")
    assert upstream.toolchain == upstream.pin[1]
    assert load_upstream("demo").workspace == "ws-2"
    assert load_upstream("demo", repo_root=first).pin == upstream.pin


def test_staging_is_nested_and_does_not_mix_generated_edits(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    outer = _tree(tmp_path / "outer", "1")
    inner = _tree(tmp_path / "inner", "2")
    (outer / "alternate").mkdir()
    (outer / "samples/example.toml").rename(outer / "alternate/example.toml")
    monkeypatch.setenv("REFUTO_DATA_ROOT", str(outer))
    monkeypatch.setenv("REFUTO_STAGE0_SAMPLES", "alternate")
    assert recipe_named("example").path == outer / "alternate/example.toml"
    assert recipe_named("example").generated_dir == outer / "samples/generated"
    with manifest.rooted(inner):
        assert recipe_named("example").generated_dir == inner / "samples/generated"
        assert sample_binding("example")[2] == "example2"
        with pytest.raises(manifest.Bad), manifest.rooted(tmp_path):
            manifest.sample("example")
        assert data_paths.data_root() == inner
    assert sample_binding("example")[2] == "example1"
