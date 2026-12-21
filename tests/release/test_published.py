import subprocess
from pathlib import Path

import pytest

from refuto.kernel.lean import Lean, Upstream
from refuto.release import published


def test_inventory_deduplicates_targets_without_combining_different_modules(tmp_path: Path) -> None:
    configs = {
        "a": ('Challenge.A', 'Solution.A', ['Main', 'Aux']),
        "b": ('Challenge.B', 'Solution.A', ['Main']),
        "c": ('Challenge.C', 'Solution.C', ['Main']),
        "d": ('Challenge.D', 'Solution.D', []),
    }
    for filename, (challenge, solution, names) in configs.items():
        (tmp_path / f'{filename}.json').write_text(published.ComparatorConfig(
            challenge_module=challenge, solution_module=solution, theorem_names=names,
        ).model_dump_json())

    targets = published.read_configs('example', tmp_path, [f'{name}.json' for name in configs])
    assert [(row.solution_module, row.theorem) for row in targets] == [
        ('Solution.A', 'Aux'), ('Solution.A', 'Main'), ('Solution.C', 'Main'),
    ]
    assert targets[1].comparator_configs == ('a.json', 'b.json')
    assert targets[1].challenge_modules == ('Challenge.A', 'Challenge.B')


def test_release_overlay_copies_tracked_closure_from_the_pin(tmp_path: Path) -> None:
    def git(*args: str) -> str:
        return subprocess.check_output(["git", "-C", str(checkout), *args], text=True).strip()

    up = Upstream("example", tmp_path, "example", ".")
    checkout = up.host_dir
    checkout.mkdir(parents=True)
    git("init", "--quiet")
    for name, text in {"Challenge.lean": "import Support\n", "Support.lean": "def constant := 0\n"}.items():
        (checkout / name).write_text(text)
    git("add", "Challenge.lean", "Support.lean")
    git("-c", "user.name=Test", "-c", "user.email=test@example.invalid", "commit", "--quiet", "-m", "pin")
    commit = git("rev-parse", "HEAD")
    (checkout / "Support.lean").write_text("def constant := 1\n")
    (checkout / "Untracked.lean").write_text("def untracked := 2\n")

    class RecordingLean(Lean):
        def __init__(self) -> None:
            self.inputs: list[tuple[str, str]] = []

        def release_imports(self, src: Path, rel: Path, log_dir: Path) -> list[Path]:
            return [Path("Support.lean")] if rel == Path("Challenge.lean") else []

        def compile(self, src: Path, rel: str, overlay: Path, log_dir: Path,
                    options: tuple[str, ...] = (), timeout: int = 3600) -> bool:
            self.inputs.append((rel, (src / rel).read_text()))
            return True

    lean = RecordingLean()
    out = tmp_path / "run"
    published._compile_pinned(up, lean, commit, Path("Challenge.lean"), out, out / "overlay", set(), set())
    assert lean.inputs == [("Support.lean", "def constant := 0\n"), ("Challenge.lean", "import Support\n")]
    with pytest.raises(ValueError, match="missing pinned source"):
        published._compile_pinned(up, lean, commit, Path("Untracked.lean"), out, out / "overlay", set(), set())


def test_a_comparator_config_keeps_its_axiom_policy(tmp_path: Path) -> None:
    text = ('{"challenge_module": "C", "solution_module": "S", "theorem_names": ["T"],'
            ' "permitted_axioms": ["propext"], "enable_nanoda": true}')
    (tmp_path / "c.json").write_text(text)
    assert published.ComparatorConfig.model_validate_json(text).enable_nanoda is True
    [d] = published.read_configs("proj", tmp_path, ["c.json"])
    assert d.permitted_axioms == ("propext",)
    assert d.model_dump(mode="json")["permitted_axioms"] == ["propext"]
    assert "permitted_axioms" not in d.model_copy(update={"permitted_axioms": ()}).model_dump(mode="json")


def test_comparator_policy_disagreement_names_both_configs(tmp_path: Path) -> None:
    (tmp_path / "a.json").write_text('{"challenge_module": "C", "solution_module": "S", "theorem_names": ["T"]}')
    (tmp_path / "b.json").write_text('{"challenge_module": "D", "solution_module": "S", "theorem_names": ["T"],'
                                     ' "permitted_axioms": []}')
    [declaration] = published.read_configs("proj", tmp_path, ["a.json"])
    assert declaration.permitted_axioms == ("propext", "Quot.sound", "Classical.choice")
    with pytest.raises(ValueError) as error:
        published.read_configs("proj", tmp_path, ["b.json", "a.json"])
    assert "a.json" in str(error.value) and "b.json" in str(error.value)


def test_comparator_configs_can_list_axioms_in_different_orders(tmp_path: Path) -> None:
    (tmp_path / "a.json").write_text('{"challenge_module": "C", "solution_module": "S", "theorem_names": ["T"],'
                                     ' "permitted_axioms": ["propext", "Quot.sound"]}')
    (tmp_path / "b.json").write_text('{"challenge_module": "D", "solution_module": "S", "theorem_names": ["T"],'
                                     ' "permitted_axioms": ["Quot.sound", "propext"]}')
    [declaration] = published.read_configs("proj", tmp_path, ["a.json", "b.json"])
    assert declaration.permitted_axioms == ("propext", "Quot.sound")
