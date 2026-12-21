"""A `lake build --no-build` answer is reused only while no file Lake may read has moved (#205)."""
from __future__ import annotations

import json
import subprocess
from collections.abc import Callable
from pathlib import Path

import pytest

from refuto.kernel import proof_view
from refuto.kernel.lean import Lean, LeanResult, lake_current
from refuto.kernel.project import Project, open_project

TOOLCHAIN = "leanprover/lean4:v4.34.1"


@pytest.fixture
def project(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> Project:
    monkeypatch.setenv("REFUTO_STAGE0_WORK", str(tmp_path / "work"))
    monkeypatch.delenv("REFUTO_LAKE_CACHE", raising=False)
    root, elan = tmp_path / "proj", tmp_path / "elan"
    root.mkdir()
    (root / "lean-toolchain").write_text(TOOLCHAIN + "\n")
    (root / "lakefile.toml").write_text('name = "proj"\n')
    (root / "lake-manifest.json").write_text(json.dumps(
        {"version": "1.1.0", "packagesDir": ".lake/packages", "packages": [], "name": "proj"}))
    (root / "Fixture.lean").write_text("def x := 1\n")
    toolchain = elan / "toolchains" / "leanprover--lean4---v4.34.1"
    (toolchain / "bin").mkdir(parents=True)
    (toolchain / "bin" / "lean").touch()
    (toolchain / "lib" / "lean").mkdir(parents=True)
    return open_project(root, elan=elan)


class Counted:
    def __init__(self, answer: bool = True, during: Callable[[], object] = lambda: None) -> None:
        self.answer = answer
        self.during = during
        self.calls = 0

    def __call__(self) -> bool:
        self.calls += 1
        self.during()
        return self.answer


def test_a_positive_answer_is_reused_until_a_file_lake_reads_moves(project: Project) -> None:
    check = Counted()
    assert lake_current(project, ["+Fixture:olean"], check)
    assert lake_current(project, ["+Fixture:olean"], check)
    assert check.calls == 1
    assert lake_current(project, ["+Other:olean"], check)
    assert check.calls == 2
    (project.root / ".git").mkdir()
    (project.root / ".git" / "index").write_text("refreshed by git status\n")
    assert lake_current(project, ["+Fixture:olean"], check)
    assert check.calls == 2
    (project.root / "Fixture.lean").write_text("def x := 2 -- edited\n")
    assert lake_current(project, ["+Fixture:olean"], check)
    assert check.calls == 3
    (project.toolchain_dir / "lib" / "lean" / "Init.olean").touch()
    assert lake_current(project, ["+Fixture:olean"], check)
    assert check.calls == 4


def test_a_negative_answer_is_asked_again(project: Project) -> None:
    check = Counted(answer=False)
    assert not lake_current(project, ["+Fixture:olean"], check)
    assert not lake_current(project, ["+Fixture:olean"], check)
    assert check.calls == 2


def test_an_answer_given_while_a_file_moved_is_not_kept(project: Project) -> None:
    edits = iter(range(100))
    moving = Counted(during=lambda: (project.root / "Fixture.lean").write_text(f"def x := {next(edits)}0\n"))
    assert lake_current(project, ["+Fixture:olean"], moving)
    assert lake_current(project, ["+Fixture:olean"], moving)
    assert moving.calls == 2


def test_a_dependency_behind_a_symbolic_link_is_read_through_it(project: Project, tmp_path: Path) -> None:
    outside = tmp_path / "dep"
    outside.mkdir()
    (outside / "Dep.lean").write_text("def y := 1\n")
    (project.root / ".lake" / "packages").mkdir(parents=True)
    (project.root / ".lake" / "packages" / "dep").symlink_to(outside)
    check = Counted()
    assert lake_current(project, ["+Fixture:olean"], check)
    (outside / "Dep.lean").write_text("def y := 22\n")
    assert lake_current(project, ["+Fixture:olean"], check)
    assert check.calls == 2


def test_the_proof_view_runs_lake_once_for_the_same_files(project: Project, monkeypatch: pytest.MonkeyPatch) -> None:
    closure = "toolchain\tLean (version test)\nFixture\t/work/project/.lake/build/lib/lean/Fixture.olean\n"
    commands: list[list[str]] = []

    def run(command: list[str], **kwargs: object) -> subprocess.CompletedProcess[str]:
        commands.append(command)
        lake = "--no-build" in command
        return subprocess.CompletedProcess(command, 0, "" if lake else closure, "")

    monkeypatch.setattr(proof_view.subprocess, "run", run)
    for _ in range(2):
        modules = proof_view._closure(project, project.toolchain_dir, ("Fixture",), None)
        assert modules == {"Fixture": "/work/project/.lake/build/lib/lean/Fixture.olean"}
    assert ["--no-build" in command for command in commands] == [False, True, False]


def test_build_current_reuses_the_answer_and_says_so_in_its_log(project: Project, tmp_path: Path,
                                                                  monkeypatch: pytest.MonkeyPatch) -> None:
    lean = Lean.__new__(Lean)
    lean.up, lean.cache, lean.cancel = project, tmp_path / "cache", None
    scripts: list[str] = []

    def timed(job: Path, mounts: list[str], script: str, log: str, **_: object) -> LeanResult:
        scripts.append(script)
        (job / log).write_text("lake output\n")
        return LeanResult("", 0, 0.1)

    monkeypatch.setattr(lean, "_timed", timed)
    assert lean.build_current(tmp_path / "first", "Fixture")
    assert lean.build_current(tmp_path / "second", "Fixture")
    assert scripts == ["lake build --no-build +Fixture:olean"]
    assert (tmp_path / "first" / "lake-no-build.Fixture.log").read_text() == "lake output\n"
    assert "same files" in (tmp_path / "second" / "lake-no-build.Fixture.log").read_text()
