"""`refuto test` on an artifact build and with `--module`, in Lean (#243), in agent mode too (#288).

The artifact build is the minimal Lake fixture's `.lake/build/lib/lean` and nothing else, split by package in two:
`lib/` holds `Minimal`, and `deps/`, given with `--import-dir`, the `Mathlib` and `Aesop` stand-ins. (Lean looks a
module up in the first directory that has its package's directory, so a package cannot be split.) Lean runs with the pinned
toolchain and those two directories as LEAN_PATH; no command the test starts runs Lake. With no sources, step 1 runs
and steps 2 and 3 are left out with the reason `no-source`.
"""
from __future__ import annotations

import contextlib
import io
import json
import shutil
import subprocess
from collections.abc import Iterator
from dataclasses import dataclass
from pathlib import Path
from typing import Any

import pytest

import scripted_agent
from conftest import STAGE0_ELAN, built_minimal
from refuto import api, cli
from refuto.audit import project
from refuto.kernel.proof import ProofChecker
from refuto.kernel.project import ProjectRecord, ProjectRef, open_project
from refuto.search.agent import session
from refuto.search.agent import stage as agent_stage

BOUNDED: str = "Minimal.Solution:Minimal.bounded"
MAIN: str = "Minimal.Solution:Minimal.main"


@dataclass(frozen=True)
class Invoked:
    code: int
    out: str
    err: str


@dataclass(frozen=True)
class Build:
    project: Path  # the built Lake fixture, for the same selection through a Lake root
    lib: Path  # its compiled Minimal package
    deps: Path  # its compiled Mathlib and Aesop stand-ins
    toolchain: str


def _main(argv: list[str], cwd: Path) -> Invoked:
    out, err = io.StringIO(), io.StringIO()
    with contextlib.chdir(cwd), contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
        try:
            code: int = cli.main(argv) or 0
        except SystemExit as stop:
            code = stop.code if isinstance(stop.code, int) else 1
    return Invoked(code, out.getvalue(), err.getvalue())


@pytest.fixture(scope="module")
def build(tmp_path_factory: pytest.TempPathFactory) -> Iterator[Build]:
    with pytest.MonkeyPatch.context() as patch:
        patch.setenv("ELAN_HOME", str(STAGE0_ELAN))
        root = built_minimal(tmp_path_factory.mktemp("minimal"), with_tactic_modules=True)
        project_dir = root / "minimal"
        artifacts = tmp_path_factory.mktemp("artifacts")
        lib, deps = artifacts / "lib", artifacts / "deps"
        shutil.copytree(project_dir / ".lake" / "build" / "lib" / "lean", lib)
        deps.mkdir()
        for path in [*lib.glob("Mathlib*"), *lib.glob("Aesop*")]:
            shutil.move(path, deps / path.name)
        yield Build(project_dir, lib, deps, (project_dir / "lean-toolchain").read_text().strip())


class _Commands:
    """Every command the process starts, as `subprocess.Popen` gets it."""

    def __init__(self, monkeypatch: pytest.MonkeyPatch) -> None:
        self.started: list[list[str]] = []
        commands = self.started

        class Recording(subprocess.Popen):  # type: ignore[type-arg]
            def __init__(self, args: Any, *rest: Any, **options: Any) -> None:
                commands.append([str(arg) for arg in args] if isinstance(args, list | tuple) else [str(args)])
                super().__init__(args, *rest, **options)

        monkeypatch.setattr(subprocess, "Popen", Recording)

    def lake(self) -> list[list[str]]:
        """The commands that name Lake, as a program or inside a shell script."""
        return [command for command in self.started
                if any(word == "lake" or word.endswith("/lake") for arg in command for word in arg.split())]


def _artifact_flags(build: Build) -> list[str]:
    return [str(build.lib), "--toolchain", build.toolchain, "--import-dir", str(build.deps)]


@pytest.mark.lean
def test_an_artifact_build_plans_step_1_and_says_why_not_the_rest(build: Build, tmp_path: Path,
                                                                    monkeypatch: pytest.MonkeyPatch) -> None:
    commands = _Commands(monkeypatch)
    got = _main(["test", *_artifact_flags(build), "--target", BOUNDED, "--target", MAIN, "--dry-run", "--json"],
                tmp_path)
    assert got.code == 0, got.err
    plan = api.TestPlan.model_validate_json(got.out)
    assert plan.build is not None and plan.build.manifest_sha256 is None and plan.build.git_commit is None
    assert plan.build.import_dirs == [str(build.lib), str(build.deps)] and plan.build.toolchain == build.toolchain
    assert sorted((t.target, t.record, t.steps) for t in plan.targets) == [
        (BOUNDED, "binding", ["hypotheses"]), (MAIN, "binding", ["hypotheses"])]
    assert all({(e.step, e.reason) for e in t.excluded} == {("definitions", "no-source"), ("statement", "no-source")}
               for t in plan.targets)
    assert commands.started and commands.lake() == []


@pytest.mark.lean
def test_module_input_selects_the_same_targets_through_both_entry_points(build: Build, tmp_path: Path) -> None:
    """`--module M` with a bare theorem names M's theorem, for a Lake root and an artifact build alike; on the Lake root
    with no target it selects the comparator entries of M."""
    def targets(argv: list[str]) -> list[str]:
        got = _main(["test", *argv, "--dry-run", "--json"], tmp_path)
        assert got.code == 0, got.err
        return [t.target for t in api.TestPlan.model_validate_json(got.out).targets]

    module = ["--module", "Minimal.Solution", "--target", "Minimal.bounded"]
    assert targets([*_artifact_flags(build), *module]) == targets([str(build.project), *module]) == [BOUNDED]
    assert sorted(targets([str(build.project), "--module", "Minimal.Solution"])) == [BOUNDED, MAIN]
    assert sorted(targets([str(build.project), "--module", "Minimal.Challenge"])) == [BOUNDED, MAIN]
    other = _main(["test", str(build.project), "--module", "Minimal.Defs", "--dry-run", "--json"], tmp_path)
    assert other.code == 2 and json.loads(other.out)["error"]["kind"] == "invalid-project"
    assert "no target in module Minimal.Defs" in json.loads(other.out)["error"]["message"]


@pytest.mark.lean
def test_a_project_source_file_plans_as_its_module(build: Build, tmp_path: Path) -> None:
    """`PATH` = a `.lean` file of the project resolves, against Lake's source roots, to the plan of the project root
    with `--module` its module, through the command and `refuto.api` alike (#287)."""
    def plan(argv: list[str]) -> dict[str, Any]:
        got = _main(["test", *argv, "--dry-run", "--json"], tmp_path)
        assert got.code == 0, got.err
        return dict(json.loads(got.out))

    solution = build.project / "Minimal" / "Solution.lean"
    by_module = plan([str(build.project), "--module", "Minimal.Solution"])
    assert plan([str(solution)]) == by_module
    assert sorted(t["target"] for t in by_module["targets"]) == [BOUNDED, MAIN]
    assert plan([str(solution), "--target", "Minimal.bounded"]) == plan(
        [str(build.project), "--module", "Minimal.Solution", "--target", "Minimal.bounded"])
    by_api = api.plan(api.TestRequest(path=solution))
    assert by_api.model_dump(mode="json") == by_module
    # A source file of no target's module is that module, with no target in it.
    other = _main(["test", str(build.project / "Minimal" / "Defs.lean"), "--dry-run", "--json"], tmp_path)
    assert other.code == 2 and "no target in module Minimal.Defs" in json.loads(other.out)["error"]["message"]


@pytest.mark.lean
def test_a_missing_import_directory_is_named(build: Build, tmp_path: Path) -> None:
    got = _main(["test", str(build.lib), "--toolchain", build.toolchain, "--target", "Mathlib.Tactic.Tauto:tauto_ok",
                 "--dry-run", "--json"], tmp_path)
    assert got.code == 2
    error = json.loads(got.out)["error"]
    assert error["kind"] == "invalid-project" and "no compiled Mathlib.Tactic.Tauto" in error["message"]
    assert "--import-dir" in error["message"]


@pytest.mark.lean
def test_an_artifact_build_runs_step_1_without_lake(build: Build, tmp_path: Path,
                                                    monkeypatch: pytest.MonkeyPatch) -> None:
    commands = _Commands(monkeypatch)
    out = tmp_path / "run"
    got = _main(["test", *_artifact_flags(build), "--target", BOUNDED, "-t", "60s", "--run-dir", str(out), "--json"],
                tmp_path)
    summary = api.TestSummary.model_validate_json(got.out)
    assert got.code == summary.exit_code == 1, got.err
    rows = {(r.target, r.step, r.direction, r.kind, r.subject, r.reason, r.blocking) for r in summary.rows}
    assert (BOUNDED, "hypotheses", "obligations", "finding", "Minimal.bounded", None, True) in rows
    assert {(r.step, r.reason) for r in summary.rows if r.kind == "excluded"} == {
        ("definitions", "no-source"), ("statement", "no-source")}
    # The provenance is the pin and the closures: no Lake manifest, no Git.
    recorded = json.loads((out / project.PROJECT_FILE).read_text())["project"]
    assert "manifest_sha256" not in recorded and recorded["git_commit"] is None
    state = ProjectRecord.model_validate(recorded)
    assert state.import_dirs == [str(build.lib), str(build.deps)] and state.toolchain == build.toolchain
    assert "Minimal.Solution" in state.closures

    result = _main(["result", str(out), "--json"], tmp_path)
    assert result.code == 1 and api.TestSummary.model_validate_json(result.out) == summary
    replayed = _main(["replay", str(out)], tmp_path)
    assert replayed.code == 0, replayed.err
    assert commands.started and commands.lake() == []


# What the scripted arm submits (tests/scripted_agent.py): `omega` proves that the hypotheses of `Minimal.bounded`
# contradict each other.
SCRIPT: tuple[str, ...] = ("omega",)
AGENT_CONFIG: str = ('[audit]\nsearch = "agent"\n[[agents]]\nname = "scripted"\nadapter = "codex"\n'
                     f"max_checks_per_target = {len(SCRIPT) + 1}\n")
SCRIPTED_CLI: str = "0" * 64  # the stored CLI digest the scripted sessions report, so that they can be reused


@pytest.mark.lean
def test_an_agent_arm_runs_on_an_artifact_build(build: Build, tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """An agent-mode test of an artifact build (#288): each session reopens the build from the import directories
    and the pin its project reference records, and its certificate replays there; `refuto replay` and session reuse
    (`--reuse-sessions`) read the session as recorded. No command the test starts runs Lake."""
    commands = _Commands(monkeypatch)
    scripted_agent.install(monkeypatch, SCRIPT, cli_sha256=SCRIPTED_CLI)
    config = tmp_path / "agent.toml"
    config.write_text(AGENT_CONFIG)
    out = tmp_path / "run"
    got = _main(["test", *_artifact_flags(build), "--target", BOUNDED, "--config", str(config), "-t", "60s",
                 "--run-dir", str(out), "--json"], tmp_path)
    summary = api.TestSummary.model_validate_json(got.out)
    assert got.code == summary.exit_code == 1, got.err
    assert (BOUNDED, "hypotheses", "finding") in {(r.target, r.step, r.kind) for r in summary.rows}

    sessions = sorted(path.parent for path in out.rglob("session-*/input.json"))
    assert sessions
    ref = ProjectRef(root=build.lib, label=build.lib.name, elan=STAGE0_ELAN, import_dirs=(build.lib, build.deps),
                     toolchain=build.toolchain)
    assert all(session.read_target(path).project == ref for path in sessions)
    # `omega` proves some of the goals, not all: the certified sessions are those with an accepted certificate.
    certified = [path for path in sessions if session.SessionRecord.model_validate_json(
        (path / "session.json").read_bytes()).outcome == "certified"]
    assert certified and all((path / "accepted").is_dir() for path in certified)
    arms = list(out.rglob(f"agent-scripted/{agent_stage.SUMMARY}"))
    assert arms and all(json.loads(arm.read_text())["certified"] for arm in arms)
    # A Lake project's reference keeps the format it had: no artifact-build fields.
    assert json.loads(ProjectRef.of(open_project(build.project), STAGE0_ELAN).model_dump_json()).keys() == {
        "root", "label", "elan", "lake_cache"}

    replayed = _main(["replay", str(out)], tmp_path)
    assert replayed.code == 0, replayed.err
    assert not any(line.startswith("Unsupported: ") for line in replayed.err.splitlines())

    # The recorded session stands in for the same experiment on the same build, as `--reuse-sessions` asks.
    first = certified[0]
    target = session.read_target(first)
    assert isinstance(target, session.GoalTarget) and target.project is not None
    job = session._Job.model_validate_json((first / "input.json").read_bytes())
    record = session.SessionRecord.model_validate_json((first / "session.json").read_bytes())
    assert record.key is not None
    job_key = ProofChecker(target.goal.job(), target.project.open(), tmp_path / "views").job_key
    reused = session.reuse_session(target, job.config, tmp_path / "reused" / first.name, first.parent,
                                   lambda: job_key, SCRIPTED_CLI)
    assert reused is not None and reused.reused_from == str(first)
    assert commands.started and commands.lake() == []
