"""`refuto audit` with [planted] and `refuto replay` of its run, from the public command line."""
import json
from collections.abc import Callable
from hashlib import sha256
from pathlib import Path
from types import SimpleNamespace

import pytest
import typer
from typer.testing import CliRunner

from refuto import cli
from refuto.audit import planted_project, preflight, project, report
from refuto.audit import replay as audit_replay
from refuto.audit.subject import Controls
from refuto.cli import audit, common
from refuto.kernel import runinfo
from refuto.kernel.project import ProjectRecord
from refuto.kernel.targets import TargetSet

PLANTED: str = "[planted]\nsample='sample'\nreference='ref'\n"


@pytest.fixture(autouse=True)
def _no_preflight(monkeypatch: pytest.MonkeyPatch) -> None:
    """These tests replace the plan and the run; tests/kernel/test_runtime.py checks the real preflight."""
    monkeypatch.setattr(preflight, "preflight", lambda *args, **kwargs: None)


def _args(tmp_path: Path, text: str = PLANTED) -> list[str]:
    directory, config = tmp_path / "project", tmp_path / "audit.toml"
    directory.mkdir()
    config.write_text(text)
    return ["audit", str(directory), "--config", str(config), "--run-dir", str(tmp_path / "out")]


def _report() -> SimpleNamespace:
    """What the command reads of the report."""
    return SimpleNamespace(counts=report.Counts.model_construct(bindings=1))


def _listing(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> None:
    listing = planted_project.ListedTarget(
        sample="sample", upstream="example", reference="ref", control=None, lean_options=[],
        binding=("example", "Solution", "T"),
        edits=[planted_project.ListedEdit(id="identity", source="identity", label="identity", sed="",
                                          declaration=None, guard=None)])
    monkeypatch.setattr(audit, "open_project", lambda *_: tmp_path / "project")
    monkeypatch.setattr(planted_project, "plan", lambda *_: SimpleNamespace(listing=lambda: listing))


def test_dry_run_lists_the_resolved_edits(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    _listing(monkeypatch, tmp_path)
    result = CliRunner().invoke(cli._app, [*_args(tmp_path), "--dry-run"])
    assert result.exit_code == 0, result.output
    data = json.loads(result.output)
    assert data["subjects"] == [{"theorem": "T", "kind": "proved", "steps": ["definitions", "statement"]}]
    assert data["edits"][0]["id"] == "identity" and "runtime" in data
    assert "agents" not in data
    assert not (tmp_path / "out").exists()


def test_dry_run_lists_the_agent_arms(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    _listing(monkeypatch, tmp_path)
    text = ('[audit]\nsearch = "agent"\n' + PLANTED + '[[agents]]\nname = "codex"\nadapter = "codex"\n'
            '[[agents]]\nname = "claude"\nadapter = "claude-code"\nmax_checks_per_target = 3\n')
    result = CliRunner().invoke(cli._app, [*_args(tmp_path, text), "--dry-run", "--agent-jobs", "3"])
    assert result.exit_code == 0, result.output
    data = json.loads(result.output)
    assert [(agent["name"], agent["adapter"], agent["max_checks_per_target"]) for agent in data["agents"]] == [
        ("codex", "codex", 20), ("claude", "claude-code", 3)]
    assert not (tmp_path / "out").exists()


@pytest.mark.parametrize("hooked", [False, True])
def test_audit_passes_the_prepared_plan_controls_and_hook(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, hooked: bool,
) -> None:
    prepared = object()
    argv = [*_args(tmp_path), "--jobs", "2", "--proof-jobs", "3", "--seed", "4", "--agent-jobs", "6",
            "--iterations", "5"]
    calls: list[runinfo.RunInfo] = []

    def hook(out: Path) -> None: ...

    def run(first: object, second: object, out: Path, controls: Controls, *, info: runinfo.RunInfo,
            **kwargs: object) -> SimpleNamespace:
        assert out == tmp_path / "out"
        assert controls == Controls(900, 2, 4, 3, 5, 6)
        assert kwargs == {"prepared": prepared, "config_bytes": PLANTED.encode(),
                          "on_planted_run_start": hook if hooked else None}
        calls.append(info)
        return _report()

    monkeypatch.setattr(audit, "open_project", lambda *_: tmp_path / "project")
    monkeypatch.setattr(planted_project, "plan", lambda *_: prepared)
    monkeypatch.setattr(planted_project, "run_project", run)
    monkeypatch.setattr(planted_project, "exit_status", lambda _: 0)
    app = cli.create_app(on_planted_run_start=hook) if hooked else cli._app
    assert cli.invoke(app, argv) == 0
    [info] = calls
    assert info.argv == argv and info.parameters["cmd"] == "audit"
    assert info.parameters["config_sha256"] == sha256(PLANTED.encode()).hexdigest()
    assert (info.parameters["max_total_time"], info.parameters["iterations"]) == (900, 5)


@pytest.mark.parametrize("changed", [["Solution"], []])
def test_audit_explains_why_its_result_is_invalid(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str], changed: list[str],
) -> None:
    provenance = ProjectRecord(path=str(tmp_path), git_commit=None, git_dirty=None, toolchain="test",
                               manifest_sha256="manifest", closures={"Solution": "old"})

    def run(first: object, second: object, out: Path, *_: object, **__: object) -> SimpleNamespace:
        out.mkdir()
        project.write_record(out, project.ProjectAuditRecord(
            project=provenance, subjects=[], label="project", changed=changed))
        return _report()

    monkeypatch.setattr(audit, "open_project", lambda *_: tmp_path / "project")
    monkeypatch.setattr(planted_project, "plan", lambda *_: object())
    monkeypatch.setattr(planted_project, "run_project", run)
    monkeypatch.setattr(planted_project, "exit_status", lambda _: 2)
    assert cli.main(_args(tmp_path)) == 2
    stderr = capsys.readouterr().err
    if changed:
        assert "project build changed: Solution" in stderr
    else:
        assert "planted identity check failed" in stderr and "build changed" not in stderr


@pytest.mark.parametrize(("text", "options", "message"), [
    ("", ["-i", "12"], "--iterations requires [planted]"),
    (PLANTED, ["--workers", "2"], "--workers does not apply"),
    (PLANTED, ["--compile-stale"], "--compile-stale does not apply"),
])
def test_audit_refuses_options_of_the_other_mode(
    tmp_path: Path, text: str, options: list[str], message: str,
) -> None:
    result = CliRunner().invoke(cli._app, [*_args(tmp_path, text), *options])
    assert result.exit_code == 2 and message in " ".join(result.output.replace("│", " ").split())
    assert not (tmp_path / "out").exists()


def _replays(outcome: audit_replay.ReplayOutcome, calls: list[tuple[Path, int]],
             ) -> Callable[[Path, int], audit_replay.ReplayOutcome]:
    def replay(out: Path, jobs: int) -> audit_replay.ReplayOutcome:
        calls.append((out, jobs))
        return outcome
    return replay


def test_replay_runs_the_planted_replay(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str],
) -> None:
    (tmp_path / project.PROJECT_FILE).touch()
    (tmp_path / report.PLANTED_AUDIT_FILE).touch()
    calls: list[tuple[Path, int]] = []
    failure = audit_replay.ReplayFailure(subject="sample", step="definitions", reason="edit changed: rejected")
    for outcome, status, message in (
        (audit_replay.ReplayOutcome(changed=False), 0, "Replayed: the search certificates."),
        (audit_replay.ReplayOutcome(changed=False, search="agent"), 0, "every certificate the agent arms left"),
        (audit_replay.ReplayOutcome(changed=False, failures=(failure,)), 1, "definitions: edit changed: rejected"),
        (audit_replay.ReplayOutcome(changed=True), 2, "project build changed; cannot replay"),
    ):
        monkeypatch.setattr(planted_project, "replay", _replays(outcome, calls))
        assert cli.main(["replay", str(tmp_path), "--jobs", "3"]) == status
        assert message in capsys.readouterr().err
    assert calls == [(tmp_path, 3)] * 4
    refused = CliRunner().invoke(cli._app, ["replay", str(tmp_path), "--at", str(tmp_path)])
    assert refused.exit_code == 2
    assert "--at does not apply to it" in " ".join(refused.output.replace("│", " ").split())


def test_an_app_takes_campaigns_and_the_planted_hook_together() -> None:
    class Campaigns:
        def target_set(self, spec: str) -> TargetSet:
            raise NotImplementedError

    def hook(out: Path) -> None: ...

    campaigns = Campaigns()
    app = cli.create_app(campaigns, on_planted_run_start=hook)
    seen: list[object] = []

    @app.command("probe")
    def probe(ctx: typer.Context) -> int:
        seen.extend([common.campaigns(ctx), common.on_planted_run_start(ctx)])
        return 0

    assert cli.invoke(app, ["probe"]) == 0
    assert seen == [campaigns, hook]


@pytest.mark.parametrize("dry_run", [False, True])
def test_the_test_command_sends_a_planted_config_to_audit(
    tmp_path: Path, capsys: pytest.CaptureFixture[str], dry_run: bool,
) -> None:
    _, directory, _, config, _, out = _args(tmp_path)
    argv = ["test", directory, "--config", config, "--run-dir", out, "--json", *(["--dry-run"] if dry_run else [])]
    assert cli.main(argv) == 2
    error = json.loads(capsys.readouterr().out)["error"]
    assert error["kind"] == "invalid-request" and "[planted]" in error["message"]
    assert "refuto audit" in error["hint"] and "lake build" not in error["hint"]
    assert not (tmp_path / "out").exists()
