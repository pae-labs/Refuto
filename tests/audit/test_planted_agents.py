"""Agent-mode planted audits: the arms, their report rows and their replay."""
import json
from collections.abc import Mapping
from pathlib import Path
from typing import Literal

import pytest

from planted_steps import fake_planted_steps, no_references, project_info, project_inputs
from refuto import api, cli
from refuto.audit import planted_project, preflight, report
from refuto.audit.config import AgentEntry, AuditConfig
from refuto.audit.subject import Controls
from refuto.checks import definitions, planted_runs
from refuto.cli import audit as audit_command
from refuto.kernel import project as kernel_project
from refuto.kernel import targets
from refuto.kernel.lean import Package
from refuto.kernel.project import ProjectRef
from refuto.kernel.proof import ProofArtifact, ProofExpression, ProofJob, ProofWork, ReplayResult
from refuto.kernel.targets import Signature
from refuto.search.agent import session
from refuto.search.agent import stage as agent_stage
from refuto.search.agent.adapters import AgentConfig
from refuto.search.agent.session import AgentTarget, GoalTarget, SessionRecord, SessionState
from refuto.search.seen import CompletedProofRecord


def _agent_mode(cfg: AuditConfig, *agents: AgentEntry) -> AuditConfig:
    return cfg.model_copy(update={"audit": cfg.audit.model_copy(update={"search": "agent"}), "agents": agents})


class _Stage:
    """Stands in for agent_stage.run_stage: certifies the first target on the edits in `certify`."""

    def __init__(self, monkeypatch: pytest.MonkeyPatch, certify: set[str], *, fail: set[str] = frozenset()) -> None:
        self.calls: list[dict[str, object]] = []
        self.certify = certify
        self.fail = fail  # the edits on which every session fails
        monkeypatch.setattr(definitions, "prove_goals", lambda *_, **__: [])
        monkeypatch.setattr(agent_stage, "run_stage", self)

    def __call__(self, ts: targets.TargetSet, config: AgentConfig, out: Path, *, package: Package,
                 project: ProjectRef | None, overlay: Path | None, forbidden_modules: tuple[str, ...],
                 shared_blocks: bool, jobs: int, reuse: agent_stage.EarlierRun | None = None,
                 points: Mapping[str, tuple[str, ...]] | None = None) -> agent_stage.StageSummary:
        self.calls.append({"targets": [t.id for t in ts.targets], "config": config, "out": out, "package": package,
                           "project": project, "overlay": overlay, "forbidden_modules": forbidden_modules,
                           "shared_blocks": shared_blocks, "jobs": jobs, "points": points})
        out.mkdir(parents=True)
        certified = (ts.targets[0].id,) if out.parent.name in self.certify else ()
        outcome = "failed" if out.parent.name in self.fail else "certified" if certified else "no-finding"
        sessions = tuple(SessionRecord(target=t.id, state=SessionState(), outcome=outcome, seconds=0)
                         for t in ts.targets)
        summary = agent_stage.StageSummary(
            sessions=sessions, certified=certified,
            certificates=tuple("session-0001/accepted/certificate.json" for _ in certified),
            invalid_sessions=(), not_attempted=(),
            usage=agent_stage.UsageTotals(sessions_reporting=0, input_tokens=0, cached_input_tokens=0,
                                          output_tokens=0, cost_usd=None))
        (out / agent_stage.SUMMARY).write_text(summary.model_dump_json())
        # As run_stage does, replay.tsv holds a row per certified session.
        (out / agent_stage.REPLAY).write_text("".join(
            agent_stage.ReplayRow(target=target, status="refuted", certificate=certificate, axioms=()).line()
            for target, certificate in zip(summary.certified, summary.certificates, strict=True)))
        return summary


def test_agent_mode_planted_edit_whose_sessions_all_failed_reached_no_verdict(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("ELAN_HOME", str(tmp_path / "elan"))
    package, plain = project_inputs(tmp_path, "checkout")
    fake_planted_steps(monkeypatch, package)
    _Stage(monkeypatch, certify=set(), fail={"identity"})
    cfg = _agent_mode(plain, AgentEntry(name="codex", adapter="codex"))
    out = tmp_path / "out"
    planted_project.run_project(package, cfg, out, Controls(60, 1, 4, 1, 2), info=project_info(),
                                prepared=planted_project.plan(package, cfg))
    assert [(row.id, row.status) for row in planted_runs.read_rows(out / "definitions/sample")] == [
        ("identity", "search-incomplete"), ("changed", "undetected"), ("control", "duplicate")]


def test_agent_mode_planted_arms_work_each_searchable_edit_in_place_of_the_search(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("ELAN_HOME", str(tmp_path / "elan"))
    package, plain = project_inputs(tmp_path, "checkout")
    fake_planted_steps(monkeypatch, package)
    stage = _Stage(monkeypatch, certify={"changed"})
    cfg = _agent_mode(plain, AgentEntry(name="codex", adapter="codex"), AgentEntry(name="claude", adapter="claude-code"))
    out = tmp_path / "out"
    planted_project.run_project(package, cfg, out, Controls(60, 1, 4, 1, 2, agent_jobs=3), info=project_info(),
                                prepared=planted_project.plan(package, cfg))
    record = report.PlantedAuditRecord.model_validate_json((out / "planted.json").read_text())
    assert record.search == "agent" and record.identity_clean
    # The duplicate control is not searchable; each other edit gets every arm, in config order.
    edits = Path("definitions/sample/edits")
    expected = {edit: [report.AgentArm(
        name=name, step="definitions", path=f"{edits / edit}/agent-{name}", targets=["Same/agreement"],
        certified=["Same/agreement"] if edit == "changed" else [],
        certificates=[f"{edits / edit}/agent-{name}/session-0001/accepted/certificate.json"] if edit == "changed"
        else []) for name in ("codex", "claude")] for edit in ("identity", "changed")}
    assert record.agents == expected
    assert [(row.id, row.status, row.claims) for row in planted_runs.read_rows(out / "definitions/sample")] == [
        ("identity", "undetected", "-"), ("changed", "detected", "agreement"), ("control", "duplicate", "=identity")]
    assert not list(out.glob("definitions/sample/edits/*/fuzz"))
    first = stage.calls[0]
    assert first["out"] == out / edits / "identity" / "agent-codex"
    assert first["overlay"] == out / edits / "identity" / "overlay"
    assert first["forbidden_modules"] == ("Fixture",) and first["shared_blocks"] is True and first["jobs"] == 3
    assert first["package"] == package and first["config"] == AgentConfig(adapter="codex")
    assert first["project"] == ProjectRef(root=package.root, label="checkout", elan=tmp_path / "elan")


def _armed_audit(tmp_path: Path, monkeypatch: pytest.MonkeyPatch, replayed: list[str], *, certify: set[str],
                 prove: set[str] = frozenset(), agents: bool = True) -> Path:
    """A planted audit whose codex arm works each searchable edit in agent mode and certifies the edits in
    `certify`, and proves the claims of the edits in `prove` that it did not refute; without `agents`, a mechanical audit that detects nothing.

    The stage and its replay are real; Lean, the sessions and the trusted checker are stubs. Each fresh
    replay appends its status, taken from `replayed[0]`, to `replayed`."""
    monkeypatch.setenv("ELAN_HOME", str(tmp_path / "elan"))
    package, cfg = project_inputs(tmp_path, "checkout")
    fake_planted_steps(monkeypatch, package, detected=())
    monkeypatch.setattr(kernel_project, "open_project", lambda *_, **__: package)
    monkeypatch.setattr(agent_stage, "Lean", lambda *_: object())
    monkeypatch.setattr(agent_stage, "definitions", lambda view, *_: {t.const: () for t in view.targets})
    monkeypatch.setattr(agent_stage.loop, "signatures",
                        lambda view, *_: {t.const: Signature(universes=0, binders=()) for t in view.targets})

    monkeypatch.setattr(agent_stage, "goal_statements", lambda goals, *_: {
        goal.id: agent_stage.GoalText(statement="True", definitions=()) for goal in goals})

    class Checker:
        def __init__(self, job: ProofJob, *_: object, **__: object) -> None:
            self.kind = job.kind

        def replay(self, artifact: ProofArtifact, work: Path) -> ReplayResult:
            if self.kind == "prove":
                return ReplayResult(status="proved")
            replayed.append(replayed[0])
            return ReplayResult(status=replayed[0])  # type: ignore[arg-type]

    def certify_as(output: Path, kind: Literal["refute", "prove"], target: str) -> SessionRecord:
        (output / "accepted" / "certificates").mkdir(parents=True)
        artifact = ProofArtifact(job_key="job", proof=ProofExpression(nodes=(("proof",),)))
        (output / "accepted" / "certificates" / "a.json").write_text(artifact.model_dump_json())
        (output / "accepted" / "seen.jsonl").write_text(CompletedProofRecord(
            kind=kind, target=target, attempt_key="a", status="refuted" if kind == "refute" else "proved", detail="",
            certificate="certificates/a.json", axioms=(), work=ProofWork()).model_dump_json() + "\n")
        return SessionRecord(target=target, state=SessionState(certified=True), outcome="certified", seconds=0)

    def attempt(job: AgentTarget | GoalTarget, config: AgentConfig, output: Path) -> SessionRecord:
        if isinstance(job, GoalTarget):
            assert job.overlay is not None and job.goal.forbidden_modules == ("Fixture",)
            output.mkdir()
            (output / "input.json").write_text(session._Job(target=job, config=config, deadline=0).model_dump_json())
            if job.overlay.parent.name in prove:
                return certify_as(output, "prove", job.goal.target)
            return SessionRecord(target=job.goal.id, state=SessionState(), outcome="no-finding", seconds=0)
        target, = job.targets.targets
        assert job.overlay is not None
        # A definitions goal may not use the solution; a separation goal reads the reference against it.
        separation = "separate" in job.overlay.parts
        assert job.forbidden_modules == (() if separation else ("Fixture",))
        output.mkdir()
        (output / "input.json").write_text(session._Job(target=job, config=config, deadline=0).model_dump_json())
        if job.overlay.parent.name not in certify:
            return SessionRecord(target=target.id, state=SessionState(), outcome="no-finding", seconds=0)
        return certify_as(output, "refute", target.id)

    monkeypatch.setattr(agent_stage, "ProofChecker", Checker)
    monkeypatch.setattr(agent_stage, "run_session", attempt)
    if agents:
        cfg = _agent_mode(cfg, AgentEntry(name="codex", adapter="codex"))
    out = tmp_path / "out"
    planted_project.run_project(package, cfg, out, Controls(60, 1, 0, 1, None), info=project_info())
    return out


_ARM_CERTIFICATE: str = "agent-codex/session-0001/accepted/certificates/a.json"


def test_planted_agent_detections_are_reported(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    replayed = ["refuted"]
    out = _armed_audit(tmp_path, monkeypatch, replayed, certify={"changed"})
    result = report.Report.model_validate_json((out / "report.json").read_text())
    rows = {row.edit: row for row in result.edits}
    changed = rows["changed"]
    [search] = changed.searches
    # The row is detected by the arm; no mechanical search left a detection.
    assert search.status == "detected" and search.refuted == ["agreement"] and not search.detections
    [input_id] = [item.id for item in result.header.inputs if item.kind == "planted"]
    assert changed.agent_detections == [report.AgentDetection(
        by="codex", run="definitions/sample", target="Same/agreement",
        certificate=report.FileRef(input=input_id, path=f"definitions/sample/edits/changed/{_ARM_CERTIFICATE}"),
        axioms=[])]
    assert not rows["identity"].agent_detections
    # The FileRef names a file of its input.
    assert (out / changed.agent_detections[0].certificate.path).is_file()
    # A definitions run given directly holds the certificate relative to itself.
    [direct] = [row for row in report.planted_edits([out / "definitions/sample"], no_references(tmp_path)) if row.edit == "changed"]
    [hit] = direct.agent_detections
    assert (hit.run, hit.certificate.path) == ("", f"edits/changed/{_ARM_CERTIFICATE}")
    assert planted_project.replay(out, jobs=1).status == 0


def test_the_claims_no_arm_refuted_at_an_edit_are_proved_apart(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    out = _armed_audit(tmp_path, monkeypatch, ["refuted"], certify=set(), prove={"changed"})
    record = report.PlantedAuditRecord.model_validate_json((out / "planted.json").read_text())
    assert {edit: [(arm.direction, arm.targets, len(arm.certified)) for arm in arms]
            for edit, arms in record.agents.items()} == {
        "identity": [("refute", ["Same/agreement"], 0), ("prove", ["Same/agreement"], 0)],
        "changed": [("refute", ["Same/agreement"], 0), ("prove", ["Same/agreement"], 1)]}
    # A proof does not make an edit detected.
    assert [(row.id, row.status) for row in planted_runs.read_rows(out / "definitions/sample")][:2] == [
        ("identity", "undetected"), ("changed", "undetected")]
    rows = {row.edit: row for row in report.Report.model_validate_json((out / "report.json").read_text()).edits}
    [claims] = rows["changed"].agent_claims
    assert claims.claims == ["Same/agreement"] and [(p.by, p.target) for p in claims.proved] == [("codex", "Same/agreement")]
    assert (out / claims.proved[0].certificate.path).is_file()
    assert rows["identity"].agent_claims[0].proved == [] and not rows["changed"].agent_detections
    assert planted_project.replay(out, jobs=1).status == 0
    # A record that drops the prove arm, or that also calls the claim refuted, does not replay.
    path = out / "planted.json"
    kept = path.read_text()
    dropped = record.model_copy(update={"agents": {**record.agents, "changed": record.agents["changed"][:1]}})
    path.write_text(dropped.model_dump_json())
    assert "for 1 claims no arm refuted" in planted_project.replay(out, jobs=1).failures[0].reason
    refute, proof = record.agents["changed"]
    both = refute.model_copy(update={"certified": proof.certified, "certificates": proof.certificates})
    path.write_text(record.model_copy(update={"agents": {**record.agents, "changed": [both, proof]}}).model_dump_json())
    with pytest.raises(ValueError, match="edit changed: Same/agreement is both refuted and proved"):
        report.planted_edits([out], no_references(tmp_path))
    path.write_text(kept)


def test_planted_audit_without_arms_reports_no_agent_fields(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    out = _armed_audit(tmp_path, monkeypatch, ["refuted"], certify={"changed"}, agents=False)
    assert "agent" not in (out / "report.json").read_text()
    assert "search" not in json.loads((out / "planted.json").read_text())
    assert planted_project.replay(out, jobs=1).status == 0


def test_an_agent_detection_of_the_identity_row_fails_the_audit(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    out = _armed_audit(tmp_path, monkeypatch, ["refuted"], certify={"identity"})
    assert planted_project.exit_status(out) == 2
    assert not report.PlantedAuditRecord.model_validate_json((out / "planted.json").read_text()).identity_clean
    [identity] = [row for row in report.planted_edits([out], no_references(tmp_path)) if row.edit == "identity"]
    assert [hit.by for hit in identity.agent_detections] == ["codex"]


def test_a_moved_planted_audit_replays_its_agent_arms(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    replayed = ["refuted"]
    out = _armed_audit(tmp_path, monkeypatch, replayed, certify={"changed"})
    moved = out.rename(tmp_path / "moved")
    signed: list[Path | None] = []
    monkeypatch.setattr(agent_stage.loop, "signatures", lambda view, _lean, _work, overlay: signed.append(overlay) or {
        t.const: Signature(universes=0, binders=()) for t in view.targets})
    assert planted_project.replay(moved, jobs=1).status == 0
    # The stages' replays of the definitions and separation certificates, then the moved audit's.
    assert replayed == ["refuted"] * 5
    # The identity row's claim was not refuted: its prove goal is rebuilt too. Lean reads every goal at the edit
    # compiled again, not at the build output the audit left.
    rebuilt = [overlay for overlay in signed if overlay is not None]
    assert [(overlay.parent.name, overlay.name) for overlay in rebuilt] == [
        ("identity", "overlay"), ("changed", "overlay"), ("changed", "proof-overlay")] and len(signed) == 3
    assert not any(overlay.is_relative_to(moved / step) for overlay in rebuilt for step in ("definitions", "statement"))


@pytest.mark.parametrize(("damage", "step", "reason"), [
    ("rejected", "definitions/sample/edits/changed/agent-codex", "Same/agreement replayed as rejected"),
    ("overlay", "definitions/sample/edits/changed/agent-codex", "the recorded run does not match this audit's arm and project"),
    ("targets", "definitions/sample/edits/changed/agent-codex",
     "recorded targets ['Same/agreement', 'Same/other'], but the subject gives ['Same/agreement']"),
    ("duplicate-row", "definitions", "records agent arms on the edits ['identity', 'changed', 'control'], not on the "
                          "searchable ['identity', 'changed']"),
    ("order", "definitions/sample/edits/changed", "are not the configured definitions arms ['codex']"),
    ("row", "definitions/sample/edits/changed", "edit changed: undetected refuting [], but the arms certified ['Same/agreement']"),
    ("mode", None, "records edits, guidance, steps or search mode other than the planned config"),
])
def test_a_changed_planted_agent_arm_fails_the_replay(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, damage: str, step: str | None, reason: str,
) -> None:
    replayed = ["refuted"]
    out = _armed_audit(tmp_path, monkeypatch, replayed, certify={"changed"})
    assert planted_project.replay(out, jobs=1).status == 0
    planted_json = out / report.PLANTED_AUDIT_FILE
    record = json.loads(planted_json.read_text())
    [arm] = record["agents"]["changed"]
    arm_dir = out / "definitions/sample/edits/changed/agent-codex"
    match damage:
        case "rejected":
            replayed[0] = "rejected"
        case "overlay":
            run = json.loads((arm_dir / "agent.json").read_text())
            run["overlay"] = str(out / "definitions/sample/edits/identity/overlay")
            (arm_dir / "agent.json").write_text(json.dumps(run))
        case "targets":
            arm.update(targets=["Same/agreement", "Same/other"])
        case "duplicate-row":
            record["agents"]["control"] = [{**arm, "path": "definitions/sample/edits/control/agent-codex"}]
        case "order":
            record["agents"]["changed"] = [arm, arm]
        case "row":
            tsv = out / "definitions/sample" / planted_runs.PLANTED_FILE
            tsv.write_text(tsv.read_text().replace("\tdetected\tagreement\t", "\tundetected\t-\t", 1))
        case "mode":
            record.pop("search")
    planted_json.write_text(json.dumps(record))
    outcome = planted_project.replay(out, jobs=1)
    assert outcome.status == 1
    # A rejected replay fails the separation's arm as well.
    failure, *separation = outcome.failures
    assert [f.step for f in separation] == (
        ["statement/separate/edits/changed/agent-codex"] if damage == "rejected" else [])
    assert failure.subject == "sample"
    assert failure.step == step
    assert reason in failure.reason


_BOTH_STEPS: str = '"definitions", "statement"'


@pytest.mark.parametrize(("steps", "detected", "sessions_fail", "code"), [
    pytest.param(_BOTH_STEPS, ("changed",), False, 0, id="edit-detected"),
    pytest.param(_BOTH_STEPS, ("identity",), False, 2, id="identity-refuted"),
    pytest.param('"definitions"', ("identity",), False, 2, id="identity-refuted-definitions-only"),
    pytest.param(_BOTH_STEPS, (), True, 2, id="identity-sessions-failed"),
])
def test_audit_and_result_exit_alike_on_a_planted_run(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, steps: str, detected: tuple[str, ...], sessions_fail: bool,
    code: int,
) -> None:
    monkeypatch.setenv("ELAN_HOME", str(tmp_path / "elan"))
    package, _ = project_inputs(tmp_path, "checkout")
    fake_planted_steps(monkeypatch, package, detected=detected)
    monkeypatch.setattr(preflight, "preflight", lambda *_, **__: None)
    monkeypatch.setattr(audit_command, "open_project", lambda *_: package)
    config = tmp_path / "audit.toml"
    config.write_text(f"""
[audit]
steps = [{steps}]
search = "{"agent" if sessions_fail else "mechanical"}"
[planted]
sample = "sample.toml"
reference = "Same.lean"
control = "control.toml"
selection = "hand"
guided = true
lean_options = ["autoImplicit=false"]
[search]
heartbeats = 123
random_arm = false
strong_steps = true
batch = 3
stall_after = 7
""")
    if sessions_fail:
        _Stage(monkeypatch, certify=set(), fail={"identity", "changed"})
        with config.open("a") as text:
            text.write('[[agents]]\nname = "codex"\nadapter = "codex"\n')
    out = tmp_path / "out"
    assert cli.main(["audit", str(package.root), "--config", str(config), "--run-dir", str(out)]) == code
    assert cli.main(["result", str(out)]) == code
    summary = api.result(out).summary
    # A planted detection measures the search; it is never a blocking finding of the project.
    assert summary.run_kind == "planted" and not any(row.blocking for row in summary.rows)
    assert [(reason.exit_code, "identity check is not clean" in reason.message) for reason in summary.reasons] == (
        [(2, True)] if code == 2 else [])
