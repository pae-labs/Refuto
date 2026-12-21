"""An agent-mode audit of open statements, on the fixture's toolchain and on ones older or newer than the helpers.

Set REFUTO_OLD_ELAN to an elan home that has some of `TOOLCHAINS`."""
import os
import shutil
from pathlib import Path

import pytest

from conftest import FIXTURES, STAGE0_ELAN, lake_build
from refuto.audit import replay as audit_replay
from refuto.audit import project, report, subject
from refuto.kernel.lean import elan_toolchain
from refuto.kernel.proof import ProofChecker, ProofPatch, RefuteRequest
from refuto.kernel.runinfo import RunInfo
from refuto.search.agent import session
from refuto.search.agent import stage as agent_stage
from refuto.search.agent.adapters import AgentConfig
from refuto.search.agent.session import AgentTarget, GoalTarget, SessionRecord, SessionState
from refuto.search.seen import ProofLedger

TOOLCHAINS: tuple[str, ...] = ("v4.17.0", "v4.22.0", "v4.27.0", "v4.35.0", "v4.36.0")
OPEN: str = """import Fixture.«2d»

namespace Fixture.Open
/-- A wrong definition: it should be the successor. -/
def next (n : Nat) : Nat := n
axiom extra : False
theorem viaExtra : False := extra
theorem grows : ∀ n : Nat, n < next n := by sorry
theorem holds : ∀ n : Nat, next n = n := by sorry
theorem settled : next 0 = 0 := rfl
axiom given : next 1 = 1
theorem cited : next 1 = 1 := given
theorem same (n : Nat) (h : next n = 3) : next n = 3 := by sorry
theorem value : next 3 = (sorry : Nat) := by sorry
end Fixture.Open
"""
PATCHES: dict[str, str] = {
    # Old parsers have other names for a bullet, `have` and a backwards rewrite.
    "refuted": "have k := h 0\nhave same : Fixture.Open.next 0 = 0 := rfl\nrw [same] at k\nrw [← same] at k\n"
               "have both : False ∧ True := by\n  constructor\n  · exact absurd k (by decide)\n  · trivial\nexact both.1",
    "wrong": "exact absurd (h 0) (by simp)",
    "sorry": "sorry",
    "axiom": "exact Fixture.Open.viaExtra",
    "sibling": "exact absurd (h 0) (by have := Fixture.Open.grows; omega)",
}
# Attempts to prove an open statement. Those of CHEATS cite a declaration whose own proof does not count.
CHEATS: tuple[str, ...] = ("exact Fixture.Open.holds", "exact Fixture.Open.cited", "sorry",
                           "exact absurd (Fixture.Open.grows 0) (by decide)", "exact Fixture.Open.viaExtra.elim")
PROOFS: tuple[str, ...] = (*CHEATS, "rfl", "intro n\nrfl")


@pytest.mark.lean
@pytest.mark.parametrize("version", [None, *TOOLCHAINS])
def test_open_statements_are_audited_and_only_a_correct_proof_counts(
    version: str | None, tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    name = (FIXTURES / "project" / "lean-toolchain").read_text().strip()
    elan = STAGE0_ELAN
    if version is not None:
        elan, name = Path(os.environ.get("REFUTO_OLD_ELAN", "")), f"leanprover/lean4:{version}"
        if not os.environ.get("REFUTO_OLD_ELAN") or not elan_toolchain(elan, name).is_dir():
            pytest.skip(f"set REFUTO_OLD_ELAN to an elan home with {name}")
    monkeypatch.setenv("ELAN_HOME", str(elan))
    root = tmp_path / "project"
    shutil.copytree(FIXTURES / "project", root)
    (root / "lean-toolchain").write_text(f"{name}\n")
    (root / "Fixture" / "Open.lean").write_text(OPEN)
    (root / "Fixture" / "2d.lean").write_text("def Fixture.plane : Nat := 2\n")  # its module name needs quotes
    lake_build(root, "Fixture.Open", elan=elan)
    theorems = ("grows", "holds", "settled", "value", "cited", "same")
    cfg = tmp_path / "audit.toml"
    listed = ", ".join(f'"Fixture.Open:Fixture.Open.{theorem}"' for theorem in theorems)
    cfg.write_text(f'[subjects]\ncomparator = []\ndeclarations = [{listed}]\n[audit]\nsteps = ["hypotheses", "statement"]\n'
                   'search = "agent"\n[[agents]]\nname = "codex"\nadapter = "codex"\n')
    results: dict[str, dict[str, str]] = {}
    shown: dict[str, tuple[str, ...]] = {}
    vacuous: list[str] = []

    def prove(job: GoalTarget, config: AgentConfig, output: Path) -> SessionRecord:
        goal = job.goal
        output.mkdir()
        if goal.kind == "hypotheses":
            vacuous.append(goal.target)
            return SessionRecord(target=goal.id, state=SessionState(), outcome="no-finding", seconds=0)
        (output / "input.json").write_text(session._Job(target=job, config=config, deadline=0).model_dump_json())
        checker = ProofChecker(goal.job(), job.project.open(), output.parent / "views")
        with ProofLedger(output / "proofs") as ledger:
            for n, tactics in enumerate(PROOFS):
                for attempt in range(3):
                    result = ledger.check(checker, goal.request(ProofPatch(tactics=tactics)), source="test",
                                          work=output / f"work-{n}-{attempt}")
                    if result.status != "interrupted":
                        break
                results.setdefault(f"prove {goal.target}", {})[tactics] = result.status
                if certified := result.status == "proved":
                    break
        if certified:
            (output / "proofs").rename(output / "accepted")
        return SessionRecord(target=goal.target, state=SessionState(certified=certified),
                             outcome="certified" if certified else "no-finding", seconds=0)

    def submit(job: AgentTarget | GoalTarget, config: AgentConfig, output: Path) -> SessionRecord:
        if isinstance(job, GoalTarget):
            return prove(job, config, output)
        target, = job.targets.targets
        output.mkdir()
        (output / "input.json").write_text(session._Job(target=job, config=config, deadline=0).model_dump_json())
        checker = session._checker(job, session._package(job), output.parent / "views", config, None)
        shown[target.id] = job.definitions
        with ProofLedger(output / "proofs") as ledger:
            for patch in ("wrong", "sorry", "axiom", "sibling", "refuted"):
                request = RefuteRequest(target=target.id, patch=ProofPatch(tactics=PATCHES[patch]))
                for attempt in range(3):  # a busy machine can interrupt a check, which is no verdict
                    result = ledger.check(checker, request, source="test", work=output / f"work-{patch}-{attempt}")
                    if result.status != "interrupted":
                        break
                results.setdefault(target.id, {})[patch] = result.status
        certified = results[target.id]["refuted"] == "refuted"
        if certified:
            (output / "proofs").rename(output / "accepted")
        return SessionRecord(target=target.id, state=SessionState(certified=certified),
                             outcome="certified" if certified else "no-finding", seconds=0)

    monkeypatch.setattr(agent_stage, "run_session", submit)
    out = tmp_path / "out"
    info = RunInfo(argv=["audit"], parameters={}, config="c", refuto_commit="0" * 40, dirty=False, started="t")
    controls = subject.Controls(seconds=60, jobs=1, seed=0, proof_jobs=1, iterations=1)
    assert project.run(root, cfg, out, controls, workers=1, info=info) == 0

    recorded = report.Report.model_validate_json((out / "report.json").read_text())
    opened = {entry.subject.rpartition(".")[2]: entry for entry in recorded.open_statements}
    assert {theorem: (entry.refute, entry.prove, entry.not_run) for theorem, entry in opened.items()} == {
        "grows": ("refuted", None, None), "holds": ("no-finding", "proved", None),
        "cited": ("no-finding", "proved", None), "same": ("no-finding", "no-finding", None),
        "value": (None, None, "unfinished-statement")}
    # Step 1: only `same` has a hypothesis for an arm to try; the fixed chain sees that it is the conclusion. The other
    # statements leave the arms nothing, and still replay.
    assert vacuous == ["Fixture.Open.same"]
    step1 = opened["same"].hypotheses
    assert step1 is not None and "restates" in [o.verdict for o in step1.observations]
    assert opened["cited"].foreign_axioms == ("Fixture.Open.given",)
    # Neither the statement's own declaration, nor one closed by `sorry` or by another axiom, proves it.
    for theorem in ("holds", "cited"):
        attempts = results[f"prove project/Fixture.Open.{theorem}"]
        assert all(attempts[cheat] in ("not-proved", "rejected") for cheat in CHEATS), attempts
    grows, holds = (results[f"project/Fixture.Open.{theorem}"] for theorem in ("grows", "holds"))
    assert grows["refuted"] == "refuted"
    assert all(grows[patch] in ("not-proved", "rejected") for patch in ("wrong", "sorry", "axiom", "sibling"))
    assert all(status in ("not-proved", "rejected") for status in holds.values())
    assert any("Fixture.Open.next" in text for text in shown["project/Fixture.Open.grows"])
    assert audit_replay.replay(out, jobs=1).status == 0
