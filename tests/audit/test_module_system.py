"""An audit of a Lean 4.36 module-system project: subjects, hypotheses and megatheorem obligations.

The fixture is a `module` file whose declarations are exposed with `public section`, the layout of
DeepMind's formal-papers. Set REFUTO_OLD_ELAN to an elan home with v4.36.0, and REFUTO_FUZZ_LEAN=1
to run in the Stage 0 sandbox.
"""
import os
import shutil
import subprocess
from pathlib import Path

import pytest

from conftest import FIXTURES, STAGE0_ELAN
from refuto.audit import replay as audit_replay
from refuto.audit import project, report, subject
from refuto.kernel.lean import elan_toolchain
from refuto.kernel.resources import sandbox_command
from refuto.kernel.runinfo import RunInfo

TOOLCHAIN: str = "leanprover/lean4:v4.36.0"


def _build(root: Path, elan: Path) -> None:
    toolchain = elan_toolchain(elan, (root / "lean-toolchain").read_text().strip())
    got = subprocess.run(
        [*sandbox_command(), "none", "/work/project", f"rw:{root}:/work/project", f"ro:{toolchain}:/toolchain", "--",
         "bash", "-c", "export PATH=/toolchain/bin:$PATH; lake build Papers.Demo"],
        capture_output=True, text=True, check=False)
    assert got.returncode == 0, got.stdout + got.stderr


@pytest.mark.lean
def test_module_system_audit_and_megatheorem_obligations(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    elan = Path(os.environ.get("REFUTO_OLD_ELAN", str(STAGE0_ELAN)))
    if not elan_toolchain(elan, TOOLCHAIN).is_dir():
        pytest.skip(f"set REFUTO_OLD_ELAN to an elan home with {TOOLCHAIN}")
    monkeypatch.setenv("ELAN_HOME", str(elan))
    root = tmp_path / "project"
    shutil.copytree(FIXTURES / "module-system", root)
    _build(root, elan)
    cfg = tmp_path / "audit.toml"
    theorems = ("refl_true", "from_false", "classical_or", "cited", "uses_bad")
    listed = ", ".join(f'"Papers.Demo:Papers.Demo.{name}"' for name in theorems)
    cfg.write_text(f'[subjects]\ncomparator = []\ndeclarations = [{listed}]\n[audit]\nsteps = ["hypotheses"]\n')
    out = tmp_path / "out"
    info = RunInfo(argv=["audit"], parameters={}, config="c", refuto_commit="0" * 40, dirty=False, started="t")
    controls = subject.Controls(seconds=60, jobs=1, seed=0, proof_jobs=1, iterations=1)
    assert project.run(root, cfg, out, controls, workers=1, info=info) == 0

    recorded = report.Report.model_validate_json((out / "report.json").read_text())
    # Declarations of a module-system module resolve, and a contradictory hypothesis is still a finding.
    assert {binding.theorem for binding in recorded.bindings} == {
        "Papers.Demo.refl_true", "Papers.Demo.from_false", "Papers.Demo.classical_or"}
    assert {binding.theorem for binding in recorded.bindings
            if any(step.state == "findings" for step in binding.steps)} == {"Papers.Demo.from_false"}
    opened = {entry.subject.rpartition(".")[2]: entry for entry in recorded.open_statements}
    # `cited` uses another axiom. `uses_bad` uses a megatheorem, whose own statement is then a subject
    # too: it is a premise the kernel never checked, so it gets the same hypotheses obligations.
    assert set(opened) == {"cited", "uses_bad", "bad"}
    assert opened["cited"].foreign_axioms == ("Papers.Demo.given",)
    for name in ("uses_bad", "bad"):
        assert opened[name].foreign_axioms[0].endswith("Papers.Demo.bad.megatheoremAx")
        step = opened[name].hypotheses
        assert step is not None and step.state == "findings"
        assert [finding.verdict for finding in step.findings] == ["vacuous"]
        assert all(finding.certificate is not None for finding in step.findings)
    assert audit_replay.replay(out, jobs=1).status == 0
