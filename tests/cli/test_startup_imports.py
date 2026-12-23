"""The project command line has no dependency on a dataset driver.

Each case runs in a fresh interpreter whose import system refuses `refuto.datasets`: the test's own
process has imported dataset modules already, so `sys.modules` here says nothing.
"""
import json
import subprocess
import sys
from pathlib import Path

import pytest

# Refuses `refuto.datasets`, runs `refuto ARGV...` and prints the exit status and the refused imports.
_PROBE: str = '''
import json
import sys
from pathlib import Path
from types import SimpleNamespace

refused: list[str] = []


class NoDatasets:
    def find_spec(self, name, path=None, target=None):
        if name == "refuto.datasets" or name.startswith("refuto.datasets."):
            refused.append(name)
            raise ImportError(f"{name}: a dataset driver was imported")
        return None


sys.meta_path.insert(0, NoDatasets())

from refuto import cli
from refuto.audit import plan as audit_plan, planted_project, preflight
from refuto.audit import replay as audit_replay
from refuto.audit.config import AuditConfig
from refuto.kernel.project import ProjectRecord

# The preflight, planning and replay are stubbed: what is tested is which modules the commands import.
preflight.preflight = lambda *a, **kw: None
_PLANNED = SimpleNamespace(subjects=[], references=[], config=AuditConfig(),
                           project=SimpleNamespace(label="p", root=Path("/p")),
                           provenance=ProjectRecord(path="/p", git_commit=None, git_dirty=None, toolchain="t",
                                                    manifest_sha256="m", closures={}))
audit_plan.plan = lambda *a, **kw: _PLANNED
audit_plan.prepare = lambda *a, **kw: _PLANNED
audit_replay.replay = lambda out, jobs: audit_replay.ReplayOutcome(changed=False)
planted_project.replay = audit_replay.replay
try:
    status = cli.main(sys.argv[1:])
except SystemExit as stop:
    status = stop.code
loaded = sorted(m for m in sys.modules if m == "refuto.datasets" or m.startswith("refuto.datasets."))
print(json.dumps({"status": status, "refused": refused, "loaded": loaded}))
'''


def _probe(argv: list[str]) -> subprocess.CompletedProcess[str]:
    return subprocess.run([sys.executable, "-c", _PROBE, *argv], capture_output=True, text=True, check=False)


def _run(argv: list[str]) -> dict[str, object]:
    done = _probe(argv)
    assert done.returncode == 0 and done.stdout, done.stderr
    result: dict[str, object] = json.loads(done.stdout.splitlines()[-1])
    return result


@pytest.mark.parametrize("argv", [
    ["--help"], ["test", "--help"], ["audit", "--help"], ["replay", "--help"], ["report", "--help"],
], ids=" ".join)
def test_help_loads_no_dataset_driver(argv: list[str]) -> None:
    assert _run(argv) == {"status": 0, "refused": [], "loaded": []}


def test_planning_a_project_audit_loads_no_dataset_driver(tmp_path: Path) -> None:
    directory = tmp_path / "project"
    directory.mkdir()
    config = tmp_path / "audit.toml"
    config.write_text("")
    argv = ["audit", str(directory), "--config", str(config), "--run-dir", str(tmp_path / "out"), "--dry-run"]
    assert _run(argv) == {"status": 0, "refused": [], "loaded": []}
    assert not (tmp_path / "out").exists()


def test_replaying_a_project_audit_loads_no_dataset_driver(tmp_path: Path) -> None:
    from refuto.audit import project

    (tmp_path / project.PROJECT_FILE).touch()
    assert _run(["replay", str(tmp_path)]) == {"status": 0, "refused": [], "loaded": []}


def test_replaying_a_planted_audit_loads_no_dataset_driver(tmp_path: Path) -> None:
    from refuto.audit import project, report

    (tmp_path / project.PROJECT_FILE).touch()
    (tmp_path / report.PLANTED_AUDIT_FILE).touch()
    assert _run(["replay", str(tmp_path)]) == {"status": 0, "refused": [], "loaded": []}


def test_planning_a_test_loads_no_dataset_driver(tmp_path: Path) -> None:
    directory = tmp_path / "project"
    directory.mkdir()
    argv = ["test", str(directory), "--run-dir", str(tmp_path / "out"), "--dry-run", "--json"]
    assert _run(argv) == {"status": 0, "refused": [], "loaded": []}
    assert not (tmp_path / "out").exists()
