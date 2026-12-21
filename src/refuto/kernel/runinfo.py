"""run-info.json: what produced a run directory.

The command writes it once, before the run starts. It holds the command line as
given and as parsed, the hash of the candidate configuration and the commit, so
two run directories can be compared without trusting their names.
"""
from __future__ import annotations

import subprocess
import time
from importlib.metadata import version
from pathlib import Path

from pydantic import BaseModel, ConfigDict

ParameterValue = str | int | float | bool | list[str] | None
PER_RUN: frozenset[str] = frozenset({"seed", "label", "run_dir"})


class RunInfo(BaseModel):
    model_config = ConfigDict(extra="forbid", frozen=True)

    argv: list[str]
    parameters: dict[str, ParameterValue]  # parsed command line, including defaults
    config: str  # loop.search_config: what a candidate key stands for
    refuto_commit: str
    dirty: bool
    started: str

    def configuration(self) -> dict[str, ParameterValue]:
        """The parameters that two runs of one configuration share."""
        return {name: value for name, value in self.parameters.items() if name not in PER_RUN}


def load(run_dir: Path) -> RunInfo:
    return RunInfo.model_validate_json((run_dir / "run-info.json").read_text())


def write(run_dir: Path, info: RunInfo) -> None:
    run_dir.mkdir(parents=True, exist_ok=True)
    (run_dir / "run-info.json").write_text(info.model_dump_json(indent=2, ensure_ascii=True) + "\n")


def code_identity() -> tuple[str, bool]:
    """The commit of the checkout this package runs from and whether it has changes; else `refuto <version>`, clean.

    The package runs from a checkout when its directory is that Git work tree's `src/refuto`. A wheel, even one in a
    virtual environment inside an unrelated repository, is identified by its version."""
    package = Path(__file__).resolve().parents[1]
    try:
        top = subprocess.run(["git", "-C", str(package), "rev-parse", "--show-toplevel"],
                             capture_output=True, text=True, check=False)
    except FileNotFoundError:  # no Git on this host
        return f"refuto {version('refuto')}", False
    if top.returncode != 0 or Path(top.stdout.strip()) / "src" / "refuto" != package:
        return f"refuto {version('refuto')}", False
    checkout = str(package.parents[1])
    commit = subprocess.run(["git", "-C", checkout, "rev-parse", "HEAD"],
                            capture_output=True, text=True, check=True).stdout.strip()
    dirty = subprocess.run(["git", "-C", checkout, "status", "--porcelain"],
                           capture_output=True, text=True, check=True).stdout != ""
    return commit, dirty


def new(argv: list[str], parameters: dict[str, ParameterValue], config: str) -> RunInfo:
    """Record the command line as given and as parsed, and the code that runs it."""
    commit, dirty = code_identity()
    return RunInfo(argv=argv, parameters=parameters, config=config, refuto_commit=commit, dirty=dirty,
                   started=time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()))
