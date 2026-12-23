"""The rows of planted.tsv, as checks/planted.py writes them and reports and replays read them.

Each row describes an edit. Its search records live under edits/<id>/fuzz/.
"""
from __future__ import annotations

from pathlib import Path
from typing import Literal

from pydantic import BaseModel, ConfigDict

from ..kernel import runinfo

type PlantedStatus = Literal[
    "detected", "undetected", "search-incomplete", "broken", "support-broken", "reference-broken", "invalid", "duplicate"]
PLANTED_FILE: str = "planted.tsv"
PLANTED_BINDING_FILE: str = "planted-binding.json"
HEADER: str = "id\tsource\tjudged\tstatus\tclaims\tseconds_to_first\titerations\tproof\n"


class PlantedRow(BaseModel):
    """One row of planted.tsv. `claims` is `-`, a comma list, or `=<id>` for a duplicate."""

    model_config = ConfigDict(extra="forbid", frozen=True)

    id: str
    source: str  # identity | hand | generated | guarded | control
    judged: str  # instance_false | -
    status: PlantedStatus
    claims: str
    seconds_to_first: str
    iterations: int
    proof: str  # yes | no:<file> | n/a | -

    def line(self) -> str:
        return "\t".join([self.id, self.source, self.judged, self.status, self.claims, self.seconds_to_first,
                          str(self.iterations), self.proof]) + "\n"

    def refuted(self) -> list[str]:
        return [] if self.claims == "-" or self.claims.startswith("=") else self.claims.split(",")


class _RunLine(BaseModel):
    """The part of run-info.json that every planted run has; the archived ones have no parsed parameters."""

    model_config = ConfigDict(extra="ignore", frozen=True)

    argv: list[str]
    parameters: dict[str, runinfo.ParameterValue] = {}


def read_rows(run_dir: Path) -> list[PlantedRow]:
    lines = (run_dir / PLANTED_FILE).read_text().splitlines(keepends=True)
    if not lines or lines[0] != HEADER:
        raise ValueError(f"{run_dir / PLANTED_FILE}: not the header of a planted run")
    fields = HEADER.rstrip("\n").split("\t")
    return [PlantedRow.model_validate(dict(zip(fields, line.rstrip("\n").split("\t"), strict=True)))
            for line in lines[1:]]


def run_sample(run_dir: Path) -> tuple[str, str, int | None]:
    """The sample, the reference file and the seed of a planted run, from its run-info.json.

    The archived runs predate the parsed parameters; their command line is
    `planted SAMPLE REFERENCE ... --seed N`."""
    info = _RunLine.model_validate_json((run_dir / "run-info.json").read_text())
    sample, oracle, seed = info.parameters.get("sample"), info.parameters.get("oracle"), info.parameters.get("seed")
    if isinstance(sample, str) and isinstance(oracle, str):
        return sample, oracle, seed if isinstance(seed, int) else None
    argv = info.argv
    if len(argv) < 3 or argv[0] != "planted":
        raise ValueError(f"{run_dir}: run-info.json names no sample and reference")
    given = argv.index("--seed") + 1 if "--seed" in argv else None
    return argv[1], argv[2], int(argv[given]) if given is not None and argv[given].isdecimal() else None
