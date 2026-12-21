"""Fix each standalone reading at the pinned release before changing definitions."""
from __future__ import annotations

import json
from collections.abc import Collection
from dataclasses import dataclass, replace
from pathlib import Path

from pydantic import BaseModel, ConfigDict, JsonValue, NonNegativeInt

from ..kernel import targets
from ..kernel.lean import Lean, LeanInvocationError, reached

HELPER: Path = Path(__file__).with_name("FrozenReadings.lean")
EXPR: Path = Path(targets.__file__).with_name("ProofExpr.lean")


class Reading(BaseModel):
    model_config = ConfigDict(extra="forbid", frozen=True)
    claim: str
    expr: JsonValue
    dependencies: list[str]


class Range(BaseModel):
    model_config = ConfigDict(extra="forbid", frozen=True)
    declaration: str
    start: NonNegativeInt
    end: NonNegativeInt


class Snapshot(BaseModel):
    model_config = ConfigDict(extra="forbid", frozen=True)
    readings: list[Reading]
    ranges: list[Range]


@dataclass(frozen=True)
class FrozenReference:
    base: targets.TargetSet
    snapshot: Snapshot
    helper: str

    def select(self, ids: Collection[str] | None = None) -> targets.TargetSet:
        kept: list[targets.Target] = []
        declarations: list[str] = []
        needed: set[str] = set()
        by_name = {r.claim: r for r in self.snapshot.readings}
        for t in self.base.targets:
            reading_id = t.id + targets.READING_SUFFIX
            if t.const not in by_name or (ids is not None and reading_id not in ids):
                continue
            reading = by_name[t.const]
            kept.append(targets.Target(reading_id, t.const + targets.READING_SUFFIX, t.block, ("frozen",)))
            needed.update(reading.dependencies)
            payload = json.dumps(reading.expr, ensure_ascii=False, separators=(",", ":"))
            decl = json.dumps(payload, ensure_ascii=False)
            declarations.append(f"theorem {t.const}{targets.READING_SUFFIX} : refuto_frozen_reading% {decl} := sorry\n")
        [block] = self.base.blocks
        lines = self.base.blocks[block].splitlines(keepends=True)
        preserve = {i for r in self.snapshot.ranges if r.declaration in needed for i in range(r.start, r.end + 1)}
        omit = {i for r in self.snapshot.ranges if r.declaration not in needed for i in range(r.start, r.end + 1)}
        source = "".join(line if i not in omit or i in preserve else "\n" for i, line in enumerate(lines))
        # The claims are blanked out of the block; the frozen readings Refuto wrote are not the reader's to confirm.
        return replace(self.base, blocks={block: source, "frozen": self.helper + "\n" + "".join(declarations)},
                       targets=kept, claims={})


def _helper() -> str:
    return "\n".join(p.read_text() for p in (targets.READING, EXPR, HELPER))


def load(base: targets.TargetSet, job: Path) -> FrozenReference:
    """The readings `freeze` fixed in `job`, over the same `base`."""
    return FrozenReference(base, Snapshot.model_validate_json((job / "readings.json").read_bytes()), _helper())


def verified(base: targets.TargetSet, theorem: str, lean: Lean, job: Path, work: Path) -> FrozenReference:
    """The readings `freeze` fixed in `job`, frozen again from `base` in `work`; raise if they differ."""
    stored = load(base, job)
    claims = {r.claim for r in stored.snapshot.readings}
    fresh = freeze(base, {t.id for t in base.targets if t.const in claims}, theorem, lean, work)
    if fresh.snapshot != stored.snapshot:
        raise ValueError(f"{job}: the frozen readings differ from those the release gives now")
    return stored


def freeze(base: targets.TargetSet, selected: Collection[str], theorem: str,
           lean: Lean, job: Path) -> FrozenReference:
    helper = _helper()
    [body] = base.blocks.values()
    head = "".join(f"import {m}\n" for m in ["Lean", *base.imports]) + "\n"
    first = head.count("\n") + 1
    last = first + len(body.splitlines()) - 1
    commands = "".join(f"#refuto_freeze_reading {t.const} {theorem}\n" for t in base.targets if t.id in selected)
    text = head + body + "\n" + helper + "\n" + commands + f"#refuto_reference_ranges {first} {last}\n"
    result = lean.run(job, text)
    log = job / "lean.log"
    if not reached(result, "refuto.frozen.end\n", log) or result.returncode != 0:
        raise LeanInvocationError(f"could not freeze the selected readings; see {log}")
    readings: list[Reading] = []
    ranges: list[Range] = []
    for line in result.output.splitlines():
        tag, _, payload = line.partition("\t")
        if tag == "refuto.frozen.reading":
            readings.append(Reading.model_validate_json(payload))
        elif tag == "refuto.frozen.range":
            ranges.append(Range.model_validate_json(payload))
    if {r.claim for r in readings} != {t.const for t in base.targets if t.id in selected}:
        raise ValueError(f"{job}: wrong frozen reading records")
    snapshot = Snapshot(readings=readings, ranges=ranges)
    (job / "readings.json").write_text(snapshot.model_dump_json(indent=2) + "\n")
    return FrozenReference(base, snapshot, helper)
