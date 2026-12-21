"""The `research` command: the definitions and statement steps of one binding in one search loop.

The command predates the split by step and keeps its records: one loop over
every selected claim of the reference, in file order, then the readings with
`--readings`. The steps alone are definitions.run and statement_refute.run.
"""
from __future__ import annotations

from pathlib import Path

from ..kernel import runinfo, targets
from ..search import loop
from . import reference, statement_refute


def run_reference(ts: targets.TargetSet, solution: str, theorem: str, out: Path, budget: loop.Budget, *,
                  batch_size: int, seed: int, info: runinfo.RunInfo, readings: bool = False) -> loop.Summary:
    """Search the selected claims of a reference against one published declaration.

    With `readings`, a shape pass first finds the selected claims that state
    `theorem` or one conjunct of it, `(type_of% @theorem) ↔ R` or `C ↔ R`, and
    the reading `R` of each is
    searched as a target of its own (targets.add_readings). The run's
    configuration hash then covers the reading declarations."""
    release = reference.prepare(ts, solution, theorem, out)
    if readings:
        statement_refute.add_readings(ts, reference.read_shapes(ts, release, out, theorem), theorem)
        info = info.model_copy(update={"config": loop.search_config(ts, loop.DEFAULT_HEARTBEATS)})
    return reference.search(ts, release, out, theorem, budget, batch_size=batch_size, seed=seed, info=info)
