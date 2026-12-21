"""One contract for asking Lean a question: a helper file, an input model and an output model.

`run_query` writes the input as JSON next to the batch file, runs the helper's command in the sandbox,
and validates the one JSON document the command writes back. The helper text reads and writes those
files through `Query.lean`; everything else Lean prints stays in the job's `lean.log`.

A query that Lean did not run to its end is an execution error (`LeanInvocationError`), and an output
that does not match the model raises `pydantic.ValidationError`. Neither is an answer.
"""
from __future__ import annotations

from collections.abc import Callable, Sequence
from dataclasses import dataclass
from pathlib import Path
from typing import Protocol

from pydantic import BaseModel

from .lean import LeanInvocationError, LeanResult, ending

QUERY: Path = Path(__file__).with_name("Query.lean")
INPUT: str = "query-input.json"
OUTPUT: str = "query-output.json"


class Runner(Protocol):
    """What a query needs from a Lean runtime: run one file, with an optional overlay before the build."""

    def run(self, job: Path, text: str, overlay: Path | None = None, timeout: float = 900) -> LeanResult: ...


@dataclass(frozen=True)
class LeanQuery[In: BaseModel, Out: BaseModel]:
    """A Lean command `command` defined by `helpers` (inlined in order after Query.lean), which reads an
    `input` document and writes an `output` document. `imports` gives the modules the file imports for
    an input; `Lean` is always imported first."""

    command: str
    helpers: tuple[Path, ...]
    input: type[In]
    output: type[Out]
    imports: Callable[[In], Sequence[str]]
    # Lean text elaborated after the imports and before the helpers, such as a reference whose claims the
    # command reads; none by default.
    preamble: Callable[[In], str] | None = None

    def text(self, value: In) -> str:
        """The Lean file that runs the query on `value`."""
        modules = dict.fromkeys(["Lean", *self.imports(value)])
        helpers = "\n".join(p.read_text() for p in (QUERY, *self.helpers))
        before = self.preamble(value) if self.preamble is not None else ""
        return "".join(f"import {m}\n" for m in modules) + "\n" + before + helpers + f"\n{self.command}\n"


def run_query[In: BaseModel, Out: BaseModel](query: LeanQuery[In, Out], value: In, lean: Runner, job: Path,
                                               overlay: Path | None = None, timeout: float = 900) -> Out:
    """Run `query` on `value` in `job`, with `overlay` in front of the build; the document it wrote."""
    job.mkdir(parents=True, exist_ok=True)
    (job / INPUT).write_text(value.model_dump_json())
    result = job / OUTPUT
    result.unlink(missing_ok=True)
    res = lean.run(job, query.text(value), overlay, timeout)
    log = job / "lean.log"
    if ending(res, log) == "stopped" or res.returncode != 0 or not result.is_file():
        raise LeanInvocationError(f"the query {query.command} did not finish (exit status {res.returncode}); see {log}")
    return query.output.model_validate_json(result.read_bytes())
