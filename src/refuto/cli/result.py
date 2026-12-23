"""`refuto result OUT`: the public summary of an audit run and the exit code `refuto test` gives for it.

It reads the run's records and runs no Lean (refuto.api.result). Exit codes: 0 the planned work ran without a
blocking result, 1 a blocking result with a certificate, 2 invalid input, a changed build or a worker failure, 3
incomplete (nothing could run, planned work got no verdict, or the run was interrupted).
"""
from __future__ import annotations

import json
import sys
from pathlib import Path
from typing import Annotated

import typer

from ..api import TestInputError, TestSummary, result as summarize_run

_INPUT_ERROR: int = 2


def _table(summary: TestSummary) -> str:
    lines = [f"run: {summary.run_dir} ({summary.run_kind})", f"exit {summary.exit_code}"]
    lines += [f"  {reason.exit_code}: {reason.message}" for reason in summary.reasons]
    lines.append("")
    for target in summary.targets:
        status = f" [{target.status}]" if target.status is not None else ""
        lines.append(f"{target.target} ({target.kind}){status}")
        for step in target.steps:
            planned = "" if step.planned else " (not planned)"
            lines.append(f"  {step.step:<12} {step.state}{planned}")
        if target.refute is not None:
            lines.append(f"  {'refute':<12} {target.refute}")
        if target.prove is not None:
            lines.append(f"  {'prove':<12} {target.prove}")
        if target.foreign_axioms:
            lines.append(f"  foreign axioms: {', '.join(target.foreign_axioms)}")
    blocking = [row for row in summary.rows if row.blocking]
    if blocking:
        lines += ["", "blocking findings:"]
        for row in blocking:
            form = f" {row.form}" if row.form is not None else ""
            edit = f" under edit {row.edit}" if row.edit is not None else ""
            lines.append(f"  {row.target} {row.step} {row.direction}{form} {row.verdict}: {row.subject}{edit}")
            lines.append(f"    certificate: {row.certificate}")
        replays = sorted({row.replay for row in blocking if row.replay is not None})
        lines += [f"  replay: {command}" for command in replays]
    interface = [row for row in summary.rows if row.kind == "interface"]
    if interface:
        lines += ["", "interface verdicts (refuto protection):"]
        for row in interface:
            lines.append(f"  {row.target} {row.subject} {row.verdict}: {row.note}")
            lines.append(f"    certificate: {row.certificate}")
    unchecked = [row for row in summary.rows if row.kind == "unchecked"]
    if unchecked:
        lines += ["", "no verdict:"]
        lines += [f"  {row.target} {row.step} {row.direction or ''} {row.subject} ({row.reason}): {row.hint}"
                  for row in unchecked]
    return "\n".join(lines)


def result(
    out: Annotated[Path, typer.Argument(metavar="OUT", help="The run directory of an audit or test, finished or not.")],
    as_json: Annotated[bool, typer.Option("--json", help="Print the summary as one JSON document.")] = False,
) -> int:
    """Summarize an audit run and exit with the code `refuto test` gives for it; runs no Lean.

    Exit 0: the planned work ran without a blocking result. 1: a blocking result with a certificate. 2: invalid
    input, a changed build or a worker failure. 3: incomplete: nothing could run, planned work got no verdict, or
    the run was interrupted.

    A planted audit exits as `refuto audit` does: 2 for a changed build or an identity check that is not clean, else 0
    whether or not edits were detected.
    """
    try:
        summarized = summarize_run(out)
    except TestInputError as error:
        if as_json:
            print(json.dumps({"error": {"kind": error.kind, "message": error.message, "hint": error.hint}}))
        else:
            print(f"{error.message}\nhint: {error.hint}", file=sys.stderr)
        return _INPUT_ERROR
    if as_json:
        print(summarized.summary.model_dump_json(indent=2))
    else:
        print(_table(summarized.summary))
    return summarized.exit_code
