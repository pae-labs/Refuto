"""Check a run's local prerequisites before any work is scheduled.

The sandbox and the toolchain are checked by `kernel.runtime.check`; the agent
CLIs of the `[[agents]]` arms are checked here, by storing (or verifying) the
pinned copy each session will run. A failure is one `PrerequisiteMissing`.
"""
from __future__ import annotations

from collections.abc import Sequence

from ..kernel.runtime import PrerequisiteMissing, Runtime, check
from ..search.agent import binaries
from ..search.agent.isolation import AdapterName


def preflight(runtime: Runtime, *, toolchain: str | None, adapters: Sequence[AdapterName] = ()) -> None:
    """Raise `PrerequisiteMissing` for the first prerequisite of the run that is missing."""
    check(runtime, toolchain)
    for adapter in dict.fromkeys(adapters):
        try:
            binaries.stored_cli(adapter, runtime.work)
        except binaries.CliError as err:
            raise PrerequisiteMissing("agent-cli", str(err)) from err
