"""Locate packaged Lean helpers and select the work directory independently of the install location.

Keep this module usable by standalone Python 3.11 launchers.
"""
from __future__ import annotations

import atexit
import os
from collections.abc import Mapping
from contextlib import ExitStack
from importlib.resources import as_file, files
from pathlib import Path
from typing import Final, Literal

KernelResource = Literal["stage0-sandbox.sh", "Closure.lean"]
SANDBOX_SCRIPT: Final = "stage0-sandbox.sh"
CLOSURE: Final = "Closure.lean"
PACKAGE: Final = "refuto.kernel"

# Each resource is materialized once and kept until this process exits, so it outlives every child that reads it.
_MATERIALIZED: ExitStack = ExitStack()
atexit.register(_MATERIALIZED.close)
_PATHS: dict[str, Path] = {}


def resource(name: KernelResource) -> Path:
    """The host path of a file shipped in `refuto.kernel`.

    A package installed as files gives the file itself. One that is not on a
    file system (a zip) gets a temporary copy, removed when this process exits."""
    if name not in _PATHS:
        _PATHS[name] = _MATERIALIZED.enter_context(as_file(files(PACKAGE).joinpath(name)))
    return _PATHS[name]


def sandbox_command() -> list[str]:
    """The start of every sandboxed command: the packaged script, run with bash (a wheel need not keep its mode)."""
    return ["bash", str(resource(SANDBOX_SCRIPT))]


def default_work(environ: Mapping[str, str] | None = None) -> Path:
    """REFUTO_STAGE0_WORK, else $XDG_CACHE_HOME/refuto, else ~/.cache/refuto.

    An empty or relative XDG_CACHE_HOME is ignored, as the XDG base directory
    specification requires."""
    env = os.environ if environ is None else environ
    work = env.get("REFUTO_STAGE0_WORK", "")
    if work:
        return Path(work).resolve()
    cache = env.get("XDG_CACHE_HOME", "")
    home = env.get("HOME", "")
    base = Path(cache) if os.path.isabs(cache) else (Path(home) if home else Path.home()) / ".cache"
    return (base / "refuto").resolve()
