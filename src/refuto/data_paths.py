"""Stage 0 input locations. The system Python launchers also use this module (Python 3.11)."""
from __future__ import annotations

import os
from collections.abc import Iterator
from contextlib import contextmanager
from contextvars import ContextVar
from pathlib import Path

# A writer validates the joined sample in isolation before it is part of a checkout.
_staging: ContextVar[Path | None] = ContextVar("refuto_staging", default=None)


class MissingDataRoot(ValueError):
    """An installed package was asked for a named research input."""


@contextmanager
def rooted(root: Path) -> Iterator[None]:
    """Use only the staged tree, including its own samples and generated edits."""
    token = _staging.set(root.resolve())
    try:
        yield
    finally:
        _staging.reset(token)


def configured_root() -> Path | None:
    if root := _staging.get():
        return root
    if value := os.environ.get("REFUTO_DATA_ROOT"):
        return Path(value).resolve()
    source = Path(__file__).resolve().parent.parent
    if source.name == "src" and (source.parent / "samples").is_dir():
        return source.parent
    return None


def data_root() -> Path:
    """The internal data tree. Project audits and explicit recipes need no such tree."""
    root = configured_root()
    if root is None:
        raise MissingDataRoot("set REFUTO_DATA_ROOT to the research checkout containing samples/ and stage0/")
    if not root.is_dir():
        raise MissingDataRoot(f"REFUTO_DATA_ROOT does not name a directory: {root}")
    return root


def samples_dir() -> Path:
    if root := _staging.get():
        return root / "samples"
    return data_root() / (os.environ.get("REFUTO_STAGE0_SAMPLES") or "samples")


def generated_dir() -> Path:
    # REFUTO_STAGE0_SAMPLES redirects hand-written samples only.
    return data_root() / "samples" / "generated"


def display_path(path: Path) -> str:
    root = configured_root()
    return str(path.relative_to(root)) if root is not None and path.is_relative_to(root) else str(path)
