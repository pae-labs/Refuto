"""`refuto skill`: print the agent skill that ships in the package, or where it is installed.

The skill is `refuto/skills/refuto-test/SKILL.md`, package data of the wheel and its only copy. Every command in
its `bash` blocks runs on the minimal Lake fixture in tests/cli/test_skill.py.
"""
from __future__ import annotations

import sys
from importlib.resources import files
from importlib.resources.abc import Traversable
from pathlib import Path
from typing import Annotated, Final

import typer

PACKAGE: Final = "refuto"
SKILL: Final[tuple[str, ...]] = ("skills", "refuto-test", "SKILL.md")


def skill_file() -> Traversable:
    """The shipped SKILL.md, as the package's resources give it."""
    return files(PACKAGE).joinpath(*SKILL)


def skill(
    path: Annotated[bool, typer.Option(
        "--path", help="Print the absolute path of the installed SKILL.md instead, for an agent harness to link.")] = False,
) -> int:
    """Print the agent skill for testing a Lean project with Refuto (SKILL.md)."""
    found = skill_file()
    if not path:
        sys.stdout.write(found.read_text(encoding="utf-8"))
        return 0
    if not isinstance(found, Path):
        print(f"the package is not installed as files, so SKILL.md has no path: {found}", file=sys.stderr)
        return 2
    print(found.resolve())
    return 0
