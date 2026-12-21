"""The shipped agent skill, `refuto/skills/refuto-test/SKILL.md`, and every command it shows.

SKILL.md is read line by line: each fenced `bash` block is a list of `refuto` commands, run from a copy of the
minimal Lake fixture (src/refuto/examples/minimal) in the order they appear. A line `# expect exit N` sets the exit
code of the next command (default 0). A `refuto test` command carries `--dry-run`, so that it starts no search,
unless a later command reads its `--run-dir`: that run is the one the later commands read, so it runs as written.

Without Lean, each command is parsed against the command line as the console script parses it: command and option
names, arity and option values. The paths a command reads are laid out first, as the earlier commands and
`lake build` would leave them. With Lean, each command runs on a built copy of the fixture and must give its exit
code, and with `--json` print exactly one JSON document.
"""
from __future__ import annotations

import contextlib
import io
import json
import shlex
import shutil
from dataclasses import dataclass
from pathlib import Path

import pytest
import yaml
from pydantic import BaseModel, ConfigDict
from typer.core import TyperGroup
from typer.main import get_command

from conftest import MINIMAL, STAGE0_ELAN, built_minimal
from refuto import cli
from refuto.cli import skill

SKILL_PATH: Path = Path(str(skill.skill_file()))
FENCE: str = "```"
EXPECT: str = "# expect exit "
SHELL_SYNTAX: tuple[str, ...] = ("|", "&", ";", "<", ">", "$", "`")
# Where the fixture's Lake build puts its compiled modules; the artifact examples read it.
BUILD_OUTPUT: str = "minimal/.lake/build/lib/lean"
# The flags whose directory a command creates, for later commands to read.
OUTPUT_FLAGS: tuple[str, ...] = ("--run-dir", "--export")


class FrontMatter(BaseModel):
    """The YAML header an agent harness reads to decide when to load the skill."""

    model_config = ConfigDict(extra="forbid")
    name: str
    description: str


@dataclass(frozen=True)
class Block:
    info: str
    line: int  # 1-based line of the opening fence
    lines: tuple[str, ...]


@dataclass(frozen=True)
class Command:
    argv: tuple[str, ...]  # after `refuto`
    expect: int
    line: int

    def flag(self, name: str) -> str | None:
        """The value given to `name`, if the command gives it."""
        for flag, value in zip(self.argv, self.argv[1:]):
            if flag == name:
                return value
        return None


def _text() -> str:
    return SKILL_PATH.read_text(encoding="utf-8")


def blocks(text: str) -> list[Block]:
    """The fenced blocks of a Markdown text, with their info strings; a fence may be indented inside a list."""
    found: list[Block] = []
    opened: tuple[str, int] | None = None
    body: list[str] = []
    for number, line in enumerate(text.splitlines(), start=1):
        stripped = line.strip()
        if not stripped.startswith(FENCE):
            if opened is not None:
                body.append(stripped)
            continue
        if opened is None:
            opened, body = (stripped.removeprefix(FENCE).strip(), number), []
        else:
            assert stripped == FENCE, f"SKILL.md:{number}: a closing fence carries text"
            found.append(Block(opened[0], opened[1], tuple(body)))
            opened = None
    assert opened is None, f"SKILL.md:{opened[1]}: the fence is never closed"
    return found


def commands(text: str) -> list[Command]:
    """Every `refuto` command of the `bash` blocks, in order, with its expected exit code."""
    found: list[Command] = []
    for block in blocks(text):
        if block.info != "bash":
            continue
        expect = 0
        for offset, line in enumerate(block.lines, start=1):
            number = block.line + offset
            if not line:
                continue
            if line.startswith(EXPECT):
                expect = int(line.removeprefix(EXPECT))
                continue
            if line.startswith("#"):
                continue
            assert not line.endswith("\\"), f"SKILL.md:{number}: write each command on one line"
            assert not any(token in line for token in SHELL_SYNTAX), \
                f"SKILL.md:{number}: a bash block holds plain refuto commands, without shell syntax"
            words = shlex.split(line, comments=True)
            assert words[0] == "refuto", f"SKILL.md:{number}: not a refuto command: {line}"
            found.append(Command(tuple(words[1:]), expect, number))
            expect = 0
    return found


def _reads(command: Command, directory: str) -> bool:
    return any(word == directory or word.startswith(f"{directory}/") for word in command.argv)


def _real_runs(found: list[Command]) -> set[int]:
    """The lines of the `refuto test` commands that run as written: a later command reads their run directory."""
    real: set[int] = set()
    for index, command in enumerate(found):
        run_dir = command.flag("--run-dir")
        if command.argv[0] == "test" and run_dir is not None and any(
                _reads(later, run_dir) for later in found[index + 1:]):
            real.add(command.line)
    return real


# --- the skill ships, and its commands are well formed (no Lean) ---------------------------------------------


def test_the_skill_ships_in_the_package_and_refuto_skill_prints_it(capsys: pytest.CaptureFixture[str]) -> None:
    assert SKILL_PATH.is_file() and SKILL_PATH.is_relative_to(Path(cli.__file__).resolve().parents[1])
    assert cli.main(["skill"]) == 0
    assert capsys.readouterr().out == _text()
    assert cli.main(["skill", "--path"]) == 0
    assert capsys.readouterr().out == f"{SKILL_PATH.resolve()}\n"
    head, _, _ = _text().removeprefix("---\n").partition("\n---\n")
    front = FrontMatter.model_validate(yaml.safe_load(head))
    assert front.name == SKILL_PATH.parent.name and front.description


def test_every_search_the_skill_shows_is_a_dry_run_unless_a_later_command_reads_it() -> None:
    found = commands(_text())
    assert found
    real = _real_runs(found)
    assert len(real) == 1, "the examples read one real run"
    for command in found:
        if command.argv[0] == "test":
            assert "--dry-run" in command.argv or command.line in real, \
                f"SKILL.md:{command.line}: a search the later commands do not read; give it --dry-run"


def test_the_skill_shows_every_testing_command_and_input() -> None:
    found = commands(_text())
    shown = {(c.argv[0], word) for c in found for word in c.argv[1:] if word.startswith("--")}
    assert {c.argv[0] for c in found} >= {"test", "result", "replay", "rederive", "report", "skill"}
    assert {("test", flag) for flag in ("--reference", "--edits", "--guarded-edits", "--theory", "--module",
                                        "--target", "--toolchain", "--steps", "--tier", "--run-dir", "--dry-run",
                                        "--json", "--compile-stale")} <= shown
    assert {("result", "--json"), ("replay", "--export")} <= shown
    # The exit codes that a test or a replay can give each occur in an example.
    assert {c.expect for c in found} == {0, 1, 2}


def _lay_out(found: list[Command], root: Path) -> None:
    """The paths the commands read, as `lake build` and the earlier commands would leave them under `root`."""
    (root / BUILD_OUTPUT).mkdir(parents=True)
    for index, command in enumerate(found):
        for flag in OUTPUT_FLAGS:
            made = command.flag(flag)
            if made is None:
                continue
            for later in found[index + 1:]:
                for word in later.argv:
                    if word == made or word.startswith(f"{made}/"):
                        path = root / word
                        if path.suffix:
                            path.parent.mkdir(parents=True, exist_ok=True)
                            path.touch()
                        else:
                            path.mkdir(parents=True, exist_ok=True)


def test_every_command_in_the_skill_parses(tmp_path: Path) -> None:
    """Each command names a real command, real options and valid values, as the console script parses it."""
    found = commands(_text())
    root = tmp_path / "fixture"
    shutil.copytree(MINIMAL, root)
    _lay_out(found, root)
    group = get_command(cli._app)
    assert isinstance(group, TyperGroup)
    with contextlib.chdir(root):
        parent = group.make_context("refuto", [])
        for command in found:
            name, resolved, rest = group.resolve_command(parent, list(command.argv))
            assert resolved is not None and name is not None, f"SKILL.md:{command.line}"
            with resolved.make_context(name, rest, parent=parent):
                pass


# --- every command runs on the built fixture (Lean) ---------------------------------------------------------


@dataclass(frozen=True)
class Invoked:
    code: int
    out: str
    err: str


def _main(argv: list[str], cwd: Path) -> Invoked:
    """`refuto ARGV...` in `cwd`, as the console script runs it."""
    out, err = io.StringIO(), io.StringIO()
    with contextlib.chdir(cwd), contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
        try:
            code: int = cli.main(argv) or 0
        except SystemExit as stop:
            code = stop.code if isinstance(stop.code, int) else 1
    return Invoked(code, out.getvalue(), err.getvalue())


@pytest.mark.lean
def test_every_command_in_the_skill_runs_on_the_fixture(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setenv("ELAN_HOME", str(STAGE0_ELAN))
    fixture = built_minimal(tmp_path)
    for command in commands(_text()):
        got = _main(list(command.argv), fixture)
        assert got.code == command.expect, f"SKILL.md:{command.line}: refuto {shlex.join(command.argv)}\n{got.err}"
        if "--json" in command.argv:
            json.loads(got.out)
