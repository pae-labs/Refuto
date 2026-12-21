"""Set up the bundled example and check prerequisites without building the target project."""
from __future__ import annotations

import os
import platform
import shlex
import shutil
import subprocess
from pathlib import Path
from tempfile import TemporaryFile
from typing import Annotated

import typer
from pydantic import ValidationError

from refuto.kernel import runtime
from refuto.kernel.project import LAKEFILES
from refuto.search.agent import binaries
from refuto.search.agent.isolation import AdapterName

EXAMPLE: Path = Path(__file__).resolve().parents[1] / "examples/minimal"


def example(destination: Annotated[Path, typer.Argument(metavar="DIR", help="New directory for the example.")]) -> int:
    """Copy the bundled Lake project, references and edit recipe into a new directory."""
    if destination.resolve().is_relative_to(EXAMPLE):
        raise typer.BadParameter("choose a directory outside the bundled example")
    try:
        shutil.copytree(EXAMPLE, destination, ignore=shutil.ignore_patterns(".lake", "__pycache__"))
    except FileExistsError as exc:
        raise typer.BadParameter(f"{destination} already exists. Choose a new directory.") from exc
    except OSError as exc:
        typer.echo(f"Cannot copy the example to {destination}: {exc}", err=True)
        return 1
    typer.echo(destination.resolve())
    return 0


def _versions(output: str, pin: str) -> str:
    """Compare release pins exactly and allow named toolchains such as nightlies."""
    lean, _, lake = output.partition("\n")
    version = lean.removeprefix("Lean (version ").partition(",")[0].rstrip(")")
    if not version.startswith("4."):
        raise ValueError(f"expected Lean 4, got {lean!r}")
    release = pin.removeprefix("leanprover/lean4:v")
    if release != pin and release != version:
        raise ValueError(f"{pin} reports Lean {version}. Check ELAN_HOME and reinstall the pinned toolchain.")
    if not lake.startswith("Lake version "):
        raise ValueError(f"unexpected output from lake --version: {lake!r}")
    _, marker, lake_lean = lake.partition("(Lean version ")
    if marker and lake_lean.rstrip(")") != version:
        raise ValueError(f"Lean {version} and {lake} disagree. Reinstall the toolchain.")
    return f"Lean {version}, {lake}"


def _check_sandbox(settings: runtime.Runtime, kind: runtime.SandboxKind, pin: str | None) -> bool:
    directory = settings.toolchain_dir(pin) if pin else None
    label = f"docker ({settings.image})" if kind == "docker" else "bubblewrap"
    try:
        output = runtime.probe_sandbox(settings, kind, directory, lake=True)
        details = _versions(output, pin) if pin else "sandbox started, toolchain not checked"
    except runtime.PrerequisiteMissing as error:
        typer.echo(f"[FAIL] {label} — {error}")
        if error.prerequisite == "bubblewrap":
            typer.echo("       Install bubblewrap and check that the host permits its user namespaces.")
        elif error.prerequisite == "docker":
            typer.echo("       Install Docker or set REFUTO_STAGE0_RUNTIME=bwrap.")
        return False
    except (ValueError, OSError, subprocess.SubprocessError) as error:
        typer.echo(f"[FAIL] {label} — {error}")
        return False
    typer.echo(f"[OK] {label} — {details}")
    return True


def _pin(project: Path) -> str:
    if not any((project / name).is_file() for name in LAKEFILES):
        raise ValueError(f"{project} needs a lakefile.toml or lakefile.lean. Pass a Lake project root.")
    pin = (project / "lean-toolchain").read_text(encoding="utf-8").strip()
    if not pin or pin.splitlines() != [pin] or pin in (".", "..") or "\0" in pin:
        raise ValueError(f"expected one toolchain name in {project / 'lean-toolchain'}")
    return pin


def check(
    project: Annotated[Path, typer.Argument(help="Lake project root. Defaults to the bundled example.",
                                             show_default=False)] = EXAMPLE / "minimal",
    agent: Annotated[AdapterName | None, typer.Option(help="Also check a pinned agent CLI.")] = None,
) -> int:
    """Check Refuto's toolchain and sandbox without running a search."""
    if platform.system() != "Linux":
        typer.echo("[FAIL] Refuto requires a Linux host with bubblewrap.")
        raise typer.Exit(1)
    typer.echo(f"[OK] Linux, Python {platform.python_version()}")
    ok = True
    for command, package in (("git", "Git"), ("bash", "Bash")):
        if found := shutil.which(command, path=os.defpath):
            typer.echo(f"[OK] {package} — {found}")
        else:
            typer.echo(f"[FAIL] Install {package} in {os.defpath}.")
            ok = False

    if shutil.which("taskset"):
        typer.echo("[OK] taskset for parallel workers")
    else:
        typer.echo("[WARN] Parallel workers need taskset from util-linux.")
    try:
        subprocess.run(["sed", "--sandbox", "-e", "s/x/y/"], input=b"x", capture_output=True,
                       timeout=10, check=True)
    except (OSError, subprocess.SubprocessError):
        typer.echo("[WARN] Definition edits require GNU sed with --sandbox support.")
    else:
        typer.echo("[OK] sed --sandbox for definition edits")
    if elan := shutil.which("elan"):
        typer.echo(f"[OK] elan — {elan}")
    else:
        typer.echo("[WARN] elan is off PATH. Add ${ELAN_HOME:-$HOME/.elan}/bin to PATH for elan and lake build.")

    try:
        settings = runtime.resolve()
    except runtime.PrerequisiteMissing as error:
        typer.echo(f"[FAIL] {error}")
        raise typer.Exit(1) from error

    try:
        settings.work.mkdir(parents=True, exist_ok=True)
        with TemporaryFile(dir=settings.work) as probe:
            probe.write(b"test")
        typer.echo(f"[OK] Writable work directory — {settings.work}")
    except OSError as error:
        typer.echo(f"[FAIL] {error}. Set REFUTO_STAGE0_WORK to a writable directory.")
        ok = False
    if settings.lake_cache is not None and not settings.lake_cache.is_dir():
        typer.echo(f"[FAIL] REFUTO_LAKE_CACHE must name an existing directory: {settings.lake_cache}")
        ok = False

    pin = None
    try:
        pin = _pin(project)
        directory = settings.toolchain_dir(pin)
        typer.echo(f"Project {project.resolve()} requires {pin}")
        if not (directory / "bin/lean").is_file() or not (directory / "bin/lake").is_file():
            typer.echo(f"[FAIL] Missing Lean or Lake under {directory}. Check ELAN_HOME or run "
                       f"`elan toolchain install {shlex.quote(pin)}`.")
            pin = None
            ok = False
    except (OSError, ValueError) as error:
        typer.echo(f"[FAIL] Project toolchain — {error}")
        ok = False

    if not _check_sandbox(settings, "bwrap", pin):
        ok = False
    if settings.sandbox == "docker" and not _check_sandbox(settings, "docker", pin):
        ok = False
    if agent is not None:
        try:
            version = binaries.check_cli(agent, settings.work)
            typer.echo(f"[OK] {agent} — {version}")
        except (binaries.CliError, ValidationError, OSError, subprocess.SubprocessError) as error:
            typer.echo(f"[FAIL] {agent} — {error}")
            ok = False
    if not ok:
        raise typer.Exit(1)
    typer.echo("Toolchain checks passed. Run lake build in the project before refuto test.")
    return 0
