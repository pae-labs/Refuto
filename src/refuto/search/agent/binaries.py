"""Keep one copy of each supported vendor CLI in the Stage 0 workspace and run only that copy.

A package manager can replace the installed CLI while an experiment runs. The first run that finds the pinned
version on PATH copies it to `agent-cli/<adapter>-<version>/`; every later session uses the copy, whatever PATH
holds by then.
"""
from __future__ import annotations

import hashlib
import os
import shutil
import subprocess
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path
from tempfile import TemporaryDirectory

from pydantic import BaseModel, ConfigDict

from ...kernel.lean import default_work
from .isolation import AdapterName

PIN: dict[AdapterName, str] = {"codex": "0.172.0", "claude-code": "2.1.332", "omp": "19.4.7"}
# The files a session needs, the executable first. They are installed side by side.
FILES: dict[AdapterName, tuple[str, ...]] = {
    "codex": ("codex", "codex-code-mode-host"),
    "claude-code": ("claude",),
    "omp": ("omp",),
}
MANIFEST: str = "manifest.json"


class CliError(RuntimeError):
    """The pinned CLI is neither stored nor installed, or its stored copy is damaged."""


class _Manifest(BaseModel):
    model_config = ConfigDict(strict=True, frozen=True, extra="forbid")

    version: str  # as the CLI prints it
    sha256: dict[str, str]  # file name -> digest


@dataclass(frozen=True)
class StoredCli:
    executable: Path
    companion: Path | None
    version: str
    sha256: str  # of the executable


def _digest(path: Path) -> str:
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def _version(executable: Path) -> str:
    return subprocess.check_output([executable, "--version"], text=True, env={"PATH": os.defpath}, timeout=30).strip()


def _matches_pin(adapter: AdapterName, version: str) -> bool:
    pin = PIN[adapter]
    return any(token == pin or token == f"{adapter}/{pin}" for token in version.split())


def _require_pin(adapter: AdapterName, executable: Path, store: Path) -> str:
    version = _version(executable)
    if not _matches_pin(adapter, version):
        raise CliError(f"{adapter}: unsupported CLI version {version!r}; expected {PIN[adapter]}. Put that version "
                           f"on PATH once; Refuto then keeps its own copy in {store}")
    return version


def _installed(adapter: AdapterName, store: Path) -> tuple[Path, str]:
    names = FILES[adapter]
    found = shutil.which(names[0])
    if found is None:
        raise CliError(f"{names[0]} is not installed; {adapter} needs version {PIN[adapter]}")
    installed = Path(found).resolve()
    version = _require_pin(adapter, installed, store)
    if missing := [name for name in names[1:] if not installed.with_name(name).is_file()]:
        raise CliError(f"the {adapter} installation at {installed.parent} must include {', '.join(missing)}")
    return installed, version


def _store(adapter: AdapterName, store: Path) -> None:
    """Copy the pinned CLI on PATH into `store`. Another process may do the same at once; the first one wins."""
    names = FILES[adapter]
    installed, _ = _installed(adapter, store)
    store.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix=f".{store.name}-", dir=store.parent) as scratch:
        copy = Path(scratch) / "copy"
        copy.mkdir()
        for name in names:
            # The executable on PATH may be a link whose target has another name.
            shutil.copyfile(installed if name == names[0] else installed.with_name(name), copy / name)
            (copy / name).chmod(0o555)
        # The installation may have changed since the first check; the copy is what will run.
        manifest = _Manifest(version=_require_pin(adapter, copy / names[0], store),
                             sha256={name: _digest(copy / name) for name in names})
        (copy / MANIFEST).write_text(manifest.model_dump_json(indent=2) + "\n")
        try:
            copy.rename(store)
        except OSError:
            if not (store / MANIFEST).is_file():
                raise


@lru_cache
def _load(adapter: AdapterName, store: Path) -> StoredCli:
    if not store.exists():
        _store(adapter, store)
    manifest = _Manifest.model_validate_json((store / MANIFEST).read_bytes())
    names = FILES[adapter]
    if set(manifest.sha256) != set(names) or not _matches_pin(adapter, manifest.version):
        raise CliError(f"{store}: the manifest is not one of {adapter} {PIN[adapter]}; remove the directory")
    if changed := [name for name in names if _digest(store / name) != manifest.sha256[name]]:
        raise CliError(f"{store}: {', '.join(changed)} changed since it was stored; remove the directory")
    return StoredCli(executable=store / names[0], companion=store / names[1] if len(names) > 1 else None,
                     version=manifest.version, sha256=manifest.sha256[names[0]])


def _store_path(adapter: AdapterName, work: Path) -> Path:
    return work / "agent-cli" / f"{adapter}-{PIN[adapter]}"


def check_cli(adapter: AdapterName, work: Path) -> str:
    """Check the stored copy or the installation on PATH without populating the store."""
    store = _store_path(adapter, work)
    if store.exists():
        return _load(adapter, store).version
    return _installed(adapter, store)[1]


def stored_cli(adapter: AdapterName, work: Path | None = None) -> StoredCli:
    """The copy of the pinned CLI in the work directory (`default_work()` unless given), made from PATH if there is
    none. Its files are checked against their recorded digests once per process."""
    return _load(adapter, _store_path(adapter, work or default_work()))
