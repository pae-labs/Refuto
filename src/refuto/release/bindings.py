"""The binding manifest: which reference file reads which published declaration, and with which claims.

A binding is one entry of `samples/research-references.json`: a published
declaration (upstream, solution module, theorem), the reference file that
transcribes the manuscript's reading of it, and optionally the claims of that
file that belong to it. Every step reads its work from here.
"""
from __future__ import annotations

from collections import Counter
from collections.abc import Collection
from pathlib import Path
from typing import Annotated

from pydantic import BaseModel, ConfigDict, Field, StringConstraints

from ..kernel import targets
from .published import Inventory


type Nonempty = Annotated[str, StringConstraints(strip_whitespace=True, min_length=1)]


class Reference(BaseModel):
    model_config = ConfigDict(extra="forbid")

    upstream: str
    solution_module: str
    theorem: str
    oracle: Path
    manuscript_locator: Nonempty | None = None
    claims: Annotated[tuple[Nonempty, ...], Field(min_length=1)] | None = None

    def key(self) -> tuple[str, str, str]:
        return self.upstream, self.solution_module, self.theorem


class References(BaseModel):
    model_config = ConfigDict(extra="forbid")

    references: list[Reference]


def select_claims(ts: targets.TargetSet, claims: tuple[str, ...] | None) -> None:
    if claims is None:
        return
    names = set(claims)
    if not names or len(names) != len(claims):
        raise ValueError("agreement claims must be nonempty and distinct")
    prefix = f"{ts.name}/"
    selected = [target for target in ts.targets if target.id.removeprefix(prefix) in names]
    missing = names - {target.id.removeprefix(prefix) for target in selected}
    if missing:
        raise ValueError(f"{ts.name}: unknown agreement claim(s): {', '.join(sorted(missing))}")
    ts.targets = selected


def checked_references(path: Path, inventory: Inventory, subset: bool) -> list[Reference]:
    return read_references(path, inventory, subset)[0]


def read_references(path: Path, inventory: Inventory, subset: bool = False, *,
                    label: str | None = None,
                    active: Collection[tuple[str, str, str]] | None = None) -> tuple[list[Reference], dict[Path, bytes]]:
    """The checked references in key order, and the bytes of each reference file they name.

    With `label`, only that project's declarations and references are checked, and each oracle
    belongs to the project whatever its `-- fuzz-upstream:` line says.
    With `active`, validate every binding key but open only active oracles.
    """
    published = {(d.upstream, d.solution_module, d.theorem): d for d in inventory.declarations
                 if label is None or d.upstream == label}
    work: dict[tuple[str, str, str], Reference] = {}
    known: dict[tuple[str, str, str], Reference] = {}
    sources: dict[Path, bytes] = {}
    refs = References.model_validate_json(path.read_text())
    for reference in refs.references:
        if label is not None and reference.upstream != label:
            continue
        key = reference.key()
        if key in known:
            raise ValueError(f"duplicate reference for {key}")
        if key not in published:
            raise ValueError(f"reference for an unpublished target: {key}")
        known[key] = reference
    if not known:
        raise ValueError(f"{path}: no references to run")
    missing = sorted(published.keys() - known.keys())
    if missing and not subset:
        raise ValueError(f"{len(missing)} published targets have no reference; first missing: {missing[0]}")
    paths = {key: (path.parent / ref.oracle).resolve(strict=active is None) for key, ref in known.items()}
    reused = Counter(paths.values())
    for key, reference in known.items():
        if active is not None and key not in active:
            continue
        oracle = paths[key]
        if (not subset or reused[oracle] > 1) and not (reference.manuscript_locator and reference.claims):
            raise ValueError(f"{key}: reference needs claims and a manuscript locator")
        if oracle not in sources:
            sources[oracle] = oracle.read_bytes()
        ts = targets.oracle(oracle, text=sources[oracle].decode(), upstream=label)
        if (label is None and ts.upstream != reference.upstream) or not ts.targets:
            raise ValueError(f"{oracle}: wrong upstream or no agreement claims for {key}")
        if label is not None and len({target.id for target in ts.targets}) != len(ts.targets):
            raise ValueError(f"{oracle}: duplicate agreement claim target IDs")
        if not set(ts.imports).intersection(published[key].challenge_modules):
            raise ValueError(f"{oracle}: does not import a published challenge for {key}")
        select_claims(ts, reference.claims)
        work[key] = reference.model_copy(update={"oracle": oracle})
    return [work[key] for key in sorted(work)], sources
