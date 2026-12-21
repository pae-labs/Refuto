"""The cited result of a PaperLib megatheorem, read from PaperLib's own annotations.

A megatheorem is a theorem whose proof is an axiom, so the kernel does not check its statement.
PaperLib records what each one cites in `annotations/<module>.jsonl`: an entry's `object` names the
Lean declarations it is about, and its `subject` is the cited work in CSL-JSON, with arXiv or DOI
identifiers. That citation is the reference the megatheorem's statement has to be checked against.
"""
from __future__ import annotations

import json
from pathlib import Path
from typing import Any

SUFFIX: str = ".megatheoremAx"


def is_megatheorem_subject(theorem: str, foreign_axioms: tuple[str, ...]) -> bool:
    """Whether this subject's own statement is backed by a megatheorem axiom.

    A theorem that merely uses a megatheorem also lists the axiom among its foreign axioms, but the
    axiom then names another theorem. PaperLib may mangle the axiom's private name, so compare the
    suffix only."""
    return any(axiom.endswith(f"{theorem}{SUFFIX}") for axiom in foreign_axioms)


def _pointer(subject: dict[str, Any]) -> str:
    citation = subject.get("citation") or {}
    identifiers = subject.get("identifiers") or {}
    title = citation.get("title") if isinstance(citation, dict) else None
    arxiv = identifiers.get("arxiv") if isinstance(identifiers, dict) else None
    doi = identifiers.get("doi") if isinstance(identifiers, dict) else None
    pointer = f"arXiv:{arxiv}" if arxiv else (f"doi:{doi}" if doi else subject.get("uri", ""))
    if title and pointer:
        return f"{title} ({pointer})"
    return title or pointer


def cited_result(root: Path, module: str, theorem: str) -> str | None:
    """The cited result of a megatheorem, or None when PaperLib has no annotation for it."""
    path = (root / ".lake" / "packages" / "PaperLib" / "annotations"
            / Path(*module.split(".")).with_suffix(".jsonl"))
    if not path.is_file():
        return None
    found: list[str] = []
    for line in path.read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        entry = json.loads(line)
        objects = entry.get("object") or []
        names = [(obj.get("location") or {}).get("declaration") for obj in objects if isinstance(obj, dict)]
        if theorem not in names:
            continue
        for subject in entry.get("subject") or []:
            if isinstance(subject, dict):
                pointer = _pointer(subject)
                if pointer and pointer not in found:
                    found.append(pointer)
    return "; ".join(found) if found else None
