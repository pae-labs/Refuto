"""Run Refuto's Lean helpers on toolchains older than the ones they are written for.

The helpers' text enters the identities of archived runs, so it stays as it is. For an old toolchain the text is
adapted as it is handed to Lean, after every identity has been computed. A file for a supported toolchain is
unchanged. The proof verifier compiles on the old toolchains as it is and is never adapted.
"""
from __future__ import annotations

from pathlib import Path

COMPAT: Path = Path(__file__).with_name("Compat.lean")
SUPPORTED: tuple[int, int] = (4, 32)  # the helpers compile unchanged from this version on

# Before the elaborator of `do` blocks was rewritten, `let mut x ← if …` bound an immutable x.
_MUTABLE: tuple[str, str] = (
    """      let mut spec ← if isProp then
          pure ((← classType? earlier d.type).getD (tagged "unknown"))
        else
          typeSpec earlier none inductiveDepth d.type
""",
    """      let described ← if isProp then
          pure ((← classType? earlier d.type).getD (tagged "unknown"))
        else
          typeSpec earlier none inductiveDepth d.type
      let mut spec := described
""")
# The names old parsers give to syntax the patch worker accepts on current ones: `rw [← h]`, `·`, `have`, `show`,
# `let`, `haveI`, `letI`, the targets of `cases` and `rcases`, `linarith`, `nlinarith`, `push_neg`, `∀ x ∈ s`, `⊆`
# and `a ≡ b [MOD n]`. They widen no more than that: what the worker rejects there is rejected here.
_OLD_KINDS: tuple[str, ...] = (
    "token.«← »", "token.«· »",
    "Lean.Parser.Tactic.tacticHave_", "Lean.Parser.Term.haveDecl", "Lean.Parser.Term.haveIdDecl", "Lean.Parser.Term.haveId",
    "Lean.Parser.Tactic.tacticLet_", "Lean.Parser.Tactic.tacticShow_", "Lean.Parser.Tactic.show",
    "Lean.Parser.Tactic.tacticHaveI_", "Lean.Parser.Tactic.tacticHaveI__",
    "Lean.Parser.Tactic.tacticLetI_", "Lean.Parser.Tactic.tacticLetI__", "Lean.Parser.Tactic.casesTarget",
    "linarith", "nlinarith", "linarithArgsRest", "Mathlib.Tactic.PushNeg.tacticPush_neg_",
    "Lean.«binderTerm∈_»", "«term_⊆_»", "Nat.«term_≡_[MOD_]»")
_SUPPORTED_SYNTAX: str = "    nullKind, groupKind, numLitKind, strLitKind,\n"

# `importModules` always loaded the environment extensions before it had this argument; 4.22 has it.
_LOAD_EXTS: tuple[str, str] = (" (loadExts := true)", "")
_HAS_LOAD_EXTS: tuple[int, int] = (4, 22)


def lean_version(toolchain: str) -> tuple[int, int] | None:
    """Major and minor version of a `lean-toolchain` line; None where it names no release (a nightly, a fork)."""
    _, marker, version = toolchain.strip().rpartition(":v")
    parts = version.split(".")
    if not marker or len(parts) < 2 or not (parts[0].isdecimal() and parts[1].isdecimal()):
        return None
    return int(parts[0]), int(parts[1])


def prelude(toolchain: str) -> str:
    """What `adapt` adds for this toolchain; empty for a supported one."""
    version = lean_version(toolchain)
    return COMPAT.read_text() if version is not None and version < SUPPORTED else ""


def adapt(text: str, toolchain: str) -> str:
    """The Lean file `text` as this toolchain can run it."""
    version, added = lean_version(toolchain), prelude(toolchain)
    if version is None or not added:
        return text
    lines = text.split("\n")
    end = 0
    for i, line in enumerate(lines):
        if line.startswith("import "):
            end = i + 1
        elif line.strip():
            break
    if "import Lean" not in lines[:end]:
        return text
    kinds = f"{_SUPPORTED_SYNTAX}    {', '.join(f'`{kind}' for kind in _OLD_KINDS)},\n"
    adapted = "\n".join([*lines[:end], added, *lines[end:]]).replace(*_MUTABLE).replace(_SUPPORTED_SYNTAX, kinds)
    return adapted.replace(*_LOAD_EXTS) if version < _HAS_LOAD_EXTS else adapted
