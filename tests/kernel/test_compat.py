"""Helper text reaches a supported toolchain unchanged, and an old one with what it lacks."""
from pathlib import Path

import pytest

from refuto.kernel import compat, render
from refuto.kernel.lean import module_file
from refuto.kernel.proof import EXPR, VERIFIER, WORKER


@pytest.mark.parametrize(("toolchain", "version"), [
    ("leanprover/lean4:v4.17.0", (4, 17)), ("leanprover/lean4:v4.33.0-rc2\n", (4, 33)),
    ("leanprover/lean4:nightly-2026-01-01", None), ("local", None), ("leanprover/lean4:v4", None),
])
def test_lean_version(toolchain: str, version: tuple[int, int] | None) -> None:
    assert compat.lean_version(toolchain) == version


def test_only_old_toolchains_get_an_adapted_file() -> None:
    text = f"import Lean\nimport Mathlib\n\n{render.SIGNATURE.read_text()}"
    for toolchain in ("leanprover/lean4:v4.32.0", "leanprover/lean4:v4.34.1", "leanprover/lean4:nightly-2026-01-01"):
        assert compat.adapt(text, toolchain) == text and compat.prelude(toolchain) == ""
    old = compat.adapt(text, "leanprover/lean4:v4.27.0")
    assert old.startswith(f"import Lean\nimport Mathlib\n{compat.COMPAT.read_text()}")
    assert "let mut spec ← if" not in old and "let mut spec := described" in old
    assert compat.adapt("theorem t : True := trivial\n", "leanprover/lean4:v4.17.0") == "theorem t : True := trivial\n"


def test_the_rewritten_text_is_still_in_the_helpers() -> None:
    assert render.SIGNATURE.read_text().count(compat._MUTABLE[0]) == 1
    worker = f"import Lean\n{WORKER.read_text()}"
    assert worker.count(compat._SUPPORTED_SYNTAX) == 1
    assert "`token.«← »" in compat.adapt(worker, "leanprover/lean4:v4.22.0") and "`token.«← »" not in worker
    assert not any(compat._MUTABLE[0] in part.read_text() for part in (EXPR, WORKER, VERIFIER))


def test_a_quoted_module_name_gives_the_file_without_quotes() -> None:
    assert module_file("Project.Geometry.«2d»", ".olean") == Path("Project/Geometry/2d.olean")
    assert module_file("Project.«a.b»", ".lean") == Path("Project/a.b.lean")
    assert module_file("Mathlib.Data.Nat", ".olean") == Path("Mathlib/Data/Nat.olean")
    for name in ("", "A..B", "A.", "A.«b", "A/B", "A.«..»", "A.«b/c»"):
        with pytest.raises(ValueError, match="unexpected module name"):
            module_file(name, ".olean")
