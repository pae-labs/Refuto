"""The pipeline packages import downward only: kernel, search, release, checks, audit, then the rest.

Each module's imports are read with `ast`, lazy imports inside functions included. The core packages
and `api` never import a benchmark driver, a baseline, the sample writer or the command line, so the
tester runs without benchmark data.
"""
import ast
from collections.abc import Iterable
from pathlib import Path

import pytest

SOURCE = Path(__file__).resolve().parents[1] / "src" / "refuto"

# Lower ranks are lower layers. Only data_paths sits below the Stage 0 sample manifests.
# `api`, the tester API that the command line and agents call, sits beside audit's other callers.
RANK: dict[str, int] = {
    "data_paths": -1, "manifest": 0, "kernel": 1, "search": 2, "release": 3, "checks": 4, "audit": 5,
    "api": 6, "datasets": 6, "triage": 6, "baselines": 6, "cli": 7,
}
# The packages that run without benchmark data, and what they never import, lazily or not.
CORE: frozenset[str] = frozenset({"kernel", "search", "release", "checks", "audit", "api"})
NOT_IN_CORE: frozenset[str] = frozenset({"datasets", "triage", "baselines", "sample_writer", "cli"})


def _module_name(path: Path) -> str:
    parts = path.relative_to(SOURCE.parent).with_suffix("").parts
    return ".".join(parts[:-1] if parts[-1] == "__init__" else parts)


def imported_modules(path: Path, text: str | None = None) -> set[str]:
    """The `refuto` modules that one source file imports, as absolute names; `text` stands in for its source."""
    name = _module_name(path)
    package = name if path.name == "__init__.py" else name.rpartition(".")[0]
    found: set[str] = set()
    for node in ast.walk(ast.parse(path.read_text() if text is None else text, str(path))):
        if isinstance(node, ast.Import):
            found.update(alias.name for alias in node.names)
        elif isinstance(node, ast.ImportFrom):
            if node.level:
                base = package.split(".")[: len(package.split(".")) - node.level + 1]
                module = ".".join([*base, *([node.module] if node.module else [])])
            else:
                module = node.module or ""
            # `from .. import manifest` names a module; `from .x import y` names a member of x.
            found.add(module)
            found.update(f"{module}.{alias.name}" for alias in node.names
                         if (SOURCE.parent / Path(*module.split("."), alias.name)).with_suffix(".py").is_file()
                         or (SOURCE.parent / Path(*module.split("."), alias.name, "__init__.py")).is_file())
    return {m for m in found if m.startswith("refuto.")}


def _layer(module: str) -> str:
    """`kernel` for `refuto.kernel.lean`; `manifest` for `refuto.manifest`; '' for `refuto` itself."""
    return module.split(".")[1] if "." in module else ""


def _modules(layers: Iterable[str] = RANK) -> list[Path]:
    wanted = set(layers)
    return sorted(path for path in SOURCE.rglob("*.py") if _layer(_module_name(path)) in wanted)


def test_relative_imports_resolve() -> None:
    assert imported_modules(SOURCE / "checks" / "research.py") >= {
        "refuto.kernel", "refuto.kernel.runinfo", "refuto.search", "refuto.search.loop", "refuto.checks.reference"}
    assert "refuto.manifest" in imported_modules(SOURCE / "kernel" / "lean.py")


@pytest.mark.parametrize("path", _modules(), ids=lambda path: _module_name(path))
def test_pipeline_packages_import_only_downward(path: Path) -> None:
    source = _module_name(path)
    upward: list[str] = []
    for target in sorted(imported_modules(path)):
        layer = _layer(target)
        if layer == _layer(source):
            continue
        if layer not in RANK or RANK[layer] >= RANK[_layer(source)]:
            upward.append(target)
    assert not upward, f"{source} imports {upward}"


def test_the_ranks_keep_the_core_from_what_it_never_imports() -> None:
    assert CORE <= RANK.keys()
    assert all(other not in RANK or RANK[other] >= RANK[layer] for layer in CORE for other in NOT_IN_CORE)


def test_a_lazy_import_counts() -> None:
    text = "def run() -> None:\n    from ..kernel import lean\n"
    assert "refuto.kernel.lean" in imported_modules(SOURCE / "checks" / "lazy.py", text)


@pytest.mark.parametrize("path", _modules(CORE), ids=lambda path: _module_name(path))
def test_core_packages_import_no_dataset_baseline_writer_or_cli(path: Path) -> None:
    banned = sorted(m for m in imported_modules(path) if _layer(m) in NOT_IN_CORE)
    assert not banned, f"{_module_name(path)} imports {banned}"


def test_project_cli_has_no_import_path_to_research_commands() -> None:
    """Check lazy imports too, including helpers shared across commands."""
    pending = ["refuto.cli"]
    visited: set[str] = set()
    allowed = CORE | {"manifest", "data_paths", "cli"}
    while pending:
        module = pending.pop()
        if module in visited:
            continue
        visited.add(module)
        path = SOURCE / "cli" / ("__init__.py" if module == "refuto.cli" else f"{module.split('.')[-1]}.py")
        for target in imported_modules(path):
            assert _layer(target) in allowed, f"{module} imports {target}"
            if target.startswith("refuto.cli."):
                pending.append(target)
    assert "refuto.cli.audit" in visited
    assert "refuto.cli.research" not in visited
