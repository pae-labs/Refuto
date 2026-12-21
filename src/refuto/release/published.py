"""The published Comparator targets of the pinned releases, and the release built from its pinned source.

`inventory` lists every published declaration; `build_release` compiles the
release-local imports of a reference from the pinned Git source into an
overlay, so that no step reads the release's mutable build directory for a
definition the reference uses.
"""
from __future__ import annotations

import subprocess
from collections import defaultdict
from pathlib import Path
from typing import Annotated

from pydantic import BaseModel, Field

from ..kernel import targets
from ..kernel.lean import Lean, Upstream, load_upstream


_RELEASE_CONFIGS: dict[str, str] = {
    "openai-math": "ComparatorChallenges/*.json",
    "ten-proofs": "ComparatorChallenges/*.json",
    "formal-math-3sum-apsp": "comparator-*.json",
    "formal-math-eth": "comparator.json",
    "formal-math-vp-vnp": "comparator.json",
    "formal-math-zeta23": "comparator*.json",
}
type _Nonempty = Annotated[str, Field(min_length=1)]


class ComparatorConfig(BaseModel):
    challenge_module: _Nonempty
    solution_module: _Nonempty
    theorem_names: list[_Nonempty]
    permitted_axioms: tuple[_Nonempty, ...] = ("propext", "Quot.sound", "Classical.choice")
    enable_nanoda: bool = False


def _no_axioms(axioms: tuple[str, ...]) -> bool:
    return not axioms


class Declaration(BaseModel):
    upstream: _Nonempty
    solution_module: _Nonempty
    theorem: _Nonempty
    challenge_modules: tuple[_Nonempty, ...]
    comparator_configs: tuple[_Nonempty, ...]
    # The axioms its Comparator configs permit; written only when set, so archived inventories read unchanged.
    permitted_axioms: tuple[_Nonempty, ...] = Field(default=(), exclude_if=_no_axioms)


class Inventory(BaseModel):
    release_commits: dict[str, str]
    declarations: list[Declaration]


def read_configs(upstream: str, root: Path, files: list[str]) -> list[Declaration]:
    rows: dict[tuple[str, str], list[tuple[str, ComparatorConfig]]] = defaultdict(list)
    for source in sorted(files):
        config = ComparatorConfig.model_validate_json((root / source).read_text())
        for theorem in set(config.theorem_names):
            rows[config.solution_module, theorem].append((source, config))
    if not rows:
        raise ValueError(f"{root}: no Comparator targets for {upstream}")
    declarations: list[Declaration] = []
    for (solution, theorem), sources in sorted(rows.items()):
        first, policy = sources[0]
        allowed = set(policy.permitted_axioms)
        for source, config in sources[1:]:
            if set(config.permitted_axioms) != allowed:
                raise ValueError(f"{root}: {first} and {source} permit different axioms for {solution}.{theorem}")
        declarations.append(Declaration(
            upstream=upstream, solution_module=solution, theorem=theorem,
            challenge_modules=tuple(sorted({config.challenge_module for _, config in sources})),
            comparator_configs=tuple(src for src, _ in sources), permitted_axioms=policy.permitted_axioms))
    return declarations


def pinned(up: Upstream) -> str:
    commit, _ = up.pin
    checkout = up.work / "upstream" / up.workspace
    head = subprocess.check_output(["git", "-C", str(checkout), "rev-parse", "HEAD"], text=True).strip()
    if head != commit:
        raise ValueError(f"{checkout}: expected {up.name} at {commit}, got {head}")
    subprocess.run(["git", "-C", str(checkout), "diff", "--quiet", "HEAD", "--"], check=True)
    return commit


def _published_configs(up: Upstream) -> list[Declaration]:
    paths = subprocess.check_output([
        "git", "-C", str(up.host_dir), "ls-files", "-z", "--", f":(glob){_RELEASE_CONFIGS[up.name]}",
    ], text=True)
    return read_configs(up.name, up.host_dir, paths.rstrip("\0").split("\0") if paths else [])


def inventory() -> Inventory:
    releases: dict[str, str] = {}
    declarations: list[Declaration] = []
    for upstream in _RELEASE_CONFIGS:
        up = load_upstream(upstream)
        releases[upstream] = pinned(up)
        declarations.extend(_published_configs(up))
    return Inventory(release_commits=releases, declarations=declarations)


def declaration_for(up: Upstream, solution: str, theorem: str) -> Declaration:
    for row in _published_configs(up):
        if (row.solution_module, row.theorem) == (solution, theorem):
            return row
    raise ValueError(f"{up.name}: no published Comparator target {solution}:{theorem}")


def _module_source(module: str) -> Path:
    segments = module.split(".")
    if not all(part.isidentifier() for part in segments):
        raise ValueError(f"invalid module import: {module}")
    return Path(*segments).with_suffix(".lean")


def _compile_pinned(up: Upstream, lean: Lean, commit: str, source: Path, out: Path, overlay: Path,
                    compiled: set[Path], active: set[Path]) -> None:
    if source in compiled:
        return
    if source in active:
        raise ValueError(f"{up.name}: cyclic release import of {source}")
    active.add(source)
    try:
        blob = subprocess.check_output(["git", "-C", str(up.host_dir), "cat-file", "blob",
                                        f"{commit}:./{source.as_posix()}"], stderr=subprocess.PIPE)
    except subprocess.CalledProcessError as error:
        raise ValueError(f"{up.name}: missing pinned source for {source}") from error
    snapshot = out / "sources" / source
    snapshot.parent.mkdir(parents=True, exist_ok=True)
    snapshot.write_bytes(blob)
    log_dir = out / "compile"
    for dependency in lean.release_imports(out / "sources", source, log_dir):
        _compile_pinned(up, lean, commit, dependency, out, overlay, compiled, active)
    if not lean.compile(out / "sources", source.as_posix(), overlay, log_dir):
        raise ValueError(f"{up.name}: could not compile {source}; see {log_dir}")
    active.remove(source)
    compiled.add(source)


def build_release(up: Upstream, commit: str, ts: targets.TargetSet, challenges: list[str],
                  out: Path) -> tuple[Lean, Path]:
    """Compile the reference's release-local imports from pinned Git source into `out/overlay`."""
    lean = Lean(up, out / "cache")
    overlay = out / "overlay"
    lean.use_pinned_release_sources()
    # Overlay the complete project-local source closure; never consult the
    # release's mutable build directory for a referenced definition.
    roots = {mod.partition(".")[0] for mod in challenges}
    compiled: set[Path] = set()
    for mod in dict.fromkeys(ts.imports):
        source = _module_source(mod)
        if mod.partition(".")[0] in roots or (up.host_dir / source).is_file():
            _compile_pinned(up, lean, commit, source, out, overlay, compiled, set())
    return lean, overlay
