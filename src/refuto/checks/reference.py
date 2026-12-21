"""The runner the definitions and statement steps share: one reference against one published declaration.

A run directory holds `published.json` and `upstream-commit.txt` (the binding's
published declaration and the pinned commit), the release built from its
pinned source (published.build_release), `shapes.json` when a shape pass ran,
and the search under `search/`, or in an agent-mode audit the elaboration check
of the goals under `goals/` and one `agent-<name>/` per arm. Which claims of the reference the search
takes is the step's choice (definitions.select, statement_refute.select); the
`research` command takes them all in one loop (research.run_reference).
"""
from __future__ import annotations

import json
from collections.abc import Sequence
from dataclasses import dataclass
from pathlib import Path

from ..kernel import runinfo, targets
from ..kernel.lean import Lean, load_upstream
from ..kernel.targets import Signature, reference_broken
from ..kernel.project import Project, require_imports_built
from ..release.published import Declaration, build_release, declaration_for, pinned
from ..search import loop
from . import dispatch, guard_plan


@dataclass(frozen=True)
class Release:
    lean: Lean
    overlay: Path | None
    declaration: Declaration


def prepare(ts: targets.TargetSet, solution: str, theorem: str, out: Path) -> Release:
    """Check the binding, create `out`, record the declaration and commit, and build the release."""
    up = load_upstream(ts.upstream)
    commit = pinned(up)
    target = declaration_for(up, solution, theorem)
    challenges = _write_declaration(ts, target, out)
    (out / "upstream-commit.txt").write_text(commit + "\n")
    lean, overlay = build_release(up, commit, ts, challenges, out)
    return Release(lean, overlay, target)


def prepare_project(ts: targets.TargetSet, project: Project, declaration: Declaration, out: Path) -> Release:
    """Record the declaration and use the project's existing build without an overlay."""
    if out.resolve().is_relative_to(project.root.resolve()):
        raise ValueError(f"{out}: output must be outside the project")
    _write_declaration(ts, declaration, out)
    lean = Lean(project, out / "cache")
    require_imports_built(lean, out / "builds", ts.imports)
    return Release(lean, None, declaration)


def _write_declaration(ts: targets.TargetSet, declaration: Declaration, out: Path) -> list[str]:
    challenges = [mod for mod in ts.imports if mod in declaration.challenge_modules]
    if not challenges:
        raise ValueError(f"reference for {declaration.theorem} must import its published challenge: "
                         f"{declaration.challenge_modules}")
    if not ts.targets:
        raise ValueError(f"reference for {declaration.theorem} declares no agreement claims")
    out.mkdir(parents=True, exist_ok=False)
    (out / "published.json").write_text(declaration.model_dump_json(indent=2) + "\n")
    return challenges


def read_shapes(ts: targets.TargetSet, release: Release, out: Path,
                theorem: str) -> list[dispatch.ClaimRecord]:
    """The shape of every target of `ts`, read against `theorem` alone; written to `out/shapes.json`."""
    records, _ = dispatch.read_shapes(ts, release.lean, out / "shape", release.overlay, [theorem])
    (out / "shapes.json").write_text(json.dumps([r.model_dump(mode="json") for r in records], indent=2,
                                                ensure_ascii=False) + "\n")
    return records


def require_elaborates(ts: targets.TargetSet, release: Release, run_dir: Path, theorem: str) -> dict[str, Signature]:
    """The signatures of the targets of `ts`, computed in `run_dir`; raise if the reference did not elaborate."""
    sigs = loop.signatures(ts, release.lean, run_dir, release.overlay)
    signature_log = run_dir / "signature" / "lean.log"
    if reference_broken(sigs, ts, signature_log.read_text()):
        raise ValueError(f"reference for {theorem} did not elaborate; see {signature_log}")
    return sigs


def search(ts: targets.TargetSet, release: Release, out: Path, theorem: str, budget: loop.Budget, *,
           batch_size: int, seed: int, info: runinfo.RunInfo, heartbeats: int = loop.DEFAULT_HEARTBEATS,
           random_arm: bool = True, strong_steps: bool = False, planner: bool = False,
           certificate_stops: loop.CertificateStop = "run",
           supplied: Sequence[guard_plan.Supplied] = ()) -> loop.Summary:
    """One search loop over the targets of `ts` in `out/search`, each certificate replayed alone as it is found.
    A certificate stops the search (`run`), or only its own target (`target`). With `planner` the points of each
    reading's difference from `theorem` (guard_plan, `out/search/plan/plan.json`, with what `supplied` gives)
    come first."""
    run_dir = out / "search"
    sigs = require_elaborates(ts, release, run_dir, theorem)
    hints = None
    if planner:
        planned = guard_plan.plan(ts, release.lean, run_dir / "plan", theorem, release.overlay, list(supplied))
        hints = guard_plan.hints(planned, ts, sigs)
    return loop.run(ts, run_dir, budget, jobs=1, batch_size=batch_size, seed=seed, overlay=release.overlay,
                    lean=release.lean, sigs=sigs, info=info, stop_after_certificate=True,
                    certificate_stops=certificate_stops,
                    heartbeats=heartbeats, random_arm=random_arm, strong_steps=strong_steps, hints=hints)
