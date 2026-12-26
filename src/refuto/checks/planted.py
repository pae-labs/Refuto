"""Planted bugs: break one upstream definition, then run the black-box loop on a reference.

For each edit of a sample (release/edits.py: the hand-picked `[[mutation.edit]]`
of its manifest and the generated ones of samples/generated/), the first file of
`[mutation].chain` is copied, edited with `sed --sandbox`, and the chain is
compiled into an overlay directory that is searched before the upstream build.
The loop then runs on the reference file with that overlay. An `identity` row
without any edit comes first; it must find nothing. `extra` adds edits that
are not in the manifest, such as a control file's (statement_separate.py).

One edit is one unit of work (`edit_row`): it gives one row of planted.tsv and
writes `edits/<id>/compiled.json` (release.edits.CompileRecord), which a later
separation run reads instead of compiling the edit again.

With proof_survival, the upstream proof is compiled under the edit too (release.edits.ProofCheck):
  import  the solution imports the edited module (openai/math): the modules
          between them are recompiled on the overlay, imports first, and the
          build output of the other modules the solution needs is copied there;
  copy    the solution carries its own copy of the definitions
          (openai/ten-proofs): the edit is applied to that copy, on the one
          line equal to the line it changed in the chain file, and the
          solution file is compiled alone; `n/a` if that line is not unique.

With `agents`, an agent-mode audit's arms work each edit's refute goals in place
of the loop (`EditAgents`): the row is `detected` when an arm certified a claim,
`search-incomplete` when no session of any arm ran to an end (each failed, or none
started) or some claim's sessions all ended as `infra-error` (`audit.subject.arms_worked`),
and `undetected` otherwise, with no seconds or iterations;
`edits/<id>/goals/` holds the signature check.

With guided, the search of a guarded edit (one that changes a predicate at one
value of a natural-number parameter) sets that parameter to the guard's value
three times out of four (search/guided.py); every other edit is searched as
without it.

planted.tsv, one row per edit (planted_runs.py):
  id, source (identity|hand|generated|guarded|control),
  hand judgement (instance_false where the manifest says instance_false = true, else -),
  status (detected|undetected|search-incomplete|broken|support-broken|reference-broken|invalid|duplicate),
  claims refuted (for `duplicate`: =<id of the earlier row>), seconds to the
  first finding, total iterations, proof (yes|no:<file>|n/a|-)

`search-incomplete` is an edit whose search got no verdict: no candidate it
checked elaborated, or the agent arms did not work its goals.

`reference-broken` is an edit that compiles but changes a type the reference
file relies on, so that some claim no longer elaborates: its signature is
missing, the signature run logs an error, or a binder type contains `sorry`
(Lean still declares a claim that failed to elaborate, with `sorry` in its
type). The search cannot say anything about it; the row is kept and the edit
is left out of both counts.

`duplicate` is an edit that gives a definition file byte-identical to the one
of an earlier row (some generated edits repeat a hand edit). It is not
compiled, searched or proof-checked, and is left out of both counts.
"""
from __future__ import annotations

import shutil
import sys
from collections.abc import Sequence
from dataclasses import dataclass
from pathlib import Path
from typing import Protocol

from ..kernel import runinfo, targets
from ..kernel.lean import Lean, Package, Upstream
from ..kernel.targets import reference_broken
from ..release.edits import (COMPILED_FILE, CompileRecord, CompileStatus, Edit, EditSelection, ProofCheck,
                             Recipe, chain_layout, duplicate_of, edits_of, package_source, relative_file, sed,
                             validate_edit_ids)
from ..search import catalog, guided as guided_search, loop
from .planted_runs import HEADER, PLANTED_BINDING_FILE, PLANTED_FILE, PlantedRow, PlantedStatus


class EditAgents(Protocol):
    """Run an agent-mode audit's arms on the refute goals of one compiled edit, whose reference elaborates on
    `overlay`; the target ids some arm certified, or None when the arms did not work the goals: no session of any
    arm ran to an end, or every session on some goal ended as `infra-error`."""

    def __call__(self, edit: str, overlay: Path) -> list[str] | None: ...


@dataclass(frozen=True)
class Planted:
    """What every edit of one planted run shares."""

    ts: targets.TargetSet
    up: Package
    lean: Lean
    chain: tuple[str, ...]
    sources: dict[str, str]
    proof: ProofCheck | None
    run_dir: Path
    budget: loop.Budget
    batch_size: int
    jobs: int
    seed: int
    lean_options: Sequence[str]
    guided: bool
    heartbeats: int
    random_arm: bool
    strong_steps: bool
    info: runinfo.RunInfo | None
    agents: EditAgents | None = None


def edit_row(p: Planted, e: Edit, earlier: dict[str, str]) -> PlantedRow:
    """Compile, search and proof-check one edit; its row of planted.tsv."""
    first = p.chain[0]
    mdir = p.run_dir / "edits" / e.id
    src, overlay = mdir / "src", mdir / "overlay"
    for f in (*p.chain, *(p.proof.files if p.proof else ())):
        original = package_source(p.up, p.sources.get(f, f))
        destination = src / relative_file(f)
        destination.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(original, destination)
    status: PlantedStatus | None = None
    claims, seconds, iterations, proved, detail = "-", "-", 0, "-", ""
    if e.prog:
        sed(e.prog, src / first)
        if (src / first).read_bytes() == package_source(p.up, p.sources.get(first, first)).read_bytes():
            status = "invalid"
    if status is None:
        same = duplicate_of((src / first).read_bytes(), earlier, e.id)
        if same is not None:
            status, claims = "duplicate", "=" + same
    if status is None:
        if p.proof is not None and not isinstance(p.up, Upstream):
            p.proof.prepare(overlay)
        for f in p.chain:
            if not p.lean.compile(src, f, overlay, mdir, p.lean_options):
                status, detail = ("broken" if f == first else "support-broken"), f
                break
    compiled: CompileStatus = status if status in ("invalid", "duplicate", "broken", "support-broken") else "compiled"
    fuzz_dir = mdir / ("fuzz" if p.agents is None else "goals")
    if status is None:
        sigs = loop.signatures(p.ts, p.lean, fuzz_dir, overlay)
        if reference_broken(sigs, p.ts, (fuzz_dir / "signature" / "lean.log").read_text()):
            status = "reference-broken"
    if status is None and p.agents is not None:
        certified = p.agents(e.id, overlay)
        status = "search-incomplete" if certified is None else "detected" if certified else "undetected"
        if certified:
            claims = ",".join(sorted({target.split("/", 1)[1] for target in certified}))
    elif status is None:
        strategy = guided_search.guided(e.guard, p.seed) if p.guided and e.guard is not None else catalog.assignments
        summary = loop.run(p.ts, fuzz_dir, p.budget, batch_size=p.batch_size, jobs=p.jobs, seed=p.seed,
                           heartbeats=p.heartbeats, random_arm=p.random_arm, strong_steps=p.strong_steps, info=p.info,
                           overlay=overlay, lean=p.lean, sigs=sigs, strategy=strategy)
        loop.recheck(fuzz_dir, p.lean, overlay, p.jobs, target_set=p.ts, sigs=sigs)
        found = loop.confirmed_findings(fuzz_dir)
        status = "detected" if found else "undetected"
        if isinstance(p.up, Upstream):
            if not p.ts.targets or summary.checked == summary.errors:
                raise ValueError(f"{mdir}: no usable evaluation; do not score this edit")
        elif summary.checked == summary.errors + summary.unelaborated:
            status = "search-incomplete"
        if found:
            claims = ",".join(sorted({row[0].split("/", 1)[1] for row in found}))
            seconds = str(min(float(row[2]) for row in found))
        iterations = summary.iterations
    if status in ("detected", "undetected", "search-incomplete"):
        if p.proof:
            # Project replay must see exactly the modules the search saw, not the surviving proof.
            proof_overlay = overlay if isinstance(p.up, Upstream) else mdir / "proof-overlay"
            if proof_overlay != overlay:
                shutil.copytree(overlay, proof_overlay)
            proved = p.proof.check(e, src, proof_overlay, mdir)
    if compiled != "duplicate":
        (mdir / COMPILED_FILE).write_text(CompileRecord(
            id=e.id, sed=e.prog, lean_options=list(p.lean_options), status=compiled, detail=detail,
            proof=proved if proved != "-" else None).model_dump_json(indent=2) + "\n")
    return PlantedRow(id=e.id, source=e.source, judged=e.judged, status=status, claims=claims,
                      seconds_to_first=seconds, iterations=iterations, proof=proved)


def unclean_identity(row: PlantedRow, *, proof: bool) -> bool:
    """Whether `row` is an identity row that did not come out undetected (with its proof compiling, if checked)."""
    return row.id == "identity" and (row.status != "undetected" or (proof and row.proof != "yes"))


def run(recipe: Recipe, up: Package, oracle_path: Path, run_dir: Path, budget: loop.Budget, *,
        which: EditSelection = "all",
        batch_size: int = 40, jobs: int = 8, seed: int = 0, proof_survival: bool = False,
        lean_options: Sequence[str] = (), extra: Sequence[Edit] = (), guided: bool = False,
        proof_jobs: int = 1, selected: Sequence[Edit] | None = None, info: runinfo.RunInfo | None = None,
        heartbeats: int = loop.DEFAULT_HEARTBEATS, random_arm: bool = True, strong_steps: bool = False,
        agents: EditAgents | None = None) -> int:
    if not isinstance(up, Upstream) and run_dir.resolve().is_relative_to(up.host_dir.resolve()):
        raise ValueError(f"{run_dir}: output must be outside the project")
    rows = [*(edits_of(recipe, which) if selected is None else selected), *extra]
    validate_edit_ids(rows)
    run_dir.mkdir(parents=True, exist_ok=True)
    if not isinstance(up, Upstream):
        if set(p.name for p in run_dir.iterdir()) - {"run-info.json", PLANTED_BINDING_FILE}:
            raise ValueError(f"{run_dir}: expected a fresh planted run directory")
        (run_dir / "edits").mkdir(exist_ok=False)
    chain = recipe.chain
    ts = targets.oracle(oracle_path, upstream=None if isinstance(up, Upstream) else up.name)
    if ts.upstream != up.name:
        raise ValueError(f"{oracle_path} is for {ts.upstream}, the sample for {up.name}")
    if info is not None:
        info = info.model_copy(update={"config": loop.search_config(ts, heartbeats, random_arm, strong_steps)})
    lean = Lean(up, run_dir / "cache")
    proof = (ProofCheck(lean, up, recipe.solution_module, chain, run_dir, lean_options, jobs=proof_jobs)
             if proof_survival else None)
    chain, sources = (chain_layout(lean, run_dir / "layout", chain) if proof is None
                      else (proof.chain, proof.sources))
    p = Planted(ts=ts, up=up, lean=lean, chain=chain, sources=sources, proof=proof, run_dir=run_dir, budget=budget,
                batch_size=batch_size, jobs=jobs, seed=seed, lean_options=lean_options, guided=guided,
                heartbeats=heartbeats, random_arm=random_arm, strong_steps=strong_steps, info=info, agents=agents)
    identity_detected = False
    earlier: dict[str, str] = {}  # sha256 of the edited definition file -> first row with it
    with (run_dir / PLANTED_FILE).open("w" if isinstance(up, Upstream) else "x") as table:
        table.write(HEADER)
        for e in rows:
            row = edit_row(p, e, earlier)
            if unclean_identity(row, proof=proof is not None):
                identity_detected = True
            table.write(row.line())
            table.flush()
    if identity_detected:
        print("identity row did not come out undetected: the reference disagrees with the original "
              "definitions, or the overlay is broken; do not read the other rows", file=sys.stderr)
        return 2
    print(run_dir)
    return 0
