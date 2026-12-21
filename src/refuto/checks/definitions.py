"""Step 2, definitions: do the release's definitions agree with the reference on concrete objects?

The step searches the claims the dispatch sends to it (dispatch.step_of):
instantiable, uninstantiable and closed claims. A certificate refutes one of
them at the release's own definitions. With `sampled` false the step takes
only the claims that have nothing to sample (every shape but instantiable),
one candidate each: the fast tier of `refuto audit`. A certificate stops the
search of its own claim only: the other claims are searched on within the
budget, so a second definition problem is reported too.

In an agent-mode audit a claim no arm refuted becomes a goal of its own: prove
the claim as it stands (`prove_goals`). A proof says that the definitions agree
with the reference on this claim, not that they are right in general.
"""
from __future__ import annotations

from collections.abc import Collection, Sequence
from dataclasses import replace
from pathlib import Path

from ..kernel import render, runinfo, targets
from ..kernel.proof import HostGoal
from ..kernel.targets import Signature
from ..search import loop
from . import dispatch, reference


def select(ts: targets.TargetSet, records: list[dispatch.ClaimRecord], sampled: bool = True) -> None:
    """Keep the targets of `ts` that this step tests, in their order; without `sampled`, the fixed ones only."""
    shape = {f"{ts.name}/{r.claim}": r.shape for r in records}
    ts.targets = [t for t in ts.targets if dispatch.step_of(shape[t.id]) == "definitions"
                  and (sampled or shape[t.id] != "instantiable")]


def goals(ts: targets.TargetSet, release: reference.Release, out: Path, *, sampled: bool = True) -> bool:
    """Narrow `ts` to the claims this step tests, as `run` does, without searching them: the refute goals of an
    agent-mode audit. False if the dispatch sends none of them here; `out` then holds `shapes.json` only."""
    select(ts, reference.read_shapes(ts, release, out, release.declaration.theorem), sampled)
    if ts.targets:
        reference.require_elaborates(ts, release, out / "goals", release.declaration.theorem)
    return bool(ts.targets)


def prove_goal(ts: targets.TargetSet, target: targets.Target, sig: Signature, *,
               forbidden_modules: Sequence[str] = ()) -> HostGoal:
    """Prove the claim `target` itself, in every universe, from the imports and blocks its refute goal has.

    The block closes the claim and its siblings with `sorry`, so a proof that cites one depends on `sorryAx` and is
    rejected. No published evidence is designated."""
    levels = [f"refuto_u{n}" for n in range(sig.universes)]
    declared = f"universe {' '.join(levels)}\n" if levels else ""
    applied = f".{{{', '.join(levels)}}}" if levels else ""
    return HostGoal(kind="prove", target=target.id, upstream=ts.upstream,
                    imports=tuple(dict.fromkeys(["Lean", *ts.imports])),
                    preamble=render._head(ts, list(target.blocks)) + declared,
                    expected=f"type_of% @{target.source}{applied}", opens=tuple(ts.opens), unfold=sig.definitions,
                    forbidden_modules=tuple(forbidden_modules))


def prove_goals(ts: targets.TargetSet, lean: loop.Runner, out: Path, refuted: Collection[str], *,
                overlay: Path | None = None, forbidden_modules: Sequence[str] = ()) -> list[HostGoal]:
    """The prove goals of the claims of `ts` that are not in `refuted`, in order; Lean reads their signatures in
    `out`. Like a refute goal, a claim without a signature is left out."""
    rest = replace(ts, targets=[t for t in ts.targets if t.id not in refuted])
    if not rest.targets:
        return []
    out.mkdir(parents=True, exist_ok=True)
    sigs = loop.signatures(rest, lean, out, overlay)
    return [prove_goal(ts, t, sigs[t.const], forbidden_modules=forbidden_modules)
            for t in rest.targets if t.const in sigs]


def run(ts: targets.TargetSet, release: reference.Release, out: Path, budget: loop.Budget, *,
        batch_size: int, seed: int, info: runinfo.RunInfo, sampled: bool = True,
        heartbeats: int = loop.DEFAULT_HEARTBEATS, random_arm: bool = True,
        strong_steps: bool = False) -> loop.Summary | None:
    """Search the selected claims of this step against one published declaration.

    None if the dispatch sends none of them here: the step does not apply.
    The run directory then holds the release and `shapes.json`, and no search. Each claim's search stops at its
    own first certificate; the others go on within the budget.
    `ts` keeps the targets searched, as the agent arms and replay rebuild them."""
    theorem = release.declaration.theorem
    select(ts, reference.read_shapes(ts, release, out, theorem), sampled)
    if not ts.targets:
        return None
    return reference.search(ts, release, out, theorem, budget, batch_size=batch_size, seed=seed, info=info,
                            heartbeats=heartbeats, random_arm=random_arm, strong_steps=strong_steps,
                            certificate_stops="target")
