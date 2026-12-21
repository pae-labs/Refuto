"""Step 3, protection direction: rules proposed by an agent arm for the queries no supplied rule decides.

A finished protection run (`statement_protect.run`) leaves a judgment `unknown` when no supplied rule decides its
member `H` on the generated candidate `Q_x` of the query. For each such scope `{H, L}` and query, `propose` asks one
agent session per kind for a proof of `H Q_x` (separates) or, when `H` is upward, of `¬ H Q_x` (protects). The goal
is stated by the host, over the frozen and supplied modules the run compiled (`work/overlay`); the session's proof
service checks each tactic script and keeps a certificate only when a fresh verifier replays its expression with the
standard axioms (`search.agent.stage.run_goals`).

A certified expression becomes a `statement_protect.ProposedRule`. It counts for nothing yet: `refuto protection
SPEC --proposals FILE` runs the spec again with the proposals among its inputs, where the host states the same goal
from the frozen declarations, adds the expression through the kernel and checks the obligation like any other. A
session that certifies nothing, and a proposal the host rejects, leave the query `unknown`.
"""
from __future__ import annotations

from pathlib import Path
from typing import Literal, TypedDict

from ..kernel.lean import load_upstream
from ..kernel.proof import HostGoal, ProofArtifact
from ..search.agent import stage as agent_stage
from ..search.agent.adapters import AgentConfig
from . import statement_protect as sp

AGENT_DIR: str = "agent"  # the agent arm's directory under the proposal directory
TARGET_PREFIX: str = "protection/"

type RuleKind = Literal["separates", "protects"]


class Slot(TypedDict):
    """What a certified proof of one goal becomes: the proposed rule without its proof."""

    id: str
    member: str
    kind: RuleKind
    query: str


def goals(spec: sp.ProtectionSpec, record: sp.ProtectionRecord) -> list[tuple[HostGoal, Slot]]:
    """One prove goal per undecided query, member and kind, with the proposed rule its proof would become (the
    proof still empty: the agent arm supplies it)."""
    order = spec.order
    if order is None:
        return []
    unknown = {(j.scope, j.query) for j in record.judgments if j.verdict == "unknown"}
    candidates = {c.query: c for c in sp.generated_candidates(spec)}
    members = {m.id: m for m in spec.interface.members}
    imports = tuple(dict.fromkeys(["Lean", *spec.background.imports, *spec.interface_modules(),
                                   *spec.supplied.modules, sp.HELPER_MODULE]))
    out: list[tuple[HostGoal, Slot]] = []
    seen: set[tuple[str, str, str]] = set()
    for scope, member in spec.ordered_scopes():
        kinds: list[RuleKind] = ["separates", "protects"] if member in order.upward else ["separates"]
        for q in spec.queries:
            if (scope.id, q.id) not in unknown:
                continue
            c = candidates[q.id]
            for kind in kinds:
                if (q.id, member, kind) in seen:
                    continue
                seen.add((q.id, member, kind))
                h = f"({members[member].statement}) ({c.lean})"
                preamble = "\n".join([*(f"import {m}" for m in imports), "",
                                      f"abbrev {c.lean} : {spec.interface.predicate} := {c.term}", ""])
                rule_id = f"{member}-{kind}"
                goal = HostGoal(kind="prove", target=f"{TARGET_PREFIX}{q.id}/{rule_id}", upstream=spec.background.upstream,
                                imports=imports, preamble=preamble, expected=h if kind == "separates" else f"¬ {h}")
                out.append((goal, Slot(id=rule_id, member=member, kind=kind, query=q.id)))
    return out


def propose(run_dir: Path, config: AgentConfig, out: Path, *, jobs: int = 1) -> Path:
    """Run the agent arm on the undecided queries of the protection run in `run_dir`, into the fresh directory `out`;
    write and return `out/proposals.json` with one proposed rule per certificate that replayed."""
    record = sp.ProtectionRecord.model_validate_json((run_dir / sp.RECORD).read_bytes())
    spec = sp.load_spec(run_dir / sp.INPUTS / sp.SPEC_COPY)
    out.mkdir(parents=True)
    wanted = goals(spec, record)
    rules: list[sp.ProposedRule] = []
    if wanted:
        package = load_upstream(spec.background.upstream)
        summary = agent_stage.run_goals([g for g, _ in wanted], config, out / AGENT_DIR, package=package,
                                        overlay=(run_dir / "work" / "overlay").resolve(), jobs=jobs)
        certified = dict(zip(summary.certified, summary.certificates, strict=True))
        for goal, slot in wanted:
            if goal.id not in certified:
                continue
            path = out / AGENT_DIR / certified[goal.id]
            artifact = ProofArtifact.model_validate_json(path.read_bytes())
            rules.append(sp.ProposedRule(**slot, proof=artifact.proof, source=str(path.relative_to(out))))
    proposals = sp.Proposals(rules=rules)
    sp.check_proposals(spec, proposals)
    (out / sp.PROPOSALS).write_text(proposals.model_dump_json(indent=2) + "\n")
    return out / sp.PROPOSALS
