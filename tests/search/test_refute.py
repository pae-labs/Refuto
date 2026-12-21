"""How each target's attempts contribute to its verdict."""
from collections.abc import Sequence
from itertools import product
from pathlib import Path
from typing import get_args

from refuto.checks import statement_separate
from refuto.checks.statement_separate import ControlStatus, EditRecord, SeparationArm
from refuto.search import loop, refute
from refuto.search.agent.stage import TargetOutcome

OUTCOMES: tuple[TargetOutcome, ...] = get_args(TargetOutcome.__value__)


def test_the_most_decisive_outcome_gives_the_verdict() -> None:
    assert refute.classify([]) == "not-attempted"
    assert refute.classify(["not-attempted"]) == "not-attempted"
    assert refute.classify(["cut-off", "no-finding", "failed"]) == "clear"
    assert refute.classify(["no-response", "refuted", "replay-unresolved"]) == "refuted"
    assert [verdict for _, verdict in refute.ORDER] == [
        v for v in get_args(refute.RefuteVerdict.__value__) if v != "not-attempted"]
    assert {outcome for outcome, _ in refute.ORDER} == set(OUTCOMES) - {"not-attempted"}


def _control(outcomes: Sequence[TargetOutcome]) -> ControlStatus:
    """The control of one reading as `statement_separate` gave it before the attempts existed."""
    for outcome, status in (("refuted", "refuted"), ("replay-unresolved", "replay-unresolved"),
                            ("no-finding", "clear"), ("cut-off", "cut-off"), ("failed", "failed"),
                            ("no-response", "no-response"), ("infra-error", "infra-error")):
        if outcome in outcomes:
            return status
    return "not-attempted"


def _controls(identity: EditRecord) -> dict[str, ControlStatus] | None:
    """`statement_separate.controls_of` before the attempts existed."""
    given = identity.search_targets if identity.search_targets is not None else identity.searched
    if identity.agents:
        per_arm = [arm.outcomes for arm in identity.agents]
        if any(outcomes is None for outcomes in per_arm):
            return None
        return {target: _control([outcomes.get(target, "not-attempted") for outcomes in per_arm if outcomes is not None])
                for target in given}
    refuted = {hit.claim for hit in identity.separations}
    return {target: "refuted" if target in refuted else "clear" if target in identity.searched else "cut-off"
            for target in dict.fromkeys([*given, *refuted])}


def test_arm_controls_combine_every_arm_on_each_target() -> None:
    targets = ["a", "b"]
    for first, second in product(OUTCOMES, repeat=2):
        arms = [SeparationArm(name="x", path="agent-x", targets=targets, worked=True, outcomes={"a": first}),
                SeparationArm(name="y", path="agent-y", targets=targets, worked=True,
                              outcomes={"a": second, "b": first})]
        identity = EditRecord(id="identity", source="identity", sed="", status="survivor", detail="", gamma=None,
                              searched=targets, separations=[], summary=None, agents=arms)
        assert statement_separate.controls_of(identity) == _controls(identity)
    legacy = identity.model_copy(update={"agents": [arms[0].model_copy(update={"outcomes": None})]})
    assert statement_separate.controls_of(legacy) is None


def test_a_search_cites_each_finding_and_bounds_the_rest(tmp_path: Path) -> None:
    bounds = [loop.TargetBound(target=t, ended="exhausted", candidates=1, checked_through=1, complete=complete,
                               decided="decide")
              for t, complete in (("a", True), ("b", True), ("c", False))]
    (tmp_path / loop.BOUNDS).write_text(loop.Bounds(targets=bounds).model_dump_json())
    (tmp_path / "findings.tsv").write_text("a\tk1\t1\t0\tx\tn := 0\n")
    (tmp_path / "recheck.tsv").write_text("k1\trefuted\tok\n")
    attempts = refute.search_attempts(tmp_path)
    assert attempts == [
        refute.RefuteAttempt(target="a", prover="search", outcome="refuted", key="k1", assignment="n := 0",
                             certificate="findings/k1.lean"),
        refute.RefuteAttempt(target="b", prover="search", outcome="no-finding"),
        refute.RefuteAttempt(target="c", prover="search", outcome="cut-off")]
    assert refute.verdicts(attempts, ["a", "b", "c", "d"]) == {
        "a": "refuted", "b": "clear", "c": "cut-off", "d": "not-attempted"}
