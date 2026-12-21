"""Step 2's prove goals: a claim no arm refuted, to prove as it stands."""
from pathlib import Path

import pytest

from conftest import fixture_project

from refuto.checks import definitions
from refuto.kernel.lean import Lean
from refuto.kernel.proof import ProofChecker, ProofPatch
from refuto.kernel.targets import Signature, Target, TargetSet
from refuto.search import loop
from refuto.search.agent import stage

BLOCK: str = """
namespace R
def two : Nat := 2
theorem agrees : two = 2 := sorry
theorem sibling : two = 2 ∧ True := sorry
theorem wrong : two = 3 := sorry
theorem poly : ∀ (α : Type u) (a b : α), a = b → b = a := sorry
end R
"""


def _claims(*names: str) -> TargetSet:
    return TargetSet("R", "openai-math", [], {"R": BLOCK}, [Target(f"R/{name}", f"R.{name}", "R") for name in names])


def test_the_goals_are_the_claims_not_refuted_that_have_a_signature(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    signed: list[list[str]] = []

    def signatures(ts: TargetSet, _lean: object, out: Path, overlay: Path | None) -> dict[str, Signature]:
        assert out.is_dir() and overlay == tmp_path / "overlay"
        signed.append([t.id for t in ts.targets])
        return {"R.agrees": Signature(universes=0, binders=()), "R.poly": Signature(universes=2, binders=())}

    monkeypatch.setattr(loop, "signatures", signatures)
    ts = _claims("agrees", "wrong", "sibling", "poly")
    goals = definitions.prove_goals(ts, object(), tmp_path / "prove", {"R/wrong"},  # type: ignore[arg-type]
                                    overlay=tmp_path / "overlay", forbidden_modules=("Solution",))
    assert signed == [["R/agrees", "R/sibling", "R/poly"]] and len(ts.targets) == 4
    assert [(g.id, g.kind, g.expected, g.forbidden_modules, g.designated_evidence) for g in goals] == [
        ("R/agrees", "prove", "type_of% @R.agrees", ("Solution",), None),
        ("R/poly", "prove", "type_of% @R.poly.{refuto_u0, refuto_u1}", ("Solution",), None)]
    assert goals[1].preamble.endswith("universe refuto_u0 refuto_u1\n") and "universe" not in goals[0].preamble
    assert definitions.prove_goals(_claims("wrong"), object(), tmp_path / "none", {"R/wrong"}) == []  # type: ignore[arg-type]
    assert len(signed) == 1 and not (tmp_path / "none").exists()


@pytest.mark.lean
def test_a_claim_is_proved_by_a_real_proof_and_not_by_citing_a_sorry(tmp_path: Path) -> None:
    upstream = fixture_project(tmp_path)
    lean = Lean(upstream, tmp_path / "cache")
    goals = {g.id: g for g in definitions.prove_goals(_claims("agrees", "sibling", "wrong", "poly"), lean,
                                                      tmp_path / "prove", {"R/wrong"})}
    assert list(goals) == ["R/agrees", "R/sibling", "R/poly"]
    texts = stage.goal_statements(list(goals.values()), lean, tmp_path / "texts")
    assert texts["R/agrees"].statement == "R.two = 2"
    assert texts["R/poly"].statement == "∀ (α : Type refuto_u0) (a b : α), a = b → b = a"
    for n, (claim, tactics, status) in enumerate([
        ("R/agrees", "rfl", "proved"),
        ("R/agrees", "exact R.agrees", "rejected"),
        ("R/agrees", "exact R.sibling.1", "rejected"),
        ("R/agrees", "exact absurd R.wrong (by decide)", "rejected"),
        ("R/poly", "intro α a b h\nexact h.symm", "proved"),
        ("R/poly", "exact R.poly", "rejected"),
    ]):
        goal = goals[claim]
        checker = ProofChecker(goal.job(), upstream, tmp_path / "views")
        result = checker.check(goal.request(ProofPatch(tactics=tactics)), tmp_path / f"check-{n}")
        assert result.status == status, (tactics, result.detail)
        assert "sorryAx" in result.detail if status == "rejected" else result.artifact is not None
        if result.artifact is not None:
            fresh = ProofChecker(goal.job(), upstream, tmp_path / f"fresh-{n}")
            assert fresh.replay(result.artifact, tmp_path / f"replay-{n}").status == "proved"
