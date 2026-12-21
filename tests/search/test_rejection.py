"""Lean confirms the hypotheses the search evaluates in Python (kernel.evaluate): false where it
says false, so that a rejected candidate is no counterexample, and true where it says true."""
import random
from collections.abc import Iterator
from itertools import islice
from pathlib import Path

import pytest

from conftest import mathlib_project

from refuto.kernel import evaluate
from refuto.kernel.choice import PROVE, PROVE_HOLE
from refuto.kernel.lean import Lean
from refuto.kernel.targets import Signature, oracle
from refuto.search import catalog, loop
from refuto.search.catalog import CATALOG, Assignment

FIXTURES = Path(__file__).resolve().parents[1] / "fixtures"
# `Nat.card` of a finite type is its `Fintype.card`, which `decide` computes for the pool's types.
PROVED: str = ('first | decide | (norm_num; done) | (simp; done) | (simp only [Nat.card_eq_fintype_card]; decide)'
               ' | fail "refuto: not confirmed"')


def _sample(sig: Signature) -> list[Assignment]:
    """The first enumerated assignments, and some of the random arm's above them."""
    out: list[Assignment] = []
    streams: tuple[Iterator[catalog.Drawn | None], ...] = (
        islice(catalog.enumerate_assignments(sig, random.Random(0), CATALOG), 60),
        islice(catalog.explore(sig, random.Random(1), CATALOG, lambda: 6), 40))
    for stream in streams:
        try:  # a stream the generators give up on (a filter that leaves nothing) ends there
            out += [d.assignment for d in stream if d is not None]
        except catalog.Unproductive:
            continue
    return out


def _statement(const: str, assignment: Assignment) -> str:
    """The statement at the assignment's objects: its hypotheses implying `False`. A proof field is
    `sorry`: what a hypothesis says of an object does not depend on the proof inside it."""
    args = "".join(f" ({b.name} := {c.term.replace(PROVE_HOLE, 'sorry')})" for b, c in assignment if c is not PROVE)
    return f"type_of% ({const}{args})"


@pytest.mark.lean
def test_every_hypothesis_the_evaluator_decides_lean_decides_the_same_way(tmp_path: Path) -> None:
    ts = oracle(FIXTURES / "Evaluated.lean")
    lean = Lean(mathlib_project(), tmp_path / "cache")
    sigs = loop.signatures(ts, lean, tmp_path)
    theorems: list[str] = []
    rejected = held = 0
    for target in ts.targets:
        sig = sigs[target.const]
        hypotheses = [b for b in sig.binders if b.is_prop]
        # Every hypothesis of the fixture is in the evaluator's language.
        assert hypotheses and all(b.formula is not None and b.formula.kind != "opaque" for b in hypotheses), target.id
        names = " ".join(b.name for b in hypotheses)
        for k, assignment in enumerate(_sample(sig)):
            env = evaluate.objects(sig, assignment)
            truths = [evaluate.truth_of(b.formula, env, CATALOG.cardinality) for b in hypotheses if b.formula]
            name = f"Refuto.Fuzz.Evaluated.check_{target.id.split('/')[1]}_{k}"
            false = evaluate.false_hypothesis(sig, env, CATALOG.cardinality)
            if false is not None:
                rejected += 1
                theorems.append(f"theorem {name} : {_statement(target.const, assignment)} := by\n"
                                f"  intro {names}\n  revert {false}\n  {PROVED}\n")
            elif all(t is True for t in truths):
                held += 1
                theorems.append(f"theorem {name} : ¬ {_statement(target.const, assignment)} := by\n"
                                f"  intro f\n  apply f <;> {PROVED}\n")
    assert rejected > 100 and held > 100, (rejected, held)
    text = ("import Mathlib\n\n" + ts.blocks[ts.targets[0].block] + "\n" + "".join(theorems)
            + "#eval IO.println \"refuto.evaluated\\tend\"\n")
    out = lean.run(tmp_path / "job", text, timeout=1800).output
    errors = [line for line in out.splitlines() if ": error" in line]
    assert "refuto.evaluated\tend" in out and not errors, "\n".join(errors[:20])
