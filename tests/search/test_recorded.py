"""Whether a certificate's text is the candidate of a recorded assignment (search.recorded), without Lean."""
import random

import pytest

from refuto.kernel import render
from refuto.kernel.choice import PROVE, Choice
from refuto.kernel.targets import Binder, FixedType, Signature, Target, TargetSet, UnknownType
from refuto.search import catalog, recorded
from refuto.search.loop import DEFAULT_HEARTBEATS

KEY: str = "ab" * 32
TARGET: Target = Target("T/c", "T.c", "b")
TS: TargetSet = TargetSet("T", "minimal", [], {"b": "theorem T.c : True := sorry\n"}, [TARGET])


def _nat(name: str) -> Binder:
    return Binder(name=name, info="explicit", is_prop=False, type="ℕ", type_spec=FixedType(name="Nat"))


def _hypothesis(name: str) -> Binder:
    return Binder(name=name, info="explicit", is_prop=True, type="p", type_spec=UnknownType())


def _text(sig: Signature, objects: list[Choice], *, strong: bool = False,
          heartbeats: int = DEFAULT_HEARTBEATS) -> str:
    return render.render_candidate(TS, TARGET, sig, list(zip(sig.binders, objects, strict=True)), KEY, heartbeats,
                                   strong)


def _check(sig: Signature, keys: list[str], text: str) -> recorded.AssignmentCheck | None:
    names = [binder.name for binder in sig.binders]
    return recorded.check(TS, TARGET, sig, list(zip(names, keys, strict=True)), KEY, text)


@pytest.mark.parametrize("strong", [False, True])
def test_every_early_candidate_is_rebuilt_from_its_keys(strong: bool) -> None:
    sig = Signature(universes=0, binders=(_nat("n"), _hypothesis("h"), _nat("n")))
    drawn = [d.assignment for d, _ in zip(catalog.assignments(sig, random.Random(0)), range(40))]
    assert len(drawn) == 40
    for assignment in drawn:
        text = render.render_candidate(TS, TARGET, sig, assignment, KEY, 777, strong)
        assert recorded.check(TS, TARGET, sig, [(b.name, c.key) for b, c in assignment], KEY, text) == "rebuilt"


def test_another_object_or_proof_is_not_the_recorded_candidate() -> None:
    sig = Signature(universes=0, binders=(_nat("n"), _hypothesis("h")))
    three, four = Choice("(3 : ℕ)", "3:ℕ"), Choice("(4 : ℕ)", "4:ℕ")
    text = _text(sig, [three, PROVE])
    assert _check(sig, ["3:ℕ", PROVE.key], text) == "rebuilt"
    assert _check(sig, ["3:ℕ", PROVE.key], _text(sig, [four, PROVE])) is None
    assert _check(sig, ["3:ℕ", "4:ℕ"], text) is None  # a hypothesis has no object
    assert _check(sig, [PROVE.key, PROVE.key], text) is None
    assert _check(sig, ["3:ℕ", PROVE.key], text.replace("  revert hc\n", "  clear hc\n")) is None
    assert _check(sig, ["3:ℕ", PROVE.key], f"{text}\ntheorem extra : True := trivial\n") is None


def test_an_object_that_is_not_found_leaves_only_its_argument_open() -> None:
    sig = Signature(universes=0, binders=(_nat("n"), _nat("m")))
    three, unknown = Choice("(3 : ℕ)", "3:ℕ"), Choice("(f (1, [2]) : ℕ)", "f:ℕ")
    text = _text(sig, [three, unknown])
    assert _check(sig, ["3:ℕ", "f:ℕ"], text) == "object-not-rebuilt"
    # The known object is still compared, and so is the text around the open one.
    assert _check(sig, ["2:ℕ", "f:ℕ"], text) is None
    assert _check(sig, ["3:ℕ", "f:ℕ"], text.replace("  revert hc\n", "  clear hc\n")) is None
    # What stands in the open place cannot end the argument, or hide its end.
    for term in ("0)) (h", "0 /- ( -/", "0 -- (", "0\n  )", '"(" ++ 0', "'(' 0", ""):
        assert _check(sig, ["3:ℕ", "f:ℕ"], _text(sig, [three, Choice(term, "f:ℕ")])) is None, term
