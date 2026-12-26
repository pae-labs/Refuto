"""Whether a certificate is the candidate of the assignment a search recorded for it.

A finding records its assignment as binder names and catalog keys. The kernel check of a certificate
(`loop.verify_certificate`) shows that the claim is false, not that it is false at the recorded objects. Here the
candidate is rendered again from the claim's signature and the recorded keys, and the certificate must be that text:

  * the object of a key is looked up in the generators the search draws from (search.catalog), a bounded number of
    objects per binder. A key stands for one term, so any generator that lists it gives the search's object;
  * the budget of a step and the stronger close steps are read off the certificate: they say how long Lean may search,
    not what it proves.

An object the bounded lookup does not reach (a large composite one that the random arm drew) leaves its place in the
text open. Everything else must still be the rendered candidate, and that place must hold one closed argument, so the
certificate does specialize the claim at that binder; only that the term is the one its key names is unchecked."""
from __future__ import annotations

from collections.abc import Iterator, Mapping, Sequence
from itertools import islice
from typing import Literal

from ..kernel import render
from ..kernel.choice import PROVE, Choice
from ..kernel.targets import Signature, Target, TargetSet
from . import catalog

# rebuilt: the certificate is the candidate rendered from the recorded assignment;
# object-not-rebuilt: it is, but for the term of an object the lookup did not reach;
# other-version: the search ran with another renderer or catalog, whose candidates this version cannot render.
type AssignmentCheck = Literal["rebuilt", "object-not-rebuilt", "other-version"]

LOOKUP_WORK: int = 200_000  # objects listed per binder and pass
MAX_PLACEMENTS: int = 64  # ways to read repeated binder names that are tried
# Stands in a term for an object that was not found. Not Lean syntax, as `choice.PROVE_HOLE`.
_OPEN: str = "⦃?⦄"
_FIRST_STEP: str = "\n    | fuzz_step "
_BUDGET: tuple[str, str] = ("set_option maxHeartbeats ", " in")
_BRACKETS: dict[str, str] = {"(": ")", "[": "]", "{": "}", "⟨": "⟩"}


def _step_budget(text: str) -> int | None:
    """The heartbeats of the first close step of a candidate's text."""
    number = text.partition(_FIRST_STEP)[2].partition(" ")[0]
    return int(number) if number.isascii() and number.isdecimal() and len(number) < 19 else None


def _placements(sig: Signature, names: Sequence[str], start: int = 0) -> Iterator[tuple[int, ...]]:
    """The positions the recorded names can have in the signature, in order: several where a name repeats."""
    if not names:
        yield ()
        return
    for i in range(start, len(sig.binders)):
        if sig.binders[i].name == names[0]:
            for rest in _placements(sig, names[1:], i + 1):
                yield (i, *rest)


def _find(generator: catalog.Generator | None, key: str, work: catalog._Work, sample: int | None) -> Choice | None:
    """The object of `key`, smallest sizes first, among the first `sample` of each layer (None: all of them)."""
    work.spent = 0
    size = 0
    try:
        while generator is not None and (generator.largest is None or size <= generator.largest):
            work.step()
            for choice in islice(generator.layer(size), sample):
                work.step()
                if choice.key == key:
                    return choice
            size += 1
    except catalog.Unproductive:
        pass
    return None


def _objects(sig: Signature, keys: Mapping[int, str]) -> dict[int, Choice] | None:
    """The object of each recorded key by binder position, `_OPEN` for one not found; None if a key cannot be its
    binder's: a hypothesis goes to the prove chain, and nothing else does."""
    if any(sig.binders[i].is_prop != (key == PROVE.key) for i, key in keys.items()):
        return None
    known = catalog.CATALOG
    work = catalog._Work(LOOKUP_WORK, known.ties.memo, 0)
    plan = catalog._plan(sig, known)
    drawn = catalog._generators(sig, known, work, plan, None)
    env: dict[int, Choice] = {}
    objects: dict[int, Choice] = {}
    for i in dict.fromkeys([*plan.order, *sorted(keys)]):
        if i not in keys:
            continue
        if sig.binders[i].is_prop:
            objects[i] = PROVE
            continue
        try:
            # A planned or guided candidate may hold an object that the binder's own rules leave out.
            generators = (drawn(i, env), catalog.derive(sig.binders[i].type_spec, catalog._Context(known, dict(env), work),
                                                        None))
        except catalog.Unproductive:
            generators = (None, None)
        # The random arm draws from the first `sample` objects of a layer, at any size; an enumeration lists whole
        # layers, at small sizes.
        found = next((choice for sample in (known.exploration.sample, None) for generator in generators
                      if (choice := _find(generator, keys[i], work, sample)) is not None), None)
        if found is not None:
            env[i] = found
        objects[i] = found if found is not None else Choice(_OPEN, keys[i])
    return objects


def _argument_end(text: str, start: int, proved: str) -> int | None:
    """Where the argument at `start` ends: at the bracket that closes the one it stands in. None if it is not one
    closed term on one line. The prove chain, which only names tactics, is skipped; no object has a comment, a
    string or a quoted bracket, which could hide a bracket from this count."""
    closing: list[str] = []
    i = start
    while i < len(text):
        if text.startswith(proved, i):
            i += len(proved)
            continue
        c = text[i]
        if c in '\n"«' or text.startswith(("--", "/-"), i):
            return None
        if c == "'" and text[i + 1:i + 2] in {*_BRACKETS, *_BRACKETS.values()}:
            return None
        if c in _BRACKETS:
            closing.append(_BRACKETS[c])
        elif c in _BRACKETS.values():
            if not closing:
                return i if i > start else None
            if closing.pop() != c:
                return None
        i += 1
    return None


def _matches(text: str, rendered: str, proved: str) -> bool:
    """Whether `text` is `rendered` with one closed argument at each `_OPEN`. An open object may hold proofs of its
    own, which add to the theorem's total budget, so with one the total is any number."""
    first, *rest = rendered.split(_OPEN)
    if not rest:
        return text == rendered
    prefix, suffix = _BUDGET
    budget, _, body = text.partition("\n")
    _, _, first = first.partition("\n")
    number = budget.removeprefix(prefix).removesuffix(suffix)
    if budget != f"{prefix}{number}{suffix}" or not (number.isascii() and number.isdecimal()):
        return False
    if not body.startswith(first):
        return False
    at = len(first)
    for piece in rest:
        end = _argument_end(body, at, proved)
        if end is None or not body.startswith(piece, end):
            return False
        at = end + len(piece)
    return at == len(body)


def check(ts: TargetSet, target: Target, sig: Signature, assignment: Sequence[tuple[str, str]], key: str,
          text: str) -> AssignmentCheck | None:
    """How far the candidate `text` (`render.candidate_text`) is the one of the recorded `assignment`; None if it is
    not. Never `other-version`: only the caller knows which version searched."""
    heartbeats = _step_budget(text)
    if heartbeats is None:
        return None
    proved, _ = render._proved(ts, heartbeats)
    best: AssignmentCheck | None = None
    for positions in islice(_placements(sig, [name for name, _ in assignment]), MAX_PLACEMENTS):
        objects = _objects(sig, {i: recorded for i, (_, recorded) in zip(positions, assignment, strict=True)})
        if objects is None:
            continue
        chosen = [(sig.binders[i], objects[i]) for i in positions]
        if any(_matches(text, render.render_candidate(ts, target, sig, chosen, key, heartbeats, strong), proved)
               for strong in (False, True)):
            if all(choice.term != _OPEN for choice in objects.values()):
                return "rebuilt"
            best = "object-not-rebuilt"
    return best
