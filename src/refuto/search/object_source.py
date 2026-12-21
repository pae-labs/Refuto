"""Target-scoped access to catalog layers and the fixed Mathlib object list."""
from __future__ import annotations

import hashlib
from collections.abc import Iterable, Sequence
from itertools import islice
from pathlib import Path
from random import Random
from sys import maxsize
from tempfile import mkdtemp
from typing import Annotated, Protocol

from pydantic import BaseModel, ConfigDict, Field

from ..kernel import render
from ..kernel.choice import PROVE_HOLE, Choice
from ..kernel.lean import LeanInvocationError, LeanResult, reached
from ..kernel.targets import Signature, Target, TargetSet, references
from . import catalog
from .catalog import Assignment, Drawn

MAX_PAGE_SIZE: int = 64
# Some generators build a whole layer even when a caller only asks for its first object.
MAX_CATALOG_LAYER: int = 64
_CHECK: Path = Path(__file__).with_name("Objects.lean")
_MARKER: str = "refuto.objects\t"
type _Nonempty = Annotated[str, Field(min_length=1)]
type _Index = Annotated[int, Field(ge=0, strict=True)]
type _CatalogLayer = Annotated[int, Field(ge=0, le=MAX_CATALOG_LAYER, strict=True)]
type _Slots = tuple[tuple[int, Choice, str | None], ...]


class InvalidObjectSelection(ValueError):
    """A requested binder or key is invalid in this target and context."""


class ObjectQueryLimit(RuntimeError):
    """A catalog lookup exhausted the generator's work budget before answering."""


class ObjectValidationInterrupted(LeanInvocationError):
    """A time or resource limit stopped Lean before it validated the objects: no answer about them."""


class _Record(BaseModel):
    model_config = ConfigDict(extra="forbid", frozen=True)


class ObjectKey(_Record):
    """Reference to an object by binder name and canonical key. None names the fixed list."""

    binder: _Nonempty
    key: _Nonempty
    layer: _CatalogLayer | None = None


class ObjectQuery(_Record):
    """List a catalog layer or the fixed list, specialized at earlier selections."""

    binder: _Nonempty
    prior: tuple[ObjectKey, ...] = ()
    layer: _CatalogLayer | None = None
    offset: Annotated[int, Field(ge=0, le=maxsize - MAX_PAGE_SIZE - 1, strict=True)] = 0
    limit: Annotated[int, Field(ge=1, le=MAX_PAGE_SIZE, strict=True)] = MAX_PAGE_SIZE


class ListedObject(_Record):
    selection: ObjectKey
    label: str


class ObjectPage(_Record):
    binder_type: str  # Display text from the signature; compatibility is checked in Lean.
    items: tuple[ListedObject, ...]
    next_offset: _Index | None


class _Named(_Record):
    key: str
    label: str
    term: str
    required: str  # A declaration that must already be in the target environment.
    source: str

    def choice(self) -> Choice:
        return Choice(self.term, self.key)


_NAMED: tuple[_Named, ...] = (
    _Named(key="zoo:nat-discrete", label="Discrete topology on Nat",
           term="(⊥ : _root_.TopologicalSpace _root_.Nat)", required="TopologicalSpace.isOpen_top_iff",
           source="Mathlib/Topology/Order.lean: TopologicalSpace ℕ instance"),
    _Named(key="zoo:nat-indiscrete", label="Indiscrete topology on Nat",
           term="(⊤ : _root_.TopologicalSpace _root_.Nat)", required="TopologicalSpace.isOpen_top_iff",
           source="Mathlib/Topology/Order.lean: TopologicalSpace complete lattice"),
    _Named(key="zoo:sierpinski", label="Sierpiński topology on Prop",
           term="_root_.sierpinskiSpace", required="sierpinskiSpace",
           source="Mathlib/Topology/Order.lean: sierpinskiSpace"),
    _Named(key="zoo:nat-counter-uniformity", label="Counterexample uniformity on Nat",
           term="_root_.counterUniformity", required="counterUniformity",
           source="Counterexamples/DiscreteTopologyNonDiscreteUniformity.lean: counterUniformity"),
)
_NAMED_BY_KEY: dict[str, _Named] = {entry.key: entry for entry in _NAMED}


def named_objects_version() -> str:
    """Content hash of the fixed list, including order and provenance, separate from search identity."""
    content = "\n".join(entry.model_dump_json() for entry in _NAMED)
    return hashlib.sha256(content.encode()).hexdigest()


class _Runner(Protocol):
    def run(self, job: Path, text: str, overlay: Path | None = None, timeout: float = 900) -> LeanResult: ...


class ObjectSource:
    """Resolve host-owned objects for one target without touching the enumeration stream."""

    def __init__(self, targets: TargetSet, target: Target, signature: Signature, runner: _Runner, jobs: Path, *,
                 overlay: Path | None = None, timeout: float = 30, catalog_: catalog.Catalog = catalog.CATALOG) -> None:
        self.target = target
        self.signature = signature
        self._targets = targets
        self._runner = runner
        self._jobs = jobs
        self._overlay = overlay
        self._timeout = timeout
        self._catalog = catalog_

    def _index(self, name: str) -> int:
        found = [i for i, binder in enumerate(self.signature.binders) if binder.name == name]
        if len(found) != 1:
            raise InvalidObjectSelection(f"{'ambiguous' if found else 'unknown'} binder {name!r}")
        binder = self.signature.binders[found[0]]
        if not binder.nameable or binder.is_prop:
            raise InvalidObjectSelection(f"binder {name!r} does not take a selectable object")
        return found[0]

    def _require_dependencies(self, i: int, env: dict[int, Choice]) -> None:
        binder = self.signature.binders[i]
        # The signature is only an early check. Lean checks the actual specialized type.
        for j in set(binder.deps or ()) | set(references(binder.type_spec)):
            if j in env:
                continue
            dep = self.signature.binders[j]
            if dep.info == "inst":
                self._require_dependencies(j, env)
            else:
                raise InvalidObjectSelection(f"binder {binder.name!r} requires earlier binder {dep.name!r}")

    def _layer(self, i: int, env: dict[int, Choice], layer: int) -> Iterable[Choice]:
        ties = self._catalog.ties
        work = catalog._Work(ties.work, ties.memo, 0)
        binder = self.signature.binders[i]
        try:
            context = catalog._Context(self._catalog, env, work)
            gen = catalog.derive(binder.type_spec, context, None)
            if gen is None or (gen.largest is not None and layer > gen.largest):
                return
            for choice in gen.layer(layer):
                work.step()
                yield choice
        except catalog.Unproductive as exc:
            raise ObjectQueryLimit(f"catalog work limit reached for {binder.name!r} at layer {layer}") from exc

    def _slots(self, keys: Sequence[ObjectKey], *, before: int | None = None) -> _Slots:
        indexed: dict[int, ObjectKey] = {}
        for key in keys:
            i = self._index(key.binder)
            if i in indexed:
                raise InvalidObjectSelection(f"duplicate selection for binder {key.binder!r}")
            if before is not None and i >= before:
                raise InvalidObjectSelection(f"prior binder {key.binder!r} must precede the listed binder")
            indexed[i] = key
        env: dict[int, Choice] = {}
        slots: list[tuple[int, Choice, str | None]] = []
        for i, key in sorted(indexed.items()):
            self._require_dependencies(i, env)
            required = None
            choice: Choice | None
            if key.layer is None:
                entry = _NAMED_BY_KEY.get(key.key)
                if entry is None:
                    raise InvalidObjectSelection(f"unknown named-object key {key.key!r}")
                choice = entry.choice()
                required = entry.required
            else:
                choice = next((c for c in self._layer(i, env, key.layer) if c.key == key.key), None)
                if choice is None:
                    raise InvalidObjectSelection(f"unknown key {key.key!r} in layer {key.layer} for {key.binder!r}")
            env[i] = choice
            slots.append((i, choice, required))
        return tuple(slots)

    def _fit(self, candidates: Sequence[_Slots]) -> tuple[bool, ...]:
        active = [slots for slots in candidates if slots]
        if not active:
            return (True,) * len(candidates)
        extra = _CHECK.read_text()
        proved = ""
        if any(PROVE_HOLE in choice.term for slots in active for _, choice, _ in slots):
            extra = f"{render.STEP.read_text()}\n{extra}"
            proved, _ = render._proved(self._targets, 50000)
        text = render._head(self._targets, list(self.target.blocks), extra)
        opens = f"open {' '.join(self._targets.opens)} in\n" if self._targets.opens else ""
        commands: list[str] = []
        for slots in active:
            args: list[str] = []
            for i, choice, required in slots:
                guard = f" requiring {required}" if required is not None else ""
                term = choice.term.replace(PROVE_HOLE, proved)
                args.append(f"{i}{guard} => ({term})")
            commands.append(f"{opens}#refuto_check_objects {self.target.const} [{', '.join(args)}]\n")
        self._jobs.mkdir(parents=True, exist_ok=True)
        job = Path(mkdtemp(prefix="objects-", dir=self._jobs))
        result = self._runner.run(job, f"{text}{''.join(commands)}#refuto_objects_end\n", self._overlay, self._timeout)
        log = job / "lean.log"
        if not reached(result, f"{_MARKER}end\n", log):
            raise ObjectValidationInterrupted(
                f"object validation was stopped by a time or resource limit after {result.seconds:.0f} s")
        if result.returncode != 0:
            raise LeanInvocationError(f"object validation did not complete successfully; see {log}")
        reports = [line.removeprefix(_MARKER) for line in result.output.splitlines() if line.startswith(_MARKER)]
        if len(reports) != len(active) + 1 or reports[-1] != "end" or any(r not in ("true", "false") for r in reports[:-1]):
            raise LeanInvocationError(f"invalid object validation results; see {log}")
        outcomes = iter(reports[:-1])
        return tuple(not slots or next(outcomes) == "true" for slots in candidates)

    def _assignment(self, slots: _Slots) -> Assignment:
        return [(self.signature.binders[i], choice) for i, choice, _ in slots]

    def resolve(self, keys: Sequence[ObjectKey]) -> Assignment:
        """Resolve the selected binders in signature order; Lean validates the whole assignment."""
        slots = self._slots(keys)
        if not self._fit((slots,))[0]:
            raise InvalidObjectSelection("selected objects do not fit the target's binder types")
        return self._assignment(slots)

    def _prior(self, i: int, keys: Sequence[ObjectKey]) -> tuple[_Slots, dict[int, Choice]]:
        slots = self._slots(keys, before=i)
        env = {j: choice for j, choice, _ in slots}
        self._require_dependencies(i, env)
        return slots, env

    def _compatible(self, prior: _Slots, candidates: Sequence[_Slots]) -> tuple[bool, ...]:
        prior_ok, *matches = self._fit((prior, *candidates))
        if not prior_ok:
            raise InvalidObjectSelection("prior objects do not fit the target's binder types")
        return tuple(matches)

    def _named(self, i: int, prior: _Slots) -> tuple[tuple[_Named, _Slots], ...]:
        options = tuple((*prior, (i, entry.choice(), entry.required)) for entry in _NAMED)
        matches = self._compatible(prior, options)
        return tuple((entry, slots) for entry, slots, fits in zip(_NAMED, options, matches, strict=True) if fits)

    def list_objects(self, query: ObjectQuery) -> ObjectPage:
        """List at most `limit` typed objects. Follow `next_offset` until it is None."""
        i = self._index(query.binder)
        prior, env = self._prior(i, query.prior)
        end = query.offset + query.limit
        if query.layer is None:
            named = self._named(i, prior)
            items = tuple(ListedObject(selection=ObjectKey(binder=query.binder, key=e.key), label=e.label)
                          for e, _ in named[query.offset:end])
            more = len(named) > end
        else:
            choices = tuple(islice(self._layer(i, env, query.layer), query.offset, end + 1))
            page = choices[:query.limit]
            matches = self._compatible(prior, tuple((*prior, (i, c, None)) for c in page))
            items = tuple(ListedObject(selection=ObjectKey(binder=query.binder, key=c.key, layer=query.layer),
                                       label=c.key) for c, fits in zip(page, matches, strict=True) if fits)
            more = len(choices) > query.limit
        return ObjectPage(binder_type=self.signature.binders[i].type, items=items, next_offset=end if more else None)

    def draw_comparison(self, binder: str, prior: Sequence[ObjectKey], rng: Random) -> Drawn | None:
        """Uniformly draw a compatible fixed-list object, with prior objects and no enumeration layer."""
        i = self._index(binder)
        slots, _ = self._prior(i, prior)
        named = self._named(i, slots)
        return Drawn(self._assignment(rng.choice(named)[1]), None) if named else None
