from itertools import islice
from pathlib import Path
from random import Random
from typing import Literal

import pytest

from conftest import mathlib_project
from pydantic import ValidationError

from refuto.kernel.lean import Lean, LeanInvocationError, LeanResult, LocalLean
from refuto.kernel.targets import (
    Binder, BinderType, BoundSize, FinType, FixedType, Signature, SortType, Target, TargetSet, UnknownType,
)
from refuto.search.catalog import CATALOG, Catalog, assignments
from refuto.search.loop import State
from refuto.search.object_source import (
    MAX_CATALOG_LAYER, MAX_PAGE_SIZE, InvalidObjectSelection, ObjectKey, ObjectQuery, ObjectQueryLimit, ObjectSource,
    ObjectValidationInterrupted,
)


class StoppedRunner:
    def run(self, job: Path, text: str, overlay: Path | None = None, timeout: float = 900) -> LeanResult:
        return LeanResult("", 124, timeout)


class FailedRunner:
    def run(self, job: Path, text: str, overlay: Path | None = None, timeout: float = 900) -> LeanResult:
        return LeanResult("refuto.objects\tend\n", 1, 0.1)


def binder(name: str, display: str, spec: BinderType, *deps: int,
           info: Literal["explicit", "inst"] = "explicit") -> Binder:
    return Binder(name=name, info=info, is_prop=False, type=display, type_spec=spec, deps=deps)


@pytest.fixture(scope="module")
def lean(tmp_path_factory: pytest.TempPathFactory) -> Lean:
    return Lean(mathlib_project(), tmp_path_factory.mktemp("objects-cache"))


def source(lean: Lean | LocalLean | StoppedRunner | FailedRunner, tmp_path: Path, declaration: str, *binders: Binder,
           imports: tuple[str, ...] = (), catalog_: Catalog = CATALOG) -> ObjectSource:
    target = Target("objects", "RefutoObjectFixture", "objects")
    targets = TargetSet("objects", "openai-math", list(imports), {"objects": declaration}, [target])
    return ObjectSource(targets, target, Signature(universes=0, binders=binders), lean, tmp_path, catalog_=catalog_)


def test_object_queries_reject_unbounded_pages_and_raw_term_field() -> None:
    with pytest.raises(ValidationError):
        ObjectQuery(binder="x", limit=MAX_PAGE_SIZE + 1)
    with pytest.raises(ValidationError):
        ObjectKey.model_validate({"binder": "x", "key": "opaque", "term": "(0 : Nat)"})
    parsed = ObjectQuery.model_validate({"binder": "y", "prior": [{"binder": "x", "key": "0:ℕ", "layer": 0}]})
    assert parsed.prior == (ObjectKey(binder="x", key="0:ℕ", layer=0),)


def test_catalog_layer_limits_apply_before_listing_or_resolving() -> None:
    assert ObjectQuery(binder="z", layer=MAX_CATALOG_LAYER).layer == MAX_CATALOG_LAYER
    assert ObjectKey(binder="z", key="opaque", layer=MAX_CATALOG_LAYER).layer == MAX_CATALOG_LAYER
    with pytest.raises(ValidationError):
        ObjectQuery(binder="z", layer=MAX_CATALOG_LAYER + 1, limit=1)
    with pytest.raises(ValidationError):
        ObjectKey(binder="z", key="opaque", layer=MAX_CATALOG_LAYER + 1)


def test_listing_and_lookup_report_generator_work_exhaustion(tmp_path: Path) -> None:
    catalog = CATALOG.model_copy(update={"ties": CATALOG.ties.model_copy(update={"work": 1})})
    objects = source(StoppedRunner(), tmp_path, "def RefutoObjectFixture (q : Rat) : Prop := True",
                     binder("q", "Rat", FixedType(name="Rat")), catalog_=catalog)
    with pytest.raises(ObjectQueryLimit):
        objects.list_objects(ObjectQuery(binder="q", layer=3, limit=1))
    with pytest.raises(ObjectQueryLimit):
        objects.resolve((ObjectKey(binder="q", layer=3, key="1/2:ℚ"),))


@pytest.mark.lean
def test_named_objects_follow_dependent_types_and_comparison_has_no_coverage(lean: Lean, tmp_path: Path) -> None:
    nat = next(i for i, member in enumerate(CATALOG.pool) if member.term == "ℕ")
    boolean = next(i for i, member in enumerate(CATALOG.pool) if member.term == "Bool")
    objects = source(lean, tmp_path,
                     "def RefutoObjectFixture (α : Type) (space : TopologicalSpace α) : Prop := True",
                     binder("α", "Type", SortType(is_prop=False, fits=(nat, boolean))),
                     binder("space", "TopologicalSpace α", UnknownType(), 0), imports=("Mathlib.Topology.Order",))
    alpha = ObjectKey(binder="α", key="ℕ", layer=CATALOG.type_choice(CATALOG.pool[nat]).size)
    wrong_alpha = ObjectKey(binder="α", key="Bool", layer=CATALOG.type_choice(CATALOG.pool[boolean]).size)
    discrete = ObjectKey(binder="space", key="zoo:nat-discrete")

    before = list(islice(assignments(objects.signature, Random(7)), 5))
    first = objects.list_objects(ObjectQuery(binder="space", prior=(alpha,), limit=1))
    assert first.items[0].selection == discrete
    assert first.items[0].label == "Discrete topology on Nat"
    assert first.next_offset == 1
    second_query = ObjectQuery(binder="space", prior=(alpha,), offset=1, limit=1)
    second = objects.list_objects(second_query)
    assert second == objects.list_objects(second_query)
    assert second.items[0].selection.key == "zoo:nat-indiscrete"
    assert second.next_offset is None
    assert not objects.list_objects(ObjectQuery(binder="space", prior=(wrong_alpha,))).items

    resolved = objects.resolve((discrete, alpha))
    assert [(b.name, c.key) for b, c in resolved] == [("α", "ℕ"), ("space", "zoo:nat-discrete")]
    assert resolved[0][0] is objects.signature.binders[0]
    with pytest.raises(InvalidObjectSelection):
        objects.resolve((discrete,))
    with pytest.raises(InvalidObjectSelection):
        objects.resolve((discrete, wrong_alpha))
    with pytest.raises(InvalidObjectSelection):
        objects.resolve((alpha, ObjectKey(binder="space", key="(⊥ : TopologicalSpace Nat)")))

    drawn = objects.draw_comparison("space", (alpha,), Random(1))
    assert drawn is not None and drawn.layer is None
    assert drawn.assignment[-1][1].key in {"zoo:nat-discrete", "zoo:nat-indiscrete"}
    state = State(objects.target, objects.signature)
    state.take(drawn)
    assert not state.drawn and state.checked_through() is None
    assert list(islice(assignments(objects.signature, Random(7)), 5)) == before


@pytest.mark.lean
def test_catalog_layers_validate_actual_dependent_type_in_lean(lean: Lean, tmp_path: Path) -> None:
    objects = source(lean, tmp_path,
                     "def RefutoObjectFixture (n : Nat) (x : Fin (if n = 3 then 3 else 1)) : Prop := True",
                     binder("n", "Nat", FixedType(name="Nat")),
                     binder("x", "Fin (if n = 3 then 3 else 1)", FinType(size=BoundSize(index=0)), 0),
                     imports=("Mathlib.Data.Nat.Notation",))
    n = ObjectKey(binder="n", key="3:ℕ", layer=3)
    zero, one = [ObjectKey(binder="x", key=f"{i}:Fin 3", layer=i) for i in range(2)]
    smaller = ObjectKey(binder="n", key="2:ℕ", layer=2)
    wrong = ObjectKey(binder="x", key="1:Fin 2", layer=1)
    assert objects.list_objects(ObjectQuery(binder="x", prior=(n,), layer=0)).items[0].selection == zero
    assert objects.resolve((one, n))[-1][1].key == one.key
    assert not objects.list_objects(ObjectQuery(binder="x", prior=(smaller,), layer=1)).items
    with pytest.raises(InvalidObjectSelection):
        objects.resolve((smaller, wrong))
    with pytest.raises(InvalidObjectSelection):
        objects.list_objects(ObjectQuery(binder="x", prior=(n.model_copy(update={"key": "-1"}),), layer=0))


@pytest.mark.lean
def test_explicitly_named_instance_can_take_a_named_object(lean: Lean, tmp_path: Path) -> None:
    objects = source(lean, tmp_path,
                     "def RefutoObjectFixture [space : TopologicalSpace Nat] : Prop := True",
                     binder("space", "TopologicalSpace Nat", UnknownType(), info="inst"),
                     imports=("Mathlib.Topology.Order",))
    assert objects.resolve((ObjectKey(binder="space", key="zoo:nat-discrete"),))[0][1].key == "zoo:nat-discrete"


@pytest.mark.lean
def test_catalog_pages_follow_the_generator_layer_order(lean: Lean, tmp_path: Path) -> None:
    objects = source(lean, tmp_path, "def RefutoObjectFixture (q : Rat) : Prop := True",
                     binder("q", "Rat", FixedType(name="Rat")), imports=("Mathlib.Data.Rat.Init",))
    first = objects.list_objects(ObjectQuery(binder="q", layer=3, limit=1))
    assert [item.selection.key for item in first.items] == ["2:ℚ"]
    assert first.next_offset == 1
    second = objects.list_objects(ObjectQuery(binder="q", layer=3, offset=first.next_offset, limit=1))
    assert [item.selection.key for item in second.items] == ["1/2:ℚ"]
    assert second.next_offset is None


def test_ambiguous_binder_cannot_be_selected(tmp_path: Path) -> None:
    x = binder("x", "Nat", FixedType(name="Nat"))
    objects = source(LocalLean(tmp_path / "unused"), tmp_path, "def RefutoObjectFixture (x x : Nat) : Prop := True", x, x)
    with pytest.raises(InvalidObjectSelection, match="ambiguous"):
        objects.list_objects(ObjectQuery(binder="x", layer=0))
    with pytest.raises(InvalidObjectSelection, match="ambiguous"):
        objects.resolve((ObjectKey(binder="x", layer=0, key="0:ℕ"),))


def test_stopped_lean_is_not_an_invalid_selection(tmp_path: Path) -> None:
    objects = source(StoppedRunner(), tmp_path, "def RefutoObjectFixture (n : Nat) : Prop := True",
                     binder("n", "Nat", FixedType(name="Nat")))
    with pytest.raises(ObjectValidationInterrupted, match="stopped by a time or resource limit"):
        objects.resolve((ObjectKey(binder="n", key="0:ℕ", layer=0),))
    with pytest.raises(ObjectValidationInterrupted):
        objects.list_objects(ObjectQuery(binder="n", layer=0))


def test_a_lean_error_in_validation_is_not_an_interruption(tmp_path: Path) -> None:
    objects = source(FailedRunner(), tmp_path, "def RefutoObjectFixture (n : Nat) : Prop := True",
                     binder("n", "Nat", FixedType(name="Nat")))
    with pytest.raises(LeanInvocationError, match="did not complete") as failure:
        objects.resolve((ObjectKey(binder="n", key="0:ℕ", layer=0),))
    assert not isinstance(failure.value, ObjectValidationInterrupted)
