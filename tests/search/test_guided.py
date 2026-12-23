"""Steering a search with the guard of an edit."""
from itertools import islice
from random import Random

import pytest

from refuto.kernel import targets
from refuto.release.edits import Guard, GuardChoice
from refuto.search import catalog, guided


def _nat(name: str) -> targets.Binder:
    return targets.Binder(name=name, info='explicit', is_prop=False, type='ℕ', type_spec=targets.FixedType(name='Nat'))


def test_steering_leaves_a_binder_that_a_later_type_depends_on() -> None:
    graph = targets.Binder(name='G', info='explicit', is_prop=False, type='SimpleGraph (Fin r)',
                           type_spec=targets.GraphType(vertex=targets.FinType(size=targets.BoundSize(index=0))))
    sig = targets.Signature(universes=0, binders=(_nat('r'), graph))
    assert guided.referenced(sig) == {0}
    steering = Random("graybox-steering:0")
    plain = [d.assignment for d in islice(catalog.assignments(sig, Random(0)), 8)]
    assert plain == [guided.steer(sig, a, steering, rank=4) for a in plain]


def test_steering_changes_only_the_guard_and_keeps_exploration() -> None:
    size = targets.Binder(name='n', info='explicit', is_prop=False, type='ℕ',
                          type_spec=targets.FixedType(name='Nat'))
    rank = size.model_copy(update={'name': 'r'})
    graph = targets.Binder(name='G', info='explicit', is_prop=False, type='SimpleGraph (Fin n)',
                           type_spec=targets.GraphType(vertex=targets.FinType(size=targets.BoundSize(index=0))))
    sig = targets.Signature(universes=0, binders=(size, rank, graph))
    baseline = [d.assignment for d in islice(catalog.assignments(sig, Random(0)), 60)]
    steering = Random("graybox-steering:0")
    drawn = [d for d in islice(guided.steered(sig, catalog.assignments(sig, Random(0)), steering, rank=4), 60)]
    assert all(d.layer is None for d in drawn)  # steered candidates are not in order of size
    assert [(a[0], a[2:]) for a in baseline] == [(d.assignment[0], d.assignment[2:]) for d in drawn]
    base_hits = sum(a[1][1].value == 4 for a in baseline)
    guided_hits = sum(d.assignment[1][1].value == 4 for d in drawn)
    assert base_hits < guided_hits < len(drawn)


def test_the_guided_strategy_steers_the_guard_parameter() -> None:
    sig = targets.Signature(universes=0, binders=(_nat('k'), _nat('r')))
    policy = guided.guided(Guard(declaration="D", parameter="k", value=7, replacement="reject"), seed=0)
    drawn = list(islice(policy(sig, Random(0)), 40))
    plain = list(islice(catalog.assignments(sig, Random(0)), 40))
    assert 20 < sum(d.assignment[0][1].value == 7 for d in drawn) < 40
    assert [d.assignment[1] for d in drawn] == [d.assignment[1] for d in plain]
    assert all(d.layer is None for d in drawn)


def test_the_guided_strategy_refuses_a_guard_without_a_nat_value() -> None:
    guard = Guard(declaration="D", parameter="b", value=None, replacement="reject",
                  choice=GuardChoice(domain="Int", slot="neg-one", term="-1", key="-1:ℤ", number=(-1, 1)))
    with pytest.raises(ValueError, match="D: the guided arm steers Nat guards only"):
        guided.guided(guard, seed=0)
