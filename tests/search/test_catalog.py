import random
from collections import Counter
from pathlib import Path
from itertools import islice
from typing import Literal

import pytest

from conftest import mathlib_project

from refuto.kernel.choice import PROVE, PROVE_HOLE, Choice
from refuto.search import catalog
from refuto.search.catalog import CATALOG, Generator, assignments, derive, first_assignment
from refuto.kernel.targets import (
    ArrowType, Binder, BinderInfo, BinderType, BoundSize, BoundType, ClassType, Constructor, ConstructorField,
    FinsetType, FinType, FixedType, GraphType, InductiveParam, InductiveType, LiteralSize, PolynomialType, SelfType,
    SetType, Signature, LitTerm, OpaqueTerm, Operation, OpTerm, RelFormula, Solves, SortType, TermSpec, UnknownType,
    VarTerm, ZModType,
)


def sig(*binders: tuple[str, BinderInfo, bool, str, BinderType]) -> Signature:
    return Signature(universes=0, binders=tuple(
        Binder(name=name, info=info, is_prop=is_prop, type=display, type_spec=type_spec)
        for name, info, is_prop, display, type_spec in binders
    ))


def generator(spec: BinderType, env: dict[int, Choice] | None = None) -> Generator | None:
    return derive(spec, catalog._Context(CATALOG, env or {}, catalog._Work(10 ** 6, 100, 0)), None)


def everything(g: Generator | None) -> list[Choice]:
    assert g is not None and g.largest is not None
    return list(g.upto(g.largest))


def keys(s: Signature, n: int, seed: int = 0) -> list[list[str]]:
    return [[c.key for _, c in d.assignment] for d in islice(assignments(s, random.Random(seed)), n)]


NAT, PROP = FixedType(name="Nat"), SortType(is_prop=True)


def fin(n: int) -> FinType:
    return FinType(size=LiteralSize(value=n))


def member(term: str) -> int:
    return next(i for i, m in enumerate(CATALOG.pool) if m.term == term)


def fitting(*terms: str) -> SortType:
    """A type variable that Lean's instance search found these pool members to fit."""
    return SortType(is_prop=False, fits=tuple(member(t) for t in terms))


def test_a_type_variable_is_passed_the_members_that_fit_it() -> None:
    terms = {c.term for c in everything(generator(fitting("Equiv.Perm (Fin 3)", "DihedralGroup 3")))}
    assert terms == {"Equiv.Perm (Fin 3)", "DihedralGroup 3"}
    # Read without a pool (as the shape pass reads readings), every member may be passed.
    assert len(everything(generator(SortType(is_prop=False)))) == len(CATALOG.pool)
    assert generator(SortType(is_prop=False, fits=())) is None  # no member fits: no generator


def test_the_pool_has_no_class_sets() -> None:
    assert all("classes" not in m.model_dump() for m in CATALOG.pool)
    assert {"ZMod 2 × ZMod 2", "Multiplicative (ZMod 2) × Multiplicative (ZMod 3)", "Fin 4", "Bool"} <= {
        m.term for m in CATALOG.pool}


def test_a_type_has_the_rank_of_its_cardinality_and_infinite_types_come_last() -> None:
    sizes = {c.term: c.size for c in everything(generator(SortType(is_prop=False)))}
    assert sizes["Empty"] == 0
    assert sizes["ZMod 1"] == sizes["Equiv.Perm (Fin 1)"] == 1 and sizes["ZMod 2"] == 2
    assert sizes["Equiv.Perm (Fin 3)"] == sizes["ZMod 6"] == sizes["DihedralGroup 3"]
    assert sizes["ℤ"] == sizes["ℝ"] == max(sizes.values()) > sizes["Equiv.Perm (Fin 4)"]


def test_empty_has_no_elements_but_builds_sets_and_functions() -> None:
    empty = CATALOG.entry("Empty")
    assert empty is not None and empty.cardinality == 0 and empty.elements == ()
    env = {0: CATALOG.type_choice(empty)}
    assert env[0].size == 0
    bound = BoundType(index=0)
    g = generator(bound, env)
    assert g is not None and g.everything(0) == ()
    assert [c.term for c in everything(generator(SetType(element=bound), env))] == ["(∅)"]
    assert [c.term for c in everything(generator(ArrowType(domain=bound, codomain=UnknownType()), env))] == [
        "_root_.Empty.elim"]


def test_functions_to_empty_and_singleton_types_have_exact_bounds() -> None:
    empty = InductiveType(name="Empty", constructors=())
    no_function = ArrowType(domain=NAT, codomain=empty)
    g = generator(no_function)
    assert g is not None and g.empty and g.everything(0) == ()
    assert keys(sig(("f", "explicit", False, "ℕ → Empty", no_function)), 2) == [[]]

    one_function = ArrowType(domain=NAT, codomain=SetType(element=empty))
    g = generator(one_function)
    assert g is not None and g.largest == 0 and g.count == 1
    assert g.everything(1) == (Choice("(fun _ => (∅))", "fun[;{}]"),)
    assert list(g.layer(64)) == []
    assert keys(sig(("f", "explicit", False, "ℕ → Set Empty", one_function)), 2) == [["fun[;{}]"]]


def test_polynomial_layers_list_coefficients_once_without_trailing_zeros() -> None:
    spec = PolynomialType(coefficient=ZModType(modulus=BoundSize(index=0)))
    two = Choice("(2 : ℕ)", "2:ℕ", value=2, size=2)
    g = generator(spec, {0: two})
    assert g is not None and g.largest is None
    assert [(c.term, c.size) for c in g.upto(3)] == [
        ("0", 0),
        ("(_root_.Polynomial.monomial 0 (1 : ZMod 2))", 2),
        ("(_root_.Polynomial.monomial 1 (1 : ZMod 2))", 3),
    ]
    objects = list(g.upto(7))
    assert len({c.key for c in objects}) == len(objects)
    one = Choice("(1 : ℕ)", "1:ℕ", value=1, size=1)
    assert [c.term for c in everything(generator(spec, {0: one}))] == ["0"]
    assert generator(spec) is None
    assert generator(PolynomialType(coefficient=UnknownType())) is None


def test_polynomial_layers_charge_work_before_yielding() -> None:
    spec = PolynomialType(coefficient=ZModType(modulus=LiteralSize(value=2)))
    for size in (6, 64):
        work = catalog._Work(3, 100, 0)
        g = derive(spec, catalog._Context(CATALOG, {}, work), None)
        assert g is not None
        with pytest.raises(catalog.Unproductive):
            next(iter(g.layer(size)))

    work = catalog._Work(128, 100, 0)
    g = derive(spec, catalog._Context(CATALOG, {}, work), None)
    assert g is not None
    first = next(iter(g.layer(64)))
    assert first.term.count("monomial") == 32 and "monomial 31 (1 : ZMod 2)" in first.term


def test_topology_choices_are_size_ordered_but_do_not_override_dependent_instances() -> None:
    x = Binder(name="X", info="explicit", is_prop=False, type="Type", type_spec=fitting("ℝ"), deps=())
    t = Binder(name="inst✝1", info="inst", is_prop=False, type="TopologicalSpace X",
               type_spec=ClassType(name="TopologicalSpace", index=0), deps=(0,), class_name="TopologicalSpace")
    s = Signature(universes=0, binders=(x, t), topology_order=True)
    ds = list(assignments(s, random.Random(3)))
    assert ds == list(assignments(s, random.Random(3)))
    rank = ds[0].assignment[0][1].size
    assert [(d.layer, d.assignment[1][1].term) for d in ds[:1]] == [(rank, "inferInstance")]
    assert {(d.layer, d.assignment[1][1].term) for d in ds[1:]} == {
        (rank + 1, "(⊥ : TopologicalSpace _)"), (rank + 1, "(⊤ : TopologicalSpace _)")}
    draws = islice(catalog.explore(s, random.Random(3), CATALOG, lambda: rank), 20)
    assert {d.assignment[1][1].term for d in draws if d is not None} == {
        "(⊥ : TopologicalSpace _)", "(⊤ : TopologicalSpace _)"}
    t2 = Binder(name="inst✝2", info="inst", is_prop=True, type="T2Space X",
                type_spec=ClassType(name="T2Space", index=0), deps=(0, 1), class_name="T2Space")
    assert keys(Signature(universes=0, binders=(x, t, t2), topology_order=True), 4) == [["ℝ"]]


def test_topology_stays_inferred_when_a_solved_term_has_a_hidden_instance_argument() -> None:
    x = Binder(name="X", info="explicit", is_prop=False, type="Type", type_spec=fitting("ℝ"), deps=())
    t = Binder(name="inst✝1", info="inst", is_prop=False, type="TopologicalSpace X",
               type_spec=ClassType(name="TopologicalSpace", index=0), deps=(0,), class_name="TopologicalSpace")
    data = Binder(name="s", info="explicit", is_prop=False, type="Set X",
                  type_spec=SetType(element=BoundType(index=0)), deps=(0,))
    h = Binder(name="h", info="explicit", is_prop=True, type="s = closure ∅", type_spec=UnknownType(),
               deps=(0, 1, 2), solves=Solves(index=2, side="lhs", term="closure ∅", deps=(0, 1)))
    s = Signature(universes=0, binders=(x, t, data, h), topology_order=True)
    assert keys(s, 4) == [["ℝ", "≔closure ∅", "⊢"]]


def test_a_product_pairs_the_elements_of_its_factors() -> None:
    klein = CATALOG.entry("ZMod 2 × ZMod 2")
    assert klein is not None and klein.cardinality == 4
    assert klein.elements[1] == "((0 : ZMod 2), (1 : ZMod 2))" and len(klein.elements) == 4


def test_duplicate_type_names_keep_their_own_members() -> None:
    # ProofNet E50 gives two type binders the name X; Lean reports for each what fits it.
    s = sig(("X", "implicit", False, "Type u", fitting("ℝ", "ℂ")),
            ("X", "explicit", False, "Type v", fitting("ℝ")),
            ("h", "explicit", True, "P", UnknownType()))
    assert {tuple(k) for k in keys(s, 10)} == {("ℝ", "ℝ", "⊢"), ("ℂ", "ℝ", "⊢")}


def test_elements_follow_the_chosen_type() -> None:
    s = SIGNATURES["group"]
    for d in islice(assignments(s, random.Random(3)), 200):
        assert [b.name for b, _ in d.assignment] == ["G", "x", "y"]
        g = d.assignment[0][1]
        assert d.assignment[1][1].term in g.elements and d.assignment[2][1].term in g.elements


def test_an_infinite_number_type_takes_its_elements_from_its_numerals() -> None:
    s = sig(("R", "implicit", False, "Type", fitting("ℚ", "ℝ")),
            ("i", "inst", False, "Field R", ClassType(name="Field", index=0)),
            ("x", "explicit", False, "R", BoundType(index=0)))
    seen = {(a[0], a[1]) for a in keys(s, 400)}
    assert ("ℚ", "1/2:ℚ") in seen and ("ℝ", "-1:ℝ") in seen


def test_hypotheses_are_proved_and_unknown_types_stop_the_prefix() -> None:
    s = sig(("n", "explicit", False, "ℕ", NAT),
            ("hn", "explicit", True, "2 ≤ n", UnknownType()),
            ("S", "explicit", False, "ℕ", UnknownType()),  # Even familiar display text is not a type identity.
            ("m", "explicit", False, "ℕ", NAT))
    a = first_assignment(s)
    assert [b.name for b, _ in a] == ["n", "hn"]
    assert a[1][1] is PROVE


def test_fin_and_relations_use_the_chosen_size() -> None:
    for d in islice(assignments(SIGNATURES["relation"], random.Random(7)), 300):
        a = d.assignment
        n = a[0][1].value
        assert a[1][1].term.startswith("(fun x0 x1 => (x0, x1) ∈ [")
        assert all(f"Fin {n})" in t for t in a[1][1].term.split("(") if ": Fin" in t)
        if n == 0:
            assert [b.name for b, _ in a] == ["n", "r"]  # Fin 0 has no elements
        else:
            assert a[2][1].term in {f"({k} : Fin {n})" for k in range(n)}


def test_a_predicate_on_fin_n_is_every_set_of_pairs() -> None:
    relations = everything(generator(ArrowType(domain=fin(2), codomain=ArrowType(domain=fin(2), codomain=PROP))))
    assert len(relations) == 2 ** 4 and len({c.key for c in relations}) == 16
    assert relations[0].term == "(fun x0 x1 => (x0, x1) ∈ [])"


def test_sets_finsets_and_graphs() -> None:
    assert len(everything(generator(SetType(element=fin(3))))) == 8
    finsets = everything(generator(FinsetType(element=fin(3))))
    assert len(finsets) == 8 and finsets[0].term == "(∅)" and "{(0 : Fin 3), (2 : Fin 3)}" in {c.term for c in finsets}
    graphs = everything(generator(GraphType(vertex=fin(4))))
    assert len(graphs) == 2 ** 6
    assert all(c.term.startswith("(SimpleGraph.fromRel (fun x0 x1 => (x0, x1) ∈ [") for c in graphs)
    # A set of naturals is finite, and there is no largest.
    naturals = generator(SetType(element=NAT))
    assert naturals is not None and naturals.largest is None
    assert [c.key for c in naturals.upto(3)] == ["{}", "{0:ℕ}", "{1:ℕ}", "{0:ℕ,1:ℕ}", "{2:ℕ}"]


def test_functions_on_a_finite_domain_are_tables_and_on_numbers_closed_forms() -> None:
    tables = everything(generator(ArrowType(domain=fin(2), codomain=fin(3))))
    assert len(tables) == 9
    assert tables[0].term == "(fun x0 => if x0 = (0 : Fin 2) then (0 : Fin 3) else (0 : Fin 3))"
    real = generator(ArrowType(domain=FixedType(name="Nat"), codomain=FixedType(name="Real")))
    assert real is not None and real.largest is None
    terms = {c.term for c in real.upto(5)}
    assert {"(fun x0 => (x0 : ℝ))", "(fun x0 => ((-1 : ℝ) ^ x0))", "(fun x0 => (1 : ℝ))"} <= terms
    # No term operates on numerals alone: a constant is a numeral of its own.
    assert "(fun x0 => ((1 : ℝ) + (1 : ℝ)))" not in terms
    exceptions = generator(ArrowType(domain=NAT, codomain=fin(2)))
    assert exceptions is not None and [c.term for c in exceptions.layer(0)] == ["(fun _ => (0 : Fin 2))"]


def test_an_inductive_type_is_made_of_its_constructors_and_a_proof_field_goes_to_the_prove_chain() -> None:
    boolean = InductiveType(name="Bool", constructors=(Constructor(name="Bool.false", fields=()),
                                                        Constructor(name="Bool.true", fields=())))
    option = InductiveType(name="Option", constructors=(
        Constructor(name="Option.none", fields=()),
        Constructor(name="Option.some", fields=(ConstructorField(name="val", info="explicit", is_prop=False,
                                                                 type_spec=boolean),))))
    assert [c.term for c in everything(generator(option))] == [
        "(Option.none)", "(Option.some (Bool.false))", "(Option.some (Bool.true))"]
    primes = InductiveType(name="Subtype", constructors=(Constructor(name="Subtype.mk", fields=(
        ConstructorField(name="val", info="explicit", is_prop=False, type_spec=NAT),
        ConstructorField(name="property", info="explicit", is_prop=True, type_spec=None))),))
    subtype = generator(primes)
    assert subtype is not None and [c.term for c in subtype.layer(7)] == [f"(Subtype.mk (7 : ℕ) {PROVE_HOLE})"]
    lists = InductiveType(name="List", constructors=(
        Constructor(name="List.nil", fields=()),
        Constructor(name="List.cons", fields=(
            ConstructorField(name="head", info="explicit", is_prop=False, type_spec=fin(2)),
            ConstructorField(name="tail", info="explicit", is_prop=False, type_spec=SelfType())))))
    g = generator(lists)
    assert g is not None and g.largest is None
    # A list of k elements of Fin 2 has size 1 + k + the sum of its elements: 2^k lists of length k.
    assert Counter(c.term.count("List.cons") for c in g.upto(4))[2] == 3


def _structure(name: str, params: dict[str, BinderType], *fields: ConstructorField) -> InductiveType:
    return InductiveType(name=name, params=tuple(InductiveParam(name=n, type_spec=t) for n, t in params.items()),
                         constructors=(Constructor(name=f"{name}.mk", fields=fields),))


DATA = ConstructorField(name="toFun", info="explicit", is_prop=False, type_spec=ArrowType(domain=fin(2), codomain=fin(2)))
PROOF = ConstructorField(name="map_add'", info="explicit", is_prop=True, type_spec=None)


def test_a_subobject_is_the_closure_of_a_finite_set_and_never_built_from_its_carrier() -> None:
    element = BoundType(index=0)
    carrier = ConstructorField(name="carrier", info="explicit", is_prop=False, type_spec=SetType(element=element))
    subgroup = _structure("Subgroup", {"G": element}, carrier, PROOF)
    env = {0: CATALOG.type_choice(CATALOG.pool[member("Equiv.Perm (Fin 3)")])}
    objects = everything(generator(subgroup, env))
    assert objects[0].term == "(Subgroup.closure (∅))" and "⊤" in [c.term for c in objects if c.size == 1]
    assert all(PROVE_HOLE not in c.term for c in objects)
    # Every subset of the six permutations, and ⊤: complete, so the field-built objects are not listed.
    assert len(objects) == 2 ** 6 + 1 and len({c.key for c in objects}) == len(objects)
    ideal = _structure("Submodule", {"R": element, "M": element}, carrier, PROOF)
    assert [c.term for c in generator(ideal, {0: CATALOG.type_choice(CATALOG.pool[member("ZMod 2")])}).layer(1)] == [
        "(Submodule.span _ {(0 : ZMod 2)})", "⊤"]
    # An infinite carrier: its finitely generated subobjects, smallest first.
    rationals = generator(_structure("AddSubgroup", {"G": FixedType(name="Rat")}, carrier, PROOF))
    assert rationals is not None and rationals.largest is None
    assert [c.term for c in rationals.layer(2)] == ["(AddSubgroup.closure {(1 : ℚ)})"]


def test_a_morphism_comes_from_its_forms_first_and_then_from_its_fields() -> None:
    zmod2 = CATALOG.type_choice(CATALOG.pool[member("ZMod 2")])
    fin2 = CATALOG.type_choice(CATALOG.pool[member("Fin 2")])
    ring, module, other = BoundType(index=0), BoundType(index=1), BoundType(index=2)
    endo = _structure("LinearMap", {"R": ring, "S": ring, "M": module, "M₂": module}, DATA, PROOF)
    g = generator(endo, {0: zmod2, 1: fin2})
    assert g is not None
    assert [c.term for c in g.upto(1)] == ["((0 : ZMod 2) • LinearMap.id)", "((1 : ZMod 2) • LinearMap.id)"]
    shift = CATALOG.structures.fields_cost
    assert [c.term for c in g.layer(shift)] == ["(LinearMap.mk (fun x0 => if x0 = (0 : Fin 2) then (0 : Fin 2) else "
                                                f"(0 : Fin 2)) {PROVE_HOLE})"]
    # On the ring itself a linear map is fixed by its value at 1: the form is complete.
    on_ring = generator(_structure("LinearMap", {"R": ring, "S": ring, "M": ring, "M₂": other}, DATA, PROOF),
                        {0: zmod2, 2: fin2})
    assert [c.term for c in everything(on_ring)] == ["(LinearMap.toSpanSingleton _ _ (0 : Fin 2))",
                                                     "(LinearMap.toSpanSingleton _ _ (1 : Fin 2))"]
    # Between two different types, the zero map, then the field-built ones.
    between = generator(_structure("LinearMap", {"R": ring, "S": ring, "M": module, "M₂": other}, DATA, PROOF),
                        {0: zmod2, 1: fin2, 2: CATALOG.type_choice(CATALOG.pool[member("Bool")])})
    assert between is not None and [c.term for c in between.layer(0)] == ["0"]
    # A parameter whose type is not known yet: no form applies, and the fields remain.
    unknown = generator(endo, {})
    assert unknown is not None and not list(unknown.upto(shift - 1)) and list(unknown.layer(shift))


def test_a_form_has_one_place_per_argument() -> None:
    with pytest.raises(ValueError, match="one per argument"):
        catalog.Form(template="(Subgroup.closure {0} {1})", args=(catalog.FormArg(param="G", kind="subset"),),
                     same=(), differ=(), cost=0, complete=True)


def nat_var(i: int) -> VarTerm:
    return VarTerm(type="Nat", index=i)


def nat_op(op: Operation, *args: TermSpec) -> OpTerm:
    return OpTerm(type="Nat", op=op, args=args)


def defining(name: str, x: int, side: Literal["lhs", "rhs"], text: str, deps: tuple[int, ...],
             value: TermSpec, display: str) -> Binder:
    """A hypothesis `x = value` (or `value = x`) as the signature pass reports it."""
    var = nat_var(x)
    lhs, rhs = (var, value) if side == "lhs" else (value, var)
    return Binder(name=name, info="explicit", is_prop=True, type=display, type_spec=UnknownType(),
                  deps=tuple(sorted({x, *deps})), formula=RelFormula(rel="eq", lhs=lhs, rhs=rhs),
                  solves=Solves(index=x, side=side, term=text, deps=deps))


def test_a_binder_a_hypothesis_defines_is_solved_after_the_binders_it_mentions() -> None:
    # (p t : ℕ) (hp : p = 4 * t + 3): p is not enumerated; it is the numeral of 4t + 3.
    nat = Binder(name="p", info="explicit", is_prop=False, type="ℕ", type_spec=NAT, deps=())
    four_t_plus_3 = nat_op("add", nat_op("mul", LitTerm(type="Nat", value=4), nat_var(1)), LitTerm(type="Nat", value=3))
    s = Signature(universes=0, binders=(
        nat, nat.model_copy(update={"name": "t"}),
        defining("hp", 0, "lhs", "(4 : ℕ) * refuto_hole_1_ + (3 : ℕ)", (1,), four_t_plus_3, "p = 4 * t + 3")))
    drawn = list(islice(assignments(s, random.Random(0)), 4))
    assert [[c.key for _, c in d.assignment] for d in drawn] == [
        ["3:ℕ", "0:ℕ", "⊢"], ["7:ℕ", "1:ℕ", "⊢"], ["11:ℕ", "2:ℕ", "⊢"], ["15:ℕ", "3:ℕ", "⊢"]]
    assert [d.layer for d in drawn] == [0, 1, 2, 3]  # a solved binder has size 0
    assert [b.name for b, _ in drawn[0].assignment] == ["p", "t", "hp"]  # listed in binder order
    # A value the search does not compute is passed as the hypothesis's term at the objects.
    opaque = defining("hp", 0, "lhs", "Nat.fib refuto_hole_1_", (1,), OpaqueTerm(), "p = Nat.fib t")
    s = s.model_copy(update={"binders": (*s.binders[:2], opaque)})
    assert [c.term for _, c in first_assignment(s)] == ["(Nat.fib ((0 : ℕ)))", "(0 : ℕ)", ""]
    # The random arm fills it the same way.
    plan = catalog._plan(s, CATALOG)
    generators = catalog._generators(s, CATALOG, catalog._Work(10 ** 6, 100, 0), plan, None)
    drawn_at_random = catalog._draw(s, generators, 5, random.Random(0), 64, CATALOG, plan)
    t = drawn_at_random[1][1].term
    assert drawn_at_random[0][1].term == f"(Nat.fib ({t}))"


def test_a_binder_whose_value_a_binder_between_needs_is_enumerated() -> None:
    # (m : ℕ) (v : Fin m) (n : ℕ) (h : m = n + 1): v needs m before n is chosen, so m is enumerated.
    s = Signature(universes=0, binders=(
        Binder(name="m", info="explicit", is_prop=False, type="ℕ", type_spec=NAT, deps=()),
        Binder(name="v", info="explicit", is_prop=False, type="Fin m", type_spec=FinType(size=BoundSize(index=0)),
               deps=(0,)),
        Binder(name="n", info="explicit", is_prop=False, type="ℕ", type_spec=NAT, deps=()),
        defining("h", 0, "lhs", "refuto_hole_2_ + (1 : ℕ)", (2,), nat_op("add", nat_var(2), LitTerm(type="Nat", value=1)),
                 "m = n + 1")))
    assert catalog._plan(s, CATALOG).solved == {}
    # Defined by an earlier binder instead, it is solved in place: (n : ℕ) (m : ℕ) (v : Fin m) (h : m = n + 1).
    t = Signature(universes=0, binders=(
        s.binders[2], s.binders[0].model_copy(update={"name": "m"}),
        s.binders[1].model_copy(update={"type_spec": FinType(size=BoundSize(index=1)), "deps": (1,)}),
        defining("h", 1, "lhs", "refuto_hole_0_ + (1 : ℕ)", (0,), nat_op("add", nat_var(0), LitTerm(type="Nat", value=1)),
                 "m = n + 1")))
    assert catalog._plan(t, CATALOG).order == (0, 1, 2, 3)
    assert keys(t, 2) == [["0:ℕ", "1:ℕ", "0:Fin 1", "⊢"], ["1:ℕ", "2:ℕ", "0:Fin 2", "⊢"]]


def test_a_cardinality_equation_chooses_the_objects_of_its_last_binder() -> None:
    from refuto.kernel.targets import CardTerm

    # `[Fintype G]` lets only the finite members of the pool fit.
    finite = tuple(i for i, t in enumerate(CATALOG.pool) if t.cardinality is not None)
    group = Binder(name="G", info="implicit", is_prop=False, type="Type", type_spec=SortType(is_prop=False, fits=finite),
                   deps=())
    card = CardTerm(type="Nat", index=0, card="fintype")
    order = Binder(name="h", info="explicit", is_prop=True, type="Fintype.card G = 105", type_spec=UnknownType(),
                   deps=(0,), formula=RelFormula(rel="eq", lhs=card, rhs=LitTerm(type="Nat", value=105)))
    # No pool type has 105 elements: no assignment, and the enumeration ends.
    assert list(assignments(Signature(universes=0, binders=(group, order)), random.Random(0))) == []
    n = Binder(name="n", info="explicit", is_prop=False, type="ℕ", type_spec=NAT, deps=())
    order_n = order.model_copy(update={"deps": (0, 1), "type": "Fintype.card G = n", "formula": RelFormula(
        rel="eq", lhs=card, rhs=nat_var(1))})
    s = Signature(universes=0, binders=(group, n, order_n))
    drawn = list(islice(assignments(s, random.Random(0)), 40))
    assert all(CATALOG.cardinality(d.assignment[0][1]) == d.assignment[1][1].value for d in drawn)
    # Above the largest finite type nothing is left: the search gives up rather than looking for ever.
    tight = CATALOG.model_copy(update={"ties": CATALOG.ties.model_copy(update={"work": 1000})})
    with pytest.raises(catalog.Unproductive):
        list(catalog.enumerate_assignments(s, random.Random(0), tight))


def test_a_type_nothing_generates_has_no_generator() -> None:
    unusable = InductiveType(name="T", constructors=(Constructor(name="T.mk", fields=(
        ConstructorField(name="x", info="explicit", is_prop=False, type_spec=UnknownType()),)),))
    only_recursive = InductiveType(name="U", constructors=(Constructor(name="U.mk", fields=(
        ConstructorField(name="x", info="explicit", is_prop=False, type_spec=SelfType()),)),))
    assert generator(unusable) is None and generator(only_recursive) is None
    empty = generator(fin(0))
    assert empty is not None and empty.empty and everything(generator(SetType(element=fin(0)))) == [
        Choice("(∅)", "{}", size=0)]


def test_hygienic_names_stop_the_prefix() -> None:
    s = sig(("n", "explicit", False, "ℕ", NAT), ("a✝", "explicit", True, "n = 1", UnknownType()),
            ("m", "explicit", False, "ℕ", NAT))
    assert [b.name for b, _ in first_assignment(s)] == ["n"]


def test_bound_sizes_use_binder_indices_even_if_names_match() -> None:
    s = sig(("n", "explicit", False, "Nat", NAT),
            ("n", "explicit", False, "Nat", NAT),
            ("v", "explicit", False, "Fin n", FinType(size=BoundSize(index=0))))
    env = {0: Choice("(3 : ℕ)", "3:ℕ", value=3), 1: Choice("(1 : ℕ)", "1:ℕ", value=1)}
    assert [c.key for c in everything(generator(s.binders[2].type_spec, env=env))] == [f"{i}:Fin 3" for i in range(3)]


@pytest.mark.parametrize(("spec", "prefix"), [
    (fin(3), "0:Fin 3"), (ArrowType(domain=fin(3), codomain=ArrowType(domain=fin(3), codomain=PROP)), "pred["),
    (FinsetType(element=fin(3)), "{"), (GraphType(vertex=fin(3)), "graph[")])
def test_sized_generators_accept_literal_sizes(spec: BinderType, prefix: str) -> None:
    assert first_assignment(sig(("x", "explicit", False, "pretty text", spec)))[0][1].key.startswith(prefix)


def test_a_proposition_binder_is_false_or_true() -> None:
    s = sig(("p", "explicit", False, "Prop", PROP))
    assert keys(s, 5) == [["False:Prop"], ["True:Prop"]]


def test_assignments_come_in_order_of_total_size_and_end_when_there_are_no_more() -> None:
    s = sig(("i", "explicit", False, "Fin 3", fin(3)), ("h", "explicit", True, "P", UnknownType()),
            ("j", "explicit", False, "Fin 2", fin(2)))
    drawn = list(assignments(s, random.Random(0)))
    assert len(drawn) == 6 and len({tuple(c.key for _, c in d.assignment) for d in drawn}) == 6
    assert [d.layer for d in drawn] == sorted(d.layer for d in drawn) == [0, 1, 1, 2, 2, 3]
    assert all(d.layer == sum(c.size for _, c in d.assignment) for d in drawn)


def test_the_seed_orders_only_assignments_of_the_same_size() -> None:
    s = SIGNATURES["group"]
    runs = [list(islice(assignments(s, random.Random(seed)), 300)) for seed in (0, 1)]
    for drawn in runs:
        assert [d.layer for d in drawn] == sorted(d.layer for d in drawn)
    assert [d.layer for d in runs[0]] == [d.layer for d in runs[1]]
    by_layer = [Counter((d.layer, tuple(c.key for _, c in d.assignment)) for d in drawn) for drawn in runs]
    last = runs[0][-1].layer
    assert {k for k in by_layer[0] if k[0] < last} == {k for k in by_layer[1] if k[0] < last}
    assert keys(s, 300, 0) != keys(s, 300, 1)
    assert keys(s, 300, 1) == keys(s, 300, 1)


def test_an_empty_prefix_is_one_candidate() -> None:
    s = sig(("h", "explicit", True, "P", UnknownType()))
    assert keys(s, 5) == [["⊢"]]
    assert keys(sig(), 5) == [[]]


# The choice keys of the first three assignments for `random.Random(11)`. A change here
# changes what a seed searches. Before #106 the third was `finRotate 1`, a second name for the
# one permutation of `Fin 1`.
DRAWS = {
    "group": [["Multiplicative (ZMod 1)", "(Multiplicative.ofAdd (0 : ZMod 1))", "(Multiplicative.ofAdd (0 : ZMod 1))"],
              ["Equiv.Perm (Fin 1)", "(1 : Equiv.Perm (Fin 1))", "(1 : Equiv.Perm (Fin 1))"],
              ["Multiplicative (ZMod 2)", "(Multiplicative.ofAdd (0 : ZMod 2))",
               "(Multiplicative.ofAdd (0 : ZMod 2))"]],
    "relation": [["0:ℕ", "pred[]"], ["1:ℕ", "pred[]", "0:Fin 1"], ["1:ℕ", "pred[(0:Fin 1,0:Fin 1)]", "0:Fin 1"]],
    "graph": [["0:ℕ", "graph[]", "{}"], ["1:ℕ", "graph[]", "{}"], ["1:ℕ", "graph[]", "{0:Fin 1}"]],
    "numbers": [["0:ℕ", "⊢", "fun x0 => x0", "0:ℂ"], ["0:ℕ", "⊢", "fun x0 => 0:ℝ", "0:ℂ"],
                ["0:ℕ", "⊢", "fun x0 => 0:ℝ", "1:ℂ"]],
}

SIGNATURES = {
    "group": sig(("G", "implicit", False, "Type u_1", fitting(
                     "Multiplicative (ZMod 1)", "Multiplicative (ZMod 2)", "Equiv.Perm (Fin 1)", "Equiv.Perm (Fin 3)",
                     "DihedralGroup 3", "QuaternionGroup 2", "Multiplicative (ZMod 2) × Multiplicative (ZMod 2)")),
                 ("i", "inst", False, "Group G", ClassType(name="Group", index=0)),
                 ("x", "explicit", False, "G", BoundType(index=0)),
                 ("y", "explicit", False, "G", BoundType(index=0))),
    "relation": sig(("n", "explicit", False, "ℕ", NAT),
                    ("r", "explicit", False, "Fin n → Fin n → Prop",
                     ArrowType(domain=FinType(size=BoundSize(index=0)),
                               codomain=ArrowType(domain=FinType(size=BoundSize(index=0)), codomain=PROP))),
                    ("i", "inst", False, "DecidableRel r", ClassType(name="DecidableRel", index=1)),
                    ("v", "explicit", False, "Fin n", FinType(size=BoundSize(index=0)))),
    "graph": sig(("n", "explicit", False, "ℕ", NAT),
                 ("G", "explicit", False, "SimpleGraph (Fin n)", GraphType(vertex=FinType(size=BoundSize(index=0)))),
                 ("i", "inst", False, "DecidableRel G.Adj", UnknownType()),
                 ("s", "explicit", False, "Finset (Fin n)", FinsetType(element=FinType(size=BoundSize(index=0))))),
    "numbers": sig(("n", "explicit", False, "ℕ", NAT),
                   ("hn", "explicit", True, "2 ≤ n", UnknownType()),
                   ("f", "explicit", False, "ℕ → ℝ", ArrowType(domain=NAT, codomain=FixedType(name="Real"))),
                   ("z", "explicit", False, "ℂ", FixedType(name="Complex")),
                   ("S", "explicit", False, "Set ℕ", UnknownType()), ("m", "explicit", False, "ℕ", NAT)),
}


def test_a_signature_and_a_seed_give_the_same_assignments_in_the_same_order() -> None:
    for name, signature in SIGNATURES.items():
        assert keys(signature, 3, 11) == DRAWS[name], name


def test_generators_that_list_too_much_without_an_assignment_give_up() -> None:
    s = sig(("S", "explicit", False, "Set (Set ℕ)", SetType(element=SetType(element=NAT))))
    tight = CATALOG.model_copy(update={"ties": CATALOG.ties.model_copy(update={"work": 3})})
    with pytest.raises(catalog.Unproductive):
        list(islice(catalog.enumerate_assignments(s, random.Random(0), tight), 50))
    # The work counts per assignment: with the usual limit the same enumeration goes on.
    assert len(list(islice(assignments(s, random.Random(0)), 50))) == 50


def with_deps(s: Signature, deps: list[tuple[int, ...]]) -> Signature:
    return Signature(universes=0, binders=tuple(b.model_copy(update={"deps": d}) for b, d in zip(s.binders, deps)))


def test_a_binder_without_a_generator_is_left_quantified_and_the_rest_filled() -> None:
    s = with_deps(sig(("n", "explicit", False, "ℕ", NAT),
                      ("S", "explicit", False, "Set X", UnknownType()),
                      ("hS", "explicit", True, "S.Nonempty", UnknownType()),
                      ("v", "explicit", False, "Fin n", FinType(size=BoundSize(index=0))),
                      ("m", "explicit", False, "ℕ", NAT)), [(), (), (1,), (0,), ()])
    assert [b.name for b, _ in first_assignment(s)] == ["n", "m"]  # n = 0: Fin 0 is empty, so v is left out too
    names = {tuple(b.name for b, _ in d.assignment) for d in islice(assignments(s, random.Random(0)), 50)}
    assert names == {("n", "m"), ("n", "v", "m")}


def test_only_an_explicit_binder_is_left_quantified() -> None:
    implicit = with_deps(sig(("S", "implicit", False, "Set X", UnknownType()), ("m", "explicit", False, "ℕ", NAT)),
                         [(), ()])
    unread = sig(("S", "explicit", False, "Set X", UnknownType()), ("m", "explicit", False, "ℕ", NAT))
    assert first_assignment(implicit) == first_assignment(unread) == []
    # Objects go by position where names repeat (render.py), so the earlier `x` can stay quantified.
    repeated = with_deps(sig(("x", "explicit", False, "X", UnknownType()), ("x", "explicit", False, "ℕ", NAT)),
                         [(), ()])
    [(binder, choice)] = first_assignment(repeated)
    assert binder is repeated.binders[1] and choice.key == "0:ℕ"


def test_every_finite_pool_type_lists_as_many_elements_as_its_cardinality() -> None:
    finite = [t for t in CATALOG.pool if t.cardinality is not None]
    assert finite and all(len(set(t.elements)) == len(t.elements) == t.cardinality for t in finite)
    assert all(not t.elements and t.numbers is not None for t in CATALOG.pool if t.cardinality is None)
    assert {t.term: len(t.elements) for t in finite if t.term.startswith("Equiv.Perm")} == {
        "Equiv.Perm (Fin 1)": 1, "Equiv.Perm (Fin 2)": 2, "Equiv.Perm (Fin 3)": 6, "Equiv.Perm (Fin 4)": 24}
    # A short list, or the same text twice, does not make a pool type.
    entry = CATALOG.entry("Equiv.Perm (Fin 3)")
    assert entry is not None
    with pytest.raises(ValueError, match="lists 5 distinct elements of 6"):
        catalog.PoolType(term=entry.term, cardinality=6, elements=entry.elements[:5], numbers=None)
    with pytest.raises(ValueError, match="lists 5 distinct elements of 6"):
        catalog.PoolType(term=entry.term, cardinality=6, elements=(*entry.elements[:5], entry.elements[0]), numbers=None)


@pytest.mark.lean
def test_the_elements_of_every_finite_pool_type_are_distinct_and_all_of_it(tmp_path: Path) -> None:
    """Lean decides, for each finite member, that its listed elements are pairwise distinct and that
    the type has as many elements as listed: so the list is the whole type."""
    from refuto.kernel.axioms import kernel_query, verdict
    from refuto.kernel.lean import Lean

    finite = [t for t in CATALOG.pool if t.cardinality is not None]
    names = [f"Refuto.Pool.member{i}" for i in range(len(finite))]
    body = "".join(
        f"theorem {name} : ([{', '.join(t.elements)}] : List ({t.term})).Nodup ∧ Fintype.card ({t.term}) = "
        f"{t.cardinality} :=\n  ⟨by decide, by first | (simp; done) | decide⟩\n"
        for name, t in zip(names, finite))
    text = ("import Lean\nimport Mathlib\n\n" + body + "".join(f"#print axioms {n}\n" for n in names)
            + kernel_query(names))
    out = Lean(mathlib_project(), tmp_path / "cache").run(tmp_path / "job", text).output
    assert {t.term: verdict(out, n)[0] for n, t in zip(names, finite)} == {t.term: "refuted" for t in finite}, out


def test_a_pair_of_types_without_a_joint_instance_is_never_a_candidate() -> None:
    from refuto.kernel.targets import JointFits

    fields, groups = ("ZMod 2", "ZMod 3", "ℚ"), ("ZMod 2", "ZMod 3", "ZMod 2 × ZMod 2", "ℚ")
    allowed = {("ZMod 2", "ZMod 2"), ("ZMod 2", "ZMod 2 × ZMod 2"), ("ZMod 3", "ZMod 3"), ("ℚ", "ℚ")}
    joint = JointFits(binders=(0, 2), members=tuple((member(f), member(v)) for f, v in sorted(allowed)))
    plain = sig(("F", "explicit", False, "Type", fitting(*fields)),
                ("i", "inst", False, "Field F", ClassType(name="Field", index=0)),
                ("V", "explicit", False, "Type", fitting(*groups)),
                ("j", "inst", False, "AddCommGroup V", ClassType(name="AddCommGroup", index=2)),
                ("m", "inst", False, "Module F V", UnknownType()),
                ("v", "explicit", False, "V", BoundType(index=2)))
    b = plain.binders
    s = Signature(universes=0, binders=(*b[:4], b[4].model_copy(update={"joint": joint}), b[5]))
    # Without the filter every pair is tried; with it, every allowed pair is reached and no other.
    assert len({(k[0], k[1]) for k in keys(plain, 2000)}) == len(fields) * len(groups)
    assert {(k[0], k[1]) for k in keys(s, 2000)} == allowed
    # Two carrier choices of size two now need a total share of at least four.
    draws = catalog.explore(s, random.Random(3), CATALOG, lambda: 2)
    drawn = [d.assignment for d in islice(draws, 200) if d is not None and len(d.assignment) > 1]
    assert drawn and {(a[0][1].key, a[1][1].key) for a in drawn} <= allowed
# One statement per structure of the forms table (`Structures`): its binders, the pool members the
# test passes for its type variables, and the type of the last binder with those members put in.
FORM_CASES: dict[str, tuple[str, dict[int, str], str]] = {
    "Subsemigroup": ("{M : Type} [Mul M] (x : Subsemigroup M)", {0: "ZMod 3"}, "Subsemigroup (ZMod 3)"),
    "AddSubsemigroup": ("{M : Type} [Add M] (x : AddSubsemigroup M)", {0: "ZMod 3"}, "AddSubsemigroup (ZMod 3)"),
    "Submonoid": ("{M : Type} [MulOneClass M] (x : Submonoid M)", {0: "ZMod 3"}, "Submonoid (ZMod 3)"),
    "AddSubmonoid": ("{M : Type} [AddZeroClass M] (x : AddSubmonoid M)", {0: "ZMod 3"}, "AddSubmonoid (ZMod 3)"),
    "Subgroup": ("{G : Type} [Group G] (x : Subgroup G)", {0: "DihedralGroup 2"}, "Subgroup (DihedralGroup 2)"),
    "AddSubgroup": ("{G : Type} [AddGroup G] (x : AddSubgroup G)", {0: "ZMod 4"}, "AddSubgroup (ZMod 4)"),
    "Subsemiring": ("{R : Type} [NonAssocSemiring R] (x : Subsemiring R)", {0: "ZMod 4"}, "Subsemiring (ZMod 4)"),
    "Subring": ("{R : Type} [Ring R] (x : Subring R)", {0: "ZMod 4"}, "Subring (ZMod 4)"),
    "Subfield": ("{K : Type} [Field K] (x : Subfield K)", {0: "ℚ"}, "Subfield ℚ"),
    "Submodule.Ideal": ("{R : Type} [CommRing R] (x : Ideal R)", {0: "ZMod 4"}, "Ideal (ZMod 4)"),
    "Submodule": ("{R M : Type} [Ring R] [AddCommGroup M] [Module R M] (x : Submodule R M)",
                  {0: "ZMod 2", 1: "ZMod 2 × ZMod 2"}, "Submodule (ZMod 2) (ZMod 2 × ZMod 2)"),
    "Subalgebra": ("{R A : Type} [CommRing R] [Ring A] [Algebra R A] (x : Subalgebra R A)", {0: "ℚ", 1: "ℝ"},
                   "Subalgebra ℚ ℝ"),
    "IntermediateField": ("{K L : Type} [Field K] [Field L] [Algebra K L] (x : IntermediateField K L)",
                          {0: "ℚ", 1: "ℂ"}, "IntermediateField ℚ ℂ"),
    "LinearMap": ("{R M N : Type} [CommRing R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]"
                  " (x : M →ₗ[R] N)", {0: "ZMod 2", 1: "ZMod 2 × ZMod 2", 2: "ZMod 2"},
                  "(ZMod 2 × ZMod 2) →ₗ[ZMod 2] ZMod 2"),
    "LinearMap.End": ("{R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : Module.End R M)",
                      {0: "ZMod 3", 1: "ZMod 3 × ZMod 3"}, "Module.End (ZMod 3) (ZMod 3 × ZMod 3)"),
    "LinearMap.ring": ("{R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : R →ₗ[R] M)",
                       {0: "ZMod 2", 1: "ZMod 2 × ZMod 2"}, "ZMod 2 →ₗ[ZMod 2] (ZMod 2 × ZMod 2)"),
    "AddMonoidHom": ("{M : Type} [AddMonoid M] (x : M →+ M)", {0: "ZMod 3"}, "ZMod 3 →+ ZMod 3"),
    "MonoidHom": ("{M : Type} [Monoid M] (x : M →* M)", {0: "ZMod 3"}, "ZMod 3 →* ZMod 3"),
    "MulEquiv": ("{G : Type} [Group G] (x : MulAut G)", {0: "Equiv.Perm (Fin 3)"}, "MulAut (Equiv.Perm (Fin 3))"),
    "RingHom": ("{R : Type} [Ring R] (x : R →+* R)", {0: "ZMod 4"}, "ZMod 4 →+* ZMod 4"),
    "Equiv": ("{α : Type} (x : α ≃ α)", {0: "Fin 3"}, "Fin 3 ≃ Fin 3"),
}


def test_every_structure_of_the_forms_table_has_a_case() -> None:
    assert {case.partition(".")[0] for case in FORM_CASES} == {s.name for s in CATALOG.structures.table}


@pytest.mark.lean
def test_every_form_object_is_an_object_of_its_structure(tmp_path: Path) -> None:
    """Lean reads each statement's binder types (Signature.lean), so the parameter names the forms
    refer to are Lean's own; every object of a form, at the pool members given, elaborates at the type."""
    from refuto.kernel.lean import Lean
    from refuto.kernel.targets import Target, TargetSet
    from refuto.search import loop

    names = {case: f"Refuto.Forms.s{i}" for i, case in enumerate(FORM_CASES)}
    block = "".join(f"theorem {names[case]} {binders} : False := sorry\n"
                    for case, (binders, _, _) in FORM_CASES.items())
    ts = TargetSet("forms", "openai-math", ["Mathlib"], {"forms": block},
                   [Target(f"forms/{case}", names[case], "forms") for case in FORM_CASES])
    lean = Lean(mathlib_project(), tmp_path / "cache")
    sigs = loop.signatures(ts, lean, tmp_path)
    examples: list[str] = []
    for case, (_, members, closed) in FORM_CASES.items():
        s = sigs[names[case]]
        env = {i: CATALOG.type_choice(CATALOG.pool[member(term)]) for i, term in members.items()}
        g = generator(s.binders[-1].type_spec, env)
        assert g is not None, case
        made = [c for c in g.upto(3) if PROVE_HOLE not in c.term]
        assert made, case
        examples += [f"noncomputable example : {closed} := {c.term}\n" for c in made[:6]]
    text = "import Mathlib\n\n" + "".join(examples) + "#eval IO.println \"refuto.forms\\tend\"\n"
    out = lean.run(tmp_path / "job", text).output
    assert "refuto.forms\tend" in out and ": error" not in out, out


@pytest.mark.lean
def test_new_catalog_objects_elaborate_in_full_lean_applications(tmp_path: Path) -> None:
    from refuto.kernel import render
    from refuto.kernel.lean import Lean
    from refuto.kernel.targets import Target, TargetSet
    from refuto.search import loop

    block = """
set_option linter.unusedVariables false
theorem CatalogEmpty (X : Type) [Fintype X] (f : X → ℕ) : True := trivial
theorem CatalogTopology (X : Type) [t : TopologicalSpace X] [Nonempty X]
    (h : @IsOpen X t ∅) : @IsOpen X t ∅ := h
theorem CatalogDependent (X : Type) [TopologicalSpace X] [T2Space X] (h : IsOpen (∅ : Set X)) :
    True := trivial
theorem CatalogSolvedTopology (X : Type) [TopologicalSpace X] (s : Set X) (h : s = closure ∅) :
    True := trivial
theorem CatalogPolynomial (n : ℕ) {q : Polynomial (ZMod n)} [Fact (q = q)] : True := trivial
theorem CatalogRational (q : Polynomial ℚ) : True := trivial
theorem CatalogRing (R : Type) [Ring R] (q : Polynomial R) : True := trivial
"""
    cases = {"CatalogEmpty": "Empty", "CatalogTopology": "ℝ", "CatalogDependent": "ℝ",
             "CatalogSolvedTopology": "ℝ", "CatalogRing": "ZMod 2"}
    names = (*cases, "CatalogPolynomial", "CatalogRational")
    ts = TargetSet("catalog", "openai-math", ["Mathlib"], {"catalog": block},
                   [Target(name, name, "catalog") for name in names])
    lean = Lean(mathlib_project(), tmp_path / "cache")
    sigs = loop.signatures(ts, lean, tmp_path)
    examples: list[str] = []
    for name in names:
        s = sigs[name]
        if name in cases:
            typ = s.binders[0].type_spec
            assert isinstance(typ, SortType) and typ.fits is not None and member(cases[name]) in typ.fits
            first = s.binders[0].model_copy(update={"type_spec": fitting(cases[name])})
            s = s.model_copy(update={"binders": (first, *s.binders[1:])})
        drawn = list(islice(assignments(s, random.Random(0)), 25))
        assert drawn
        if name == "CatalogEmpty":
            assert any(b.name == "f" for b, _ in drawn[0].assignment)
        if name == "CatalogTopology":
            assert len(drawn) == 3
        if name == "CatalogDependent":
            assert len(drawn) == 1 and all(b.info != "inst" for b, _ in drawn[0].assignment)
        if name == "CatalogSolvedTopology":
            solution = s.binders[-1].solves
            assert solution is not None and 1 in solution.deps and "refuto_hole_1_" not in solution.term
            assert len(drawn) == 1 and all(b.info != "inst" for b, _ in drawn[0].assignment)
        if name in {"CatalogPolynomial", "CatalogRational", "CatalogRing"}:
            drawn = [d for d in drawn if any(b.name == "q" for b, _ in d.assignment)]
            assert any("monomial 1 " in c.term for d in drawn for _, c in d.assignment)
        for d in drawn:
            proof = "(by exact ⟨rfl⟩)" if name == "CatalogPolynomial" else "(by simp)"
            term, _ = render._apply(s, d.assignment, proof, True, name, name)
            result = "True"
            if name == "CatalogTopology":
                topology = next(c.term for b, c in d.assignment if b.class_name == "TopologicalSpace")
                result = f"@IsOpen ℝ {topology} ∅"
            examples.append(f"example : {result} := {term}\n")
    text = "import Mathlib\n" + block + "".join(examples) + "#eval IO.println \"refuto.catalog\\tend\"\n"
    res = lean.run(tmp_path / "job", text, timeout=30)
    assert res.returncode == 0 and "refuto.catalog\tend" in res.output, res.output


@pytest.mark.lean
def test_topology_without_the_order_import_keeps_the_inferred_instance(tmp_path: Path) -> None:
    from refuto.kernel.lean import Lean
    from refuto.kernel.targets import Target, TargetSet
    from refuto.search import loop

    block = """
instance : TopologicalSpace Bool where
  IsOpen _ := True
  isOpen_univ := trivial
  isOpen_inter := by intros; trivial
  isOpen_sUnion := by intros; trivial

theorem CatalogSelective (X : Type) [TopologicalSpace X] : True := trivial
example : True := CatalogSelective Bool
"""
    t = Target("selective", "CatalogSelective", "catalog")
    ts = TargetSet("catalog", "openai-math", ["Mathlib.Topology.Defs.Basic"], {"catalog": block}, [t])
    lean = Lean(mathlib_project(), tmp_path / "cache")
    s = loop.signatures(ts, lean, tmp_path)[t.const]
    assert not s.topology_order and keys(s, 4) == [["Bool"]]
