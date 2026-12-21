"""The evaluator computes as Lean does, and answers unknown where it cannot."""
from fractions import Fraction

import pytest

from refuto.kernel.choice import Choice
from refuto.kernel.evaluate import Count, false_hypothesis, objects, truth_of, value_of
from refuto.kernel.targets import (
    Binder, CardTerm, CastTerm, ConstantFormula, Connective, FixedType, FormulaSpec, LitTerm, NumberFormula,
    NumberTypeName, OpaqueTerm, Operation, OpTerm, RelFormula, Signature, SortType, TermSpec, UnknownType, VarTerm,
)


def number(p: int, q: int = 1) -> Choice:
    return Choice(f"({p}/{q})", f"{p}/{q}", number=(p, q))


def no_type(choice: Choice) -> Count:
    return None


def op(t: NumberTypeName, name: Operation, *args: TermSpec) -> OpTerm:
    return OpTerm(type=t, op=name, args=args)


def lit(t: NumberTypeName, v: int) -> LitTerm:
    return LitTerm(type=t, value=v)


def var(t: NumberTypeName, i: int) -> VarTerm:
    return VarTerm(type=t, index=i)


def at(spec: TermSpec, *values: Choice) -> Fraction | None:
    return value_of(spec, dict(enumerate(values)), no_type)


@pytest.mark.parametrize(("t", "name", "a", "b", "expected"), [
    ("Nat", "sub", 2, 5, 0), ("Nat", "div", 7, 2, 3), ("Nat", "div", 7, 0, 0), ("Nat", "mod", 7, 0, 7),
    ("Int", "sub", 2, 5, -3), ("Int", "div", -7, 2, -4), ("Int", "div", 7, -2, -3), ("Int", "div", -7, -2, 4),
    ("Int", "mod", -7, 2, 1), ("Int", "mod", -7, -2, 1), ("Int", "mod", 7, -2, 1), ("Int", "div", 5, 0, 0),
    ("Int", "mod", -5, 0, -5), ("Rat", "div", 1, 0, 0), ("Real", "div", 3, 4, Fraction(3, 4)), ("Real", "pow", 2, 10, 1024),
])
def test_arithmetic_is_lean_s(t: NumberTypeName, name: Operation, a: int, b: int, expected: Fraction | int) -> None:
    assert at(op(t, name, var(t, 0), var(t, 1)), number(a), number(b)) == expected


def test_what_the_evaluator_does_not_compute_is_unknown() -> None:
    assert at(op("Nat", "pow", var("Nat", 0), var("Nat", 1)), number(3), number(10 ** 6)) is None
    assert at(op("Real", "mod", var("Real", 0), var("Real", 1)), number(3), number(2)) is None  # no `%` on ℝ
    assert at(op("Nat", "neg", var("Nat", 0)), number(3)) is None
    assert at(var("Int", 0), number(1, 2)) is None  # not an integer: a choice of another type
    assert at(var("Nat", 0)) is None  # a binder without an object
    assert at(OpaqueTerm()) is None
    assert at(CastTerm(type="Real", arg=var("Int", 0)), number(-3)) == -3


def test_the_cardinality_of_a_type_and_nat_card_of_an_infinite_one() -> None:
    def cardinality(choice: Choice) -> Count:
        return {"Fin 3": 3, "ℕ": "infinite"}.get(choice.key)

    fin3, nat = Choice("Fin 3", "Fin 3"), Choice("ℕ", "ℕ")
    assert value_of(CardTerm(type="Nat", index=0, card="fintype"), {0: fin3}, cardinality) == 3
    assert value_of(CardTerm(type="Nat", index=0, card="nat"), {0: nat}, cardinality) == 0
    assert value_of(CardTerm(type="Nat", index=0, card="fintype"), {0: nat}, cardinality) is None


def truth(spec: FormulaSpec, *values: Choice) -> bool | None:
    return truth_of(spec, dict(enumerate(values)), no_type)


def test_relations_primes_and_parity() -> None:
    def rel(r: str, a: int, b: int) -> bool | None:
        return truth(RelFormula.model_validate({"rel": r, "lhs": var("Int", 0), "rhs": var("Int", 1)}),
                     number(a), number(b))

    assert rel("dvd", 0, 0) is True and rel("dvd", 0, 3) is False and rel("dvd", -2, 6) is True
    assert rel("lt", -1, 0) is True and rel("le", 1, 0) is False and rel("ne", 2, 2) is False
    assert [truth(NumberFormula(kind="prime", arg=lit("Nat", n))) for n in (0, 1, 2, 9, 97)] == [
        False, False, True, False, True]
    assert truth(NumberFormula(kind="odd", arg=var("Int", 0)), number(-3)) is True
    assert truth(NumberFormula(kind="even", arg=var("Int", 0)), number(-3)) is False


def test_connectives_are_false_only_when_known_to_be() -> None:
    false, true, unknown = (ConstantFormula(kind=k) for k in ("false", "true", "opaque"))
    assert truth(Connective(kind="and", args=(false, unknown))) is False
    assert truth(Connective(kind="and", args=(true, unknown))) is None
    assert truth(Connective(kind="or", args=(true, unknown))) is True
    assert truth(Connective(kind="or", args=(false, unknown))) is None
    assert truth(Connective(kind="implies", args=(false, unknown))) is True
    assert truth(Connective(kind="implies", args=(true, false))) is False
    assert truth(Connective(kind="iff", args=(unknown, false))) is None
    assert truth(Connective(kind="not", args=(unknown,))) is None


def test_the_first_false_hypothesis_is_named() -> None:
    n = Binder(name="n", info="explicit", is_prop=False, type="ℕ", type_spec=FixedType(name="Nat"))
    unread = Binder(name="h0", info="explicit", is_prop=True, type="P n", type_spec=UnknownType())
    small = Binder(name="h1", info="explicit", is_prop=True, type="n < 2", type_spec=UnknownType(),
                   formula=RelFormula(rel="lt", lhs=var("Nat", 0), rhs=lit("Nat", 2)))
    sig = Signature(universes=0, binders=(n, unread, small))
    assert false_hypothesis(sig, {0: number(1)}, no_type) is None
    assert false_hypothesis(sig, {0: number(2)}, no_type) == "h1"
    assert false_hypothesis(sig, {}, no_type) is None
    t = Binder(name="T", info="implicit", is_prop=False, type="Type", type_spec=SortType(is_prop=False))
    assert objects(Signature(universes=0, binders=(t, t, n)), [(n, number(1))]) == {2: number(1)}
