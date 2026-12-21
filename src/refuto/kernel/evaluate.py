"""Hypotheses evaluated in Python on a candidate's objects, before Lean sees the candidate.

The signature pass describes a hypothesis as a formula where it is built from numbers of
ℕ ℤ ℚ ℝ, the binders of those types, the cardinality of a type binder, numerals, arithmetic,
comparisons, divisibility, primality and parity (targets.FormulaSpec, Signature.lean). Here
each part is computed as Lean computes it: truncated subtraction and floor division on ℕ,
Euclidean division and remainder on ℤ, division by zero is zero, `n % 0 = n`. A value the
evaluator cannot compute exactly (an opaque part, an object without a known number, a power
too large to compute) is unknown, and so is every formula that depends on it: only a formula
that comes out false rejects a candidate. A Lean-gated test has Lean prove the negation of each
hypothesis this module calls false on a sample of candidates (tests/search/test_rejection.py).
"""
from __future__ import annotations

from collections.abc import Callable, Mapping, Sequence
from fractions import Fraction
from typing import Literal

from .choice import Choice
from .targets import (
    Binder, CardTerm, CastTerm, ConstantFormula, Connective, FormulaSpec, LitTerm, NumberFormula, NumberTypeName,
    OpaqueTerm, OpTerm, RelFormula, Signature, TermSpec, ValTerm, VarTerm,
)

# The largest power the evaluator computes, by the bits of its result; a larger one is unknown.
POWER_BITS: int = 1 << 16
# The largest number whose primality the evaluator decides by trial division; a larger one is unknown.
PRIME_LIMIT: int = 10 ** 12

# The number of elements of a type the candidate chose for a type binder: a count, `infinite`, or
# None where it is not known.
type Count = int | Literal["infinite"] | None
type Cardinality = Callable[[Choice], Count]


def _integral(t: NumberTypeName) -> bool:
    return t in ("Nat", "Int")


def _number(choice: Choice | None) -> Fraction | None:
    if choice is None or choice.number is None:
        return None
    return Fraction(*choice.number)


def _power(base: Fraction, exponent: Fraction) -> Fraction | None:
    if exponent.denominator != 1 or exponent < 0:
        return None
    n = int(exponent)
    if base in (0, 1, -1) or n <= 1:
        return base ** n
    bits = max(abs(base.numerator).bit_length(), base.denominator.bit_length())
    return None if bits * n > POWER_BITS else base ** n


def _operation(op: OpTerm, args: list[Fraction]) -> Fraction | None:
    """One operation of `op.type`, as Lean defines it there."""
    t = op.type
    match op.op, args:
        case "add", [a, b]:
            return a + b
        case "sub", [a, b]:
            return max(a - b, Fraction(0)) if t == "Nat" else a - b
        case "mul", [a, b]:
            return a * b
        case "neg", [a] if t != "Nat":
            return -a
        case "pow", [a, b]:
            return _power(a, b)
        case "div", [a, b]:
            if b == 0:
                return Fraction(0)
            if not _integral(t):
                return a / b
            if t == "Nat":
                return Fraction(int(a) // int(b))
            r = int(a) % abs(int(b))  # Int.ediv: a = b * q + r with 0 ≤ r < |b|
            return Fraction((int(a) - r) // int(b))
        case "mod", [a, b] if _integral(t):
            if b == 0:
                return a
            return Fraction(int(a) % abs(int(b)))
    return None


def value_of(spec: TermSpec, env: Mapping[int, Choice], cardinality: Cardinality) -> Fraction | None:
    """The value of a term at the candidate's objects (`env`, by binder index), or None if unknown."""
    match spec:
        case VarTerm(index=i) | ValTerm(index=i):
            value = _number(env.get(i))
            if value is not None and spec.type in ("Nat", "Int") and value.denominator != 1:
                return None
            if value is not None and spec.type == "Nat" and value < 0:
                return None
            return value
        case LitTerm(value=v):
            return Fraction(v)
        case CardTerm(index=i, card=card):
            choice = env.get(i)
            n = None if choice is None else cardinality(choice)
            if n == "infinite":
                return Fraction(0) if card == "nat" else None  # `Nat.card` of an infinite type is 0
            return None if n is None else Fraction(n)
        case CastTerm(arg=arg):
            return value_of(arg, env, cardinality)
        case OpTerm(args=args):
            values = [value_of(a, env, cardinality) for a in args]
            if any(v is None for v in values):
                return None
            return _operation(spec, [v for v in values if v is not None])
        case OpaqueTerm():
            return None
    return None


def _prime(n: Fraction) -> bool | None:
    if n.denominator != 1:
        return None
    k = int(n)
    if k < 2:
        return False
    if k > PRIME_LIMIT:
        return None
    d = 2
    while d * d <= k:
        if k % d == 0:
            return False
        d += 1
    return True


def truth_of(spec: FormulaSpec, env: Mapping[int, Choice], cardinality: Cardinality) -> bool | None:
    """The truth of a formula at the candidate's objects, or None if unknown."""
    match spec:
        case RelFormula(rel=rel, lhs=lhs, rhs=rhs):
            a, b = value_of(lhs, env, cardinality), value_of(rhs, env, cardinality)
            if a is None or b is None:
                return None
            match rel:
                case "eq":
                    return a == b
                case "ne":
                    return a != b
                case "lt":
                    return a < b
                case "le":
                    return a <= b
                case "dvd":
                    if a.denominator != 1 or b.denominator != 1:
                        return None
                    return b == 0 if a == 0 else int(b) % abs(int(a)) == 0
        case NumberFormula(kind=kind, arg=arg):
            n = value_of(arg, env, cardinality)
            if n is None or n.denominator != 1:
                return None
            match kind:
                case "prime":
                    return _prime(n)
                case "even":
                    return int(n) % 2 == 0
                case "odd":
                    return int(n) % 2 == 1
        case Connective(kind=kind, args=args):
            values = [truth_of(a, env, cardinality) for a in args]
            match kind, values:
                case "not", [p]:
                    return None if p is None else not p
                case "and", [p, q]:
                    return False if False in (p, q) else None if None in (p, q) else True
                case "or", [p, q]:
                    return True if True in (p, q) else None if None in (p, q) else False
                case "implies", [p, q]:
                    return True if p is False or q is True else None if None in (p, q) else False
                case "iff", [p, q]:
                    return None if p is None or q is None else p == q
        case ConstantFormula(kind=kind):
            return {"true": True, "false": False}.get(kind)
    return None


def objects(sig: Signature, assignment: Sequence[tuple[Binder, Choice]]) -> dict[int, Choice]:
    """The objects of an assignment by binder index. The assignment lists the signature's own binders
    in order; two binders equal as values are told apart by identity."""
    found: dict[int, Choice] = {}
    rest = iter(enumerate(sig.binders))
    for binder, choice in assignment:
        for i, b in rest:
            if b is binder:
                found[i] = choice
                break
        else:
            raise ValueError(f"binder {binder.name} is not in the signature, or out of order")
    return found


def false_hypothesis(sig: Signature, env: Mapping[int, Choice], cardinality: Cardinality) -> str | None:
    """The name of the first hypothesis that is false at the candidate's objects, or None if none is
    known to be: then the candidate goes to Lean."""
    for b in sig.binders:
        if b.is_prop and b.formula is not None and truth_of(b.formula, env, cardinality) is False:
            return b.name
    return None
