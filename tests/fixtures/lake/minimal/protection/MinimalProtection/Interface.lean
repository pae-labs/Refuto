import Minimal.Solution

/-!
# A protection interface on the minimal fixture

`Minimal.IsEven` is abstracted as the shared predicate `P`. The one retained statement is the first conjunct of
`Minimal.main`. The reference asks the same of `P` at a query `n`, so the challenge protects it at every query.
-/

namespace Refuto.MinimalProtection

/-- The shared predicate, in place of `Minimal.IsEven`. -/
abbrev Predicate := Nat → Prop

/-- The original definition `D`. -/
def original : Predicate := fun n => Minimal.IsEven n

/-- `H`: the first conjunct of `Minimal.main`, with `IsEven` abstracted as `P`. -/
def Challenge (P : Predicate) : Prop := ∀ n : Nat, P (n * (n + 1))

/-- The reference template `R_n(P)`. -/
def Agrees (P : Predicate) (n : Nat) : Prop := P (n * (n + 1))

/-- The query. -/
def two : Nat := 2

end Refuto.MinimalProtection
