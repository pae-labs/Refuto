import Minimal.Defs

namespace Minimal

/-- The main theorem: `n (n + 1)` is even, and the index `0` is admissible. -/
theorem main : (∀ n : Nat, IsEven (n * (n + 1))) ∧ Admissible 0 := sorry

/-- A bound whose hypotheses contradict each other. -/
theorem bounded (n : Nat) (h₁ : n < 2) (h₂ : 5 < n) : IsEven n := sorry

end Minimal
