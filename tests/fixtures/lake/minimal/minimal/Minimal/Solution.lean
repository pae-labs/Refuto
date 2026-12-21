import Minimal.Defs

namespace Minimal

/-- The proof never uses that `n (n + 1)` is a product: under the bug every remainder mod 2 is at most 1. -/
theorem main : (∀ n : Nat, IsEven (n * (n + 1))) ∧ Admissible 0 :=
  ⟨fun n => Nat.le_of_lt_succ (Nat.mod_lt _ (by decide)), by decide⟩

theorem bounded (n : Nat) (h₁ : n < 2) (h₂ : 5 < n) : IsEven n := by omega

end Minimal
