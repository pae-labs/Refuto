import MinimalProtection.Interface

/-! Supplied proofs for the minimal protection spec. -/

namespace Refuto.MinimalProtection

theorem original_challenge : Challenge original := fun n => Minimal.main.1 n

theorem original_agrees (n : Nat) : Agrees original n := Minimal.main.1 n

theorem two_protected (P : Predicate) (h : Challenge P) : Agrees P two := h two

end Refuto.MinimalProtection
