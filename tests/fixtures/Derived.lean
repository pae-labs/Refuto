-- fuzz-upstream: openai-math
import Mathlib

/-!
Claims whose counterexamples only derived generators reach: a subtype (a structure
with a proof field), a finite set, a function between number types, an option and a
list. Each is false, and `ok` is true, so no candidate may ever refute it.
-/

namespace Refuto.Fuzz.Derived

theorem subtype_small : ∀ (p : {n : ℕ // 2 ≤ n}), p.val < 3 := sorry

theorem finset_small : ∀ (s : Finset (Fin 3)), s.card ≤ 2 := sorry

theorem monotone_at_zero : ∀ (f : ℕ → ℤ), f 0 ≤ f 1 := sorry

theorem option_some : ∀ (o : Option Bool), o.isSome := sorry

theorem list_short : ∀ (l : List (Fin 2)), l.length < 2 := sorry

theorem ok : ∀ (s : Finset (Fin 2)) (b : Bool), s.card ≤ 2 ∧ (b || !b) := sorry

end Refuto.Fuzz.Derived
