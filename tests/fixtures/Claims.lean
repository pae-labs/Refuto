-- fuzz-upstream: openai-math
import Mathlib.Data.Nat.Basic

/-!
Claims with known answers, for the fuzzer's own tests. `small` and `rel_symm`
are false and have small counterexamples; `add_zero'` is true, so no candidate
may ever refute it.
-/

namespace Refuto.Fuzz.Fixture

theorem small : ∀ (n : ℕ) (hn : 2 ≤ n), n < 3 := sorry

theorem add_zero' : ∀ n : ℕ, n + 0 = n := sorry

theorem rel_symm : ∀ (n : ℕ) (r : Fin n → Fin n → Prop) [DecidableRel r] (u v : Fin n),
    r u v → r v u := sorry

end Refuto.Fuzz.Fixture
