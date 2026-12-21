-- fuzz-upstream: openai-math
import Mathlib.Data.Nat.Basic

/-!
Whole-statement claims with known answers, for the fuzzer's own tests.
`published` stands for a published declaration. `wrong_reading` and
`flipped` state it against readings that fail at small numerals;
`right_reading` states it against a true reading. `closed_fact` is closed and
true.
-/

namespace Refuto.Fuzz.WholeFixture

theorem published : ∀ n : ℕ, n + 0 = n := sorry

theorem wrong_reading : (type_of% (@published)) ↔ (∀ (n : ℕ) (hn : 2 ≤ n), n < 3) := sorry

theorem right_reading : (type_of% (@published)) ↔ (∀ n : ℕ, 0 + n = n) := sorry

theorem flipped : (∀ n : ℕ, n < 4) ↔ (type_of% (@published)) := sorry

theorem closed_fact : 2 + 2 = 4 := sorry

end Refuto.Fuzz.WholeFixture
