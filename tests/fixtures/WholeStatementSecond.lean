-- fuzz-upstream: openai-math
import Mathlib.Data.Nat.Basic

/-!
A second transcription of WholeStatement.lean, for the fuzzer's own tests. It
names the same published stand-in, so it elaborates only after
WholeStatement.lean. `right_reading` and `closed_fact` say what the first
transcription says; `wrong_reading` reads `n < 3` as `n < 4`.
-/

namespace Refuto.Fuzz.WholeFixtureSecond

theorem published : ∀ n : ℕ, n = n + 0 := sorry

theorem wrong_reading : (type_of% (@Refuto.Fuzz.WholeFixture.published)) ↔ (∀ (n : ℕ) (hn : 2 ≤ n), n < 4) := sorry

theorem right_reading : (type_of% (@Refuto.Fuzz.WholeFixture.published)) ↔ (∀ n : ℕ, 0 + n = n) := sorry

theorem flipped : (∀ n : ℕ, n ≤ 3) ↔ (type_of% (@Refuto.Fuzz.WholeFixture.published)) := sorry

theorem closed_fact : 2 + 2 = 4 := sorry

end Refuto.Fuzz.WholeFixtureSecond
