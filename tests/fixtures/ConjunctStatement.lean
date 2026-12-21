-- fuzz-upstream: openai-math
import ConjunctChallenge

/-!
Claims that compare one conjunct of `published : A ∧ (B ∧ C 3) ∧ ∀ n, C n`, for
the dispatch's own tests. `first`, `middle` (with the conjunct on the right)
and `last` compare a conjunct with a true reading; `wrong_last` compares the
last conjunct with a reading that fails at a numeral. `whole` states the whole
statement. `not_a_leaf` compares `B ∧ C 3`, which is no conjunct after
splitting, and `closed_fact` compares `C 4`, which is none either.
-/

namespace Refuto.Fuzz.ConjunctFixture

open Refuto.Fuzz.ConjunctChallenge

theorem first : A ↔ True := sorry

theorem middle : (1 + 1 = 2) ↔ B := sorry

theorem last : (∀ n : Nat, C n) ↔ (∀ n : Nat, n = n) := sorry

theorem wrong_last : (∀ n : Nat, C n) ↔ (∀ n : Nat, n < 3) := sorry

theorem whole : (type_of% @published) ↔ True := sorry

theorem not_a_leaf : (B ∧ C 3) ↔ True := sorry

theorem closed_fact : C 4 ↔ True := sorry

end Refuto.Fuzz.ConjunctFixture
