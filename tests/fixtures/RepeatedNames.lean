-- fuzz-upstream: openai-math
import Mathlib

/-!
Claims in which two binders share a name, for the fuzzer's own tests: a named argument cannot
reach the earlier binder, so the search passes their objects by position. A later binder of the
name shadows the earlier one in what follows it. `shadowed`, `shadowed_type`,
`repeated_hypothesis` and `repeated_type` are false and have small counterexamples; `repeated_true` is true, so no
candidate may ever refute it.
-/

namespace Refuto.Fuzz.RepeatedNames

-- False at the first `s = 0`, the second `s = 3`: the conclusion is about the second.
theorem shadowed : ∀ (s : ℕ) (hs : s < 2) (s : ℕ), s < 3 := sorry

-- False at `s = 2` and the element `1 : Fin 2`: the type of the second `s` is about the first.
theorem shadowed_type : ∀ (s : ℕ) (s : Fin s), s.val = 0 := sorry

-- False at `n = 2`, `m = 1`: two hypotheses of the same name, each proved by the prove chain.
theorem repeated_hypothesis : ∀ (n : ℕ) (hs : 0 < n) (m : ℕ) (hs : m < n), m = 0 := sorry

-- False at a second `α` with two elements: the objects are pool types such as `Fin 2`, applications
-- that go in parentheses when passed by position.
theorem repeated_type : ∀ (α : Type) [Fintype α] (α : Type) [Fintype α], Fintype.card α ≤ 1 := sorry

theorem repeated_true : ∀ (s : ℕ) (s : ℕ), s + 0 = s := sorry

end Refuto.Fuzz.RepeatedNames
