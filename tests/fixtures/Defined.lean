-- fuzz-upstream: openai-math
import Mathlib

/-!
Claims with a binder that a hypothesis defines, for the fuzzer's own tests: the search takes the
binder's value from the hypothesis instead of enumerating it (catalog._Plan). `later`, `term` and
`function` are false and have small counterexamples; `defined_true` is true, so no candidate may
ever refute it.
-/

namespace Refuto.Fuzz.Defined

-- `p` is defined by `t`, which comes after it: false at `t = 1`, `p = 7`.
theorem later (p t : ℕ) (hp : p = 4 * t + 3) : p ≠ 7 := sorry

-- A value the search does not compute: `m` is `Nat.fib n`, false at `n = 6`.
theorem term (n m : ℕ) (hm : m = Nat.fib n) : m ≠ 8 := sorry

-- A function given as a term: false at once.
theorem function (f : ℕ → ℕ) (hf : f = fun i => i * (i + 1)) : f 2 ≠ 6 := sorry

-- True for every `t`: no candidate may refute it.
theorem defined_true (p t : ℕ) (hp : p = 2 * t) : p % 2 = 0 := sorry

end Refuto.Fuzz.Defined
