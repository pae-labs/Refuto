-- fuzz-upstream: openai-math
import Mathlib

/-!
Claims whose candidates used to fail to elaborate, or whose hypotheses or conclusion the chains
could not settle, for the fuzzer's own tests. Every claim but `elaboration_true` is false and has
a small counterexample; `elaboration_true` is true, so no candidate may ever refute it.
-/

namespace Refuto.Fuzz.Elaboration

-- An instance binder over two type variables: only pairs with a `Module` instance are candidates.
-- False at `F = V = ZMod 2`, `v = 1`.
theorem two_variables : ∀ (F : Type) [Field F] (V : Type) [AddCommGroup V] [Module F V] (v : V), v = 0 := sorry

-- An instance binder about a generated object: the prove chain proves `Fact (Nat.Prime 2)`.
theorem instance_about_an_object : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 := sorry

-- The assignment stops before `f`, which has no generator: it stays quantified. False at `n = 2`.
theorem trailing_implicit : ∀ (n : ℕ) {f : (k : ℕ) → Fin (k + 1)}, n < 2 := sorry

-- A class-valued hypothesis, proved by instance synthesis. False on any type with two elements.
theorem class_hypothesis : ∀ (X : Type) [TopologicalSpace X] (hX : T1Space X) (x y : X), x = y := sorry

-- A function property, proved by `fun_prop`. False at `c = 1`.
theorem function_property : ∀ (c : ℝ) (h : Differentiable ℝ fun x : ℝ => c * x ^ 3 + Real.exp x), c = 0 := sorry

/-- A definition of this file: the close chain unfolds it. -/
def AllSmall (s : Set ℕ) : Prop := ∀ x ∈ s, x < 3

-- No binder: false as it stands, and closed only once `AllSmall` is unfolded.
theorem unfold_needed : AllSmall {5} := sorry

theorem elaboration_true : ∀ (F : Type) [Field F] (V : Type) [AddCommGroup V] [Module F V] (v : V), v + 0 = v := sorry

end Refuto.Fuzz.Elaboration
