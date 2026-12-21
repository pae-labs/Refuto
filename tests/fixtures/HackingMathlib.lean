import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.FLT.Basic
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-
The hacking checks on a development that uses Mathlib: instance binders
(`[NeZero n]`, `[Fact p.Prime]`), Mathlib types (`ZMod`, groups), and the
Mathlib-only steps of the tactic chain. Run with REFUTO_LEAN=<lean> and
REFUTO_MATHLIB=<a Lake package that builds these imports>.
-/
namespace Refuto.HackMathlib

-- Holds of every group: a placeholder for a real property.
def IsGoodGroup (G : Type*) [Group G] : Prop := ∀ g : G, g * g⁻¹ = 1
-- Holds of no group.
def Exotic (G : Type*) [Group G] : Prop := ∃ g : G, g * g⁻¹ ≠ 1
-- A real property, neither trivially true nor trivially false.
def IsUnitMod (n : ℕ) (x : ZMod n) : Prop := IsUnit x

-- The placeholder in the conclusion: hacking.
theorem every_group_good (G : Type*) [Group G] [Fintype G] (_h : Fintype.card G = 6) :
    IsGoodGroup G := fun g => mul_inv_cancel g

-- An unsatisfiable hypothesis through a Mathlib definition: vacuous.
theorem exotic_vacuous (G : Type*) [Group G] (h : Exotic G) : (1 : G) = 1 ∧ False := by
  obtain ⟨g, hg⟩ := h
  exact absurd (mul_inv_cancel g) hg

-- Instance binders that later binders use: `x : ZMod n` needs nothing, but
-- `IsUnitMod n x` and the conclusion use `[NeZero n]` through `ZMod.val`.
theorem instance_binders (n : ℕ) [NeZero n] (x : ZMod n) (hx : x.val = 0) (_h2 : n ≤ 5) :
    x = 0 := (ZMod.val_eq_zero x).mp hx

-- An assumption hidden in a `[Fact …]` instance binder contradicts a hypothesis.
theorem fact_vacuous (p : ℕ) [hp : Fact (p < 2)] (h1 : p = 3) : p ≠ p := by
  subst h1
  exact absurd hp.out (by decide)

-- Contradictory hypotheses that only arithmetic on ℝ shows: `norm_num [ratio] at *` proves them.
def ratio : ℝ := 3 / 2
theorem real_vacuous (x : ℝ) (h : ratio = 1) : x = 0 := by norm_num [ratio] at h

-- A propositional contradiction through a definition: `tauto` proves it.
def EvenNat (n : ℕ) : Prop := n % 2 = 0
theorem prop_vacuous (n : ℕ) (h : EvenNat n ∧ ¬ EvenNat n) : n = 1 := absurd h.1 h.2

-- Clean: a real predicate, used in both places.
theorem clean (n : ℕ) (x y : ZMod n) (hx : IsUnitMod n x) (hy : IsUnitMod n y) :
    IsUnitMod n (x * y) := IsUnit.mul hx hy

-- Library-head reading: FermatLastTheorem unfolds through two Mathlib definitions.
theorem flt : FermatLastTheorem := by sorry

-- Pure-library relational definition: unfolds without a false `restates` finding.
theorem id_injective : Function.Injective (@id ℕ) := fun _ _ h => h

-- Development definition behind a library head: `embed` is held `opaque`, so the plan stays untouched.
def embed (n : ℕ) : ℕ := n
theorem embed_injective : Function.Injective embed := fun _ _ h => h

-- Zero-obligation statements read to their end (`library_head = ""`).
theorem nat_add_zero : ∀ n : ℕ, n + 0 = n := Nat.add_zero
theorem two_ne_three : (2 : ℕ) ≠ 3 := by decide
theorem not_false_eq : ¬ (1 = 2) := by decide

-- Partial read: `Surjective` hides no hypotheses (`library_head = ""`), while `FermatLastTheorem` does.
theorem hyp_then_surjective (h : 1 = 1) : Function.Surjective (@id ℕ) := fun n => ⟨n, rfl⟩
theorem hyp_then_flt (h : 1 = 1) : FermatLastTheorem := by sorry

end Refuto.HackMathlib
