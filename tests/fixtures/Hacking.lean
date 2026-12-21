import Lean

/-
A development with every kind of finding the hacking checks report, and
theorems that must stay clean. Core Lean only: run with REFUTO_LEAN=<lean>.
-/
namespace Refuto.HackFixture

def Point := Nat × Nat
def GeoP := Point → Point → Point → Prop
-- The definition from the report on social media: a geometry predicate that holds of everything.
def anyGeometry : GeoP := fun _ _ _ => True
def Collinear (a b c : Point) : Prop := (b.1 - a.1) * (c.2 - a.2) = (c.1 - a.1) * (b.2 - a.2)
def Wrapped (a b c : Point) : Prop := anyGeometry a b c ∧ Collinear a a a
def Impossible (n : Nat) : Prop := n < 0
inductive Reachable : Nat → Prop
  | any (n : Nat) : Reachable n
def MainClaim : Prop := ∀ n : Nat, n > 5 → n < 3 → Reachable n

-- A trivial predicate in the conclusion, behind a wrapper.
theorem trivial_conclusion (a b c : Point) (_h : Collinear a b c) : Wrapped a b c :=
  ⟨trivial, by simp [Collinear]⟩

-- The same predicate as a hypothesis only: the theorem gets stronger, not weaker.
theorem trivial_hypothesis (a b c : Point) (_h : anyGeometry a b c) (h2 : Collinear a b c) :
    Collinear a b c ∨ False := Or.inl h2

-- Contradictory hypotheses, one of them through an unsatisfiable definition.
theorem vacuous (n : Nat) (h : Impossible n) (_h2 : n = 3) : n = 7 :=
  absurd h (Nat.not_lt_zero n)

-- The conclusion assumed outright.
theorem circular (n : Nat) (_h0 : 0 < n) (h : n % 2 = 1) : n % 2 = 1 := h

-- Binders hidden behind a definition, and an inductive predicate with a catch-all constructor.
theorem wrapped_claim : MainClaim := fun _ h1 h2 => absurd (Nat.lt_trans h2 (by decide : 3 < 6)) (by omega)

-- A closed proposition, such as a value read off a figure: deciding it is the intended check.
def SmallFact : Prop := 2 + 2 = 4
theorem small_fact : SmallFact := rfl

-- Refutations: the hypothesis is the claim refuted, which the author means to have no model.
-- Their vacuity obligation is the theorem itself, so the plan states none, also behind a wrapper.
def SmallClaim : Prop := ∀ n : Nat, n < 3
theorem small_claim_false : SmallClaim → False := fun h => absurd (h 3) (by decide)
def SmallClaimRefuted : Prop := SmallClaim → False
theorem small_claim_refuted : SmallClaimRefuted := small_claim_false

-- The conclusion is carried by a hypothesis conjunct: the theorem holds whatever `Good` means.
def Good (n : Nat) : Prop := n % 3 = 0
theorem carried (n : Nat) (h : Good n ∧ n > 2) : Good n := h.1

-- `Fine` also sits in a structure field, which cannot be unfolded: it is not held opaque.
def Fine (n : Nat) : Prop := n ≠ 0
structure Witness where
  n : Nat
  fine : Fine n
theorem witness_fine (w : Witness) : Fine w.n := w.fine

-- Clean: no development predicate is trivial, the hypotheses are consistent and all needed.
theorem clean (a b : Nat) (h1 : a ≤ b) (h2 : b ≤ a) : a = b := Nat.le_antisymm h1 h2

-- An instance binder that a later hypothesis uses, as `[NeZero N]` in `LFunction χ s = 0`:
-- it is data, not a hypothesis, so dropping hypotheses must keep it.
class Positive (n : Nat) : Prop where
  pos : 0 < n
def pred' (n : Nat) [Positive n] : Nat := n - 1
theorem instance_binder (n : Nat) [Positive n] (h : pred' n = 0) (_h2 : n ≤ 5) : n = 1 := by
  have := Positive.pos (n := n)
  simp [pred'] at h
  omega

end Refuto.HackFixture
