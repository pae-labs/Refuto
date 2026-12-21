import GraphProtection.Interface

/-!
A frozen interface whose protections hold for trivial reasons (tests/checks/test_statement_protect.py, #334):
the reference `Weak` holds of every predicate, `Restated` is the reference at the star, and `Pinned` admits
only the original definition.
-/

namespace Refuto.GraphProtection.Vacuous

open Refuto.GraphProtection

/-- A reference template that every predicate satisfies. -/
def Weak (P : Predicate) {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Prop :=
  P _ 2 G → P _ 2 G

/-- A member that restates the reference at the star. -/
def Restated (P : Predicate) : Prop := Weak P star

/-- `IsDegenerate` written out again, so that `Pinned` does not name the abstracted constant. -/
def copy : Predicate := fun _ r G => ∀ s, s.Nonempty → ∃ v ∈ s, (TwoDegenerateGraphs.neighborsWithin G s v).card ≤ r

/-- A member that admits only the original definition. -/
def Pinned (P : Predicate) : Prop := P = copy

end Refuto.GraphProtection.Vacuous
