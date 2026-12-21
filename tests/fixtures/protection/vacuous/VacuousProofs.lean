import GraphProtection.VacuousInterface

/-! The supplied proofs of the vacuous fixture (#334). -/

namespace Refuto.GraphProtection.Vacuous

open Refuto.GraphProtection

theorem weak_original {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Weak original G := fun h => h

theorem restated_original : Restated original := fun h => h

theorem pinned_original : Pinned original := rfl

theorem challenge_protects : ∀ P : Predicate, Challenge P → Weak P star := fun _ _ h => h

theorem restated_protects : ∀ P : Predicate, Restated P → Weak P star := fun _ h => h

theorem pinned_protects : ∀ P : Predicate, Pinned P → Weak P star := fun _ _ h => h

end Refuto.GraphProtection.Vacuous
