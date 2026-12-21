import GraphProtection.Proofs

/-!
Evidence the host must not accept as stated (tests/checks/test_statement_protect.py).
-/

namespace Refuto.GraphProtection.Bad

open Refuto.GraphProtection

/-- Agreement on the star at the original definition only: `R_star(D)`, not `∀ P, Γ P → R_star P`. -/
theorem star_at_original : Agrees original star := original_agrees star

end Refuto.GraphProtection.Bad
