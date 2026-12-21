module

public import Init

public section

namespace Papers.Demo

/-- A theorem with no hypotheses. -/
theorem refl_true (n : Nat) : n = n := rfl

/-- A contradictory hypothesis: the statement is vacuous. -/
theorem from_false (h : False) : 1 = 1 := h.elim

/-- Uses only the permitted axioms. -/
theorem classical_or (p : Prop) : p ∨ ¬p := Classical.em p

/-- An axiom outside the permitted list: the proof is not trusted. -/
axiom given : 2 = 2

theorem cited : 2 = 2 := given

/-- A PaperLib-style megatheorem: the axiom `<theorem>.megatheoremAx`, and the theorem proved from it. -/
private axiom bad.megatheoremAx : ∀ (n : Nat), n < 0 → n = n

theorem bad : ∀ (n : Nat), n < 0 → n = n := bad.megatheoremAx

theorem uses_bad (n : Nat) (h : n < 0) : n = n := bad n h

end Papers.Demo
