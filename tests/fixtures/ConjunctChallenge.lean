/-
A published declaration whose statement is a nested conjunction, closed by
`sorry` as a challenge module closes it. ConjunctSolution.lean declares the
same names and proves it. Core Lean only: run with REFUTO_LEAN=<lean>.
-/
namespace Refuto.Fuzz.ConjunctChallenge

def A : Prop := True
def B : Prop := 1 + 1 = 2
def C (n : Nat) : Prop := n = n

theorem published : A ∧ (B ∧ C 3) ∧ ∀ n : Nat, C n := sorry

end Refuto.Fuzz.ConjunctChallenge
