/-
The solution of ConjunctChallenge.lean: the same names, and `published` proved.
-/
namespace Refuto.Fuzz.ConjunctChallenge

def A : Prop := True
def B : Prop := 1 + 1 = 2
def C (n : Nat) : Prop := n = n

theorem published : A ∧ (B ∧ C 3) ∧ ∀ n : Nat, C n := ⟨trivial, ⟨rfl, rfl⟩, fun _ => rfl⟩

end Refuto.Fuzz.ConjunctChallenge
