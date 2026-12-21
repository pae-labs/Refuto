/- The challenge of the copy-mode solution Fixture.Copy, which repeats its definitions instead of importing it. -/
namespace Fixture.Copy
-- Not the solution's `zero`: an edit of `R` that names it makes the two copies of `R` differ (#331).
def zero : Nat := 1
def R (n : Nat) : Prop := n = n
theorem copyTarget (n : Nat) : R n → R n := sorry
end Fixture.Copy
