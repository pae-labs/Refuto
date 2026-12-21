namespace Fixture.Copy
def zero : Nat := 0
def R (n : Nat) : Prop := n = n
theorem copyTarget (n : Nat) : R n → R n := id
theorem copyOther : R 0 → R 0 := id
end Fixture.Copy
