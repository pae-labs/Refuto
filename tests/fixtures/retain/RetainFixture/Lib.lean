/- The original release: every proof checks. `retain-edits/` holds edited copies of this module. -/
namespace RetainFixture

def f (n : Nat) : Nat := n + 1

def h (n : Nat) : Nat := n

theorem L : ∀ n, n < f n := by
  intro n
  unfold f
  omega

theorem target : 0 < f 0 := L 0

theorem unrelated : f 1 = 2 := rfl

theorem h_spec : h 0 = 0 := rfl

end RetainFixture
