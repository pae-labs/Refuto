/- `RetainFixture.Lib` with `f` and `h` edited. The edit of `f` breaks the unrelated proof
`unrelated`; the edit of `h` breaks the statement of `h_spec`. `target` still checks. -/
namespace RetainFixture

def f (n : Nat) : Nat := n + 2

def h (b : Bool) : Nat := if b then 1 else 0

theorem L : ∀ n, n < f n := by
  intro n
  unfold f
  omega

theorem target : 0 < f 0 := L 0

theorem unrelated : f 1 = 2 := rfl

theorem h_spec : h 0 = 0 := rfl

end RetainFixture
