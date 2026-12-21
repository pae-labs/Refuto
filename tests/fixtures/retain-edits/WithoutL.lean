/- `RetainFixture.Lib` with the proof of `target` changed so that it no longer uses `L`, and `L`
removed. `f` is unchanged. -/
namespace RetainFixture

def f (n : Nat) : Nat := n + 1

def h (n : Nat) : Nat := n

theorem target : 0 < f 0 := Nat.zero_lt_succ 0

theorem unrelated : f 1 = 2 := rfl

theorem h_spec : h 0 = 0 := rfl

end RetainFixture
