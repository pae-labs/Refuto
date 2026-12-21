import RetainFixture.Lib

namespace RetainFixture

/-- A retained proof that uses `unrelated`, which an edit of `f` breaks. -/
theorem dependent : f 1 = 2 ∧ 0 < f 0 := ⟨unrelated, target⟩

/-- Depends on `L` across the module boundary. -/
theorem viaL (n : Nat) : n < f n + 1 := Nat.lt_succ_of_lt (L n)

end RetainFixture
