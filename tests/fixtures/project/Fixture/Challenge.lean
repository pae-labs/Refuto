namespace Fixture
theorem false_claim : ∀ n : Nat, n = 0 := by sorry
theorem add_zero' (n : Nat) : n + 0 = n := by sorry
end Fixture

theorem «ℕ» : ∀ n : Nat, True → n = 0 := by sorry

export Fixture (false_claim)
