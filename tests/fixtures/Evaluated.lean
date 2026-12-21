-- fuzz-upstream: openai-math
import Mathlib

/-!
Statements whose hypotheses the search evaluates in Python (kernel.evaluate), for the fuzzer's own
tests: every part of the evaluator's language over ℕ, ℤ, ℚ and ℝ, with the edge cases where Lean's
arithmetic differs from school arithmetic (truncated subtraction, division by zero, Euclidean
division of negative integers). The conclusions are `False`, so that the statement at a
candidate's objects is its hypotheses implying `False`.
-/

namespace Refuto.Fuzz.Evaluated

theorem nat_sub (m n : ℕ) (h : m - n = 0) (h' : n - m ≠ 1) : False := sorry
theorem nat_div (m n : ℕ) (h : m / n + m % n < 2) : False := sorry
theorem int_div (a b : ℤ) (h : a / b = 1) (h' : a % b ≤ 1) : False := sorry
theorem int_neg (a : ℤ) (h : -a + 2 < a ^ 2) : False := sorry
theorem rat_ops (x y : ℚ) (h : x / y ≤ x - 1) : False := sorry
theorem real_ops (x : ℝ) (n : ℕ) (h : (n : ℝ) / 2 < x ^ n) : False := sorry
theorem prime_dvd (p q : ℕ) (hp : Nat.Prime p) (hq : p ∣ q + 1) : False := sorry
theorem parity (a : ℤ) (b : ℕ) (h : Even a ∨ Odd b) (h' : ¬ (a > 1 ∧ b ≥ 2)) : False := sorry
theorem card {G : Type} [Fintype G] (n : ℕ) (h : Fintype.card G = n + 1) : False := sorry
theorem nat_card {G : Type} (n : ℕ) (h : Nat.card G ≤ n) : False := sorry
theorem primes (p q : Nat.Primes) (h : (p : ℕ) * q < 10) : False := sorry
theorem connectives (m n : ℕ) (h : m < n ↔ n ∣ m) (h' : m = 1 → n = 2) : False := sorry
theorem casts (a : ℤ) (n : ℕ) (h : ((n : ℤ) : ℝ) - a > ((1 / 2 : ℚ) : ℝ)) : False := sorry
theorem int_dvd (a b : ℤ) (h : a ∣ b - 1) (h' : b ≥ a) : False := sorry

end Refuto.Fuzz.Evaluated
