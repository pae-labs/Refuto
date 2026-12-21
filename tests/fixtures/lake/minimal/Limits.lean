-- fuzz-upstream: minimal
-- fuzz-close: (simp [Minimal.IsEven] at *; done)
import Minimal.Challenge

/-!
A second reading of the minimal fixture (tests/fixtures/lake/minimal), for the cases where a test stops short
rather than finds something; limits.json binds both claims to `Minimal.bounded`.

* `even_unfolds` restates the release's `IsEven`, so step 2 holds at every number and its search runs until its
  budget ends: a normal cutoff.
* `bounded_reading` reads `Minimal.bounded` with its hypotheses. Every guard value of `IsEven n` (0 to 3) makes
  `5 < n` false, so guarded edits find no reachable guard.
-/
namespace Refuto.Fuzz.Oracle.Limits

theorem even_unfolds (n : Nat) : Minimal.IsEven n ↔ n % 2 ≤ 1 := sorry

theorem bounded_reading : (type_of% @Minimal.bounded) ↔
    (∀ n : Nat, n < 2 → 5 < n → Minimal.IsEven n) := sorry

end Refuto.Fuzz.Oracle.Limits
