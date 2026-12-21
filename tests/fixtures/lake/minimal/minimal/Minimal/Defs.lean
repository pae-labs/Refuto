/-! The definitions both targets use. `IsEven` carries the fixture's definition bug. -/

-- Mathlib's notation, which the search writes its natural-number objects in.
notation "ℕ" => Nat

namespace Minimal

-- No `: Prop` in the header: a `Nat` guard site needs none.
/-- Even numbers. The bug: `≤ 1` should be `= 0`, so every number counts as even. -/
abbrev IsEven (n : Nat) := n % 2 ≤ 1

/-- Admissible indices up to 10; this doc comment shares the line of its `abbrev`. -/ abbrev Admissible (n : Nat) : Prop := n ≤ 10

end Minimal
