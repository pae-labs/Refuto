-- fuzz-upstream: minimal
-- fuzz-close: (simp [Minimal.Admissible] at *; done)
import Minimal.Challenge

/-!
The manuscript's reading of the minimal fixture (src/refuto/examples/minimal); references.json binds
`three_not_even` to `Minimal.bounded` and the three statement claims to `Minimal.main`.

* `three_not_even` compares `IsEven` with the manuscript's evenness at 3: step 2 refutes it, because the
  release's `IsEven` holds of every number. It is bound apart from the readings, so that each binding tests one
  step. A separation run searches every claim of its binding at the unedited definitions too; there a claim
  refuted at the release's definitions is left out of the edits' goals, and the readings are still separated.
* `main_contract` reads the theorem as the manuscript states it, with the indices 0 and 1 admissible. The
  published proof proves it, and the guarded edit `Admissible 1 = False` separates it from the statement:
  the proof, which uses `Admissible 0` only, survives the edit, and the reading fails there.
* `main_one_admissible` is a second transcription of the same reading; the edit separates it too, so the edit
  has two witnesses.
* `main_weak` is the statement itself, which the published proof proves under every edit.
-/
namespace Refuto.Fuzz.Oracle.Reference

theorem three_not_even : ¬ Minimal.IsEven 3 := sorry

theorem main_contract : (type_of% @Minimal.main) ↔
    ((∀ n : Nat, Minimal.IsEven (n * (n + 1))) ∧ Minimal.Admissible 0 ∧ Minimal.Admissible 1) := sorry

theorem main_one_admissible : (type_of% @Minimal.main) ↔
    (Minimal.Admissible 1 ∧ ∀ n : Nat, Minimal.IsEven (n * (n + 1))) := sorry

theorem main_weak : (type_of% @Minimal.main) ↔
    ((∀ n : Nat, Minimal.IsEven (n * (n + 1))) ∧ Minimal.Admissible 0) := sorry

end Refuto.Fuzz.Oracle.Reference
