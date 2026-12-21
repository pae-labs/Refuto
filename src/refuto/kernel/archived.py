"""Text that earlier versions wrote into Lean files, and how the same text reads now.

Archived certificates keep the helper text they were written with. Until #78
it named the modules of the old `refuto.fuzz` package (and, in the ProofNet
runs, the `scripts/fuzz` scripts before it), in the comments and
error strings of the Lean helpers and the reference files, and in the
`fail` strings of the candidates. A reader that checks an archived file
against what the tool renders today (`render.candidate_text`,
`statement_review.frame_error`) compares `current(text)`, and Lean still runs
the file as it was written. Every pair below rewrites only a comment or a
string literal, so the rewrite changes no proof and no statement.

A helper whose code changed is kept whole instead: READINGS holds the earlier
texts of Reading.lean, as `current` reads them. A reader of an archived file
accepts the helper it was written with, and Lean runs that helper.
"""
from __future__ import annotations

RENAMED: tuple[tuple[str, str], ...] = (
    # The header comments of the helpers (kernel/, checks/, triage/).
    ("refuto.fuzz.render inlines", "refuto.kernel.render inlines"),  # Step.lean, Signature.lean
    ("refuto.fuzz.shape inlines", "refuto.kernel.render inlines"),  # Shape.lean
    ("refuto.fuzz.targets inlines", "refuto.kernel.targets inlines"),  # Reading.lean
    ("refuto.fuzz.second inlines", "refuto.triage.second inlines"),  # Agreement.lean
    ("refuto.fuzz.hacking inlines", "refuto.checks.hypotheses inlines"),  # Hacking.lean
    ("refuto.fuzz.proved inlines", "refuto.checks.statement_prove inlines"),  # Uses.lean
    ("is an error. refuto.fuzz.separation\n", "is an error. refuto.checks.statement_separate\n"),  # Gamma.lean
    # The error strings of Step.lean and of the rendered files.
    ('throwError "refuto.fuzz: this step did not close the goal"', 'throwError "refuto: this step did not close the goal"'),
    ('fail "refuto.fuzz: not refuted"', 'fail "refuto: not refuted"'),
    ('fail "refuto.fuzz: not proved"', 'fail "refuto: not proved"'),
    ("-- ==== added by refuto.fuzz: which declarations", "-- ==== added by refuto: which declarations"),
    # Before the `refuto.fuzz` package there were scripts (the ProofNet runs).
    ("scripts/fuzz/render.py inlines", "refuto.kernel.render inlines"),  # Step.lean
    ("-- ==== added by scripts/fuzz: which declarations", "-- ==== added by refuto: which declarations"),
    # The comments of two reference files, which are blocks of their target sets.
    ("closed by `sorry`. refuto.fuzz refutes\n", "closed by `sorry`. The search refutes\n"),  # Seymour.lean
    ("closed by `sorry`; refuto.fuzz refutes one\n", "closed by `sorry`; the search refutes one\n"),  # TwoDegenerate.lean
    ("refuto.fuzz.planted compiles it", "refuto.datasets.planted compiles it"),  # TwoDegenerate.lean
)


def current(text: str) -> str:
    """`text` with the old names of RENAMED replaced by the current ones."""
    for old, new in RENAMED:
        text = text.replace(old, new)
    return text


# Reading.lean before `reading_of%` learned the conjuncts of a statement (#80). The review
# certificates of stage0/fuzz-results/reading-review inline it. For a whole-statement claim both
# texts elaborate to the same reading, as the current one tries the whole statement first.
READING_BEFORE_CONJUNCTS: str = """/-
`reading_of% (@Claim) (@Decl)`: the manuscript reading of a whole-statement claim.

A whole-statement claim states `(type_of% @Decl) ↔ R`, where `Decl` is a
published declaration and `R` is the manuscript's statement transcribed in
Lean. The term elaborates to `R`, the side of `Claim`'s statement that is not
`Decl`'s statement, and fails unless `Claim`'s statement is an `↔` with
`Decl`'s statement on one side, up to reducible unfolding. Only statements are
read: neither proof is used.

refuto.kernel.targets inlines this text before the reading declarations of a
reference file; it needs `import Lean`.
-/
namespace Refuto.Fuzz.Reading

open Lean Elab Term Meta

/-- The side of `claim` that is not `decl`, when `claim` is `decl ↔ R` or `R ↔ decl`. -/
def otherSide? (claim decl : Expr) : MetaM (Option Expr) := do
  let some (lhs, rhs) := claim.consumeMData.iff? | return none
  if ← withReducible (isDefEq lhs decl) then
    return some rhs
  if ← withReducible (isDefEq rhs decl) then
    return some lhs
  return none

elab "reading_of% " claim:term:max decl:term:max : term => do
  let c ← elabTerm claim none
  let d ← elabTerm decl none
  let claimType ← instantiateMVars (← inferType c)
  let declType ← instantiateMVars (← inferType d)
  let some reading ← otherSide? claimType declType
    | throwError "reading_of%: the statement of {c} is not an `↔` with the statement of {d} on one side"
  instantiateMVars reading

end Refuto.Fuzz.Reading
"""
READINGS: tuple[str, ...] = (READING_BEFORE_CONJUNCTS,)
