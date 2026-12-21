/-
`reading_of% (@Claim) (@Decl)`: the manuscript reading of a statement claim.

A statement claim states `S ↔ R` (or `R ↔ S`), where `Decl` is a published
declaration, `S` is its statement or one conjunct of it, and `R` is the
manuscript's version of `S` transcribed in Lean. The term elaborates to `R`,
the side of `Claim`'s statement that is not `S`, and fails unless `Claim`'s
statement is such an `↔`, up to reducible unfolding. The whole statement is
tried first; then each conjunct, from the left, after splitting nested `∧`.
Only statements are read: neither proof is used.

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

/-- The conjuncts of `e` after splitting nested `∧`, from the left, each with its path from `e`:
`1` for `.1`, `2` for `.2`. A statement that is no conjunction is its one conjunct, at the empty path. -/
partial def conjuncts (e : Expr) (path : Array Nat := #[]) : MetaM (Array (Array Nat × Expr)) := do
  match (← whnfR e).consumeMData.and? with
  | some (a, b) => return (← conjuncts a (path.push 1)) ++ (← conjuncts b (path.push 2))
  | none => return #[(path, e)]

/-- The reading of `claim` against the statement `decl`, and the path of the conjunct it compares:
empty when it compares the whole statement. -/
def readingOf? (claim decl : Expr) : MetaM (Option (Expr × Array Nat)) := do
  if let some reading ← otherSide? claim decl then
    return some (reading, #[])
  for (path, conjunct) in ← conjuncts decl do
    if path.isEmpty then
      continue
    if let some reading ← otherSide? claim conjunct then
      return some (reading, path)
  return none

elab "reading_of% " claim:term:max decl:term:max : term => do
  let c ← elabTerm claim none
  let d ← elabTerm decl none
  let claimType ← instantiateMVars (← inferType c)
  let declType ← instantiateMVars (← inferType d)
  let some (reading, _) ← readingOf? claimType declType
    | throwError "reading_of%: the statement of {c} is not an `↔` with the statement of {d}, or one of its conjuncts, on one side"
  instantiateMVars reading

end Refuto.Fuzz.Reading
