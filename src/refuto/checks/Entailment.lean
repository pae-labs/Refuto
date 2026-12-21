/-
`entailment_of% (@Claim) (@Decl)`: the implication `S → R` of a statement claim.

For a statement claim `S ↔ R` (or `R ↔ S`), where `S` is `Decl`'s statement or
one conjunct of it (`Refuto.Fuzz.Reading`), elaborate to `S → R` from `Claim`'s
own statement so any universe parameters shared between `S` and `R` stay unified,
without referencing either `Claim`'s or `Decl`'s proof term.

Inlined after `Reading.lean` for referenced subjects with foreign axioms; needs
`import Lean`.
-/
namespace Refuto.Fuzz.Entailment

open Lean Elab Term Meta

def sidePair? (claim part : Expr) : MetaM (Option (Expr × Expr)) := do
  let some (lhs, rhs) := claim.consumeMData.iff? | return none
  if ← withReducible (isDefEq lhs part) then
    return some (lhs, rhs)
  if ← withReducible (isDefEq rhs part) then
    return some (rhs, lhs)
  return none

def entailmentOf? (claim decl : Expr) : MetaM (Option Expr) := do
  if let some (premise, reading) ← sidePair? claim decl then
    return some (mkForall `_ .default premise reading)
  for (path, conjunct) in ← Refuto.Fuzz.Reading.conjuncts decl do
    if path.isEmpty then
      continue
    if let some (premise, reading) ← sidePair? claim conjunct then
      return some (mkForall `_ .default premise reading)
  return none

elab "entailment_of% " claim:term:max decl:term:max : term => do
  let c ← elabTerm claim none
  let d ← elabTerm decl none
  let claimType ← instantiateMVars (← inferType c)
  let declType ← instantiateMVars (← inferType d)
  let some arrow ← entailmentOf? claimType declType
    | throwError "entailment_of%: the statement of {c} is not an `↔` with the statement of {d}, or one of its conjuncts, on one side"
  instantiateMVars arrow

end Refuto.Fuzz.Entailment
