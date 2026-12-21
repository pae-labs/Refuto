/-
`#fuzz_claims <namespace>`: print a `refuto.claims` record with the namespace and the full
names of the theorems declared in this file under it whose proof uses an explicit `sorry`
(`sorryAx _ false`): the claims of a reference, as Lean sees them. A private theorem is listed
under the name it was written with. Internal names (auxiliary `_proof_` lemmas, equation
lemmas) are left out, and so is a proof that uses `sorry` only where elaboration failed
(`sorryAx _ true`): that is a broken declaration, which the error in the log reports.

refuto.kernel.render inlines this text after the imports of a signature file, so that
refuto.kernel.targets can check that the claims the oracle reader found are all of them; it
needs `import Lean`.
-/
namespace Refuto.Fuzz.Claims

open Lean Elab Command

private def explicitSorry (e : Expr) : Bool :=
  (e.find? fun s => s.isAppOf ``sorryAx && s.getAppNumArgs ≥ 2 && (s.getArg! 1).isConstOf ``Bool.false).isSome

elab "#fuzz_claims " id:ident : command => do
  let ns := id.getId
  let claims := (← getEnv).constants.map₂.foldl (init := #[]) fun acc name info =>
    let user := (privateToUserName? name).getD name
    match info with
    | .thmInfo val =>
      if ns.isPrefixOf user && user != ns && !user.isInternalDetail && explicitSorry val.value then
        acc.push user.toString
      else acc
    | _ => acc
  let record := Json.mkObj [("namespace", toJson ns.toString), ("claims", toJson (claims.qsort (· < ·)))]
  IO.println s!"refuto.claims\t{record.compress}"

end Refuto.Fuzz.Claims
