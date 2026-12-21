/- A proposed rule's proof reaches the obligations file as a structured expression (`ProofExpr.lean`), never as
   source. The host adds it as a theorem of the goal it stated itself, through the kernel; a proof that does not
   decode or that the kernel rejects adds nothing, and the obligation that cites it does not check. -/
namespace Refuto.Protection
open Lean Elab Command

def addProposed (name goal candidate : Name) (text : String) : CommandElabM Unit := do
  let proof ← match Json.parse text >>= Refuto.Checker.decode with
    | .ok e => pure e
    | .error detail => throwError "the proposed proof does not decode: {detail}"
  if proof.hasLooseBVars then
    throwError "unbound variable in the proposed proof"
  let type := mkApp (mkConst goal) (mkConst candidate)
  let decl := Declaration.thmDecl { name, levelParams := [], type, value := proof }
  liftCoreM <| withOptions (debug.skipKernelTC.set · false) (addDecl decl)

end Refuto.Protection
