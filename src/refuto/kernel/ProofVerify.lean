/- This process receives only a structured expression, never a tactic, a worker
   module, a claimed declaration type, or a claimed axiom report. -/
namespace Refuto.Checker
open Lean Elab Command

-- Lean 4.32 takes its recursion limit from the runtime; newer pins pass it here.
private def addChecked (env : Environment) (opts : Options) (decl : Declaration) :
    Except Kernel.Exception Environment := by
  first
  | exact env.addDeclCore (Core.getMaxHeartbeats opts).toUSize (maxRecDepth.get opts).toUSize decl none
      (doCheck := true)
  | exact env.addDeclCore (Core.getMaxHeartbeats opts).toUSize decl none (doCheck := true)

private def verifyExpr (allowed : List Name) (uses : Environment → Name → Option Bool)
    (heartbeats depth : Nat) (proof : Expr) : CommandElabM Unit := do
  if proof.hasLooseBVars then
    return ← respond "rejected" "unbound variable in proof"
  let env ← getEnv
  let some (.defnInfo expected) := env.find? `Refuto.Checker.expected |
    throwError "missing host-defined expected type"
  let name := `Refuto.Checker.checked
  let decl := Declaration.thmDecl {
    name, levelParams := expected.levelParams, type := expected.value, value := proof
  }
  let opts := maxRecDepth.set (maxHeartbeats.set (debug.skipKernelTC.set (← getOptions) false) heartbeats) depth
  match addChecked env opts decl with
  | .error .deterministicTimeout
  | .error .deepRecursion
  | .error .excessiveMemory
  | .error .interrupted =>
    respond "interrupted" "the kernel exceeded a resource limit"
  | .error e =>
    respond "rejected" (← (e.toMessageData opts).toString)
  | .ok checked =>
    unless (checked.toKernelEnv.find? name).isSome do
      throwError "checked declaration missing from kernel environment"
    setEnv checked
    let axioms ← collectAxioms name
    let bad := axioms.filter (!allowed.contains ·)
    if !bad.isEmpty then
      respond "rejected" s!"disallowed axioms: {String.intercalate " " (bad.toList.map toString)}"
    else
      respond "accepted" "" [
        ("axioms", toJson (axioms.map toString)),
        ("uses_designated_evidence", toJson (uses checked name))]

def verify (allowed : List Name) (uses : Environment → Name → Option Bool)
    (heartbeats depth : Nat) : CommandElabM Unit := do
  let text ← IO.FS.readFile "/input/proof.json"
  match Json.parse text >>= decode with
  | .ok proof => verifyExpr allowed uses heartbeats depth proof
  | .error detail => respond "rejected" detail

end Refuto.Checker
