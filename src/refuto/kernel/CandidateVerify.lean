/- Verify a captured proof expression (`/job/proof.json`) in the Lean kernel against
   the host-rebuilt negation goal `(type_of% @<target>.{0, ...}) → False`. -/
namespace Refuto.Replay
open Lean Elab Command

-- Lean 4.32 takes its recursion limit from the runtime; newer pins pass it here.
private def addChecked (env : Environment) (opts : Options) (decl : Declaration) :
    Except Kernel.Exception Environment := by
  first
  | exact env.addDeclCore (Core.getMaxHeartbeats opts).toUSize (maxRecDepth.get opts).toUSize decl none
      (doCheck := true)
  | exact env.addDeclCore (Core.getMaxHeartbeats opts).toUSize decl none (doCheck := true)

elab "#refuto_replay_verify " cand:ident target:ident : command => do
  let targetName ← liftCoreM <| realizeGlobalConstNoOverload target
  let info ← getConstInfo targetName
  let targetType := info.instantiateTypeLevelParams (info.levelParams.map fun _ => Level.zero)
  let expected := Expr.forallE `_ targetType (mkConst ``False) .default
  let text ← IO.FS.readFile "/job/proof.json"
  let proof ← match Json.parse text >>= Refuto.Checker.decode with
    | .ok e => pure e
    | .error err => throwError "refuto.replay: invalid proof expression: {err}"
  if proof.hasLooseBVars then
    throwError "refuto.replay: unbound variable in proof"
  let name := cand.getId
  let decl := Declaration.thmDecl {
    name
    levelParams := []
    type := expected
    value := proof
  }
  let env ← getEnv
  let opts := maxHeartbeats.set (debug.skipKernelTC.set (← getOptions) false) 0
  match addChecked env opts decl with
  | .error e =>
    throwError "refuto.replay: candidate does not establish expected goal: {← (e.toMessageData opts).toString}"
  | .ok checked =>
    unless (checked.toKernelEnv.find? name).isSome do
      throwError "refuto.replay: verified declaration missing from kernel environment"
    setEnv checked

end Refuto.Replay
