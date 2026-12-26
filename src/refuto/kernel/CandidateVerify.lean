/- Verify a captured proof expression (`/job/proof.json`) in the Lean kernel against
   the host-rebuilt negation goal `(type_of% @<target>.{0, ...}) → False`, and write the verdict to
   `/job/verified.json` with the nonce the host made for this run. The process runs no code of the
   certificate. It does elaborate the target set's reference blocks and import the project, which are
   trusted inputs: their code could read the nonce from this file. -/
namespace Refuto.Replay
open Lean Elab Command

-- The same as in ProofVerify.lean, whose text is part of every agent attempt key (kernel/proof.py): moving it to a
-- shared file would change those keys.
-- Lean 4.32 takes its recursion limit from the runtime; newer pins pass it here.
private def addChecked (env : Environment) (opts : Options) (decl : Declaration) :
    Except Kernel.Exception Environment := by
  first
  | exact env.addDeclCore (Core.getMaxHeartbeats opts).toUSize (maxRecDepth.get opts).toUSize decl none
      (doCheck := true)
  | exact env.addDeclCore (Core.getMaxHeartbeats opts).toUSize decl none (doCheck := true)

private def report (nonce status detail : String) (axioms : Array Name := #[]) : IO Unit :=
  IO.FS.writeFile "/job/verified.json" (Json.mkObj [("nonce", toJson nonce), ("status", toJson status),
    ("detail", toJson detail), ("axioms", toJson (axioms.map toString))]).compress

elab "#refuto_replay_verify " cand:ident target:ident nonce:str : command => do
  let reject (detail : String) : CommandElabM Unit := do
    report nonce.getString "rejected" detail
    throwError "refuto.replay: {detail}"
  let targetName ← liftCoreM <| realizeGlobalConstNoOverload target
  let info ← getConstInfo targetName
  let targetType := info.instantiateTypeLevelParams (info.levelParams.map fun _ => Level.zero)
  let expected := Expr.forallE `_ targetType (mkConst ``False) .default
  let text ← IO.FS.readFile "/job/proof.json"
  let proof ← match Json.parse text >>= Refuto.Checker.decode with
    | .ok e => pure e
    | .error err => return ← reject s!"invalid proof expression: {err}"
  if proof.hasLooseBVars then
    return ← reject "unbound variable in proof"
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
    reject s!"candidate does not establish expected goal: {← (e.toMessageData opts).toString}"
  | .ok checked =>
    unless (checked.toKernelEnv.find? name).isSome do
      throwError "refuto.replay: verified declaration missing from kernel environment"
    setEnv checked
    report nonce.getString "accepted" "" (← collectAxioms name)

end Refuto.Replay
