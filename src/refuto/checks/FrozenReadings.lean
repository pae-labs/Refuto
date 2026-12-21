/- Freeze the expression chosen in the unedited build; replay does not re-match its agreement. -/
namespace Refuto.Fuzz.FrozenReadings
open Lean Elab Command Term Meta

private def localDependencies (env : Environment) (e : Expr) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := e.getUsedConstants
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if (env.getModuleIdxFor? n).isSome || seen.contains n then continue
    seen := seen.insert n
    if let some info := env.find? n then
      for dep in info.getUsedConstantsAsSet do todo := todo.push dep
  return seen

elab "#refuto_freeze_reading " claim:ident stmt:ident : command => liftTermElabM do
  let c ← realizeGlobalConstNoOverload claim
  let s ← realizeGlobalConstNoOverload stmt
  let decl ← mkConstWithFreshMVarLevels s
  let claimType := (← getConstInfo c).type
  let some (reading, _) ← Reading.readingOf? claimType (← inferType decl)
    | throwError "{c} does not compare a reading with {s}"
  let env ← getEnv
  let .ok payload := Refuto.Checker.encode env env reading
    | throwError "cannot encode pinned reading for {c}"
  let deps := (localDependencies env reading).toList.map (·.toString)
  IO.println s!"refuto.frozen.reading\t{(Json.mkObj [("claim", toJson c.toString), ("expr", payload), ("dependencies", toJson deps)]).compress}"

elab "#refuto_reference_ranges " first:num last:num : command => do
  let env ← getEnv
  for (name, _) in env.constants.map₂.toList do
    let some entry ← findDeclarationRanges? name | continue
    let r := entry.range
    if first.getNat ≤ r.pos.line && r.endPos.line ≤ last.getNat then
      IO.println s!"refuto.frozen.range\t{(Json.mkObj [("declaration", toJson name.toString), ("start", toJson (r.pos.line - first.getNat)), ("end", toJson (r.endPos.line - first.getNat))]).compress}"
  IO.println "refuto.frozen.end"

elab "refuto_frozen_reading% " payload:str : term => do
  match Json.parse payload.getString >>= Refuto.Checker.decode with
  | .error err => throwError "invalid frozen reading: {err}"
  | .ok e =>
    let params := (collectLevelParams {} e).params.toList
    let e := e.instantiateLevelParams params (← params.mapM fun _ => mkFreshLevelMVar)
    unless ← isProp e do throwError "frozen reading is not a proposition"
    return e

end Refuto.Fuzz.FrozenReadings
