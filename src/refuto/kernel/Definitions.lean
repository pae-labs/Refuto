/-
`#fuzz_definitions <name>`: print one `refuto.definitions.of` record with the full name of the
constant and the project's own definitions that its type uses, directly or through other
definitions, each printed after the ones it uses.

A definition is the project's own when its module is built neither by the toolchain nor by a Lake
package (`.lake/packages`). Definitions of the current file are followed but not printed: the reader
already has the file. The text is what Lean prints for the elaborated terms, so it has no source
comments. Theorems are neither followed nor printed. A proof inside a term prints as `⋯`, or as the name of the
auxiliary theorem Lean made of it.
A recursive definition prints as its unfolding equation instead of its compiled recursor. Lean cannot
generate that equation for every recursive definition (one by a dependent `match` written in tactic
mode, say); such a definition prints as its compiled value, with the auxiliary functional that holds its
body unfolded, and the command still prints its record.

refuto.kernel inlines this text after the imports of a statement file; it needs `import Lean`.
-/
namespace Refuto.Fuzz.Definitions

open Lean Elab Command Meta

/-- Is `mod` built by the toolchain or by a Lake package? -/
private def external (mod : Name) : IO Bool := do
  let path ← IO.FS.realPath (← findOLean mod)
  let parts := path.components
  if (parts.zip (parts.drop 1)).contains (".lake", "packages") then return true
  let some root := (← IO.appDir).parent | return false
  return (← IO.FS.realPath root).components.isPrefixOf parts

/-- The declaration a reader would look up for `name`: a constructor, recursor or projection belongs to its type. -/
private def owner (name : Name) : MetaM Name := do
  let env ← getEnv
  match env.find? name with
  | some (.ctorInfo c) => return c.induct
  | some (.recInfo r) => return r.getMajorInduct
  | _ => return (env.getProjectionStructureName? name).getD name

/-- The text of `name`, and the terms whose constants it uses. `none` for a theorem. -/
private def describe (name : Name) : MetaM (Option (String × Array Expr)) := do
  let show' (e : Expr) : MetaM String := return (← ppExpr e).pretty 110
  let info ← getConstInfo name
  let type ← show' info.type
  match info with
  | .defnInfo d =>
    let recursive ← isRecursiveDefinition name
    -- An error here would end the command before its record. A runtime limit is not caught.
    let eqn? ← if recursive then
        try getUnfoldEqnFor? name (nonRec := true) catch _ => pure none
      else pure none
    if let some eqn := eqn? then
      let law := (← getConstInfo eqn).type
      return some (s!"def {name} : {type}\nwith equation {← show' law}", #[info.type, law])
    -- Without its equation, a recursive definition shows its body inside the recursor: the auxiliary
    -- functional (`_f`, `_unary`) that holds the body is unfolded.
    let value ← if recursive then deltaExpand d.value (fun aux => aux.getPrefix == name && aux.isInternal)
      else pure d.value
    return some (s!"def {name} : {type} :=\n{← show' value}", #[info.type, value])
  | .inductInfo i =>
    let mut text := s!"{if isStructure (← getEnv) name then "structure" else "inductive"} {name} : {type}"
    let mut uses := #[info.type]
    for c in i.ctors do
      let ctor := (← getConstInfo c).type
      text := text ++ s!"\n| {c} : {← show' ctor}"
      uses := uses.push ctor
    return some (text, uses)
  | .axiomInfo _ => return some (s!"axiom {name} : {type}", #[info.type])
  | .opaqueInfo _ => return some (s!"opaque {name} : {type}", #[info.type])
  | _ => return none

private partial def visit (seen : IO.Ref NameSet) (outside : IO.Ref (NameMap Bool)) (out : IO.Ref (Array String))
    (e : Expr) : MetaM Unit := do
  for used in e.getUsedConstants do
    let name ← owner used
    if (← seen.get).contains name then continue
    seen.modify (·.insert name)
    let env ← getEnv
    let mod? := (env.getModuleIdxFor? name).bind fun i => env.header.moduleNames[i.toNat]?
    if let some mod := mod? then
      let known ← match (← outside.get).find? mod with
        | some known => pure known
        | none => do
          let known ← external mod
          outside.modify (·.insert mod known)
          pure known
      if known then continue
    let some (text, uses) ← describe name | continue
    for use in uses do visit seen outside out use
    -- An auxiliary definition, such as a compiled `match`, prints inside the terms that use it.
    if mod?.isSome && !name.isInternalDetail then out.modify (·.push text)

elab "#fuzz_definitions " id:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverload id
  let out ← IO.mkRef #[]
  let seen ← IO.mkRef (({} : NameSet).insert name)
  let outside ← IO.mkRef ({} : NameMap Bool)
  liftTermElabM <| withOptions (fun o => pp.maxSteps.set (pp.deepTerms.set o true) 1000000) do
    visit seen outside out (← getConstInfo name).type
  let record := Json.mkObj [("const", toJson name.toString), ("definitions", toJson (← out.get))]
  IO.println s!"refuto.definitions.of\t{record.compress}"

end Refuto.Fuzz.Definitions
