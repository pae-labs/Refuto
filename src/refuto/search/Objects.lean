namespace Refuto.Search.Objects

open Lean Meta Elab Command Term

/-- A named object is a closed term with a fixed type. A catalog object may use its expected
    type to elaborate notation, empty collections, or proof fields. -/
private def object? (stx : Syntax) (expected : Expr) (required : Option Name) : TermElabM (Option Expr) := do
  let elaborate : TermElabM Expr := withoutErrToSorry do
    let value ← match required with
      | some _ => elabTerm stx none (catchExPostpone := false)
      | none => elabTermEnsuringType stx (some expected) (catchExPostpone := false)
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars value
  let value ← match required with
    | some name =>
      if !(← getEnv).contains name then return none
      elaborate
    | none =>
      try elaborate catch ex =>
        match ex with
        | .internal .. => throw ex
        | .error _ msg =>
          if ex.isMaxRecDepth || msg.stripNestedTags.kind == `runtime.maxHeartbeats then throw ex
          return none
  if value.hasSorry || value.hasMVar || value.hasFVar then return none
  if !(← isDefEq (← inferType value) expected) then return none
  return some value

/-- Walk the actual Pi telescope and substitute selected values before checking later slots.
    Omitted data are local variables and cannot be used by a supplied object's expected type.
    An omitted instance may be filled by ordinary instance synthesis at its specialized type. -/
private partial def fits (type : Expr) (slots : List (Nat × Syntax × Option Name)) (i : Nat := 0) : TermElabM Bool := do
  let (index, term, required) :: rest := slots | return true
  let .forallE name domain body info := type | throwError "object slot outside target telescope"
  let walk (arg : Expr) := fits (body.instantiate1 arg) slots (i + 1)
  if i == index then
    if domain.hasFVar then return false
    let some value ← object? term domain required | return false
    fits (body.instantiate1 value) rest (i + 1)
  else if i > index then
    throwError "object slots are not in binder order"
  else if info.isInstImplicit && !domain.hasFVar then
    match ← synthInstance? domain with
    | some value => walk value
    | none => withLocalDeclD name domain walk
  else
    withLocalDeclD name domain walk

declare_syntax_cat refutoObjectSlot
syntax num (" requiring " ident)? " => " term : refutoObjectSlot

elab "#refuto_check_objects " id:ident " [" slots:refutoObjectSlot,* "]" : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverload id
  let info ← getConstInfo name
  let type := info.type.instantiateLevelParams info.levelParams (info.levelParams.map fun _ => Level.zero)
  let slots ← slots.getElems.toList.mapM fun (slot : TSyntax `refutoObjectSlot) =>
    match slot.raw with
    | `(refutoObjectSlot| $i:num requiring $required:ident => $term:term) =>
      pure (i.getNat, term.raw, some required.getId)
    | `(refutoObjectSlot| $i:num => $term:term) => pure (i.getNat, term.raw, none)
    | _ => throwUnsupportedSyntax
  let ok ← liftTermElabM <| fits type slots
  IO.println s!"refuto.objects\t{ok}"

elab "#refuto_objects_end" : command => IO.println "refuto.objects\tend"

end Refuto.Search.Objects
