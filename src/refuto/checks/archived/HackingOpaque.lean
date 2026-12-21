/-
`refuto_opaque% P t`, for a definition `P` of the development and a term `t`
(`@T.{0}`), elaborates to `∀ Q, φ[Q]`: φ is the type of `t` with every
definition whose value leads to `P` unfolded, and every occurrence of `P`
replaced by a variable `Q` of `P`'s type. A proof says that `T` holds whatever
`P` means, as if `P` were an opaque constant without axioms: the statement does
not depend on `P`'s definition.

`P` cannot be held opaque, and the elaborator fails, when something in the
statement that cannot be unfolded leads to `P` (an inductive type or structure,
an opaque constant, a theorem), when `P` occurs at two universe levels, or when
it does not occur at all.

refuto.checks.hypotheses inlines this text after Hacking.lean in plan files,
and in the obligation files and certificates of `opaque` obligations only, so
the other obligations keep their keys and certificates.
-/
namespace Refuto.Hack

open Lean Elab Meta Term

/-- The constants among those `roots` lead to whose type, value (a definition
or an opaque constant) or constructors lead to `p`, with `p` itself. Modules
imported before `p`'s cannot lead to it and are not read. -/
private def leadingTo (p : Name) (roots : Array Name) : MetaM NameSet := do
  let env ← getEnv
  let before (c : Name) : Bool := match env.getModuleIdxFor? c, env.getModuleIdxFor? p with
    | some ic, some ip => ic.toNat < ip.toNat
    | some _, none => true
    | none, _ => false
  let mut uses : Std.HashMap Name (Array Name) := {}
  let mut todo := roots
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if c == p || uses.contains c || before c then continue
    let some ci := env.find? c | continue
    let mut used := ci.type.getUsedConstants
    match ci with
    | .defnInfo v => used := used ++ v.value.getUsedConstants
    | .opaqueInfo v => used := used ++ v.value.getUsedConstants
    | .inductInfo v =>
      for k in v.ctors do
        if let some kc := env.find? k then used := used ++ kc.type.getUsedConstants
    | _ => pure ()
    uses := uses.insert c used
    todo := todo ++ used
  -- Least fixed point: a constant leads to `p` when something it uses does.
  let mut reach : NameSet := NameSet.empty.insert p
  let mut changed := true
  while changed do
    changed := false
    for (c, used) in uses do
      if !reach.contains c && used.any reach.contains then
        reach := reach.insert c
        changed := true
  return reach

/-- `∀ Q, φ[Q]` for the closed type `ty` (see the header), or none when `p`
cannot be held opaque in it. -/
def opaqueStatement (p : Name) (ty : Expr) : MetaM (Option Expr) := do
  let env ← getEnv
  let some ci@(.defnInfo _) := env.find? p | return none
  let reach ← leadingTo p ty.getUsedConstants
  let e ← deltaExpand ty fun n => n != p && reach.contains n && (env.find? n matches some (.defnInfo _))
  if e.getUsedConstants.any fun n => n != p && reach.contains n then return none
  let some occ := e.find? (·.isConstOf p) | return none
  let us := occ.constLevels!
  if (e.find? fun x => x.isConstOf p && x.constLevels! != us).isSome then return none
  withLocalDeclD `Q (ci.instantiateTypeLevelParams us) fun q => do
    let stmt ← mkForallFVars #[q] (e.replace fun x => if x.isConstOf p then some q else none)
    -- `P` may sit where its value matters for typing, and `Q` does not fit there.
    try
      check stmt
      return if ← isProp stmt then some stmt else none
    catch _ => return none

syntax (name := holdOpaque) "refuto_opaque% " ident ppSpace term:max : term

@[term_elab holdOpaque] def elabHoldOpaque : TermElab := fun stx _ => do
  let p ← realizeGlobalConstNoOverload stx[1]
  let ty ← typeOfTerm stx[2]
  let some stmt ← opaqueStatement p ty | throwError "refuto.hack: {p} cannot be held opaque in {ty}"
  return stmt

end Refuto.Hack
