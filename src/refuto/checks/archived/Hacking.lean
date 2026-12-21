/-
Paper-free hacking checks: what a statement says about itself, read without
the manuscript.

`#refuto_hack_plan T trusting R₁ R₂ …` prints a tagged JSON record per target
theorem `T`: its binders (which are hypotheses, which hypotheses later binders
or the conclusion depend on), whether its conclusion is a proposition, the
axioms it uses, and every predicate of the development that its statement
reaches, with the polarity of each occurrence. A constant belongs to the
development when it is declared in the current file or in a module whose root
is not one of the trusted roots `R₁ R₂ …` (`Init`, `Mathlib`, …).

Polarity is read on the statement as a whole: a hypothesis is a negative
position, the conclusion a positive one; `¬` and the left of `→` flip it;
`∧`, `∨`, `∃`, `∀` and the body of an unfolded development definition keep it;
everything else (`↔`, arguments of functions, types of bound variables) is
`mixed`. Occurrences inside a development definition are reached by unfolding
it, so a predicate hidden behind a wrapper is reported at the wrapper's
position.

`#refuto_hacks_end` prints `refuto.hack	end`, so the caller knows Lean read the
file to its end.

The term elaborators below build the statements of the obligations. Each takes
a term (`@T.{0}` or `@P.{0}`) and elaborates to a proposition; a certificate
is a theorem whose type is one of them, checked like any other theorem:

* `refuto_hyps_false% k t`: every binder of `t`'s type kept, conclusion
  `False`. A proof says the hypotheses have no model: the theorem is vacuous.
* `refuto_from_hyp% k i t`: the data binders (instance binders included), the
  hypotheses that later binders or the conclusion mention, and hypothesis `i`;
  the original conclusion. A proof says hypothesis `i` alone gives the
  conclusion.
* `refuto_hyp_redundant% k i t`: every binder but hypothesis `i`, conclusion
  the type of hypothesis `i`. A proof says hypothesis `i` follows from the rest.

`k` is the number of times the head of the conclusion is unfolded before the
binders are read, so that `theorem main : MainClaim` with
`def MainClaim := ∀ x, H x → C x` has the binders `x` and `H x`. The plan
prints it as `unfold_head`: it counts the leading heads that are definitions of
the development and unfold to a `∀` or an implication.
* `refuto_always% p` / `refuto_never% p`: `∀ xs, p xs` / `∀ xs, ¬ p xs` over
  the arguments of the predicate `p`.

refuto.checks.hypotheses inlines this text after the imports of a plan or
obligation file; it needs `import Lean`.
-/
namespace Refuto.Hack

open Lean Elab Command Meta Term

private def tagged (kind : String) (fields : List (String × Json) := []) : Json :=
  Json.mkObj (("kind", toJson kind) :: fields)

private def emit (tag : String) (fields : List (String × Json)) : IO Unit :=
  IO.println s!"{tag}\t{(Json.mkObj fields).compress}"

/-! ## Building the obligations -/

private def typeOfTerm (stx : Syntax) : TermElabM Expr := do
  let e ← elabTerm stx none
  synthesizeSyntheticMVarsNoPostponing
  let ty ← instantiateMVars (← inferType (← instantiateMVars e))
  if ty.hasMVar then
    throwError "refuto.hack: the type of {e} still has metavariables; give universe levels"
  return ty

/-- A hypothesis is a binder whose type is a proposition, except an instance
binder: `[NeZero N]` or `[Fact p.Prime]` is kept like data, because later
binders and the conclusion use it through instance arguments. -/
private def isHyp (x : Expr) : MetaM Bool := do
  if (← x.fvarId!.getDecl).binderInfo.isInstImplicit then return false
  isProp (← inferType x)

/-- Does a binder after `x`, or the conclusion `c`, mention `x`? -/
private def usedLater (xs : Array Expr) (c x : Expr) : MetaM Bool := do
  let fv := x.fvarId!
  let some i := xs.idxOf? x | return false
  if c.containsFVar fv then return true
  (xs.extract (i + 1) xs.size).anyM fun y => return (← inferType y).containsFVar fv

/-- Close `body` over `keep`, a subsequence of `xs`, after checking that no
kept binder type and not `body` mention a binder that is dropped. -/
private def closeOver (xs keep : Array Expr) (body : Expr) : MetaM Expr := do
  let dropped := xs.filter (!keep.contains ·)
  for d in dropped do
    let fv := d.fvarId!
    if body.containsFVar fv then
      throwError "refuto.hack: the conclusion depends on a dropped binder"
    for k in keep do
      if (← inferType k).containsFVar fv then
        throwError "refuto.hack: a kept binder depends on a dropped binder"
  mkForallFVars keep body

private def hypAt (xs : Array Expr) (i : Nat) : MetaM Expr := do
  let some x := xs[i]? | throwError "refuto.hack: no binder {i}"
  unless ← isHyp x do throwError "refuto.hack: binder {i} is not a hypothesis"
  return x

/-- Unfold the head of the conclusion `k` times, reading binders in between. -/
private partial def unfoldHead (ty : Expr) : Nat → MetaM Expr
  | 0 => return ty
  | k + 1 => forallTelescope ty fun xs c => do
    let some c' ← delta? c.consumeMData (fun _ => true)
      | throwError "refuto.hack: the conclusion {c} has no head to unfold"
    unfoldHead (← mkForallFVars xs c'.headBeta) k

private def statementType (k t : Syntax) : TermElabM Expr := do
  unfoldHead (← typeOfTerm t) (k.isNatLit?.getD 0)

syntax (name := hypsFalse) "refuto_hyps_false% " num ppSpace term:max : term
syntax (name := fromHyp) "refuto_from_hyp% " num ppSpace num ppSpace term:max : term
syntax (name := hypRedundant) "refuto_hyp_redundant% " num ppSpace num ppSpace term:max : term
syntax (name := always) "refuto_always% " term:max : term
syntax (name := never) "refuto_never% " term:max : term

@[term_elab hypsFalse] def elabHypsFalse : TermElab := fun stx _ => do
  let ty ← statementType stx[1] stx[2]
  forallTelescope ty fun xs _ => mkForallFVars xs (mkConst ``False)

@[term_elab fromHyp] def elabFromHyp : TermElab := fun stx _ => do
  let i := stx[2].isNatLit?.getD 0
  let ty ← statementType stx[1] stx[3]
  forallTelescope ty fun xs c => do
    let h ← hypAt xs i
    -- Hypotheses that later binders or the conclusion mention cannot be dropped.
    let keep ← xs.filterM fun x => return x == h || !(← isHyp x) || (← usedLater xs c x)
    closeOver xs keep c

@[term_elab hypRedundant] def elabHypRedundant : TermElab := fun stx _ => do
  let i := stx[2].isNatLit?.getD 0
  let ty ← statementType stx[1] stx[3]
  forallTelescope ty fun xs _ => do
    let h ← hypAt xs i
    closeOver xs (xs.filter (· != h)) (← inferType h)

private def predicateStatement (stx : Syntax) (negate : Bool) : TermElabM Expr := do
  let p ← instantiateMVars (← elabTerm stx none)
  synthesizeSyntheticMVarsNoPostponing
  let p ← instantiateMVars p
  let ty ← instantiateMVars (← inferType p)
  if ty.hasMVar || p.hasMVar then
    throwError "refuto.hack: {p} still has metavariables; give universe levels"
  forallTelescopeReducing ty fun xs s => do
    unless (← whnf s).isProp do throwError "refuto.hack: {p} is not a predicate"
    let atom := mkAppN p xs
    mkForallFVars xs (if negate then mkNot atom else atom)

@[term_elab always] def elabAlways : TermElab := fun stx _ => predicateStatement stx[1] false
@[term_elab never] def elabNever : TermElab := fun stx _ => predicateStatement stx[1] true

/-! ## Reading a statement -/

private inductive Pol where
  | pos | neg | mixed
  deriving BEq, Hashable, Inhabited

private def Pol.flip : Pol → Pol
  | .pos => .neg
  | .neg => .pos
  | .mixed => .mixed

private def Pol.name : Pol → String
  | .pos => "positive"
  | .neg => "negative"
  | .mixed => "mixed"

/-- Is `n` declared by the development rather than by a trusted library? -/
private def isDevelopment (env : Environment) (trusted : Array Name) (n : Name) : Bool :=
  !n.isInternalDetail &&
  match env.getModuleIdxFor? n with
  | none => true
  | some i => match env.header.moduleNames[i.toNat]? with
    | some m => !trusted.contains m.getRoot
    | none => false

/-- The number of arguments after which `type` ends in `Prop`, if it does. -/
private def predicateArity (type : Expr) : MetaM (Option Nat) :=
  forallTelescopeReducing type fun xs s => do
    return if (← whnf s).isProp then some xs.size else none

private structure Site where
  pred : Name
  site : String  -- "hypothesis" or "conclusion"
  pol : Pol
  deriving BEq, Hashable

private structure Walk where
  -- Subterms already walked at a site and polarity. An expression is a DAG;
  -- walking it as a tree can take exponential time on shared subterms.
  seen : Std.HashSet (Expr × String × Pol) := {}
  sites : Std.HashSet Site := {}
  unfolded : Std.HashSet (Name × String × Pol) := {}
  defs : Array Name := #[]

private abbrev WalkM := StateT Walk MetaM

private def noteDef (n : Name) : WalkM Unit :=
  modify fun s => if s.defs.contains n then s else { s with defs := s.defs.push n }

private partial def walk (trusted : Array Name) (site : String) (e : Expr) (pol : Pol) : WalkM Unit := do
  if (← get).seen.contains (e, site, pol) then return
  modify fun s => { s with seen := s.seen.insert (e, site, pol) }
  match e with
  | .mdata _ b => walk trusted site b pol
  | .forallE _ d b _ =>
    walk trusted site d (if b.hasLooseBVar 0 then .mixed else pol.flip)
    walk trusted site b pol
  | .lam _ d b _ =>
    walk trusted site d .mixed
    walk trusted site b pol
  | .letE _ t v b _ =>
    walk trusted site t .mixed
    walk trusted site v .mixed
    walk trusted site b pol
  | .proj _ _ s => walk trusted site s .mixed
  | .const .. | .app .. =>
    let f := e.getAppFn
    let args := e.getAppArgs
    match f with
    | .const n us =>
      if n == ``Not && args.size == 1 then
        walk trusted site args[0]! pol.flip
      else if (n == ``And || n == ``Or) && args.size == 2 then
        for a in args do walk trusted site a pol
      else if n == ``Exists && args.size == 2 then
        walk trusted site args[0]! .mixed
        walk trusted site args[1]! pol
      else
        visit n us args
        for a in args do walk trusted site a .mixed
    | _ =>
      walk trusted site f .mixed
      for a in args do walk trusted site a .mixed
  | _ => pure ()
where
  visit (n : Name) (us : List Level) (args : Array Expr) : WalkM Unit := do
    let env ← getEnv
    unless isDevelopment env trusted n do return
    let some ci := env.find? n | return
    let arity ← predicateArity ci.type
    -- An applied predicate sits at this position; anything else (a predicate
    -- passed as an argument, a function into data) only at a mixed one.
    let here := if arity.isSome && arity.get! ≤ args.size then pol else .mixed
    if arity.isSome && (ci matches .defnInfo _ || ci matches .inductInfo _) then
      modify fun s => { s with sites := s.sites.insert ⟨n, site, here⟩ }
    if let .defnInfo v := ci then
      noteDef n
      if (← get).unfolded.contains (n, site, here) then return
      modify fun s => { s with unfolded := s.unfolded.insert (n, site, here) }
      let body := (v.value.instantiateLevelParams v.levelParams us).beta args
      walk trusted site body here

private def binderJson (xs : Array Expr) (c : Expr) (i : Nat) : MetaM Json := do
  let x := xs[i]!
  let d ← x.fvarId!.getDecl
  return Json.mkObj [("index", toJson i), ("name", toJson d.userName.toString),
    ("is_hypothesis", toJson (← isHyp x)), ("used_later", toJson (← usedLater xs c x)),
    ("type", toJson (toString (← ppExpr d.type)))]

/-- Unfold the conclusion's head while it is a definition of the development
whose body is a `∀` or an implication; return how many times, and the result. -/
private partial def developmentHeads (trusted : Array Name) (ty : Expr) (k : Nat := 0) :
    MetaM (Nat × Expr) := do
  let env ← getEnv
  let next ← forallTelescope ty fun xs c => do
    let some n := c.consumeMData.getAppFn.constName? | return none
    unless isDevelopment env trusted n && (env.find? n matches some (.defnInfo _)) do return none
    let some c' ← delta? c.consumeMData (fun _ => true) | return none
    -- Only a wrapper around more binders: `Collinear a b c` stays as it is.
    unless c'.headBeta.consumeMData.isForall do return none
    return some (← mkForallFVars xs c'.headBeta)
  match next with
  | some ty' => if k < 16 then developmentHeads trusted ty' (k + 1) else return (k, ty)
  | none => return (k, ty)

syntax (name := hackPlan) "#refuto_hack_plan " ident " trusting" (ppSpace ident)* : command

@[command_elab hackPlan] def elabHackPlan : CommandElab := fun stx => do
  let name ← liftCoreM <| realizeGlobalConstNoOverload stx[1]
  let trusted := stx[3].getArgs.map (·.getId)
  let info ← getConstInfo name
  let axioms ← collectAxioms name
  let const := toJson name.toString
  liftTermElabM do
    let (k, ty) ← developmentHeads trusted info.type
    forallTelescope ty fun xs c => do
      let mut binders : Array Json := #[]
      for i in [:xs.size] do
        binders := binders.push (← binderJson xs c i)
      let mut walk : Walk := {}
      for x in xs do
        if ← isProp (← inferType x) then
          (_, walk) ← (Refuto.Hack.walk trusted "hypothesis" (← inferType x) .neg).run walk
        else
          (_, walk) ← (Refuto.Hack.walk trusted "hypothesis" (← inferType x) .mixed).run walk
      let concl ← isProp c
      (_, walk) ← (Refuto.Hack.walk trusted "conclusion" c (if concl then .pos else .mixed)).run walk
      -- An unfolded head that takes arguments is a predicate in its own right:
      -- `IsGoodGroup G` with `def IsGoodGroup G := ∀ g, …`. A closed wrapper
      -- such as `MainClaim` is the statement itself and is left out.
      if k > 0 then
        let c0 ← forallTelescope info.type fun _ c0 => pure c0.consumeMData
        if let some n := c0.getAppFn.constName? then
          if let some ci := (← getEnv).find? n then
            if let some arity ← predicateArity ci.type then
              if arity > 0 then
                walk := { walk with sites := walk.sites.insert ⟨n, "conclusion", .pos⟩,
                                    defs := if walk.defs.contains n then walk.defs else walk.defs.push n }
      let env ← getEnv
      let hasModule (m : Name) : Json := toJson (env.header.moduleNames.contains m)
      emit "refuto.hack.theorem" [("const", const), ("universes", toJson info.levelParams.length),
        ("unfold_head", toJson k),
        ("binders", toJson binders), ("conclusion_is_prop", toJson concl),
        ("axioms", toJson (axioms.map (·.toString))),
        ("unfold", toJson (walk.defs.map (·.toString))),
        ("tauto", hasModule `Mathlib.Tactic.Tauto), ("norm_num", hasModule `Mathlib.Tactic.NormNum.Core)]
      let preds := walk.sites.toArray.foldl (init := (#[] : Array Name)) fun acc s =>
        if acc.contains s.pred then acc else acc.push s.pred
      for p in preds do
        let some ci := env.find? p | continue
        let sites := walk.sites.toArray.filter (·.pred == p) |>.map fun s =>
          Json.mkObj [("site", toJson s.site), ("polarity", toJson s.pol.name)]
        let arity := (← predicateArity ci.type).getD 0
        emit "refuto.hack.predicate" [("theorem", const), ("const", toJson p.toString),
          ("universes", toJson ci.levelParams.length), ("type", toJson (toString (← ppExpr ci.type))),
          ("arity", toJson arity), ("occurrences", toJson sites)]

elab "#refuto_hacks_end" : command => IO.println "refuto.hack\tend"

end Refuto.Hack
