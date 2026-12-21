import Lean

/-!
# Lean side of `refuto protection` (checks/statement_protect.py)

The host compiles this module next to the interface and the supplied evidence, and calls
its commands from the two files it writes for a run. Every report is one line,
`refuto.protect\t` and a JSON object, so the host never reads Lean's pretty printer.

* `reportStatement` prints the elaborated statement of a declaration (a definition's value or
  a theorem's type). The host elaborates each goal twice: once without the supplied modules,
  once in the file that cites the supplied proofs, and requires the same expression.
* `reportIndependence` follows the meaning of a constant (types, and the values of
  definitions, never proofs of theorems) and reports a path to any abstracted constant.
* `reportReplay` sends every constant of the host-compiled modules to the kernel again, in an
  environment of their other imports, so an option set inside those modules
  (`debug.skipKernelTC`) cannot have let a declaration skip the kernel.

The theorems at the end are the criterion for a hereditary interface `Γ P := H P ∧ L P`, where
`L` is downward closure under a preorder `below` and `H` is preserved when the accepted set
grows (#292, after `TestOrder.separation_iff` and `protection_iff` of the companion manuscript's
`proofs/Metatheory.lean`). For a query input `x` the greatest downward-closed predicate rejecting
`x` is `tabulate (fun y => ¬ below x y)`: it separates exactly when `H` holds of it, and a proof
that `H` fails of it protects `x`. `observation_forced` is the limit of edits that see only an
observation of the input.
-/

namespace Refuto.Protection

open Lean Elab Command

def emit (fields : List (String × Json)) : IO Unit :=
  IO.println s!"refuto.protect\t{(Json.mkObj fields).compress}"

/-- The constants that the meaning of `info` reads: its type, a definition's value and an
inductive type's constructors; not a theorem's proof. -/
def meaningOf (info : ConstantInfo) : Array Name :=
  let exprs : List Expr := match info with
    | .defnInfo d => [d.type, d.value]
    | .opaqueInfo d => [d.type, d.value]
    | _ => [info.type]
  let used := exprs.foldl (fun acc e => acc ++ e.getUsedConstants) #[]
  match info with
  | .inductInfo d => used ++ d.ctors.toArray
  | .ctorInfo d => used.push d.induct
  | _ => used

/-- A path from `root` to the first constant of `targets` that its meaning reaches. -/
def reachPath (env : Environment) (targets : NameSet) (root : Name) : Option (List Name) := Id.run do
  let mut parent : Std.HashMap Name Name := {}
  let mut seen : NameSet := NameSet.empty.insert root
  let mut queue : Array Name := #[root]
  let mut i := 0
  let mut hit : Option Name := none
  while i < queue.size && hit.isNone do
    let n := queue[i]!
    i := i + 1
    if targets.contains n then
      hit := some n
    else if let some info := env.find? n then
      for m in meaningOf info do
        unless seen.contains m do
          seen := seen.insert m
          parent := parent.insert m n
          queue := queue.push m
  let some last := hit | return none
  let mut path := [last]
  let mut cur := last
  let mut steps := 0
  while steps < queue.size do
    steps := steps + 1
    match parent.get? cur with
    | some p =>
      path := p :: path
      cur := p
    | none => steps := queue.size
  return some path

def reportIndependence (roots targets : List Name) : CommandElabM Unit := do
  let env ← getEnv
  let goal := targets.foldl NameSet.insert {}
  for root in roots do
    if (env.find? root).isNone then
      emit [("kind", "independence"), ("constant", toJson root.toString), ("status", "unknown-constant")]
    else
      match reachPath env goal root with
      | none =>
        emit [("kind", "independence"), ("constant", toJson root.toString), ("status", "independent")]
      | some path =>
        emit [("kind", "independence"), ("constant", toJson root.toString), ("status", "depends"),
          ("path", toJson (path.map Name.toString))]

def reportStatement (label : String) (decl : Name) : CommandElabM Unit := do
  let env ← getEnv
  match env.find? decl with
  | some (.defnInfo d) =>
    emit [("kind", "statement"), ("label", toJson label), ("expr", toJson (toString d.value)),
      ("levels", toJson d.levelParams.length)]
  | some (.thmInfo d) =>
    emit [("kind", "statement"), ("label", toJson label), ("expr", toJson (toString d.type)),
      ("levels", toJson d.levelParams.length)]
  | _ => emit [("kind", "statement"), ("label", toJson label), ("expr", Json.null)]

def reportReplay (modules : List Name) : CommandElabM Unit := do
  let env ← getEnv
  let mut constants : Std.HashMap Name ConstantInfo := {}
  let mut imports : Array Import := #[]
  for m in modules do
    let some idx := env.header.moduleNames.idxOf? m |
      return ← emit [("kind", "replay"), ("status", "missing-module"), ("module", toJson m.toString)]
    let data := env.header.moduleData[idx]!
    for n in data.constNames do
      if let some info := env.find? n then
        constants := constants.insert n info
    for i in data.imports do
      unless modules.contains i.module || imports.any (·.module == i.module) do
        imports := imports.push i
  let base ← importModules imports {} (loadExts := false)
  try
    let _ ← base.replay constants
    emit [("kind", "replay"), ("status", "ok"), ("constants", toJson constants.size)]
  catch e =>
    emit [("kind", "replay"), ("status", "rejected"), ("detail", toJson (← e.toMessageData.toString))]

/-! ## Building the interface from the frozen statements (#336)

`refuto_abstract_predicate T D := c abstracting p` and `refuto_abstract N : T := c abstracting p`
hold the definition `p` abstract in the type of the frozen constant `c`, as `opaqueStatement` of
`Hacking.lean` does: every definition that leads to `p` is unfolded, and every occurrence of `p`,
all at the same closed universe levels, becomes one bound `P : T`. The first command defines `T`
and `D := p` at those levels; the second defines `N : T → Prop`. Each fails, so the module does
not compile, when another constant still leads to `p`, the levels differ or are not closed, `p`
sits where its value matters, the result is not a proposition, its type is not `T`, or
substituting `p` back does not give `c`'s type: nothing is specialised. -/

open Meta in
/-- The constants among those `roots` lead to whose type, value or constructors lead to `p`, with `p`. -/
def leadingTo (p : Name) (roots : Array Name) : MetaM NameSet := do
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
  let mut reach : NameSet := NameSet.empty.insert p
  let mut changed := true
  while changed do
    changed := false
    for (c, used) in uses do
      if !reach.contains c && used.any reach.contains then
        reach := reach.insert c
        changed := true
  return reach

open Meta in
/-- `(T, fun P => φ[P], levels)` for the closed proposition `ty` with the definition `p` abstracted. -/
def abstractStatement (p : Name) (ty : Expr) : MetaM (Expr × Expr × List Level) := do
  let env ← getEnv
  let some ci@(.defnInfo _) := env.find? p | throwError "refuto.protect: {p} is not a definition"
  let reach ← leadingTo p ty.getUsedConstants
  let e ← deltaExpand ty fun n => n != p && reach.contains n && (env.find? n matches some (.defnInfo _))
  if let some n := e.getUsedConstants.find? fun n => n != p && reach.contains n then
    throwError "refuto.protect: {n} still leads to {p} after unfolding the definitions that do"
  let some occ := e.find? (·.isConstOf p) | throwError "refuto.protect: {p} does not occur"
  let us := occ.constLevels!
  if (e.find? fun x => x.isConstOf p && x.constLevels! != us).isSome then
    throwError "refuto.protect: {p} occurs at different universe levels"
  if us.any (·.hasParam) then throwError "refuto.protect: {p} occurs at a universe parameter"
  let t := ci.instantiateTypeLevelParams us
  let value ← withLocalDeclD `P t fun q => do
    mkLambdaFVars #[q] (e.replace fun x => if x.isConstOf p then some q else none)
  try check value catch _ => throwError "refuto.protect: {p} cannot be abstracted where its value matters"
  unless ← isDefEq (← inferType value) (← mkArrow t (mkSort .zero)) do
    throwError "refuto.protect: the abstracted statement is not a proposition"
  unless ← isDefEq (value.beta #[mkConst p us]) ty do
    throwError "refuto.protect: substituting {p} back does not give the frozen statement"
  return (t, value, us)

syntax (name := abstractCmd) "refuto_abstract " ident " : " ident " := " ident " abstracting " ident : command
syntax (name := abstractPredicateCmd)
  "refuto_abstract_predicate " ident ident " := " ident " abstracting " ident : command

private def addAbbrev (name : Name) (type value : Expr) : CommandElabM Unit := do
  let full := (← getCurrNamespace) ++ name
  liftCoreM <| addDecl <| .defnDecl {
    name := full, levelParams := [], type, value, hints := .abbrev, safety := .safe }
  setReducibleAttribute full

private def frozen (stx : Syntax) : TermElabM ConstantInfo := do
  let ci ← getConstInfo (← realizeGlobalConstNoOverload stx)
  unless ci.levelParams.isEmpty do throwError "refuto.protect: {ci.name} is universe polymorphic"
  return ci

/-- `refuto_abstract N : T := c abstracting p` defines `N : T → Prop`, the type of `c` with `p` abstracted. -/
@[command_elab abstractCmd] def elabAbstract : CommandElab := fun stx => do
  let (type, value) ← liftTermElabM do
    let ci ← frozen stx[5]
    let (t, v, _) ← abstractStatement (← realizeGlobalConstNoOverload stx[7]) ci.type
    let expected ← mkConstWithLevelParams (← realizeGlobalConstNoOverload stx[3])
    unless ← Meta.isDefEq t expected do
      throwError "refuto.protect: abstracting in {ci.name} gives the type {t}, not {expected}"
    return (← mkArrow expected (mkSort .zero), v)
  addAbbrev stx[1].getId type value

/-- `refuto_abstract_predicate T D := c abstracting p` defines `T`, the type of the shared variable that
abstracting `p` in `c` gives, and `D : T`, the constant `p` at the levels of `c`. -/
@[command_elab abstractPredicateCmd] def elabAbstractPredicate : CommandElab := fun stx => do
  let (t, d, sort) ← liftTermElabM do
    let ci ← frozen stx[4]
    let p ← realizeGlobalConstNoOverload stx[6]
    let (t, _, us) ← abstractStatement p ci.type
    return (t, mkConst p us, ← Meta.inferType t)
  addAbbrev stx[1].getId sort t
  addAbbrev stx[2].getId (mkConst ((← getCurrNamespace) ++ stx[1].getId)) d

/-! ## The criterion for a hereditary interface -/

section Criterion

universe u v w

variable {X : Type u} {T : Type v} (below : X → X → Prop) (evaluate : T → X → Prop)
  (tabulate : (X → Prop) → T)

/-- The generated candidate separates: it is downward closed, rejects `x`, and `H` holds of it. -/
theorem avoid_separates (refl : ∀ x, below x x) (trans : ∀ x y z, below x y → below y z → below x z)
    (evalTab : ∀ (p : X → Prop) (x : X), evaluate (tabulate p) x ↔ p x)
    (H L R : T → Prop) (law : ∀ P, L P ↔ ∀ a b, below a b → evaluate P b → evaluate P a)
    (x : X) (reduce : ∀ P, R P ↔ evaluate P x) (ok : H (tabulate fun y => ¬ below x y)) :
    (H (tabulate fun y => ¬ below x y) ∧ L (tabulate fun y => ¬ below x y)) ∧
      ¬ R (tabulate fun y => ¬ below x y) := by
  refine ⟨⟨ok, (law _).mpr ?_⟩, ?_⟩
  · intro a b hab hb
    exact (evalTab _ _).mpr fun hxa => ((evalTab _ _).mp hb) (trans _ _ _ hxa hab)
  · intro hr
    exact ((evalTab _ _).mp ((reduce _).mp hr)) (refl x)

/-- A proof that `H` fails of the generated candidate protects `x`: no model of `H ∧ L` rejects it. -/
theorem avoid_protects
    (evalTab : ∀ (p : X → Prop) (x : X), evaluate (tabulate p) x ↔ p x)
    (H L R : T → Prop) (law : ∀ P, L P ↔ ∀ a b, below a b → evaluate P b → evaluate P a)
    (mono : ∀ P Q, (∀ y, evaluate P y → evaluate Q y) → H P → H Q)
    (x : X) (reduce : ∀ P, R P ↔ evaluate P x) (no : ¬ H (tabulate fun y => ¬ below x y)) :
    ∀ P, H P ∧ L P → R P := by
  intro P ⟨hp, lp⟩
  refine (reduce P).mpr (Classical.byContradiction fun reject => no (mono P _ ?_ hp))
  intro y hy
  exact (evalTab _ _).mpr fun hxy => reject ((law P).mp lp x y hxy hy)

/-- An edit that sees only `observe` cannot reject `y` when the interface forces `x` and the two
inputs look the same: every such edit in `Γ` agrees on `y`. -/
theorem observation_forced {O : Sort w} (evalTab : ∀ (p : X → Prop) (x : X), evaluate (tabulate p) x ↔ p x)
    (Γ Rx Ry : T → Prop) (observe : X → O) (x y : X)
    (rx : ∀ P, Rx P ↔ evaluate P x) (ry : ∀ P, Ry P ↔ evaluate P y)
    (forced : ∀ P, Γ P → Rx P) (same : observe x = observe y) :
    ∀ f : O → Prop, Γ (tabulate fun z => f (observe z)) → Ry (tabulate fun z => f (observe z)) := by
  intro f h
  have hx := (evalTab _ _).mp ((rx _).mp (forced _ h))
  rw [same] at hx
  exact (ry _).mpr ((evalTab _ _).mpr hx)

end Criterion

end Refuto.Protection
