/-
`#fuzz_signature <name>`: print a tagged JSON record for the number of universe
parameters, then one for each binder (including binders of the conclusion).
The binder's `type` is diagnostic display text; `type_spec` describes its
elaborated type; `deps` lists the earlier binders its type mentions. References
are zero-based positions in the same telescope.

A `type_spec` is recursive. Besides the kinds that name a type outright (a
sort, an earlier binder, `ℕ ℤ ℚ ℝ ℂ`, `Fin n`, a class), it describes the
structure of the type: the element type of `Set`, `Finset` and `SimpleGraph`,
the domain and codomain of a non-dependent function, and the parameters (by
the names the type gives them, described where a parameter is a type) and the
constructors of an inductive type (a structure is one with one constructor)
with the type of each field, its parameters already put in. A field whose type is the
inductive type itself is `self`. Inductive types are described
`inductiveDepth` deep; deeper, and wherever the type is none of these, the
kind is `unknown`.

A hypothesis also gets a `formula` (see "Hypotheses" below), and, where it is
`x = e` or `e = x` with `x` an earlier data binder and `e` free of `x`, a
`solves` record: `x`, `e` as text that reads back, and the binders `e` mentions.

`#fuzz_pool i T` declares a closed type as a member of the pool of types for a
type variable. When a pool is declared, the `type_spec` of a type variable lists
the members that have every instance its later instance binders ask of it
(`fits`), by Lean's instance search.

An explicit binder with a default value (`optParam`, `autoParam`) says so (`default`). An
instance binder also names its class (`class_name`); one that mentions two or more type
variables lists the tuples of members for them that have it (`joint`). Before the binders, a
`refuto.defs` record lists the definitions of the file itself that the statement mentions.

`#fuzz_signatures_end`: print `refuto.signatures  end`. It is the last command
of a signature file, so the line shows that Lean read the file to its end.

refuto.kernel.render inlines this text after the imports of a signature
file; it needs `import Lean`.
-/
namespace Refuto.Fuzz.Signature

open Lean Elab Command Meta

private def tagged (kind : String) (fields : List (String × Json) := []) : Json :=
  Json.mkObj (("kind", toJson kind) :: fields)

private inductive FinSize where
  | literal (value : Nat)
  | bound (index : Nat)
  deriving BEq

private def FinSize.json : FinSize → Json
  | .literal n => tagged "literal" [("value", toJson n)]
  | .bound i => tagged "bound" [("index", toJson i)]

private def earlierIndex? (earlier : Array Expr) (e : Expr) : Option Nat :=
  let e := e.consumeMData
  if e.isFVar then earlier.idxOf? e else none

private def natArgument? (earlier : Array Expr) (former : Name) (type : Expr) : MetaM (Option FinSize) := do
  let .app fn size := type.consumeMData | return none
  unless fn.isConstOf former do return none
  if let some i := earlierIndex? earlier size then
    return some (.bound i)
  return (← getNatValue? size).map FinSize.literal

private def fixedName? (e : Expr) : Option Name := do
  let name ← e.consumeMData.constName?
  if name == `Nat || name == `Int || name == `Rat || name == `Real || name == `Complex then
    some name
  else
    none

private def classType? (earlier : Array Expr) (type : Expr) : MetaM (Option Json) := do
  let fn := type.getAppFn
  let some name := fn.constName? | return none
  -- These decidability abbreviations are used as instance arguments too.
  unless Lean.isClass (← getEnv) name || name == `DecidableEq || name == `DecidableRel || name == `DecidablePred do
    return none
  let args := type.getAppArgs
  let info ← getFunInfoNArgs fn args.size
  let mut index : Option Nat := none
  for i in [:args.size] do
    if info.paramInfo[i]!.isExplicit then
      if index.isSome then return none
      let some j := earlierIndex? earlier args[i]! | return none
      index := some j
  return index.map fun i => tagged "class" [("name", toJson name.toString), ("index", toJson i)]

private def binderInfoText : BinderInfo → String
  | .default => "explicit"
  | .implicit => "implicit"
  | .strictImplicit => "strict"
  | .instImplicit => "inst"

/-- How many inductive types deep a binder type is described. -/
private def inductiveDepth : Nat := 4

mutual

/-- The structured description of `type`. `self` is the inductive type whose
constructor fields are being described, if any; `depth` counts how many more
inductive types may be opened. -/
private partial def typeSpec (earlier : Array Expr) (self : Option Expr) (depth : Nat) (type : Expr) :
    MetaM Json := do
  let type := type.cleanupAnnotations
  if type.isSort then
    return tagged "sort" [("is_prop", toJson type.isProp)]
  if let some i := earlierIndex? earlier type then
    return tagged "bound" [("index", toJson i)]
  if self == some type then
    return tagged "self"
  if let some name := fixedName? type then
    return tagged "fixed" [("name", toJson name.toString)]
  if let some size ← natArgument? earlier `Fin type then
    return tagged "fin" [("size", size.json)]
  if let .app fn arg := type then
    if fn.isConstOf `Set then
      return tagged "set" [("element", ← typeSpec earlier self depth arg)]
    if fn.isConstOf `Finset then
      return tagged "finset" [("element", ← typeSpec earlier self depth arg)]
    if fn.isConstOf `SimpleGraph then
      return tagged "graph" [("vertex", ← typeSpec earlier self depth arg)]
  if type.isAppOfArity `Polynomial 2 then
    let ring := type.getAppArgs[0]!
    let coefficient ← if let some modulus ← natArgument? earlier `ZMod ring then
        pure (tagged "zmod" [("modulus", modulus.json)])
      else
        typeSpec earlier self depth ring
    return tagged "polynomial" [("coefficient", coefficient)]
  if let .forallE _ lhs rhs bi := type then
    if bi.isExplicit && !rhs.hasLooseBVars then
      return tagged "arrow" [("domain", ← typeSpec earlier self depth lhs),
                             ("codomain", ← typeSpec earlier self depth rhs)]
    return tagged "unknown"
  if let some cls ← classType? earlier type then
    return cls
  if let some spec ← inductiveSpec? earlier depth type then
    return spec
  return tagged "unknown"

/-- The constructors of `type` with the types of their fields, if `type`
unfolds to an inductive type with no indices that is not a class. A failure to
unfold, a resource limit included, describes nothing. -/
private partial def inductiveSpec? (earlier : Array Expr) (depth : Nat) (type : Expr) : MetaM (Option Json) := do
  if depth == 0 then
    return none
  let env ← getEnv
  let saved ← saveState
  let unfolded? ← tryCatchRuntimeEx (some <$> whnf type) fun _ => do saved.restore; pure none
  let some unfolded := unfolded? | return none
  let .const name levels := unfolded.getAppFn | return none
  let some (.inductInfo info) := env.find? name | return none
  if info.numIndices != 0 || info.all.length != 1 || info.isUnsafe || Lean.isClass env name
      || unfolded.getAppNumArgs != info.numParams then
    return none
  let params := unfolded.getAppArgs
  -- The parameters by the names the type gives them; a parameter that is a type is described.
  let names ← forallTelescope info.type fun xs _ => xs.mapM fun x => return (← x.fvarId!.getDecl).userName
  let mut described : Array Json := #[]
  for i in [:params.size] do
    let p := params[i]!
    let spec ← if (← isType p) then typeSpec earlier none (depth - 1) p else pure (tagged "unknown")
    described := described.push (Json.mkObj [("name", toJson (names[i]?.getD .anonymous).toString),
                                             ("type_spec", spec)])
  let mut constructors : Array Json := #[]
  for ctor in info.ctors do
    if isPrivateName ctor then
      return none
    let ctorType ← instantiateForall (← inferType (mkConst ctor levels)) params
    let fields ← forallTelescope ctorType fun xs _ => do
      let mut out : Array Json := #[]
      for x in xs do
        let d ← x.fvarId!.getDecl
        let isProp ← Meta.isProp d.type
        -- A data field whose type mentions an earlier field is not described.
        let dependent := d.type.hasAnyFVar fun f => xs.any (·.fvarId! == f)
        let spec ← if isProp then pure Json.null
          else if dependent then pure (tagged "unknown")
          else typeSpec earlier (some unfolded) (depth - 1) d.type
        out := out.push (Json.mkObj [("name", toJson d.userName.toString),
                                     ("info", toJson (binderInfoText d.binderInfo)),                                     ("is_prop", toJson isProp), ("type_spec", spec)])
      pure out
    constructors := constructors.push (Json.mkObj [("name", toJson ctor.toString), ("fields", Json.arr fields)])
  return some (tagged "inductive" [("name", toJson name.toString), ("params", Json.arr described),
                                   ("constructors", Json.arr constructors)])

end

private def emit (tag : String) (fields : List (String × Json)) : IO Unit :=
  IO.println s!"{tag}\t{(Json.mkObj fields).compress}"

/-- `#fuzz_pool i T`: declare the closed type `T` as member `i` of the pool of types passed for
a type variable. A type that does not elaborate (a former the environment lacks) is left out
without a message, so the pool never makes a signature file fail. -/
elab "#fuzz_pool " i:num t:term : command => do
  let saved ← get
  let ok ← liftTermElabM do
    try
      let ty ← Term.withoutErrToSorry <| Term.elabType t
      Term.synthesizeSyntheticMVarsNoPostponing
      let ty ← instantiateMVars ty
      if ty.hasMVar || ty.hasFVar then return false
      let sort ← inferType ty
      unless (← isDefEq sort (mkSort Level.one)) do return false
      addDecl (.defnDecl { name := Name.mkNum `Refuto.Fuzz.Pool i.getNat, levelParams := [], type := sort,
                           value := ty, hints := .abbrev, safety := .safe })
      return true
    catch _ => return false
  unless ok do set saved

/-- The members of the pool, by number: the values of the constants `#fuzz_pool` declared. -/
private def poolTypes : CoreM (Array (Nat × Expr)) := do
  let env ← getEnv
  let mut out := #[]
  for i in [:256] do
    if let some (.defnInfo d) := env.find? (Name.mkNum `Refuto.Fuzz.Pool i) then
      out := out.push (i, d.value)
  return out

/-- The instance of `cls` that instance search finds, if any. Each search has a heartbeat budget of its own,
and a failure, a resource limit included, is a no. -/
private def hasInstance (cls : Expr) : MetaM (Option Expr) := do
  let now ← IO.getNumHeartbeats
  let saved ← saveState
  tryCatchRuntimeEx
    (withTheReader Core.Context (fun c => { c with initHeartbeats := now, maxHeartbeats := 20000 * 1000 })
      (synthInstance? cls))
    (fun _ => do saved.restore; pure none)

/-- Both topology literals must elaborate in this environment, with no statement-local instances. -/
private def topologyOrderAvailable : MetaM Bool := do
  let env ← getEnv
  unless env.contains `TopologicalSpace && env.contains `Bot && env.contains `Top do return false
  withLocalDeclD `X (mkSort Level.one) fun x => do
    let topology := mkApp (mkConst `TopologicalSpace [levelZero]) x
    let bot ← hasInstance (← mkAppM `Bot #[topology])
    let top ← hasInstance (← mkAppM `Top #[topology])
    return bot.isSome && top.isSome

/-- For each binder of `type` that is a type variable, the pool members (by number) that have an
instance of every instance binder after it whose type mentions that variable and, besides it,
only instance binders already found for the member. The universe parameters are set to 0, as in
a candidate. -/
private def poolFits (type : Expr) (pool : Array (Nat × Expr)) : MetaM (Array (Option (Array Nat))) := do
  let params := (collectLevelParams {} type).params
  let ground := type.instantiateLevelParams params.toList (params.toList.map fun _ => levelZero)
  forallTelescope ground fun xs _ => do
    let mut out := #[]
    for i in [:xs.size] do
      let x := xs[i]!
      let xType ← whnf (← inferType x)
      unless xType.isSort && !xType.isProp do
        out := out.push none
        continue
      let mut asked : Array (Expr × Expr) := #[]  -- (instance binder, its type)
      for j in [i+1:xs.size] do
        let d ← xs[j]!.fvarId!.getDecl
        if d.binderInfo.isInstImplicit && d.type.containsFVar x.fvarId! then
          asked := asked.push (xs[j]!, d.type)
      let mut fits := #[]
      for (n, member) in pool do
        let mut found : Array Expr := #[x]  -- binders with a value, and the values
        let mut values : Array Expr := #[member]
        let mut ok := true
        for (binder, cls) in asked do
          unless !cls.hasAnyFVar (fun f => !found.any (·.fvarId! == f)) do
            continue  -- it mentions another binder: whether it holds depends on more than the member
          match ← hasInstance (cls.replaceFVars found values) with
          | some inst =>
            found := found.push binder
            values := values.push inst
          | none =>
            ok := false
            break
        if ok then fits := fits.push n
      out := out.push (some fits)
    return out

/-- The largest number of member tuples `jointFits` asks about for one instance binder. -/
private def jointLimit : Nat := 4096

/-- For each instance binder whose type mentions two or more type variables and, besides them, only
instance binders whose types do the same (`[Module F V]`, `[InnerProductSpace 𝕜 V]`): the type
variables, and the tuples of pool members for them, each member among its variable's `fits`, for
which instance search finds the binder, the instance binders it mentions found first. A binder
that mentions anything else, or more than `jointLimit` tuples, is not described. -/
private def jointFits (type : Expr) (pool : Array (Nat × Expr)) (fits : Array (Option (Array Nat))) :
    MetaM (Array (Option (Array Nat × Array (Array Nat)))) := do
  let params := (collectLevelParams {} type).params
  let ground := type.instantiateLevelParams params.toList (params.toList.map fun _ => levelZero)
  let members : Std.HashMap Nat Expr := pool.foldl (fun m (n, e) => m.insert n e) {}
  forallTelescope ground fun xs _ => do
    let isVar (k : Nat) : Bool := match fits[k]? with | some (some _) => true | _ => false
    let mut out := #[]
    for j in [:xs.size] do
      let d ← xs[j]!.fvarId!.getDecl
      unless d.binderInfo.isInstImplicit do
        out := out.push none
        continue
      -- The binders it needs: those its type mentions, and theirs, through instance binders.
      let mut needed : Array Nat := #[]
      let mut todo : Array Nat := #[j]
      let mut ok := true
      while !todo.isEmpty do
        let k := todo.back!
        todo := todo.pop
        let kd ← xs[k]!.fvarId!.getDecl
        for m in [:k] do
          if kd.type.containsFVar xs[m]!.fvarId! && !needed.contains m then
            needed := needed.push m
            if isVar m then continue
            if (← xs[m]!.fvarId!.getDecl).binderInfo.isInstImplicit then todo := todo.push m
            else ok := false
      let vars := (needed.filter isVar).qsort (· < ·)
      let insts := ((needed.filter (!isVar ·)).push j).qsort (· < ·)
      let choices := vars.map fun k => (fits[k]!).getD #[]
      let count := choices.foldl (fun n c => n * c.size) 1
      if !ok || vars.size < 2 || count > jointLimit then
        out := out.push none
        continue
      let mut tuples : Array (Array Nat) := #[#[]]
      for c in choices do
        tuples := tuples.flatMap fun t => c.map t.push
      let mut accepted := #[]
      for t in tuples do
        let mut found : Array Expr := vars.map (xs[·]!)
        let mut values : Array Expr := t.map (members[·]!)
        let mut holds := true
        for k in insts do
          let kd ← xs[k]!.fvarId!.getDecl
          if kd.type.hasAnyFVar (fun f => !found.any (·.fvarId! == f)) then
            holds := false
            break
          match ← hasInstance (kd.type.replaceFVars found values) with
          | some inst =>
            found := found.push xs[k]!
            values := values.push inst
          | none =>
            holds := false
            break
        if holds then accepted := accepted.push t
      out := out.push (some (vars, accepted))
    return out

/-- The definitions of this file (not imported, not private, not internal) that `type` mentions:
a close step unfolds them. -/
private def localDefinitions (type : Expr) : CoreM (Array Name) := do
  let env ← getEnv
  let mut out := #[]
  for c in type.getUsedConstants do
    if env.getModuleIdxFor? c |>.isSome then continue
    if c.isInternal || isPrivateName c then continue
    if let some (.defnInfo _) := env.find? c then
      unless out.contains c do out := out.push c
  return out
/-! ### Hypotheses

A hypothesis is described as a `formula` where it is built from what the search can evaluate on
the objects it chooses: numbers of `ℕ ℤ ℚ ℝ`, binders of those types, `Fintype.card` and
`Nat.card` of a type binder, the value of a subtype binder, numerals, `+ - * / %`, negation,
powers by a natural number, casts between those types; and over them `= ≠ < ≤ > ≥ ∣`,
`Nat.Prime`, `Even`, `Odd`, `¬ ∧ ∨ ↔ →`, `True`, `False`. Anything else is `opaque`. An
operation counts only if its instance is the one instance search finds for its class without
any binder of the statement, so that it means what it means in Mathlib. -/

/-- The number types a formula evaluates in. -/
private def numberName? (type : Expr) : MetaM (Option Name) := do
  let type ← instantiateMVars type
  let some name := fixedName? type | return none
  return if name == `Complex then none else some name

/-- Is `inst` the instance instance search finds for its own type, and free of the statement's binders? -/
private def canonical (inst : Expr) : MetaM Bool := do
  if inst.hasFVar || inst.hasMVar then return false
  let saved ← saveState
  tryCatchRuntimeEx (do
    let some found ← synthInstance? (← inferType inst) | return false
    withTransparency .instances (isDefEq inst found))
    (fun _ => do saved.restore; pure false)

private def opaqueSpec : Json := tagged "opaque"

/-- The description of a number-valued term `e`, with its type. -/
private partial def termSpec (earlier : Array Expr) (e : Expr) : MetaM Json := do
  let e := e.consumeMData
  let some type ← numberName? (← inferType e) | return opaqueSpec
  let typed (kind : String) (fields : List (String × Json)) : Json :=
    tagged kind (("type", toJson type.toString) :: fields)
  if let some i := earlierIndex? earlier e then
    return typed "var" [("index", toJson i)]
  let binary (op : String) (a b : Expr) (inst : Expr) : MetaM Json := do
    unless ← canonical inst do return opaqueSpec
    return typed "op" [("op", toJson op), ("args", Json.arr #[← termSpec earlier a, ← termSpec earlier b])]
  match (e.getAppFn.constName?.getD .anonymous).toString, e.getAppArgs with
  | "OfNat.ofNat", #[_, .lit (.natVal n), inst] =>
    return if ← canonical inst then typed "lit" [("value", toJson n)] else opaqueSpec
  | "HAdd.hAdd", #[_, _, _, inst, a, b] => binary "add" a b inst
  | "HSub.hSub", #[_, _, _, inst, a, b] => binary "sub" a b inst
  | "HMul.hMul", #[_, _, _, inst, a, b] => binary "mul" a b inst
  | "HDiv.hDiv", #[_, _, _, inst, a, b] => binary "div" a b inst
  | "HMod.hMod", #[_, _, _, inst, a, b] =>
    if type == `Nat || type == `Int then binary "mod" a b inst else return opaqueSpec
  | "HPow.hPow", #[_, exponent, _, inst, a, b] =>
    if exponent.consumeMData.isConstOf `Nat then binary "pow" a b inst else return opaqueSpec
  | "Neg.neg", #[_, inst, a] =>
    unless ← canonical inst do return opaqueSpec
    return typed "op" [("op", toJson "neg"), ("args", Json.arr #[← termSpec earlier a])]
  | "Nat.cast", #[_, inst, a] | "Int.cast", #[_, inst, a] | "Rat.cast", #[_, inst, a] =>
    unless ← canonical inst do return opaqueSpec
    return typed "cast" [("arg", ← termSpec earlier a)]
  | "Subtype.val", #[_, _, x] =>
    return match earlierIndex? earlier x with
      | some i => typed "val" [("index", toJson i)]
      | none => opaqueSpec
  | "Fintype.card", #[α, _] =>
    return match earlierIndex? earlier α with
      | some i => typed "card" [("index", toJson i), ("card", toJson "fintype")]
      | none => opaqueSpec
  | "Nat.card", #[α] =>
    return match earlierIndex? earlier α with
      | some i => typed "card" [("index", toJson i), ("card", toJson "nat")]
      | none => opaqueSpec
  | _, _ => return opaqueSpec

/-- The description of a proposition `p` as a formula. -/
private partial def formulaSpec (earlier : Array Expr) (p : Expr) : MetaM Json := do
  let p := p.consumeMData
  let relation (rel : String) (a b : Expr) (inst : Option Expr) : MetaM Json := do
    if let some inst := inst then
      unless ← canonical inst do return opaqueSpec
    let some _ ← numberName? (← inferType a) | return opaqueSpec
    return tagged "rel" [("rel", toJson rel), ("lhs", ← termSpec earlier a), ("rhs", ← termSpec earlier b)]
  let unary (kind : String) (n : Expr) (inst : Option Expr) : MetaM Json := do
    if let some inst := inst then
      unless ← canonical inst do return opaqueSpec
    let some type ← numberName? (← inferType n) | return opaqueSpec
    unless type == `Nat || type == `Int do return opaqueSpec
    return tagged kind [("arg", ← termSpec earlier n)]
  let connective (kind : String) (args : Array Expr) : MetaM Json := do
    return tagged kind [("args", Json.arr (← args.mapM (formulaSpec earlier)))]
  if p.isConstOf ``True then return tagged "true"
  if p.isConstOf ``False then return tagged "false"
  if let .forallE _ a b _ := p then
    if !b.hasLooseBVars && (← Meta.isProp a) && (← Meta.isProp b) then
      return ← connective "implies" #[a, b]
    return opaqueSpec
  match (p.getAppFn.constName?.getD .anonymous).toString, p.getAppArgs with
  | "Eq", #[_, a, b] => relation "eq" a b none
  | "Ne", #[_, a, b] => relation "ne" a b none
  | "LT.lt", #[_, inst, a, b] => relation "lt" a b inst
  | "LE.le", #[_, inst, a, b] => relation "le" a b inst
  | "GT.gt", #[_, inst, a, b] => relation "lt" b a inst
  | "GE.ge", #[_, inst, a, b] => relation "le" b a inst
  | "Dvd.dvd", #[_, inst, a, b] =>
    if let some type ← numberName? (← inferType a) then
      if type == `Nat || type == `Int then return ← relation "dvd" a b inst
    return opaqueSpec
  | "Nat.Prime", #[n] => unary "prime" n none
  | "Even", #[_, inst, n] => unary "even" n inst
  | "Odd", #[_, inst, n] => unary "odd" n inst
  | "Not", #[a] => connective "not" #[a]
  | "And", #[a, b] => connective "and" #[a, b]
  | "Or", #[a, b] => connective "or" #[a, b]
  | "Iff", #[a, b] => connective "iff" #[a, b]
  | _, _ => return opaqueSpec

/-- Print an equality solution for re-elaboration after replacing earlier binders by their objects.
Structure literals retain their type even when nested in notation that cannot infer it. -/
private def holeText (earlier : Array Expr) (e : Expr) : MetaM String := do
  let mut lctx ← getLCtx
  for i in [:earlier.size] do
    lctx := lctx.setUserName earlier[i]!.fvarId! (Name.mkSimple s!"refuto_hole_{i}_")
  withLCtx lctx (← getLocalInstances) do
    withOptions (fun o => o |>.setBool `pp.fullNames true |>.setBool `pp.funBinderTypes true
        |>.setBool `pp.numericTypes true |>.setBool `pp.structureInstanceTypes true
        |>.setBool `pp.unicode.fun true) do
      return toString (← ppExpr e)

/-- For a hypothesis `x = e` or `e = x`, with `x` an earlier binder that is data and `e` free of
it, the binder `x` and `e` as text (`holeText`); with both sides binders, the later one is `x`. -/
private def solves? (earlier : Array Expr) (p : Expr) : MetaM (Option Json) := do
  let some (_, a, b) := p.consumeMData.eq? | return none
  let side (x e : Expr) (which : String) : MetaM (Option Json) := do
    let some i := earlierIndex? earlier x | return none
    if e.containsFVar earlier[i]!.fvarId! || (← Meta.isProp (← inferType x)) then return none
    let deps := (List.range earlier.size).filter fun j => e.containsFVar earlier[j]!.fvarId!
    return some (Json.mkObj [("index", toJson i), ("side", toJson which), ("term", toJson (← holeText earlier e)),
                             ("deps", toJson deps)])
  match earlierIndex? earlier a, earlierIndex? earlier b with
  | some i, some j => if i < j then side b a "rhs" else side a b "lhs"
  | some _, none => side a b "lhs"
  | none, _ => side b a "rhs"

/-- Print the records of one statement: its universe count, then each binder of its telescope.
With a pool declared, a type variable's `type_spec` lists in `fits` the members it may be. -/
private def emitStatement (const : String) (universes : Nat) (type : Expr) : TermElabM Unit := do
  let const := toJson const
  emit "refuto.univ" [("const", const), ("universes", toJson universes),
                      ("topology_order", toJson (← topologyOrderAvailable))]
  let pool ← poolTypes
  let fits ← if pool.isEmpty then pure #[] else poolFits type pool
  let joint ← if pool.isEmpty then pure #[] else jointFits type pool fits
  let defs ← localDefinitions type
  emit "refuto.defs" [("const", const), ("definitions", toJson (defs.map (·.toString)))]
  forallTelescope type fun xs _ => do
    let mut earlier := #[]
    for x in xs do
      let d ← x.fvarId!.getDecl
      let ty ← ppExpr d.type
      let isProp ← Meta.isProp d.type
      -- A hypothesis is proved, never generated: only a class it may be is described.
      let mut spec ← if isProp then
          pure ((← classType? earlier d.type).getD (tagged "unknown"))
        else
          typeSpec earlier none inductiveDepth d.type
      if let some (some members) := fits[earlier.size]? then
        if spec == tagged "sort" [("is_prop", toJson false)] then
          spec := tagged "sort" [("is_prop", toJson false), ("fits", toJson members)]
      let deps := (List.range earlier.size).filter fun j => d.type.containsFVar earlier[j]!.fvarId!
      -- Anonymous instances can be generated too. Their hygiene scopes depend on the file position,
      -- so use the binder index in the signature and in candidate keys.
      let binderName := if d.binderInfo.isInstImplicit && d.userName.hasMacroScopes then
          s!"inst✝{earlier.size}" else d.userName.toString
      let mut fields := [("name", toJson binderName), ("info", toJson (binderInfoText d.binderInfo)),
                         ("is_prop", toJson isProp), ("type", toJson (toString ty)), ("type_spec", spec),
                         ("deps", toJson deps)]
      if d.type.isOptParam || d.type.isAutoParam then
        fields := fields ++ [("default", toJson true)]
      if d.binderInfo.isInstImplicit then
        if let some cls := d.type.getAppFn.constName? then
          fields := fields ++ [("class_name", toJson cls.toString)]
      if let some (some (vars, tuples)) := joint[earlier.size]? then
        fields := fields ++ [("joint", Json.mkObj [("binders", toJson vars), ("members", toJson tuples)])]
      if isProp then
        fields := fields ++ [("formula", ← formulaSpec earlier d.type)]
        if let some solved ← solves? earlier d.type then
          fields := fields ++ [("solves", solved)]
      let binder := Json.mkObj fields
      emit "refuto.sig" [("const", const), ("index", toJson earlier.size), ("binder", binder)]
      earlier := earlier.push x

elab "#fuzz_signature " id:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverload id
  let info ← getConstInfo name
  liftTermElabM <| emitStatement name.toString info.levelParams.length info.type

elab "#fuzz_signatures_end" : command => IO.println "refuto.signatures\tend"

end Refuto.Fuzz.Signature
