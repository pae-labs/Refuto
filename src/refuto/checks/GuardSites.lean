/- Find release-local predicate applications in a statement or standalone reading, at every explicit
   argument of a predicate returning `Prop`. Follow definition bodies, not proof terms, and carry outer
   reading binders through simple aliases.

   `#refuto_guard_sites "<input>"` reads one JSON input (`published_guards.SitesInput`) and prints one
   JSON document (`published_guards.SitesOutput`) on a line tagged `refuto.guard.sites`. Each site names
   the parameter's domain, the outer binder or typed literal that reaches it, and, for every guard domain, the
   exact source span of the predicate's term body as Lean parses it: past any doc comment, attributes and
   modifiers, also when they share the line, so Python reads no Lean syntax to place a guard. Beyond the guard
   domains a site names the parameter's shape (type variable, function space, structure). The document also
   holds each reached predicate's boundary slots and droppable hypotheses, and the proposition fields of each
   release-local structure a reached predicate takes. -/
namespace Refuto.Fuzz.GuardSites

open Lean Elab Command Meta

structure SourceFile where
  module : String
  path : String
  deriving FromJson

structure Input where
  roots : Array String
  modules : Array String
  files : Array SourceFile := #[]
  deriving FromJson

private def localDef? (env : Environment) (modules : NameSet) (name : Name) : Option (Name × DefinitionVal) := do
  let i ← env.getModuleIdxFor? name
  let mod ← env.header.moduleNames[i.toNat]?
  guard (modules.contains mod)
  let .defnInfo info ← env.find? name | none
  return (mod, info)

/-- The domain of a parameter type, by its head constant, and a collection's element type. -/
def domainOf (type : Expr) : String × Option Expr :=
  let t := type.consumeMData
  if type.isConstOf ``Nat then ("Nat", none)
  else if t.isConstOf ``Int then ("Int", none)
  else if t.isConstOf `Rat then ("Rat", none)
  else if t.isConstOf `Real then ("Real", none)
  else if t.isAppOfArity ``List 1 then ("List", some t.appArg!)
  else if t.isAppOfArity `Finset 1 then ("Finset", some t.appArg!)
  else if t.isAppOfArity `Set 1 then ("Set", some t.appArg!)
  else ("other", none)

/-- An integer or (with `fractions`) a fraction of integer numerals, in lowest terms. -/
partial def number? (fractions : Bool) (e : Expr) : Option (Int × Nat) :=
  let e := e.consumeMData
  if e.isAppOfArity ``OfNat.ofNat 3 then
    (e.getArg! 1).rawNatLit?.map fun n => ((n : Int), 1)
  else if e.isAppOfArity ``Neg.neg 3 then
    (number? fractions (e.getArg! 2)).map fun (p, q) => (-p, q)
  else if fractions && e.isAppOfArity ``HDiv.hDiv 6 then do
    let (p, q) ← number? fractions (e.getArg! 4)
    let (r, s) ← number? fractions (e.getArg! 5)
    guard (q == 1 && s == 1 && r != 0)
    let g := Nat.gcd p.natAbs r.natAbs
    let sign : Int := if r < 0 then -1 else 1
    return (sign * p / (g : Int), r.natAbs / g)
  else none

def empty? (e : Expr) : Bool :=
  let e := e.consumeMData
  e.isAppOfArity ``EmptyCollection.emptyCollection 2 || e.isAppOfArity ``List.nil 1
    || e.isAppOfArity `Finset.empty 1

/-- The typed literal an argument is, for a domain beyond `Nat`. -/
def literal? (domain : String) (arg : Expr) : Json :=
  match domain with
  | "Int" | "Rat" | "Real" =>
    match number? (domain != "Int") arg with
    | some (p, q) => Json.mkObj [("kind", toJson "number"), ("numerator", toJson p), ("denominator", toJson q)]
    | none => Json.null
  | "List" | "Finset" | "Set" => if empty? arg then Json.mkObj [("kind", toJson "empty")] else Json.null
  | _ => Json.null

private def position (p : Position) : Json :=
  Json.mkObj [("line", toJson p.line), ("column", toJson p.column)]

private def before (a b : Position) : Bool :=
  a.line < b.line || (a.line == b.line && a.column ≤ b.column)

/-- Whether a command's source range holds a position (a declaration's name). -/
private def holds (map : FileMap) (cmd : Syntax) (at_ : Position) : Bool :=
  match cmd.getPos?, cmd.getTailPos? with
  | some a, some b => before (map.toPosition a) at_ && before at_ (map.toPosition b)
  | _, _ => false

/-- Every `ident` under a syntax node. -/
private partial def idents (stx : Syntax) : Array Name :=
  if stx.isIdent then #[stx.getId] else stx.getArgs.foldl (fun out s => out ++ idents s) #[]

/-- The namespaces a file enters or opens, with their prefixes, to activate scoped syntax before parsing. -/
private partial def scopes (stx : Syntax) : Array Name :=
  let here : Array Name :=
    if stx.isOfKind ``Lean.Parser.Command.namespace then
      (stx[1].getId.components.foldl (fun (acc : Array Name) c => acc.push ((acc.back?.getD .anonymous) ++ c)) #[])
    else if stx.isOfKind ``Lean.Parser.Command.open then idents stx
    else #[]
  stx.getArgs.foldl (fun out s => out ++ scopes s) here

/-- Parse a source file without elaborating it, with the scoped syntax of the namespaces it names. -/
def parseFile (env : Environment) (opts : Options) (path : System.FilePath) : IO (Array Syntax × FileMap) := do
  let input ← IO.FS.readFile path
  let ictx := Parser.mkInputContext input path.toString
  let pass (env : Environment) : IO (Array Syntax) := do
    let (_, st, msgs) ← Parser.parseHeader ictx
    let mut st := st
    let mut msgs := msgs
    let mut out := #[]
    repeat
      let pmctx : Parser.ParserModuleContext := { env, options := opts }
      let (cmd, st', msgs') := Parser.parseCommand ictx pmctx st msgs
      st := st'
      msgs := msgs'
      if Parser.isTerminalCommand cmd then break
      out := out.push cmd
    return out
  let first ← pass env
  let names := first.foldl (fun acc c => acc ++ scopes c) #[]
  let spaces := names.foldl (fun acc n => if acc.contains n then acc else acc.push n) #[]
  -- An `open` inside a namespace may name a namespace relative to it.
  let opened := spaces.foldl (fun acc n => acc ++ (spaces.map (· ++ n)) |>.push n) #[]
  let env := opened.foldl (fun env n => Parser.parserExtension.activateScoped env n) env
  return (← pass env, ictx.fileMap)

private partial def unwrapIn (stx : Syntax) : Syntax :=
  if stx.isOfKind ``Lean.Parser.Command.in then unwrapIn stx[2] else stx

private def child? (stx : Syntax) (kind : SyntaxNodeKind) : Option Syntax :=
  stx.getArgs.find? (·.isOfKind kind)

/-- How often `parameter` is named in the header's binders, and whether one of them is explicit. -/
private def headerBinders (binders : Syntax) (parameter : Name) : Nat × Bool := Id.run do
  let mut count := 0
  let mut explicit := false
  for b in binders.getArgs do
    let inGroup := ((idents b[1]).filter (· == parameter)).size
    let bare := if b.isIdent && b.getId == parameter then 1 else 0
    let named := inGroup + bare
    count := count + named
    if named > 0 && b.isOfKind ``Lean.Parser.Term.explicitBinder then explicit := true
  return (count, explicit)

/-- The kinds of body a `Nat` guard is not put in front of: a tactic block, a `fun` or a `match`. -/
def natUnguarded : Array SyntaxNodeKind :=
  #[``Lean.Parser.Term.byTactic, ``Lean.Parser.Term.byTactic', ``Lean.Parser.Term.fun, ``Lean.Parser.Term.match]

/-- The header binders and term body of `def`/`abbrev name … : Prop := body` at `selection`; a reason otherwise.
With `nat` the header need not declare `Prop` and a `where` or termination clause may follow the body. -/
def termBody (cmds : Array Syntax) (map : FileMap) (selection : Position) (nat : Bool) : Except String (Syntax × Syntax) :=
  Id.run do
  let some cmd := cmds.find? (holds map · selection)
    | return .error "declaration not found in the parsed source"
  let cmd := unwrapIn cmd
  unless cmd.isOfKind ``Lean.Parser.Command.declaration do
    return .error "not a single declaration"
  let decl := cmd[1]
  unless decl.isOfKind ``Lean.Parser.Command.definition || decl.isOfKind ``Lean.Parser.Command.abbrev do
    return .error "not a def or abbrev"
  let some sig := child? decl ``Lean.Parser.Command.optDeclSig
    | return .error "no binder header"
  let some value := child? decl ``Lean.Parser.Command.declValSimple
    | return .error "not a term body"
  let resultType := sig[1][0][1]  -- optType: optional (typeSpec: " : " term)
  unless nat || resultType.isOfKind ``Lean.Parser.Term.prop do
    return .error "the header does not declare the type Prop"
  if value.getArgs.size < 2 then
    return .error "not a term body"
  if !nat && (value.getArgs.extract 2 value.getArgs.size).any (·.getPos?.isSome) then
    return .error "the body has a where or termination clause"
  return .ok (sig[0], value[1])

private def spanOf (map : FileMap) (stx : Syntax) : Option Json :=
  match stx.getPos?, stx.getTailPos? with
  | some a, some b => some (Json.mkObj [("start", position (map.toPosition a)), ("end", position (map.toPosition b))])
  | _, _ => none

/-- The term body of `def`/`abbrev name (… parameter …) : Prop := body`, by its source span; a reason otherwise.
For a `Nat` parameter (`nat`) the header need not declare `Prop` (the site's elaborated type is a `Prop` already),
a `where` or termination clause may follow the body, and the body is not a tactic block, `fun` or `match`. -/
def bodySpan (cmds : Array Syntax) (map : FileMap) (selection : Position) (parameter : Name) (nat : Bool) : Json :=
  match termBody cmds map selection nat with
  | .error reason => Json.mkObj [("reason", toJson reason)]
  | .ok (binders, body) =>
    let (count, explicit) := headerBinders binders parameter
    if !(count == 1 && explicit) then
      Json.mkObj [("reason", toJson "the parameter is not one explicit header binder")]
    else if nat && natUnguarded.any body.isOfKind then
      Json.mkObj [("reason", toJson "the body is a tactic block, a fun or a match")]
    else (spanOf map body).getD (Json.mkObj [("reason", toJson "the body has no source position")])

/-! ## Boundary slots

Inside a predicate's term body, the terms whose change moves a boundary of the predicate rather than its value at
one point: a comparison's relation (`threshold`, or `sign` against the literal `0`), the literal a cardinality is
compared with (`cardinality`), and a range or interval whose emptiness is a condition on the parameters (`range`).
Lean reports each slot's exact span and a stable identifier, `l<line>c<column>` of its first character, so that
Python changes the source by span and reads no Lean syntax. -/

/-- The relations of a comparison, by syntax kind (`<=` and `>=` parse as `≤` and `≥`). -/
def relations : Array (SyntaxNodeKind × String) :=
  #[(`«term_<_», "lt"), (`«term_≤_», "le"), (`«term_>_», "gt"), (`«term_≥_», "ge"), (`«term_=_», "eq")]

/-- The cardinality functions a `cardinality` slot compares with a literal. -/
def cardinalities : Array Name :=
  #[`Finset.card, `Fintype.card, `Nat.card, `Set.ncard, `Multiset.card, ``List.length, ``Array.size]

/-- The ranges and intervals of a `range` slot, by arity, and when each is empty: `range n` and `List.range n`
at `n = 0`, `Icc a b` when `¬(a ≤ b)`, `Ico a b` and `Ioc a b` when `¬(a < b)` (in any preorder). -/
def ranges : Array (Name × Nat × String) :=
  #[(`Finset.range, 1, "eq"), (``List.range, 1, "eq"), (`Finset.Icc, 2, "le"), (`Set.Icc, 2, "le"),
    (`Finset.Ico, 2, "lt"), (`Finset.Ioc, 2, "lt"), (`Set.Ico, 2, "lt"), (`Set.Ioc, 2, "lt")]

/-- The one known constant a source identifier names, among those the elaborated body uses: the name itself, or
a name it is a suffix of (`range` under `open Finset`). None if no or several known constants match. -/
def resolveKnown (used : NameSet) (known : Array Name) (id : Name) : Option Name :=
  match known.filter (fun c => used.contains c && (c == id || id.isSuffixOf c)) with
  | #[c] => some c
  | _ => none

private def kindHas (stx : Syntax) (part : String) : Bool := (stx.getKind.toString.splitOn part).length > 1

private def identArgs (stx : Syntax) : Array Name :=
  stx.getArgs.filterMap fun a => if a.isIdent then some a.getId else none

/-- The names a body binds again: binder identifiers of `fun`, `∀`, `∃`, `let`, `match` patterns and the
binders of notations (`∑ x ∈ s, …`). A parameter that a body binds again is not the parameter everywhere. -/
partial def rebound (stx : Syntax) : Array Name :=
  let here : Array Name :=
    if stx.isOfKind ``Lean.binderIdent then idents stx
    else if stx.isOfKind ``Lean.Parser.Term.basicFun then
      stx[0].getArgs.foldl (fun out a => if a.isIdent then out.push a.getId
        else if a.isOfKind ``Lean.Parser.Term.typeAscription || a.isOfKind ``Lean.Parser.Term.paren then
          out ++ idents a[1]
        else out) #[]
    else if stx.isOfKind ``Lean.Parser.Term.forall then identArgs stx[1]
    else if stx.isOfKind ``Lean.Parser.Term.letIdDecl || stx.isOfKind ``Lean.Parser.Term.letPatDecl
        || stx.isOfKind ``Lean.Parser.Term.letEqnsDecl then idents stx[0]
    else if stx.isOfKind ``Lean.Parser.Term.matchAlt then idents stx[1]
    else if stx.isOfKind ``Lean.Parser.Term.explicitBinder || stx.isOfKind ``Lean.Parser.Term.implicitBinder
        || stx.isOfKind ``Lean.Parser.Term.strictImplicitBinder || stx.isOfKind ``Lean.Parser.Term.instBinder then
      idents stx[1]
    else if kindHas stx "Binder" && !kindHas stx "binderPred" then identArgs stx
    else #[]
  stx.getArgs.foldl (fun out s => out ++ rebound s) here

/-- A side of a comparison or an argument of a range: exactly a header parameter, an integer literal, the
cardinality function it applies, and the header parameters it names. -/
structure Side where
  parameter : Option Name := none
  number : Option Int := none
  card : Option Name := none
  mentions : Array Name := #[]
  deriving Inhabited

private partial def strip (stx : Syntax) : Syntax :=
  if stx.isOfKind ``Lean.Parser.Term.paren || stx.isOfKind ``Lean.Parser.Term.typeAscription then strip stx[1]
  else stx

private def intLiteral (stx : Syntax) : Option Int :=
  match stx.isNatLit? with
  | some n => some n
  | none => if stx.isOfKind `«term-_» then (stx[1].isNatLit?).map fun n => -(n : Int) else none

def sideOf (header : Array Name) (used : NameSet) (stx : Syntax) : Side :=
  let t := strip stx
  let mentions := (idents t).foldl (fun out n =>
    let r := n.getRoot
    if header.contains r && !out.contains r then out.push r else out) #[]
  let card : Option Name :=
    if t.isIdent && t.getId.getNumParts == 2 && header.contains t.getId.getRoot then
      resolveKnown used cardinalities (Name.mkSimple t.getId.getString!)
    else if t.isOfKind ``Lean.Parser.Term.proj && t[2].isIdent then resolveKnown used cardinalities t[2].getId
    else if t.isOfKind ``Lean.Parser.Term.app && t[0].isIdent then resolveKnown used cardinalities t[0].getId
    else if t.isOfKind `Finset.«term#_» && used.contains `Finset.card then some `Finset.card
    else none
  let parameter := if t.isIdent && header.contains t.getId then some t.getId else none
  { parameter, number := intLiteral t, card, mentions }

private def sideJson (s : Side) : Json :=
  match s.parameter, s.number with
  | some p, _ => Json.mkObj [("parameter", toJson p.toString)]
  | none, some n => Json.mkObj [("number", toJson n)]
  | none, none => Json.null

private def slotName (map : FileMap) (stx : Syntax) : String :=
  match stx.getPos? with
  | some a => let p := map.toPosition a; s!"l{p.line}c{p.column}"
  | none => ""

private def slotRow (map : FileMap) (shadowed : Array Name) (kind : String) (at_ : Syntax) (mentions : Array Name)
    (extra : List (String × Json)) : Option Json := do
  let span ← spanOf map at_
  return Json.mkObj ([("slot", toJson (slotName map at_)), ("kind", toJson kind), ("span", span),
    ("parameters", toJson (mentions.map (·.toString))),
    ("shadowed", toJson ((mentions.filter shadowed.contains).map (·.toString)))] ++ extra)

/-- The `threshold`, `sign` and `cardinality` slots of one comparison `l rel r`. -/
def comparisonSlots (map : FileMap) (header shadowed : Array Name) (used : NameSet) (stx : Syntax)
    (relation : String) : Array Json := Id.run do
  let mut out : Array Json := #[]
  let l := sideOf header used stx[0]
  let r := sideOf header used stx[2]
  let mentions := l.mentions ++ r.mentions.filter (!l.mentions.contains ·)
  let named := l.mentions.size > 0 || r.mentions.size > 0
  let other := (l.mentions.size > 0 && r.mentions.size > 0) || l.number.isSome || r.number.isSome
  if relation != "eq" && named && other then
    let kind := if l.number == some 0 || r.number == some 0 then "sign" else "threshold"
    let (parameter, number) : Option Name × Option Int := match l.parameter, r.number, r.parameter, l.number with
      | some p, some n, _, _ => (some p, some n)
      | _, _, some p, some n => (some p, some n)
      | _, _, _, _ => (none, none)
    if let some j := slotRow map shadowed kind stx[1] mentions [("relation", toJson relation),
        ("parameter", toJson (parameter.map (·.toString))), ("literal", toJson number)] then
      out := out.push j
  let card : Option (Side × Syntax × Nat) := match l.card, r.card, l.number, r.number with
    | some _, _, _, some n => if n ≥ 0 then some (l, stx[2], n.toNat) else none
    | _, some _, some n, _ => if n ≥ 0 then some (r, stx[0], n.toNat) else none
    | _, _, _, _ => none
  if let some (side, lit, k) := card then
    if let some j := slotRow map shadowed "cardinality" (strip lit) side.mentions [("relation", toJson relation),
        ("form", toJson (side.card.map (·.toString))), ("literal", toJson k)] then
      out := out.push j
  return out

/-- The `range` slot of `form a b`, when every argument is a header parameter or an integer literal and one is a
parameter: `empty` says when the range is empty, `negated` (`left relation right`). -/
def rangeSlot (map : FileMap) (header shadowed : Array Name) (used : NameSet) (stx : Syntax) : Option Json := do
  guard (stx.isOfKind ``Lean.Parser.Term.app && stx[0].isIdent)
  let form ← resolveKnown used (ranges.map (·.1)) stx[0].getId
  let (_, arity, relation) ← ranges.find? (·.1 == form)
  let args := stx[1].getArgs.map (sideOf header used ·)
  guard (args.size == arity && args.all (fun a => a.parameter.isSome || a.number.isSome)
    && args.any (·.parameter.isSome))
  let (left, right) := if arity == 1 then (args[0]!, ({ number := some 0 } : Side)) else (args[0]!, args[1]!)
  slotRow map shadowed "range" stx (args.filterMap (·.parameter)) [("form", toJson form.toString),
    ("empty", Json.mkObj [("relation", toJson relation), ("negated", toJson (arity == 2)),
      ("left", sideJson left), ("right", sideJson right)])]

/-- Every boundary slot under `stx`, in source order. -/
partial def slots (map : FileMap) (header shadowed : Array Name) (used : NameSet) (stx : Syntax) : Array Json :=
  let here := match relations.find? (stx.isOfKind ·.1) with
    | some (_, relation) => comparisonSlots map header shadowed used stx relation
    | none => #[]
  let here := match rangeSlot map header shadowed used stx with
    | some j => here.push j
    | none => here
  stx.getArgs.foldl (fun out a => out ++ slots map header shadowed used a) here

/-! ## Drops

A drop edit deletes one hypothesis of a predicate's term body (a premise `a` of `a → b`, or a conjunct of
`a ∧ b`, under any `∀` and parentheses), or one proposition field of a release-local structure that a reached
predicate takes. Lean reports the text the edit deletes, with the `→` or `∧` that joins it, and a stable
identifier, `l<line>c<column>` of the dropped term's (or field binder's) first character. -/

private def deletion (map : FileMap) (start stop : Option String.Pos.Raw) : Option Json := do
  let a ← start
  let b ← stop
  return Json.mkObj [("start", position (map.toPosition a)), ("end", position (map.toPosition b))]

private def dropRow (map : FileMap) (header : Array Name) (kind : String) (dropped : Syntax)
    (start stop : Option String.Pos.Raw) : Array Json := Id.run do
  let some span := deletion map start stop | return #[]
  let mentions := (idents dropped).foldl (fun out n =>
    let r := n.getRoot
    if header.contains r && !out.contains r then out.push r else out) #[]
  return #[Json.mkObj [("slot", toJson (slotName map dropped)), ("kind", toJson kind), ("span", span),
    ("parameters", toJson (mentions.map (·.toString)))]]

/-- The premises and conjuncts of a term body that a drop edit may delete, in source order. -/
partial def drops (map : FileMap) (header : Array Name) (stx : Syntax) : Array Json :=
  let t := strip stx
  if t.isOfKind ``Lean.Parser.Term.forall then drops map header t[t.getNumArgs - 1]
  else if t.isOfKind ``Lean.Parser.Term.arrow then
    dropRow map header "premise" t[0] t[0].getPos? t[2].getPos? ++ drops map header t[2]
  else if t.isOfKind `«term_∧_» then
    let (l, r) := (t[0], t[2])
    let right := if (strip r).isOfKind `«term_∧_» then drops map header r
      else dropRow map header "conjunct" r l.getTailPos? r.getTailPos? ++ drops map header r
    dropRow map header "conjunct" l l.getPos? r.getPos? ++ drops map header l ++ right
  else #[]

/-- The boundary slots and droppable hypotheses of a predicate's term body, with the body's span; a reason when
it has no such body. -/
def boundaries (cmds : Array Syntax) (map : FileMap) (selection : Position) (used : NameSet) : Json :=
  match termBody cmds map selection false with
  | .error reason => Json.mkObj [("reason", toJson reason)]
  | .ok (binders, body) =>
    let header := binders.getArgs.foldl (fun out b => if b.isIdent then out.push b.getId else out ++ idents b[1]) #[]
    let shadowed := (rebound body).filter header.contains
    match spanOf map body with
    | none => Json.mkObj [("reason", toJson "the body has no source position")]
    | some span => Json.mkObj [("body", span), ("slots", Json.arr (slots map header shadowed used body)),
        ("drops", Json.arr (drops map header body))]

/-- `f.eq_1`, `f.eq_def`, `f.eq_unfold`: an equation lemma Lean generates for `f` (as stage0/Definitions.lean). -/
def isEquationOf (f : Name) : Name → Bool
  | .str p s => p == f && (s == "eq_def" || s == "eq_unfold" || (s.startsWith "eq_" && (s.drop 3).isNat))
  | _ => false

/-- The constants an expression mentions; a primitive projection counts as its projection function. -/
def mentions (env : Environment) (e : Expr) : IO (Array Name) := do
  let found ← IO.mkRef ({} : NameSet)
  e.forEach fun sub => do
    match sub with
    | .const n _ => found.modify (·.insert n)
    | .proj s i _ =>
      if let some field := (getStructureFields env s)[i]? then
        if let some fn := getProjFnForField? env s field then found.modify (·.insert fn)
    | _ => pure ()
  return (← found.get).foldl (·.push ·) #[]

/-- Every constant of the release-local modules, by name, with the constants its type and value mention: the
lower bound on what the proofs use (equation lemmas, fields, constructors, recursors) that a drop checks. -/
def releaseUses (env : Environment) (modules : NameSet) : IO (Array (Name × Array Name)) := do
  let names := env.constants.map₁.fold (init := #[]) fun acc n _ =>
    match env.getModuleIdxFor? n >>= (env.header.moduleNames[·.toNat]?) with
    | some m => if modules.contains m then acc.push n else acc
    | none => acc
  let sorted := names.qsort (fun a b => a.toString < b.toString)
  sorted.mapM fun n => do
    let some ci := env.find? n | return (n, #[])
    let inValue ← match ci.value? (allowOpaque := true) with
      | some v => mentions env v
      | none => pure #[]
    return (n, (← mentions env ci.type) ++ inValue)

/-- The first release constant, outside `skip`, that mentions a constant `hit` holds. -/
def firstUser (uses : Array (Name × Array Name)) (skip hit : Name → Bool) : Option Name :=
  uses.findSome? fun (c, used) => if !skip c && used.any hit then some c else none

/-- What Lean generates for a structure `s` itself: its constructor, recursors, projections, `noConfusion`,
`ctorIdx`, the lemmas of its constructor, `ext` lemmas and internal details. They follow an edit of `s`. -/
def generatedFor (env : Environment) (s c : Name) : Bool :=
  c == s || (s.isPrefixOf c && (c.isInternalDetail || isAuxRecursor env c || isNoConfusion env c
    || (env.getProjectionFnInfo? c).isSome
    || [`noConfusionType, `ctorIdx, `ext, `ext_iff].any (c == s ++ ·)
    || (match env.find? c with | some (.ctorInfo _) | some (.recInfo _) => true | _ => false)
    || (match env.find? c.getPrefix with | some (.ctorInfo _) => true | _ => false)))

/-- The field binders of a `structure`/`class` command, with the names each declares. -/
private partial def fieldBinders (stx : Syntax) : Array (Syntax × Array Name) :=
  if stx.isOfKind ``Lean.Parser.Command.structSimpleBinder then #[(stx, #[stx[1].getId])]
  else if stx.isOfKind ``Lean.Parser.Command.structExplicitBinder
      || stx.isOfKind ``Lean.Parser.Command.structImplicitBinder
      || stx.isOfKind ``Lean.Parser.Command.structInstBinder then
    #[(stx, stx[2].getArgs.filterMap fun a => if a.isIdent then some a.getId else none)]
  else stx.getArgs.foldl (fun out a => out ++ fieldBinders a) #[]

/-- The proposition fields of a release-local structure `s`: for each, the span of its own binder in the
structure's source (a drop deletes it) and its identifier, the first release constant that projects, builds or
eliminates `s`'s field (`used_by`, `use`), or why it has no binder of its own. -/
def structureFields (cmds : Option (Array Syntax × FileMap)) (selection : Option Position)
    (uses : Array (Name × Array Name)) (s : Name) : MetaM Json := do
  let env ← getEnv
  let some info := getStructureInfo? env s | return Json.mkObj [("reason", toJson "not a structure")]
  let some (.inductInfo ind) := env.find? s | return Json.mkObj [("reason", toJson "not a structure")]
  let binders : Except String (Array (Syntax × Array Name) × FileMap) := match cmds, selection with
    | some (cmds, map), some at_ => match cmds.find? (holds map · at_) with
      | some cmd =>
        let cmd := unwrapIn cmd
        if cmd.isOfKind ``Lean.Parser.Command.declaration && cmd[1].isOfKind ``Lean.Parser.Command.structure then
          .ok (fieldBinders cmd[1], map)
        else .error "not a structure command"
      | none => .error "declaration not found in the parsed source"
    | _, _ => .error "no source file or declaration range"
  let eliminators := [s ++ `rec, s ++ `casesOn, s ++ `recOn]
  let mut out : Array Json := #[]
  for field in info.fieldNames do
    let some proj := getProjFnForField? env s field | continue
    let isProof ← forallTelescope (← getConstInfo proj).type fun _ r => isProp r
    unless isProof do continue
    let mut row : List (String × Json) := [("field", toJson field.toString)]
    let user := firstUser uses (generatedFor env s) fun c => c == proj
    let built := firstUser uses (generatedFor env s) fun c => ind.ctors.contains c
    let cases := firstUser uses (generatedFor env s) fun c => eliminators.contains c
    match user, built, cases with
    | some u, _, _ => row := row ++ [("used_by", toJson u.toString), ("use", toJson "projects")]
    | none, some u, _ => row := row ++ [("used_by", toJson u.toString), ("use", toJson "builds")]
    | none, none, some u => row := row ++ [("used_by", toJson u.toString), ("use", toJson "eliminates")]
    | none, none, none => pure ()
    match binders with
    | .error reason => row := row ++ [("reason", toJson reason)]
    | .ok (bs, map) =>
      match bs.filter (·.2.contains field) with
      | #[(b, names)] =>
        if names.size != 1 then row := row ++ [("reason", toJson "the field shares its binder with other fields")]
        else if let some span := spanOf map b then
          row := row ++ [("slot", toJson (slotName map b)), ("span", span)]
        else row := row ++ [("reason", toJson "the field has no source position")]
      | _ => row := row ++ [("reason", toJson "the field is not declared in the structure's own fields")]
    out := out.push (Json.mkObj row)
  return Json.mkObj [("fields", Json.arr out)]

/-- How a parameter beyond the guard domains may be specialized: a type variable (`closed` when its sort is
exactly `Type`), a function space or a structure (`closed` when its type names no earlier parameter and no
universe variable), with the structure's name. A site of a type variable `α : Type u` also says whether the
predicate's module imports `Nat.card` (`polymorphic`, `card`). -/
def shapeOf (type : Expr) : MetaM (String × Bool × Option Name) := do
  let t := type.consumeMData
  let closed := !t.hasFVar && !t.hasLevelParam && !t.hasMVar
  match t with
  | .sort l => return if l.isZero then ("other", false, none) else ("type", l == Level.one, none)
  | .forallE .. => return ("function", closed, none)
  | _ =>
    if let .const s _ := t.getAppFn then
      if isStructure (← getEnv) s then return ("structure", closed, some s)
    return ("other", false, none)

/-- Whether `mod` imports, directly or not, the module that declares `c` (or declares it itself): an edit of `mod`
can then name `c`. -/
def imports (env : Environment) (mod c : Name) : Bool := Id.run do
  let some i := env.getModuleIdxFor? c | return false
  let some target := env.header.moduleNames[i.toNat]? | return false
  let names := env.header.moduleNames
  let mut seen : NameSet := {}
  let mut todo := #[mod]
  while !todo.isEmpty do
    let m := todo.back!
    todo := todo.pop
    if m == target then return true
    if seen.contains m then continue
    seen := seen.insert m
    if let some j := names.idxOf? m then
      if let some data := env.header.moduleData[j]? then
        todo := todo ++ data.imports.map (·.module)
  return false

structure State where
  sites : Array Json := #[]
  binders : Array Json := #[]
  bodies : Std.HashMap (Name × Nat) Json := {}
  boundaries : Std.HashMap Name Json := {}  -- by declaration, in the order first reached (`order`)
  order : Array Name := #[]
  parsed : Std.HashMap String (Array Syntax × FileMap) := {}
  structures : Std.HashMap Name Json := {}  -- by structure, in the order first reached (`structureOrder`)
  structureOrder : Array Name := #[]
  uses : Option (Array (Name × Array Name)) := none  -- `releaseUses`, made once when first needed

/-- A source file parsed once per run. -/
private def parsedFile (st : IO.Ref State) (path : String) : MetaM (Array Syntax × FileMap) := do
  if let some p := (← st.get).parsed[path]? then return p
  let p ← parseFile (← getEnv) (← getOptions) path
  st.modify fun s => { s with parsed := s.parsed.insert path p }
  return p

/-- `releaseUses`, made once per run. -/
private def usesOf (st : IO.Ref State) (modules : NameSet) : MetaM (Array (Name × Array Name)) := do
  if let some u := (← st.get).uses then return u
  let u ← releaseUses (← getEnv) modules
  st.modify fun s => { s with uses := some u }
  return u

/-- The proposition fields of a release-local structure, reported once per run. -/
private def reportStructure (st : IO.Ref State) (files : Std.HashMap Name String) (modules : NameSet) (s : Name)
    : MetaM Unit := do
  if (← st.get).structures.contains s then return
  let env ← getEnv
  let some mod := env.getModuleIdxFor? s >>= (env.header.moduleNames[·.toNat]?) | return
  unless modules.contains mod do return
  let loc ← findDeclarationRanges? s
  let parsed ← match files[mod]? with
    | some path => some <$> parsedFile st path
    | none => pure none
  let found ← structureFields parsed (loc.map (·.selectionRange.pos)) (← usesOf st modules) s
  let row := Json.mkObj [("module", toJson mod.toString), ("structure", toJson s.toString)]
  st.modify fun x => { x with structures := x.structures.insert s (row.mergeObj found),
                              structureOrder := x.structureOrder.push s }

private def report (st : IO.Ref State) (files : Std.HashMap Name String) (modules : NameSet) (root name mod : Name)
    (outer args : Array Expr) (info : DefinitionVal) : MetaM Unit := do
  forallTelescope info.type fun params result => do
    unless result.isProp && !args.isEmpty do return
    let loc ← findDeclarationRanges? name
    let span := loc.map fun r => Json.mkObj [
      ("start", toJson r.range.pos), ("end", toJson r.range.endPos),
      ("name_start", toJson r.selectionRange.pos), ("name_end", toJson r.selectionRange.endPos)]
    let names ← params.mapM fun p => return (← p.fvarId!.getDecl).userName
    unless (← st.get).boundaries.contains name do
      let found ← match files[mod]?, loc with
        | some path, some r => do
          let (cmds, map) ← parsedFile st path
          let used := info.value.getUsedConstants.foldl (·.insert ·) ({} : NameSet)
          pure (boundaries cmds map r.selectionRange.pos used)
        | _, _ => pure (Json.mkObj [("reason", toJson "no source file or declaration range")])
      let unfolded := firstUser (← usesOf st modules) (isEquationOf name) (isEquationOf name)
      let row := Json.mkObj [("module", toJson mod.toString), ("declaration", toJson name.toString),
                             ("unfolded_by", toJson (unfolded.map (·.toString)))]
      st.modify fun s => { s with boundaries := s.boundaries.insert name (row.mergeObj found),
                                  order := s.order.push name }
    for i in [:min params.size args.size] do
      let p ← params[i]!.fvarId!.getDecl
      if !p.binderInfo.isExplicit then continue
      let (domain, element) := domainOf p.type
      let arg := args[i]!.consumeMData
      let binder := outer.idxOf? arg
      let value ← if domain == "Nat" then getNatValue? arg else pure none
      let mut extra : List (String × Json) := []
      let (shape, closed, struct) ← shapeOf p.type
      if domain == "other" then
        extra := [("shape", toJson shape), ("closed", toJson closed), ("structure", toJson (struct.map (·.toString)))]
        -- A type variable `α : Type u`: an edit can guard on `Nat.card α` when the predicate's module imports it.
        if let .sort (.succ l) := p.type.consumeMData then
          if !l.isZero then
            extra := extra ++ [("polymorphic", toJson true), ("card", toJson (imports (← getEnv) mod `Nat.card))]
        if let some s := struct then reportStructure st files modules s
      if domain != "Nat" then
        let element ← element.mapM fun e => return toString (← ppExpr e)
        extra := extra ++ [("type", toJson (toString (← ppExpr p.type))), ("element", toJson element),
                  ("literal", literal? domain arg)]
      if domain != "other" || shape != "other" then
        let body ← match (← st.get).bodies[(name, i)]?, files[mod]?, loc with
          | some known, _, _ => pure known
          | none, some path, some r => do
            let (cmds, map) ← parsedFile st path
            let found := bodySpan cmds map r.selectionRange.pos p.userName (domain == "Nat")
            st.modify fun s => { s with bodies := s.bodies.insert (name, i) found }
            pure found
          | none, _, _ => pure (Json.mkObj [("reason", toJson "no source file or declaration range")])
        extra := extra ++ [("body", body)]
      let row := Json.mkObj ([("root", toJson root.toString), ("module", toJson mod.toString),
                            ("declaration", toJson name.toString), ("parameter", toJson p.userName.toString),
                            ("parameter_index", toJson i),
                            ("ambiguous", toJson ((names.filter (· == p.userName)).size != 1)),
                            ("span", toJson span), ("binder", toJson binder), ("value", toJson value),
                            ("domain", toJson domain)] ++ extra)
      st.modify fun s => { s with sites := s.sites.push row }

private partial def visit (st : IO.Ref State) (files : Std.HashMap Name String) (modules : NameSet) (root : Name)
    (outer : Array Expr) (seen : IO.Ref ExprSet) (active : NameSet) (expr : Expr) : MetaM Unit := do
  let e := expr.consumeMData
  if (← seen.get).contains e then return
  seen.modify (·.insert e)
  let go := visit st files modules root outer seen
  match e with
  | .forallE _ type body _ | .lam _ type body _ =>
    go active type
    go active body
  | .letE _ type value body _ =>
    go active type
    go active (body.instantiate1 value)
  | .proj _ _ body => go active body
  | _ =>
    let fn := e.getAppFn.consumeMData
    let args := e.getAppArgs
    for arg in args do go active arg
    if let .const name levels := fn then
      let env ← getEnv
      if active.contains name then return
      if let some (mod, info) := localDef? env modules name then
        unless name.isInternal do report st files modules root name mod outer args info
        let body := info.value.instantiateLevelParams info.levelParams levels
        go (active.insert name) (mkAppN body args).headBeta
      else if (env.getModuleIdxFor? name).isNone then
        if let some (.defnInfo info) := env.find? name then
          let body := info.value.instantiateLevelParams info.levelParams levels
          go (active.insert name) (mkAppN body args).headBeta
    else if e.isApp then
      go active fn

/-- The sites reached from each root, with `modules` the release-local modules. -/
def sites (roots : Array Name) (modules : NameSet) (files : Std.HashMap Name String)
    : MetaM (Array Json × Array Json × Array Json × Array Json) := do
  let st ← IO.mkRef ({} : State)
  for n in roots do
    forallTelescope (← getConstInfo n).type fun outer body => do
      for i in [:outer.size] do
        let d ← outer[i]!.fvarId!.getDecl
        st.modify fun s => { s with binders := s.binders.push (Json.mkObj [
          ("root", toJson n.toString), ("index", toJson i), ("name", toJson d.userName.toString),
          ("domain", toJson (domainOf d.type).1)]) }
      let seen ← IO.mkRef ({} : ExprSet)
      for param in outer do
        visit st files modules n outer seen {} (← param.fvarId!.getDecl).type
      visit st files modules n outer seen {} body
  let st ← st.get
  return (st.sites, st.binders, st.order.filterMap (st.boundaries[·]?),
    st.structureOrder.filterMap (st.structures[·]?))

elab "#refuto_guard_sites " input:str : command => liftTermElabM do
  let json ← IO.ofExcept (Json.parse input.getString)
  let input : Input ← IO.ofExcept (fromJson? json)
  let roots ← input.roots.mapM fun r => realizeGlobalConstNoOverload (mkIdent r.toName)
  let modules := input.modules.foldl (fun found m => found.insert m.toName) ({} : NameSet)
  let files := input.files.foldl (fun m f => m.insert f.module.toName f.path) ({} : Std.HashMap Name String)
  let (found, binders, bounds, structs) ← sites roots modules files
  let doc := Json.mkObj [("sites", Json.arr found), ("binders", Json.arr binders), ("boundaries", Json.arr bounds),
                         ("structures", Json.arr structs)]
  IO.println s!"refuto.guard.sites\t{doc.compress}"

end Refuto.Fuzz.GuardSites
