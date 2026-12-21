/-
The theorems Γ of an edit (docs/theory.md#what-an-edit-preserves), each compared with its original statement.

`#refuto_gamma_baseline` runs in the original build. Its input names `modules` and `targets`; its output
lists, as `theorems`, every non-internal theorem declared in the modules, in module order, and then each
target theorem declared in another module. A record holds the theorem's module, its name (as text and as
`parts`), its universe parameters, its closed type, encoded with every constant kept so that an edited
definition stays a reference by name, and whether it is a target.

`#refuto_gamma` runs in the edited build. Its input names `modules` and the `originals` to compare. Its
output has one row per non-internal theorem declared in the modules, in module order, then one per
original declared elsewhere or not found: `unchanged` or `changed` for an original theorem, `new` for
another one, `missing` for an original theorem that the edited build does not declare in its module.
A present row lists the axioms its theorem uses transitively. `axioms` is the union of the axioms of
every theorem of the modules, internal ones included. `collectAxioms` runs once per theorem.

A constant that Lean creates on demand for a reserved name (an equation lemma `f.eq_1` or `f.eq_def`, a
congruence lemma `S.mk.congr_simp`) lands in whichever module first asks for it, so it is no theorem of a
module: neither command lists it among the theorems of the modules, and its axioms still count. A target or an
original that is one is read wherever Lean created it, or created by the query when no imported module holds it,
and compared like any other; it is `missing` only when Lean cannot create it (its definition is gone).

The baseline also lists, as `generated`, every generated constant that a listed statement reaches through
the statements and the types and values of generated constants: a definition or theorem whose name is
internal once a private prefix is removed (`_proof_1`, `_aux`), or a matcher. A record holds its name, its
universe parameters, its kind, its type and, for a definition, its value. `#refuto_gamma` takes them as
`generated`.

Two statements are the same when they are equal after removing metadata, binder names and the names of
the declaration's universe parameters, which are compared by position. Binder information, levels,
projections and literals must match. A constant matches a constant of the same name, except that a
generated constant of the snapshot and a generated constant of the edited build, whatever their names,
match when they are of the same kind, their types are the same and, for definitions, their values are
the same, by this same rule; a theorem's proof is not compared. So a matcher that an edit renumbers
(`Q.match_1` becomes `Q.match_3`) still matches, and one whose body changed does not. An auto-named
instance of the snapshot matches an instance of the same name, or an auto-named instance of the edited
build that is the same by that rule: an edit that renames it (`instCNat` becomes `instCNat_1`) leaves
the statement as it was, and one that only changes its body does so too, as for a user-named definition.
A user-named constant matches by name only. A snapshot without `generated` or `instances` compares those
constants by name. A `changed` row names the generated constants that either statement mentions.

Lean keeps no flag for an auto-named instance, so its declaration ranges decide: an instance is auto-named
when its selection range starts where its declaration range does. Lean selects the `instance` keyword of
an `instance` command without a name, and the class of a `deriving` clause, while a written name follows
the keyword. An auto-named instance with a doc comment, attributes or other modifiers before the keyword
therefore reads as user-named and compares by name. The baseline lists, as `instances`, the auto-named
instances declared in its `modules` that a listed statement reaches, through the statements and the types
and values of generated constants and of those instances, in the format of `generated`.

An unchanged statement type does not make the edited build a model of the original Γ with one symbol's value
changed: a definition that no statement changes can still have another value, because its elaboration asked
about the edited symbol (#293). So the baseline also lists, as `definitions`, every constant that the listed
statements reach through content, where content is a definition's or an opaque constant's value, an inductive
type's constructors, and every type, but not a theorem's proof; it follows only constants declared in the modules,
in the query's own text (`local`), or generated. A record holds its name, universe parameters, kind, role, type,
value, and an inductive type's parameters, indices and constructors. Given them, `#refuto_gamma` adds `model`:
from each retained original, it compares as above, except that a constant of the modules (`named`), or an
auto-named instance of the same name, matches only the edited build's constant of its name with the same kind,
universe parameters, type and content. One symbol, a definition or opaque constant of the modules, may differ in
value, keeping its type: it is none when nothing differs, else the first constant on a differing path that leaves
nothing differing when free. `drift` lists, for each root that still differs, the path from it to the first
difference. A theorem's proof may change; a wrapper `def w := s` of the symbol keeps its value. `reached` lists, in
the format of `definitions`, what the edited statements reach in the edited build, following the constants of the
input's `named` modules.

The reference's claims are roots of the same check, in queries of their own (#331): the reference may import the
challenge's own copies of the definitions, which cannot be elaborated beside Γ's modules, and it is elaborated again
at each edit. `#refuto_gamma_reference_baseline` elaborates the reference's text before its command, in the original
build, and lists as `definitions` what its claims reach, following the constants of those of the input's `modules`
the reference imports (listed as `modules`) and the constants the reference declares; `references` holds each
claim's name, universe parameters and type. `#refuto_gamma_reference` elaborates the same text in an edited build
and gives the model check from the claims, where a constant the reference declares (`local`) matches by name and
content as a `named` one does, and the symbol `symbol`, when it fits, is tried first; `reached` is what the edited
claims reach. Where the reference is not known to elaborate in the edited build (`elaborated` false), it imports the
reference's modules alone and starts from the claims as the original build stated them, and a `local` constant
never matches. A snapshot of #293 records the claims in `references` of the statements' snapshot; there they are
roots of `#refuto_gamma`'s check, and a `local` constant never matches.

A named module that is not imported is an error. refuto.kernel.lean_query inlines Query.lean, ProofExpr.lean
and this text after the imports; it needs `import Lean`.
-/
namespace Refuto.Fuzz.Gamma

open Lean Elab Command Meta

def nameJson : Name → Array Json
  | .anonymous => #[]
  | .str p s => (nameJson p).push (toJson s)
  | .num p n => (nameJson p).push (toJson n)

def readName (j : Json) : Except String Name := do
  (← j.getArr?).foldlM (init := .anonymous) fun p c =>
    match c with
    | .str s => pure (.str p s)
    | _ => return .num p (← c.getNat?)

private def node (tag : String) (fields : Array Json := #[]) : Json :=
  .arr (#[toJson tag] ++ fields)

private def writeLevel : Level → Except String Json
  | .zero => pure (node "zero")
  | .succ u => return node "succ" #[← writeLevel u]
  | .max u v => return node "max" #[← writeLevel u, ← writeLevel v]
  | .imax u v => return node "imax" #[← writeLevel u, ← writeLevel v]
  | .param n => pure (node "param" #[.arr (nameJson n)])
  | .mvar _ => .error "unresolved universe metavariable"

private def writeBinder : BinderInfo → Json
  | .default => toJson (0 : Nat)
  | .implicit => toJson (1 : Nat)
  | .strictImplicit => toJson (2 : Nat)
  | .instImplicit => toJson (3 : Nat)

-- The format of Refuto.Checker.decode. Nodes are shared by `Expr.equal`, which compares binder names and
-- information; `Expr`'s own `==` does not, and would merge two binders that differ only there.
private partial def encodeExpr (e : Expr) : StateT (Array Json × Std.HashMap ExprStructEq Nat) (Except String) Nat := do
  if let some i := (← get).2[(e : ExprStructEq)]? then return i
  let expr := fun x => toJson <$> encodeExpr x
  let name := fun x => Json.arr (nameJson x)
  let data ← match e with
    | .mdata _ b => return ← encodeExpr b
    | .const n us => pure <| node "const" #[name n, .arr (← liftM <| us.toArray.mapM writeLevel)]
    | .bvar i => pure <| node "var" #[toJson i]
    | .sort u => pure <| node "sort" #[← liftM (writeLevel u)]
    | .app f a => pure <| node "app" #[← expr f, ← expr a]
    | .lam n t b i => pure <| node "lam" #[name n, ← expr t, ← expr b, writeBinder i]
    | .forallE n t b i => pure <| node "forall" #[name n, ← expr t, ← expr b, writeBinder i]
    | .letE n t v b d => pure <| node "let" #[name n, ← expr t, ← expr v, ← expr b, toJson d]
    | .lit (.natVal n) => pure <| node "nat" #[toJson n]
    | .lit (.strVal s) => pure <| node "str" #[toJson s]
    | .proj n i b => pure <| node "proj" #[name n, toJson i, ← expr b]
    | .fvar _ | .mvar _ => throw "statement is not closed"
  let i := (← get).1.size
  modify fun (nodes, seen) => (nodes.push data, seen.insert e i)
  return i

def encode (e : Expr) : Except String Json := do
  let (_, (nodes, _)) ← (encodeExpr e).run (#[], {})
  return Json.mkObj [("nodes", .arr nodes)]

private partial def strip (e : Expr) : StateM (Std.HashMap ExprStructEq Expr) Expr := do
  if let some r := (← get)[(e : ExprStructEq)]? then return r
  let r ← match e with
    | .mdata _ b => strip b
    | .app f a => pure <| .app (← strip f) (← strip a)
    | .lam _ t b i => pure <| .lam .anonymous (← strip t) (← strip b) i
    | .forallE _ t b i => pure <| .forallE .anonymous (← strip t) (← strip b) i
    | .letE _ t v b d => pure <| .letE .anonymous (← strip t) (← strip v) (← strip b) d
    | .proj s i b => pure <| .proj s i (← strip b)
    | _ => pure e
  modify (·.insert e r)
  return r

/-- `type` without metadata and binder names, with the universe parameters `levels` renamed by position. -/
def normalize (levels : List Name) (type : Expr) : Expr :=
  let positional := (List.range levels.length).map fun i => Level.param (.num `_refuto_level i)
  ((strip type).run' {}).instantiateLevelParams levels positional

/-- An internal name of a user declaration (`_proof_1`, `_aux`), or a matcher. A private name is user-named. -/
def isGenerated (env : Environment) (n : Name) : Bool :=
  (privateToUserName n).isInternal || isMatcherCore env n

/-- A constant Lean creates on demand for a reserved name (an equation lemma `f.eq_1` or `f.eq_def`, a
congruence lemma `S.mk.congr_simp`), in whichever module first asks for it. No module declares it. -/
def isOnDemand (env : Environment) (n : Name) : Bool :=
  isReservedName env n

def generated (env : Environment) (e : Expr) : Array Name :=
  e.getUsedConstants.filter (isGenerated env)

/-- The widths, in code points, of every way to write a suffix of `n`'s components as an identifier: each
component bare or between `«` and `»`, and the whole name also after `_root_.`. A superset of the widths a
written declaration name of `n` can have. -/
def writtenWidths (n : Name) : List Nat := Id.run do
  let parts := n.components.map fun
    | .str _ s => s.length
    | .num _ k => (toString k).length
    | .anonymous => 0
  let mut out : List Nat := []
  let mut width := 0
  let mut count := 0
  for l in parts.reverse do
    width := width + l + (if count == 0 then 0 else 1)
    count := count + 1
    out := out ++ (List.range (count + 1)).map (width + 2 * ·)
  return out ++ (List.range (count + 1)).map ("_root_.".length + width + 2 * ·)

/-- An instance declared without a written name. Lean selects the `instance` keyword of an `instance` command
without a name and the class of a `deriving` clause, and a written name otherwise. So the instance is
auto-named when its selection range starts where its declaration range does, or, past a doc comment,
attributes or modifiers, when the selection is one line exactly as wide as `instance` and no way of writing the
instance's name is that wide. An auto-named instance whose name can be written 8 code points wide
(`instDNat`) with something before its keyword reads as user-named. A generated constant is not one. -/
def isAutoNamedInstance (env : Environment) (n : Name) : Bool :=
  !isGenerated env n && isInstanceCore env n &&
    match declRangeExt.find? (level := .exported) env n <|> declRangeExt.find? (level := .server) env n with
    | some r =>
      let sel := r.selectionRange
      sel.pos == r.range.pos ||
        (sel.pos.line == sel.endPos.line && sel.endPos.column == sel.pos.column + "instance".length &&
          !(writtenWidths n).contains "instance".length)
    | none => false

/-- The definitions and theorems that `roots` reach through the types and values of the constants `keep`
accepts, sorted by name. -/
def reachable (env : Environment) (keep : Name → Bool) (roots : Array Expr) : Array (Name × ConstantInfo) :=
  Id.run do
  let used := fun (e : Expr) => e.getUsedConstants.filter keep
  let mut todo : Array Name := roots.foldl (fun acc e => acc ++ used e) #[]
  let mut seen : NameSet := {}
  let mut out : Array (Name × ConstantInfo) := #[]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    match env.find? n with
    | some info@(.defnInfo d) =>
      out := out.push (n, info)
      todo := todo ++ used d.type ++ used d.value
    | some info@(.thmInfo t) =>
      out := out.push (n, info)
      todo := todo ++ used t.type
    | _ => pure ()
  return out.qsort fun a b => a.1.toString < b.1.toString

/-- What the model check reads of a constant: its kind, and the constants its content names. A definition's or
an opaque constant's value is content, a theorem's proof is not, and an inductive type's constructors are. -/
def contentOf : ConstantInfo → Option (String × Array Name)
  | .defnInfo d => some ("definition", d.type.getUsedConstants ++ d.value.getUsedConstants)
  | .opaqueInfo d => some ("opaque", d.type.getUsedConstants ++ d.value.getUsedConstants)
  | .thmInfo t => some ("theorem", t.type.getUsedConstants)
  | .axiomInfo a => some ("axiom", a.type.getUsedConstants)
  | .inductInfo i => some ("inductive", i.type.getUsedConstants ++ i.ctors.toArray)
  | .ctorInfo c => some ("constructor", c.type.getUsedConstants.push c.induct)
  | .recInfo r => some ("recursor", r.type.getUsedConstants)
  | .quotInfo _ => none

/-- The constants that `roots` reach through the content (`contentOf`) of the constants `keep` accepts, sorted by
name. -/
def closure (env : Environment) (keep : Name → Bool) (roots : Array Expr) : Array (Name × ConstantInfo) :=
  Id.run do
  let mut todo : Array Name := roots.foldl (fun acc e => acc ++ e.getUsedConstants.filter keep) #[]
  let mut seen : NameSet := {}
  let mut out : Array (Name × ConstantInfo) := #[]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some info := env.find? n | continue
    let some (_, used) := contentOf info | continue
    out := out.push (n, info)
    todo := todo ++ used.filter keep
  return out.qsort fun a b => a.1.toString < b.1.toString

private def sorted (names : Array Name) : Array String :=
  (names.map (·.toString)).qsort (· < ·)

private def moduleIndex (env : Environment) (m : String) : CommandElabM Nat := do
  let some idx := env.header.moduleNames.findIdx? fun n => n.toString == m || n.toString (escape := false) == m
    | throwError "refuto gamma: {m} is not imported"
  return idx

private def moduleOf (env : Environment) (n : Name) : Option String := do
  return env.header.moduleNames[← env.getModuleIdxFor? n]!.toString

/-- The module of `n`, or else of the nearest prefix of `n` that a module declares: where an on-demand constant
created by this query belongs. -/
private def declaredIn (env : Environment) : Name → Option String
  | .anonymous => none
  | n@(.str p _) | n@(.num p _) => moduleOf env n <|> declaredIn env p

/-- The constant `n`, created in this query when it is an on-demand constant that no imported module holds. A
failure of Lean's own action is an execution error. -/
private def realize (n : Name) : CommandElabM (Option ConstantInfo) := do
  if !(← getEnv).contains n && isOnDemand (← getEnv) n then
    liftCoreM (executeReservedNameAction n)
  return (← getEnv).find? n

private def theorems (env : Environment) (idx : Nat) : Array (Name × ConstantInfo) :=
  env.header.moduleData[idx]!.constNames.filterMap fun n =>
    match env.find? n with
    | some info@(.thmInfo _) => some (n, info)
    | _ => none

private def strings (input : Json) (key : String) : CommandElabM (Array String) :=
  ofExcept (input.getObjValAs? (Array String) key)

private def original (module : String) (n : Name) (info : ConstantInfo) (target : Bool) : Except String Json := do
  return Json.mkObj [("module", toJson module), ("name", toJson n.toString), ("parts", .arr (nameJson n)),
    ("levels", .arr (info.levelParams.toArray.map (.arr ∘ nameJson))), ("type", ← encode info.type),
    ("target", toJson target)]

private def generatedJson (n : Name) (info : ConstantInfo) : Except String Json := do
  let (kind, value) ← match info with
    | .defnInfo d => pure ("definition", ← encode d.value)
    | _ => pure ("theorem", Json.null)
  return Json.mkObj [("name", toJson n.toString), ("parts", .arr (nameJson n)),
    ("levels", .arr (info.levelParams.toArray.map (.arr ∘ nameJson))), ("kind", toJson kind),
    ("type", ← encode info.type), ("value", value)]

/-- How the model check compares a constant: `generated` and `instance` as the statements do, `named` (declared
in a recompiled module) by name and content, `local` (declared by the reference) not at all. -/
private def roleOf (env : Environment) (indices : Array Nat) (n : Name) : String :=
  if isGenerated env n then "generated"
  else if isAutoNamedInstance env n && (env.getModuleIdxFor? n).any (indices.contains ·.toNat) then "instance"
  else if (env.getModuleIdxFor? n).isNone && !isOnDemand env n then "local"
  else "named"

private def helperJson (env : Environment) (indices : Array Nat) (n : Name) (info : ConstantInfo) :
    Except String Json := do
  let some (kind, _) := contentOf info | throw s!"{n}: not a constant the model check reads"
  let value ← match info with
    | .defnInfo d => encode d.value
    | .opaqueInfo d => encode d.value
    | _ => pure Json.null
  let (params, indices', ctors) := match info with
    | .inductInfo i => (i.numParams, i.numIndices, i.ctors.toArray)
    | _ => (0, 0, #[])
  return Json.mkObj [("name", toJson n.toString), ("parts", .arr (nameJson n)),
    ("levels", .arr (info.levelParams.toArray.map (.arr ∘ nameJson))), ("kind", toJson kind),
    ("role", toJson (roleOf env indices n)), ("type", ← encode info.type), ("value", value),
    ("params", toJson params), ("indices", toJson indices'),
    ("constructors", .arr (ctors.map (.arr ∘ nameJson)))]

private def rootJson (n : Name) (info : ConstantInfo) : Except String Json := do
  return Json.mkObj [("name", toJson n.toString), ("parts", .arr (nameJson n)),
    ("levels", .arr (info.levelParams.toArray.map (.arr ∘ nameJson))), ("type", ← encode info.type)]

/-- The model check's records (`definitions`) of the constants that `roots` reach through content, following the
constants of the modules `indices`, generated ones and those this query's text declares. -/
private def helperRecords (env : Environment) (indices : Array Nat) (roots : Array Expr) : Except String (Array Json) :=
  let inModules := fun n => isGenerated env n || (env.getModuleIdxFor? n).all (indices.contains ·.toNat)
  (closure env inModules roots).mapM fun (n, info) => helperJson env indices n info

/-- The indices of those of `modules` that this environment imports, and their names as given. -/
private def importedModules (env : Environment) (modules : Array String) : Array (Nat × String) :=
  modules.filterMap fun m =>
    (env.header.moduleNames.findIdx? fun n => n.toString == m || n.toString (escape := false) == m).map (·, m)

/-- The constants of the reference's claims `names`, elaborated before the command. -/
private def readClaims (env : Environment) (names : Array String) : CommandElabM (Array (Name × ConstantInfo)) :=
  names.mapM fun c => do
    let some n := Syntax.decodeNameLit ("`" ++ c) | throwError "refuto gamma: {c} is not a name"
    let some info := env.find? n | throwError "refuto gamma: the reference declares no {n}"
    pure (n, info)

elab "#refuto_gamma_baseline" : command => do
  let input ← Refuto.Query.input
  let targets ← (← strings input "targets").mapM fun t => do
    let some n := Syntax.decodeNameLit ("`" ++ t) | throwError "refuto gamma: {t} is not a name"
    pure n
  let mut out : Array Json := #[]
  let mut types : Array Expr := #[]
  let mut listed : NameSet := {}
  let mut indices : Array Nat := #[]
  let mut privates : Array Json := #[]
  for m in ← strings input "modules" do
    let env ← getEnv
    let idx ← moduleIndex env m
    indices := indices.push idx
    let module := env.header.moduleNames[idx]!.toString
    for (n, info) in theorems env idx do
      unless n.isInternal || isOnDemand env n do
        listed := listed.insert n
        out := out.push (← ofExcept (original module n info (targets.contains n)))
        types := types.push info.type
      -- A private theorem the user wrote: internal, so not compared, but still an original theorem.
      if isPrivateName n && !(privateToUserName n).isInternal then
        privates := privates.push (Json.mkObj [("module", toJson module), ("name", toJson n.toString)])
  for n in targets do
    if listed.contains n then continue
    let some info@(.thmInfo _) ← realize n | continue
    let some module := declaredIn (← getEnv) n | continue
    listed := listed.insert n
    out := out.push (← ofExcept (original module n info true))
    types := types.push info.type
  let env ← getEnv
  -- Only an instance an edit recompiles can be renamed by it.
  let keep := fun n => isGenerated env n ||
    (isAutoNamedInstance env n && (env.getModuleIdxFor? n).any (indices.contains ·.toNat))
  let reached := reachable env keep types
  let aux ← (reached.filter (isGenerated env ·.1)).mapM fun (n, info) => ofExcept (generatedJson n info)
  let insts ← (reached.filter (!isGenerated env ·.1)).mapM fun (n, info) => ofExcept (generatedJson n info)
  let helpers ← ofExcept (helperRecords env indices types)
  Refuto.Query.output (Json.mkObj [("theorems", .arr out), ("generated", .arr aux), ("instances", .arr insts),
    ("private", .arr privates), ("definitions", .arr helpers)])

elab "#refuto_gamma_reference_baseline" : command => do
  let input ← Refuto.Query.input
  let env ← getEnv
  let found := importedModules env (← strings input "modules")
  let claims ← readClaims env (← ofExcept ((← ofExcept (input.getObjVal? "reference")).getObjValAs? (Array String)
    "claims"))
  let helpers ← ofExcept (helperRecords env (found.map (·.1)) (claims.map (·.2.type)))
  let references ← claims.mapM fun (n, info) => ofExcept (rootJson n info)
  Refuto.Query.output (Json.mkObj [("modules", toJson (found.map (·.2))), ("definitions", .arr helpers),
    ("references", .arr references)])

private structure Original where
  module : String
  name : Name
  levels : List Name
  type : Expr

private def readLevels (j : Json) : Except String (List Name) := do
  (← (← j.getObjVal? "levels").getArr?).toList.mapM readName

private def readOriginal (j : Json) : Except String Original := do
  return { module := ← j.getObjValAs? String "module", name := ← readName (← j.getObjVal? "parts"),
           levels := ← readLevels j, type := ← Refuto.Checker.decode (← j.getObjVal? "type") }

/-- A generated constant of the snapshot: its universe parameters, its type, and a definition's value. -/
private structure Aux where
  levels : List Name
  type : Expr
  value : Option Expr

private def readAux (j : Json) : Except String (Name × Aux) := do
  let value ← match ← j.getObjValAs? String "kind" with
    | "definition" => some <$> Refuto.Checker.decode (← j.getObjVal? "value")
    | "theorem" => pure none
    | k => throw s!"unknown kind of generated constant {k}"
  return (← readName (← j.getObjVal? "parts"),
          { levels := ← readLevels j, type := ← Refuto.Checker.decode (← j.getObjVal? "type"), value })

/-- A constant of the model check's snapshot (`definitions`): an `Aux` with its kind, its role (`roleOf`) and, for
an inductive type, its numbers of parameters and indices and its constructors. -/
private structure Helper where
  aux : Aux
  kind : String
  role : String
  params : Nat
  indices : Nat
  constructors : List Name

private def readHelper (j : Json) : Except String (Name × Helper) := do
  let value ← match ← j.getObjVal? "value" with
    | .null => pure none
    | v => some <$> Refuto.Checker.decode v
  let ctors ← (← (← j.getObjVal? "constructors").getArr?).toList.mapM readName
  return (← readName (← j.getObjVal? "parts"),
          { aux := { levels := ← readLevels j, type := ← Refuto.Checker.decode (← j.getObjVal? "type"), value },
            kind := ← j.getObjValAs? String "kind", role := ← j.getObjValAs? String "role",
            params := ← j.getObjValAs? Nat "params", indices := ← j.getObjValAs? Nat "indices",
            constructors := ctors })

private structure Sides where
  env : Environment  -- the edited build
  snapshot : Std.HashMap Name Aux  -- the generated constants of the original build
  instances : Std.HashMap Name Aux  -- the auto-named instances of the original build
  -- The model check (`#refuto_gamma`'s `model`): the constants whose content it compares, and the one symbol
  -- whose value may differ. Empty for a statement comparison.
  helpers : Std.HashMap Name Helper := {}
  -- Whether the reference was elaborated again in the edited build, so that its own constants (`local`) match
  -- by name and content; otherwise they never match.
  locals : Bool := false
  symbol : Option Name := none
  path : Array Name := #[]  -- the root, then the constants whose content is being compared, outermost first

/-- Pairs of constants assumed or found to match, pairs of normalized subterms found equal, and the path of the
first mismatch. A mismatch anywhere makes the whole comparison fail, so an assumption never outlives a failed
one. -/
private structure SameState where
  consts : Std.HashSet (Name × Name) := {}
  exprs : Std.HashSet (ExprStructEq × ExprStructEq) := {}
  failure : Option (Array Name) := none

private abbrev SameM := ReaderT Sides (StateM SameState)

/-- Record `path` as where the comparison failed, unless an inner mismatch already did; false. -/
private def fail (path : Array Name) : SameM Bool := do
  modify fun s => if s.failure.isNone then { s with failure := some path } else s
  return false

/-- The edited build's definition or theorem `n`, if `kind` accepts it. -/
private def editedAux (env : Environment) (kind : Environment → Name → Bool) (n : Name) : Option ConstantInfo :=
  if kind env n then
    match env.find? n with
    | some info@(.defnInfo _) | some info@(.thmInfo _) => some info
    | _ => none
  else none

/-- `a` (from the snapshot) and `b` (from the edited build), both normalized, are the same. -/
private partial def sameExpr (a b : Expr) : SameM Bool := do
  if (← get).exprs.contains ((a : ExprStructEq), (b : ExprStructEq)) then return true
  let r ← match a, b with
    | .const n us, .const n' us' => pure (us == us') <&&> sameConst n n'
    | .app f x, .app f' x' => sameExpr f f' <&&> sameExpr x x'
    | .lam _ t c i, .lam _ t' c' i' => pure (i == i') <&&> sameExpr t t' <&&> sameExpr c c'
    | .forallE _ t c i, .forallE _ t' c' i' => pure (i == i') <&&> sameExpr t t' <&&> sameExpr c c'
    | .letE _ t v c d, .letE _ t' v' c' d' =>
      pure (d == d') <&&> sameExpr t t' <&&> sameExpr v v' <&&> sameExpr c c'
    | .proj s i x, .proj s' i' x' => pure (s == s' && i == i') <&&> sameExpr x x'
    | .app .., _ | .lam .., _ | .forallE .., _ | .letE .., _ | .proj .., _ | .const .., _ => pure false
    | _, _ => pure (a.equal b)  -- variables, sorts and literals
  if r then modify fun s => { s with exprs := s.exprs.insert ((a : ExprStructEq), (b : ExprStructEq)) }
  else discard <| fail (← read).path
  return r
where
  /-- Two generated constants match by their kind, type and a definition's value, two auto-named instances
  by their name or by these, and any other pair by name. In the model check a constant of a recompiled module
  also needs the same content (`sameHelper`), and so does one the reference declares where the reference was
  elaborated again (`locals`); otherwise that one never matches. -/
  sameConst (n n' : Name) : SameM Bool := do
    let sides ← read
    if let some h := sides.helpers[n]? then
      if h.role == "local" && !sides.locals then return ← fail (sides.path.push n)
      if h.role == "named" || h.role == "local" || (h.role == "instance" && n == n') then
        if n != n' then return ← fail (sides.path.push n)
        return ← sameHelper n h
    if let some o := sides.snapshot[n]? then
      let some info := editedAux sides.env isGenerated n' | return n == n'
      sameContent n n' o info
    else if let some o := sides.instances[n]? then
      if n == n' then return true
      let some info := editedAux sides.env isAutoNamedInstance n' | return false
      sameContent n n' o info
    else return n == n'
  /-- The snapshot's constant `n`, `o`, and the edited build's `n'`, `info`, are of the same kind, and their
  types and a definition's values are the same. -/
  sameContent (n n' : Name) (o : Aux) (info : ConstantInfo) : SameM Bool := do
    if (← get).consts.contains (n, n') then return true
    modify fun s => { s with consts := s.consts.insert (n, n') }
    let levels := info.levelParams
    if o.levels.length != levels.length then return ← fail ((← read).path.push n)
    withReader (fun sides => { sides with path := sides.path.push n }) do
    let typed ← sameExpr (normalize o.levels o.type) (normalize levels info.type)
    match o.value, info with
    | some v, .defnInfo d => pure typed <&&> sameExpr (normalize o.levels v) (normalize levels d.value)
    | none, .thmInfo _ => pure typed
    | _, _ => fail (← read).path
  /-- The edited build's `n` has the kind, the universe parameters, the type and the content of the snapshot's
  `h`: a definition's or an opaque constant's value, an inductive type's parameters, indices and constructors.
  Only the type of the model's symbol counts. -/
  sameHelper (n : Name) (h : Helper) : SameM Bool := do
    if (← get).consts.contains (n, n) then return true
    modify fun s => { s with consts := s.consts.insert (n, n) }
    let sides ← read
    let path := sides.path.push n
    let some info := sides.env.find? n | fail path
    let some (kind, _) := contentOf info | fail path
    let levels := info.levelParams
    if kind != h.kind || h.aux.levels.length != levels.length then return ← fail path
    withReader (fun sides => { sides with path }) do
    unless ← sameExpr (normalize h.aux.levels h.aux.type) (normalize levels info.type) do return false
    if sides.symbol == some n then return true
    match h.aux.value, info with
    | some v, .defnInfo d => sameExpr (normalize h.aux.levels v) (normalize levels d.value)
    | some v, .opaqueInfo d => sameExpr (normalize h.aux.levels v) (normalize levels d.value)
    | none, .inductInfo i =>
      if i.numParams != h.params || i.numIndices != h.indices || i.ctors != h.constructors then
        return ← fail path
      h.constructors.allM fun c => sameConst c c
    | none, _ => pure true
    | some _, _ => fail path

/-- The original statement `o` and the edited one `info` are the same (the rule of this file's header). -/
private def same (sides : Sides) (o : Original) (info : ConstantInfo) : Bool :=
  o.levels.length == info.levelParams.length &&
    ((sameExpr (normalize o.levels o.type) (normalize info.levelParams info.type)).run sides).run' {}

/-- A claim of the reference, as the snapshot's `references` holds it: its name, universe parameters and type. -/
private def readRoot (j : Json) : Except String (Name × List Name × Expr) := do
  return (← readName (← j.getObjVal? "parts"), ← readLevels j, ← Refuto.Checker.decode (← j.getObjVal? "type"))

/-- A root of the model check: its name, and its original and edited statements, normalized; none for an edited
statement the build lacks or whose universe parameters differ in number. -/
private abbrev Root := Name × Expr × Option Expr

/-- The path of each root whose statement differs, or reaches content that differs, with `symbol`'s value free.
A root that fails leaves no assumption for the next one. -/
private def drift (sides : Sides) (symbol : Option Name) (roots : Array Root) : Array (Array Name) := Id.run do
  let mut state : SameState := {}
  let mut out : Array (Array Name) := #[]
  for (n, a, b) in roots do
    let some b := b | out := out.push #[n]; continue
    let (ok, after) := ((sameExpr a b).run { sides with symbol, path := #[n] }).run state
    if ok then state := after
    else out := out.push (after.failure.getD #[n])
  return out

/-- The model check: the symbol whose value alone may differ, and the paths to content that differs with it free.
With nothing differing, no symbol. Otherwise the definitions and opaque constants of the recompiled modules on the
paths are tried as the symbol, first the last constant of each path (where the difference is), then the others,
each in the order of the paths, `prefer` before them all when it is one; the first that leaves nothing differing
is the symbol. With none, the first candidate and the paths it leaves, or no symbol and the paths without one when
no path has a candidate. -/
private def model (sides : Sides) (roots : Array Root) (prefer : Option Name := none) :
    Option Name × Array (Array Name) := Id.run do
  let first := drift sides none roots
  if first.isEmpty then return (none, #[])
  let candidate := fun (acc : Array Name) (n : Name) =>
    match sides.helpers[n]? with
    | some h => if h.role == "named" && (h.kind == "definition" || h.kind == "opaque") && !acc.contains n
                then acc.push n else acc
    | none => acc
  let leaves := first.foldl (init := #[]) fun acc path => if path.size > 1 then candidate acc path.back! else acc
  let candidates := first.foldl (init := leaves) fun acc path => (path.extract 1 path.size).foldl candidate acc
  let candidates := match prefer with
    | some p => if candidates.contains p then #[p] ++ candidates.erase p else candidates
    | none => candidates
  let mut fallback : Option (Name × Array (Array Name)) := none
  for c in candidates do
    let paths := drift sides (some c) roots
    if paths.isEmpty then return (some c, #[])
    if fallback.isNone then fallback := some (c, paths)
  match fallback with
  | some (c, paths) => return (some c, paths)
  | none => return (none, first)

private def row (module : String) (n : Name) (status : String) (axioms : Option (Array Name))
    (generated : Array Name := #[]) : Json :=
  Json.mkObj [("module", toJson module), ("name", toJson n.toString), ("status", toJson status),
    ("axioms", match axioms with | some a => toJson (sorted a) | none => Json.null),
    ("generated", toJson (sorted generated))]

private def compare (sides : Sides) (o : Original) (info : ConstantInfo) : String × Array Name :=
  if same sides o info then ("unchanged", #[])
  else ((o.type.getUsedConstants.filter sides.snapshot.contains ++ generated sides.env o.type ++
      generated sides.env info.type).foldl (fun acc n => if acc.contains n then acc else acc.push n) #[])
    |> ("changed", ·)

/-- Create the on-demand constants among the `named` constants of the snapshot, as the edited build would. -/
private def realizeNamed (helpers : Array (Name × Helper)) : CommandElabM Unit := do
  for (n, h) in helpers do
    if h.role == "named" then discard <| realize n

/-- `Sides` for the model check of the snapshot's `helpers` in the edited build `env`. -/
private def modelSides (env : Environment) (helpers : Array (Name × Helper)) (locals : Bool) : Sides :=
  let byRole := fun (role : String) => helpers.foldl (init := ({} : Std.HashMap Name Aux)) fun m (n, h) =>
    if h.role == role then m.insert n h.aux else m
  { env, snapshot := byRole "generated", instances := byRole "instance",
    helpers := helpers.foldl (fun m (n, h) => m.insert n h) {}, locals }

/-- The model check from `roots` as JSON (`gamma.ModelCheck`); `reference` says the claims were roots. -/
private def modelJson (sides : Sides) (roots : Array Root) (prefer : Option Name) (reference : Bool) : Json :=
  let (symbol, paths) := model sides roots prefer
  Json.mkObj [("symbol", match symbol with | some s => toJson s.toString | none => .null),
    ("drift", toJson (paths.map (·.map (·.toString)))), ("reference", toJson reference)]

elab "#refuto_gamma" : command => do
  let input ← Refuto.Query.input
  let originals ← ofExcept do (← (← input.getObjVal? "originals").getArr?).mapM readOriginal
  let aux ← ofExcept do (← (← input.getObjVal? "generated").getArr?).mapM readAux
  let insts ← ofExcept do (← (← input.getObjVal? "instances").getArr?).mapM readAux
  let env ← getEnv
  let byKey := fun (entries : Array (Name × Aux)) => entries.foldl (fun m (n, a) => m.insert n a) {}
  let sides : Sides := { env, snapshot := byKey aux, instances := byKey insts }
  let byName : Std.HashMap Name Original := originals.foldl (fun m o => m.insert o.name o) {}
  let mut rows : Array Json := #[]
  let mut compared : NameSet := {}
  let mut axioms : NameSet := {}
  for m in ← strings input "modules" do
    let idx ← moduleIndex env m
    let module := env.header.moduleNames[idx]!.toString
    for (n, info) in theorems env idx do
      let used ← liftCoreM (collectAxioms n)
      for ax in used do
        axioms := axioms.insert ax
      if n.isInternal || isOnDemand env n then continue
      match byName[n]? with
      | some o =>
        if o.module == module then
          compared := compared.insert n
          let (status, names) := compare sides o info
          rows := rows.push (row module n status used names)
        else
          rows := rows.push (row module n "new" used)
      | none => rows := rows.push (row module n "new" used)
  for o in originals do
    if compared.contains o.name then continue
    -- An on-demand constant compares by content wherever Lean created it, here if no module did.
    let onDemand := isOnDemand (← getEnv) o.name
    match ← realize o.name with
    | some info@(.thmInfo _) =>
      if onDemand || moduleOf (← getEnv) o.name == some o.module then
        let (status, names) := compare { sides with env := ← getEnv } o info
        rows := rows.push (row o.module o.name status (← liftCoreM (collectAxioms o.name)) names)
      else
        rows := rows.push (row o.module o.name "missing" none)
    | _ => rows := rows.push (row o.module o.name "missing" none)
  let model ← match input.getObjVal? "definitions" with
    | .ok (.arr entries) => do
      let helpers ← ofExcept (entries.mapM readHelper)
      realizeNamed helpers
      let references ← match input.getObjVal? "references" with
        | .ok (.arr rs) => some <$> ofExcept (rs.mapM readRoot)
        | _ => pure none
      let env ← getEnv
      let edited : Array (Option ConstantInfo) := originals.map fun o => match env.find? o.name with
        | some info@(.thmInfo t) => if t.levelParams.length == o.levels.length then some info else none
        | _ => none
      let statements : Array Root := (originals.zip edited).map fun (o, info) =>
        (o.name, normalize o.levels o.type, info.map fun i => normalize i.levelParams i.type)
      -- A snapshot of #293: the claims, elaborated once in the original build, are roots too.
      let claims : Array Root := (references.getD #[]).map fun (n, levels, type) =>
        (n, normalize levels type, some (normalize levels type))
      let mut indices : Array Nat := #[]
      for m in ← strings input "named" do
        indices := indices.push (← moduleIndex env m)
      let roots := edited.filterMap (·.map (·.type)) ++ (references.getD #[]).map (·.2.2)
      let reached ← ofExcept (helperRecords env indices roots)
      pure (some (modelJson (modelSides env helpers false) (statements ++ claims) none references.isSome, reached))
    | _ => pure none
  Refuto.Query.output (Json.mkObj [("rows", .arr rows), ("axioms", toJson (sorted axioms.toList.toArray)),
    ("model", match model with | some (m, _) => m | none => .null),
    ("reached", match model with | some (_, r) => .arr r | none => .null)])

elab "#refuto_gamma_reference" : command => do
  let input ← Refuto.Query.input
  let helpers ← ofExcept do (← (← input.getObjVal? "definitions").getArr?).mapM readHelper
  let references ← ofExcept do (← (← input.getObjVal? "references").getArr?).mapM readRoot
  let prefer ← match input.getObjVal? "symbol" with
    | .ok (.str s) => do
      let some n := Syntax.decodeNameLit ("`" ++ s) | throwError "refuto gamma: {s} is not a name"
      pure (some n)
    | _ => pure none
  let elaborated ← ofExcept (input.getObjValAs? Bool "elaborated")
  realizeNamed helpers
  let env ← getEnv
  -- Each claim as the reference states it in this build, elaborated again before this command; without that, as
  -- the original build stated it, its constants read in this build.
  let edited : Array (Option Expr) := references.map fun (n, levels, type) =>
    if elaborated then
      (env.find? n).bind fun info => if info.levelParams.length == levels.length then some info.type else none
    else some type
  let claims : Array Root := (references.zip edited).map fun ((n, levels, type), info) =>
    (n, normalize levels type, if elaborated then
      (env.find? n).bind fun i => info.map fun t => normalize i.levelParams t
    else some (normalize levels type))
  let indices := importedModules env (← strings input "modules")
  let reached ← ofExcept (helperRecords env (indices.map (·.1)) (edited.filterMap id))
  Refuto.Query.output (Json.mkObj [("model", modelJson (modelSides env helpers elaborated) claims prefer true),
    ("reached", .arr reached)])

end Refuto.Fuzz.Gamma
