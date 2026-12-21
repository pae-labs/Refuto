/- A closed Lean expression as a postfix DAG. No syntax, free variables,
   metavariables, or metadata cross the worker boundary. -/
namespace Refuto.Checker
open Lean

private def nameParts : Name → Array Json
  | .anonymous => #[]
  | .str p s => (nameParts p).push (toJson s)
  | .num p n => (nameParts p).push (toJson n)

private def readName (j : Json) : Except String Name := do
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
  | .param n => pure (node "param" #[.arr (nameParts n)])
  | .mvar _ => .error "unresolved universe metavariable"

private partial def readLevel (j : Json) : Except String Level := do
  match ← j.getArr? with
  | #[.str "zero"] => pure .zero
  | #[.str "succ", u] => return .succ (← readLevel u)
  | #[.str "max", u, v] => return .max (← readLevel u) (← readLevel v)
  | #[.str "imax", u, v] => return .imax (← readLevel u) (← readLevel v)
  | #[.str "param", n] => return .param (← readName n)
  | _ => throw "invalid universe level"

private def writeBinder : BinderInfo → Json
  | .default => toJson (0 : Nat)
  | .implicit => toJson (1 : Nat)
  | .strictImplicit => toJson (2 : Nat)
  | .instImplicit => toJson (3 : Nat)

private def readBinder (j : Json) : Except String BinderInfo := do
  match ← j.getNat? with
  | 0 => pure .default
  | 1 => pure .implicit
  | 2 => pure .strictImplicit
  | 3 => pure .instImplicit
  | _ => throw "invalid binder info"

private def getExpr (prior : Array Expr) (j : Json) : Except String Expr := do
  let some e := prior[← j.getNat?]? | throw "invalid expression reference"
  return e

private def readExpr (prior : Array Expr) (j : Json) : Except String Expr := do
  let get := getExpr prior
  match ← j.getArr? with
  | #[.str "var", i] => return .bvar (← i.getNat?)
  | #[.str "sort", u] => return .sort (← readLevel u)
  | #[.str "const", n, us] =>
    return .const (← readName n) (← (← us.getArr?).toList.mapM readLevel)
  | #[.str "app", f, a] => return .app (← get f) (← get a)
  | #[.str "lam", n, t, b, i] => return .lam (← readName n) (← get t) (← get b) (← readBinder i)
  | #[.str "forall", n, t, b, i] =>
    return .forallE (← readName n) (← get t) (← get b) (← readBinder i)
  | #[.str "let", n, t, v, b, d] =>
    return .letE (← readName n) (← get t) (← get v) (← get b) (← d.getBool?)
  | #[.str "nat", n] => return .lit (.natVal (← n.getNat?))
  | #[.str "str", .str s] => return .lit (.strVal s)
  | #[.str "proj", n, i, e] => return .proj (← readName n) (← i.getNat?) (← get e)
  | _ => throw "invalid expression node"

def decode (j : Json) : Except String Expr := do
  let nodes ← (← j.getObjVal? "nodes").getArr?
  let es ← nodes.foldlM (init := #[]) fun es j => return es.push (← readExpr es j)
  let some e := es.back? | throw "empty expression"
  return e

private structure Encoder where
  nodes : Array Json := #[]
  seen : Std.HashMap Expr Nat := {}

-- Inline tactic-generated auxiliaries, not imported or host declarations.
private partial def encodeExpr (base env : Environment) (e : Expr) : StateT Encoder (Except String) Nat := do
  if let some i := (← get).seen[e]? then return i
  let recur := encodeExpr base env
  let expr := fun x => toJson <$> recur x
  let name := fun x => Json.arr (nameParts x)
  let data ← match e with
    | .mdata _ b => return ← recur b
    | .const n us =>
      if !base.contains n then
        let some info := env.find? n | throw s!"unknown auxiliary declaration {n}"
        let some value := info.value? true | throw s!"auxiliary declaration has no proof: {n}"
        return ← recur (value.instantiateLevelParams info.levelParams us)
      pure <| node "const" #[name n, .arr (← liftM <| us.toArray.mapM writeLevel)]
    | .bvar i => pure <| node "var" #[toJson i]
    | .sort u => pure <| node "sort" #[← liftM (writeLevel u)]
    | .app f a => pure <| node "app" #[← expr f, ← expr a]
    | .lam n t b i => pure <| node "lam" #[name n, ← expr t, ← expr b, writeBinder i]
    | .forallE n t b i => pure <| node "forall" #[name n, ← expr t, ← expr b, writeBinder i]
    | .letE n t v b d => pure <| node "let" #[name n, ← expr t, ← expr v, ← expr b, toJson d]
    | .lit (.natVal n) => pure <| node "nat" #[toJson n]
    | .lit (.strVal s) => pure <| node "str" #[toJson s]
    | .proj n i b => pure <| node "proj" #[name n, toJson i, ← expr b]
    | .fvar _ | .mvar _ => throw "proof expression is not closed"
  let i := (← get).nodes.size
  modify fun s => { nodes := s.nodes.push data, seen := s.seen.insert e i }
  return i

def encode (base env : Environment) (e : Expr) : Except String Json := do
  let (_, state) ← (encodeExpr base env e).run {}
  return Json.mkObj [("nodes", .arr state.nodes)]

private def responseFile : System.FilePath := "/out/response.json"

def respond (status detail : String) (fields : List (String × Json) := []) : IO Unit :=
  IO.FS.writeFile responseFile (Json.mkObj ([("status", toJson status), ("detail", toJson detail)] ++ fields)).compress

end Refuto.Checker
