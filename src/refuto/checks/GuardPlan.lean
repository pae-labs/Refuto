/- Test points from the difference between a proved theorem and a reading of it.

   `#refuto_guard_plan` reads one input (`guard_plan.PlanInput`) and writes one output (`guard_plan.PlanOutput`)
   through `Query.lean`. For each pair it takes the reading's elaborated statement `∀ xs, B xs → C xs` and the
   theorem's `∀ xs, A xs → C xs` (or one top-level conjunct of the theorem's statement). It aligns the theorem's
   non-proof binders with the reading's by definitional type: in order, or by the theorem's binder names when the
   pair supplies an alignment. The two conclusions must be equal up to reducible unfolding or, failing that, up
   to default unfolding; the plan records which. Premises are split at `∧`; a conjunct the other side also has
   (by the same test) is shared. Each conjunct only the theorem has must be an ordered comparison (`<`, `≤`, `>`,
   `≥`, `=`, `≠`, or a negation of one) in `Nat`, `Int`, `Rat` or `Real` whose free variables are aligned binders
   of those types, at least one: a binder against a numeral, two binders, or arithmetic terms over them.

   For each such atom `a` over binders `S`, a point `w` (a value for each binder of `S`) is a member of `B ∧ ¬A`
   when Lean proves, at `S = w`, every premise conjunct of the reading that mentions binders of `S` alone, and
   `¬ a`. The difference is empty when Lean proves `∀ S, B_S → a` for every atom. Neither is a counterexample:
   a point only says where to test. It needs `GuardSites.lean` (for `domainOf` and `number?`) and `Query.lean`
   before it. -/
namespace Refuto.Fuzz.GuardPlan

open Lean Elab Term Meta Command

structure PairIn where
  reading : String
  «theorem» : String
  /-- Supplied: the theorem's binder names, one per non-proof binder of the reading, in the reading's order. -/
  alignment : Option (Array String) := none
  deriving FromJson

structure Input where
  pairs : Array PairIn
  points : Nat := 3
  tries : Nat := 64
  tactics : Array String := #[]
  deriving FromJson

/-- A number as a numerator and a positive denominator, in lowest terms. -/
abbrev Q := Int × Nat

def norm (p : Int) (q : Nat) : Q :=
  let g := Nat.gcd p.natAbs q
  if g == 0 then (p, q) else (p / (g : Int), q / g)

def add (a b : Q) : Q := norm (a.1 * (b.2 : Int) + b.1 * (a.2 : Int)) (a.2 * b.2)

def cmp (a b : Q) : Ordering := compare (a.1 * (b.2 : Int)) (b.1 * (a.2 : Int))

/-- `w op c`, by arithmetic: only to order the points Lean then checks. -/
def holds (op : String) (w c : Q) : Bool :=
  let o := cmp w c
  match op with
  | "lt" => o == .lt
  | "le" => o != .gt
  | "gt" => o == .gt
  | "ge" => o != .lt
  | "eq" => o == .eq
  | "ne" => o != .eq
  | _ => false

def flip : String → String
  | "lt" => "gt"
  | "le" => "ge"
  | "gt" => "lt"
  | "ge" => "le"
  | o => o

def negate : String → String
  | "lt" => "ge"
  | "le" => "gt"
  | "gt" => "le"
  | "ge" => "lt"
  | "eq" => "ne"
  | _ => "eq"

/-- A comparison `lhs op rhs` and its type. A negation flips the relation: the domains are linear orders. -/
partial def relation? (e : Expr) : Option (String × Expr × Expr × Expr) :=
  let e := e.consumeMData
  if e.isAppOfArity ``LT.lt 4 then some ("lt", e.getArg! 0, e.getArg! 2, e.getArg! 3)
  else if e.isAppOfArity ``LE.le 4 then some ("le", e.getArg! 0, e.getArg! 2, e.getArg! 3)
  else if e.isAppOfArity ``GT.gt 4 then some ("gt", e.getArg! 0, e.getArg! 2, e.getArg! 3)
  else if e.isAppOfArity ``GE.ge 4 then some ("ge", e.getArg! 0, e.getArg! 2, e.getArg! 3)
  else if e.isAppOfArity ``Eq 3 then some ("eq", e.getArg! 0, e.getArg! 1, e.getArg! 2)
  else if e.isAppOfArity ``Ne 3 then some ("ne", e.getArg! 0, e.getArg! 1, e.getArg! 2)
  else if e.isAppOfArity ``Not 1 then
    (relation? (e.getArg! 0)).map fun (op, t, a, b) => (negate op, t, a, b)
  else none

def numeric (domain : String) : Bool := domain == "Nat" || domain == "Int" || domain == "Rat" || domain == "Real"

def domainOfVar (x : Expr) : MetaM String := return (Refuto.Fuzz.GuardSites.domainOf (← inferType x)).1

/-- A comparison over aligned numeric binders. `value` is set when it compares one binder with a numeral, as
`x op value`; otherwise `op` is the comparison's own. -/
structure Atom where
  binders : Array Nat  -- indices of the reading's telescope, ascending
  domain : String  -- the type the comparison is in
  op : String
  value : Option Q := none

def Atom.json (a : Atom) (text : String) : Json :=
  Json.mkObj [("binders", toJson a.binders), ("domain", toJson a.domain), ("op", toJson a.op),
              ("numerator", match a.value with | some v => toJson v.1 | none => Json.null),
              ("denominator", match a.value with | some v => toJson v.2 | none => Json.null),
              ("text", toJson text)]

/-- The atom `e` is: an ordered comparison in a numeric type whose free variables are aligned binders (`vars`,
each of a numeric type), indexed in `outer`. -/
def atom? (outer vars : Array Expr) (e : Expr) : MetaM (Option Atom) := do
  let some (op, type, lhs, rhs) := relation? e | return none
  let domain := (Refuto.Fuzz.GuardSites.domainOf type).1
  unless numeric domain do return none
  let fvars := (collectFVars {} e).fvarIds
  if fvars.isEmpty then return none
  let mut binders : Array Nat := #[]
  for f in fvars do
    let some x := vars.find? (·.fvarId! == f) | return none
    unless numeric (← domainOfVar x) do return none
    let some i := outer.findIdx? (· == x) | return none
    unless binders.contains i do binders := binders.push i
  binders := binders.qsort (· < ·)
  let fractions := domain == "Rat" || domain == "Real"
  let isVar (x : Expr) : Bool := x.consumeMData.isFVar
  if binders.size == 1 then
    if isVar lhs then
      if let some v := Refuto.Fuzz.GuardSites.number? fractions rhs then
        return some { binders, domain, op, value := some v }
    if isVar rhs then
      if let some v := Refuto.Fuzz.GuardSites.number? fractions lhs then
        return some { binders, domain, op := flip op, value := some v }
  return some { binders, domain, op }

partial def conjunctsOf (e : Expr) : Array Expr :=
  match e.consumeMData.and? with
  | some (a, b) => conjunctsOf a ++ conjunctsOf b
  | none => #[e]

/-- Walk the theorem's statement with the reading's non-proof binders `xs`: its conclusion, its premises and
the names it gives the binders (in the reading's order), or why they do not align. Without `order` the
theorem's binders take the reading's in turn; with it, the theorem's binder named `order[i]` is `xs[i]`. -/
partial def walk (s : Expr) (xs : Array Expr) (order : Option (Array String)) (names : Array (Option Name))
    (hyps : Array Expr) : MetaM (Except String (Expr × Array Expr × Array Name)) := do
  match s.consumeMData with
  | .forallE n d b _ =>
    if ← isProp d then
      if b.hasLooseBVars then
        return .error "a later part of the theorem depends on a premise's proof"
      walk (b.instantiate1 (mkConst ``True.intro)) xs order names (hyps.push d)
    else
      let index := match order with
        | some o => o.findIdx? (· == n.toString)
        | none => names.findIdx? Option.isNone
      let some i := index
        | return .error (if order.isSome then s!"the supplied alignment does not name the theorem's binder {n}"
                         else "the theorem has more binders than the reading")
      if names[i]!.isSome then
        return .error s!"the supplied alignment names the theorem's binder {n} twice"
      let x := xs[i]!
      unless ← isDefEq d (← inferType x) do
        return .error s!"the theorem's binder {n} does not have the type of the reading's"
      walk (b.instantiate1 x) xs order (names.set! i (some n)) hyps
  | other =>
    if names.all Option.isSome then return .ok (other, hyps, names.filterMap id)
    -- The reading has binders left: unfold the theorem's statement (a named proposition) to find them.
    let next ← whnfR other
    if next != other then return ← walk next xs order names hyps
    let next ← whnf other
    if next != other then return ← walk next xs order names hyps
    return .error "the reading has more binders than the theorem"

/-- How `a` and `b` are the same proposition: up to reducible unfolding, or else up to default unfolding (with
the heartbeats of a fresh command); none if neither shows it. -/
def same (a b : Expr) : MetaM (Option String) := do
  if ← withReducible (isDefEq a b) then return some "reducible"
  let ok ← try withCurrHeartbeats (isDefEq a b) catch _ => pure false
  return if ok then some "default" else none

def proves (goal : Expr) (tactics : Array (String × Syntax)) : TermElabM (Option String) := do
  for (text, tac) in tactics do
    let saved ← saveState
    modifyThe Core.State fun s => { s with messages := {} }
    let ok ← try
        let stx ← `(by intros; $(⟨tac⟩):tactic)
        let e ← withoutErrToSorry <| elabTermEnsuringType stx goal
        synthesizeSyntheticMVarsNoPostponing
        let e ← instantiateMVars e
        pure (!e.hasSorry && !e.hasMVar && !(← MonadLog.hasErrors))
      catch _ => pure false
    saved.restore
    if ok then return some text
  return none

def valueExpr (type : Expr) (v : Q) : MetaM Expr := do
  let n ← mkNumeral type v.1.natAbs
  let n ← if v.1 < 0 then mkAppM ``Neg.neg #[n] else pure n
  if v.2 == 1 then return n
  mkAppM ``HDiv.hDiv #[n, ← mkNumeral type v.2]

def conj (ps : Array Expr) (last : Expr) : MetaM Expr :=
  ps.foldrM (fun p acc => mkAppM ``And #[p, acc]) last

/-- Candidate values of a binder of `domain`: each base, then 0, and ±1 (±1/2 for `Rat` and `Real`) around it. -/
def near (domain : String) (bases : Array Q) : Array Q := Id.run do
  let half := domain == "Rat" || domain == "Real"
  let steps : Array Q := #[(0, 1), (-1, 1), (1, 1)] ++ (if half then #[(-1, 2), (1, 2)] else #[])
  let mut out : Array Q := #[]
  for c in bases ++ #[(0, 1)] do
    for s in steps do
      let w := add c s
      if domain == "Nat" && w.1 < 0 then continue
      unless out.contains w do out := out.push w
  return out

/-- Index tuples into lists of the given sizes whose indices sum to `t`. -/
partial def withSum (sizes : List Nat) (t : Nat) : Array (List Nat) :=
  match sizes with
  | [] => if t == 0 then #[[]] else #[]
  | n :: rest => Id.run do
    let mut out : Array (List Nat) := #[]
    for i in [0:min n (t + 1)] do
      for tail in withSum rest (t - i) do
        out := out.push (i :: tail)
    return out

/-- At most `cap` index tuples into lists of the given sizes, nearest the first entries first. -/
def grid (sizes : Array Nat) (cap : Nat) : Array (List Nat) := Id.run do
  if sizes.any (· == 0) then return #[]
  let total := sizes.foldl (fun a n => a + (n - 1)) 0
  let mut out : Array (List Nat) := #[]
  for t in [0:total + 1] do
    for tuple in withSum sizes.toList t do
      if out.size ≥ cap then return out
      out := out.push tuple
  return out

/-- The numerals in `e`, integers only unless `fractions`. -/
partial def numerals (fractions : Bool) (e : Expr) : Array Q :=
  match Refuto.Fuzz.GuardSites.number? true e with
  | some v => if fractions || v.2 == 1 then #[v] else #[]
  | none =>
    match e.consumeMData with
    | .app f a => numerals fractions f ++ numerals fractions a
    | _ => #[]

/-- `e` mentions some of `xs` and no other free variable. -/
def within (e : Expr) (xs : Array Expr) : Bool :=
  let mine (f : FVarId) : Bool := xs.any (·.fvarId! == f)
  e.hasAnyFVar mine && !e.hasAnyFVar (fun f => !mine f)

def pp (e : Expr) : MetaM String := return toString (← ppExpr e)

def unsupported (pair : PairIn) (reason : String) : Json :=
  Json.mkObj [("reading", toJson pair.reading), ("theorem", toJson pair.«theorem»), ("status", toJson "unsupported"),
              ("reason", toJson reason)]

def name (text : String) : MetaM Name := do
  let some n := Syntax.decodeNameLit ("`" ++ text) | throwError "refuto guard plan: {text} is not a name"
  return n

def anySame (xs : Array Expr) (e : Expr) : MetaM Bool := xs.anyM fun x => return (← same e x).isSome

def planPair (pair : PairIn) (limit tries : Nat) (tactics : Array (String × Syntax)) : TermElabM Json := do
  let reading ← getConstInfo (← name pair.reading)
  let proved ← getConstInfo (← name pair.«theorem»)
  let whole := proved.type
  let parts := conjunctsOf whole
  let statements : Array (Nat × Expr) := #[(0, whole)] ++ (if parts.size > 1 then (parts.mapIdx fun i p => (i + 1, p)) else #[])
  forallTelescope reading.type fun rs rBody => do
    let mut vars : Array Expr := #[]
    let mut premises : Array Expr := #[]
    for r in rs do
      let t ← inferType r
      if ← isProp t then premises := premises.push t else vars := vars.push r
    if let some o := pair.alignment then
      if o.size != vars.size then
        return unsupported pair s!"the supplied alignment names {o.size} binders; the reading has {vars.size}"
    let mut reason := "no statement of the theorem aligns with the reading"
    for (part, s) in statements do
      match ← walk s vars pair.alignment (vars.map fun _ => none) #[] with
      | .error e => reason := e
      | .ok (sBody, sHyps, sNames) =>
        let matched ← same sBody rBody
        if matched.isNone then
          reason := "the conclusions differ"
          continue
        let conclusion := matched.getD ""
        let rConj := premises.foldl (fun acc p => acc ++ conjunctsOf p) #[]
        let sConj := sHyps.foldl (fun acc p => acc ++ conjunctsOf p) #[]
        let mut shared : Array Expr := #[]
        let mut theoremOnly : Array Expr := #[]
        for c in sConj do
          if ← anySame rConj c then shared := shared.push c
          else theoremOnly := theoremOnly.push c
        let mut readingOnly : Array Expr := #[]
        for r in rConj do
          unless ← anySame sConj r do readingOnly := readingOnly.push r
        let mut atoms : Array (Atom × Expr) := #[]
        let mut outside : Array String := #[]
        for c in theoremOnly do
          match ← atom? rs vars c with
          | some a => atoms := atoms.push (a, c)
          | none => outside := outside.push (← pp c)
        let binders ← (vars.zip sNames).mapM fun (x, n) => do
          let d ← x.fvarId!.getDecl
          return Json.mkObj [("index", toJson (rs.findIdx? (· == x)).get!), ("name", toJson d.userName.toString),
                             ("theorem_name", toJson n.toString),
                             ("domain", toJson (Refuto.Fuzz.GuardSites.domainOf d.type).1)]
        let readingJson ← readingOnly.mapM fun r => do
          let a ← atom? rs vars r
          return Json.mkObj [("text", toJson (← pp r)), ("atom", match a with | some a => a.json "" | none => Json.null)]
        let base : List (String × Json) := [("reading", toJson pair.reading), ("theorem", toJson pair.«theorem»),
          ("part", toJson part), ("alignment", toJson (if pair.alignment.isSome then "supplied" else "automatic")),
          ("conclusion", toJson conclusion), ("binders", Json.arr binders),
          ("shared", Json.arr (← shared.mapM fun c => return toJson (← pp c))),
          ("theorem_only", Json.arr (← atoms.mapM fun (a, c) => return a.json (← pp c))),
          ("reading_only", Json.arr readingJson)]
        unless outside.isEmpty do
          return Json.mkObj (base ++ [("status", toJson "unsupported"),
            ("reason", toJson "a premise only the theorem has is not an ordered comparison over aligned numeric binders"),
            ("outside", toJson outside)])
        let mut points : Array Json := #[]
        let mut implied : Array Json := #[]
        let mut unproved := 0
        for (a, c) in atoms do
          let xs := a.binders.map (rs[·]!)
          let bx := rConj.filter (within · xs)
          let goal ← mkForallFVars xs (← bx.foldrM (fun h acc => mkArrow h acc) c)
          let empty ← proves goal tactics
          implied := implied.push (Json.mkObj [("atom", toJson (← pp c)),
                                               ("proved_by", match empty with | some t => toJson t | none => Json.null)])
          if empty.isSome then continue
          -- Per binder: values near the numerals the atom and the reading's comparisons on it name.
          let mut lists : Array (Array Q) := #[]
          for (i, x) in a.binders.zip xs do
            let known ← bx.filterMapM fun r => do
              let k ← atom? rs vars r
              return k.filter fun k => k.binders == #[i] && k.value.isSome
            let domain ← domainOfVar x
            -- An atom on one binder against a numeral starts there; any other starts at the numerals it and the
            -- reading's premises on its binders name.
            let own := match a.value with
              | some v => #[v]
              | none => (#[c] ++ bx).foldl (fun acc e => acc ++ numerals (domain == "Rat" || domain == "Real") e) #[]
            let bases := own ++ known.filterMap (·.value)
            let ws := (near domain bases).filter fun w =>
              known.all fun k => match k.value with | some v => holds k.op w v | none => true
            lists := lists.push ws
          let mut found := 0
          for tuple in grid (lists.map (·.size)) tries do
            if found ≥ limit then break
            let ws := (lists.zip tuple.toArray).map fun (l, k) => l[k]!
            if let some v := a.value then
              if holds a.op ws[0]! v then continue
            let vs ← (xs.zip ws).mapM fun (x, w) => do valueExpr (← inferType x) w
            let member ← conj (bx.map (·.replaceFVars xs vs)) (mkNot (c.replaceFVars xs vs))
            match ← proves member tactics with
            | some t =>
              found := found + 1
              let values ← ((a.binders.zip xs).zip (ws.zip vs)).mapM fun ((i, x), (w, v)) => do
                return Json.mkObj [("binder", toJson i), ("name", toJson (← x.fvarId!.getDecl).userName.toString),
                  ("domain", toJson (← domainOfVar x)), ("numerator", toJson w.1), ("denominator", toJson w.2),
                  ("value", toJson (← pp v))]
              points := points.push (Json.mkObj [("values", Json.arr values), ("excludes", toJson (← pp c)),
                                                 ("proved_by", toJson t)])
            | none => unproved := unproved + 1
        let status :=
          if implied.all (fun j => (j.getObjValD "proved_by").isNull == false) then "empty"
          else if points.isEmpty then "no-point" else "points"
        return Json.mkObj (base ++ [("status", toJson status), ("implied", Json.arr implied),
                                    ("points", Json.arr points), ("unproved", toJson unproved)])
    return unsupported pair reason

elab "#refuto_guard_plan" : command => do
  let input : Input ← ofExcept (fromJson? (← Refuto.Query.input))
  let env ← getEnv
  let tactics := input.tactics.filterMap fun t =>
    match Parser.runParserCategory env `tactic t with
    | .ok stx => some (t, stx)
    | .error _ => none
  let pairs ← liftTermElabM <| input.pairs.mapM fun p =>
    withCurrHeartbeats (planPair p input.points input.tries tactics)
  Refuto.Query.output (Json.mkObj [("pairs", Json.arr pairs)])

end Refuto.Fuzz.GuardPlan
