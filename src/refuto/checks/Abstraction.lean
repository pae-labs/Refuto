/- A supplied abstraction of a theorem–reading pair over a new symbol, checked in Lean.

   `#refuto_abstraction` reads one input (`abstraction.CheckInput`) and writes one output (`abstraction.CheckOutput`)
   through `Query.lean`. The user supplies a symbol `f : τ`, the term `original : τ` it abstracts, a model
   `model : τ`, and the theorem's and the reading's statements `T f` and `R f` written over `f`. Lean checks:

   1. `T original` is definitionally equal to the published theorem's statement, and `R original` to the reading's:
      the statements over `f` are abstractions of the two, not other propositions.
   2. `T model` has a proof (one of the tactics, the supplied one first), which the kernel accepts as a declaration;
      its axioms are reported. The published theorem may be cited, so a sorry in it shows up as `sorryAx`.
   3. The target declaration the search refutes states `R model` (up to definitional equality).

   Then `¬ R model`, found and replayed by the ordinary refute search, together with `T model` gives
   `∃ f, T f ∧ ¬ R f`: no argument that uses only what `T` says about `f` proves `R`. It is not a refutation of the
   reading at the release's definitions. -/
namespace Refuto.Fuzz.Abstraction

open Lean Elab Term Meta Command

structure Input where
  «theorem» : String
  reading : String
  target : String
  symbol : String
  type : String
  original : String
  model : String
  theorem_statement : String
  reading_statement : String
  tactics : Array String := #[]
  deriving FromJson

def name (text : String) : MetaM Name := do
  let some n := Syntax.decodeNameLit ("`" ++ text) | throwError "refuto abstraction: {text} is not a name"
  return n

def parse (text : String) : TermElabM Syntax := do
  match Parser.runParserCategory (← getEnv) `term text with
  | .ok stx => return stx
  | .error e => throwError "refuto abstraction: cannot parse {text}: {e}"

def elabClosed (text : String) (expected : Option Expr) : TermElabM Expr := do
  let e ← withoutErrToSorry <| elabTerm (← parse text) expected
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  if e.hasMVar || e.hasSorry then throwError "refuto abstraction: {text} does not elaborate to a closed term"
  return e

def same (a b : Expr) : MetaM Bool := do
  try withCurrHeartbeats (isDefEq a b) catch _ => pure false

/-- The first tactic whose proof of `goal` the kernel accepts as a theorem, with that theorem's axioms. The
declaration (and any auxiliary lemma the elaboration made) is added only to read its axioms, then undone. -/
def kept (goal : Expr) (tactics : Array (String × Syntax)) : TermElabM (Option (String × Array Name)) := do
  let mut n := 0
  for (text, tac) in tactics do
    n := n + 1
    let saved ← saveState
    modifyThe Core.State fun s => { s with messages := {} }
    let found ← try
        let stx ← `(by $(⟨tac⟩):tactic)
        let e ← withoutErrToSorry <| elabTermEnsuringType stx goal
        synthesizeSyntheticMVarsNoPostponing
        let e ← instantiateMVars e
        if e.hasSorry || e.hasMVar || (← MonadLog.hasErrors) then pure none
        else
          let declName := Name.mkSimple s!"refutoAbstractionKept{n}"
          addDecl (.thmDecl { name := declName, levelParams := [], type := goal, value := e })
          pure (some (← collectAxioms declName))
      catch _ => pure none
    saved.restore
    if let some axioms := found then return some (text, axioms)
  return none

def check (input : Input) (tactics : Array (String × Syntax)) : TermElabM Json := do
  let proved ← getConstInfo (← name input.«theorem»)
  let reading ← getConstInfo (← name input.reading)
  let target ← getConstInfo (← name input.target)
  let type ← elabClosed input.type none
  let original ← elabClosed input.original (some type)
  let model ← elabClosed input.model (some type)
  let binder := s!"fun ({input.symbol} : {input.type}) => "
  let tAbs ← elabClosed (binder ++ "(" ++ input.theorem_statement ++ " : Prop)") none
  let rAbs ← elabClosed (binder ++ "(" ++ input.reading_statement ++ " : Prop)") none
  let at_ (f x : Expr) : MetaM Expr := Core.betaReduce (mkApp f x)
  let base : List (String × Json) := [
    ("theorem_instance", toJson (← same (← at_ tAbs original) proved.type)),
    ("reading_instance", toJson (← same (← at_ rAbs original) reading.type)),
    ("target_instance", toJson (← same (← at_ rAbs model) target.type))]
  match ← kept (← at_ tAbs model) tactics with
  | some (tac, axioms) =>
    return Json.mkObj (base ++ [("kept_by", toJson tac), ("axioms", toJson (axioms.map toString))])
  | none => return Json.mkObj (base ++ [("kept_by", Json.null), ("axioms", Json.arr #[])])

elab "#refuto_abstraction" : command => do
  let input : Input ← ofExcept (fromJson? (← Refuto.Query.input))
  let env ← getEnv
  let tactics := input.tactics.filterMap fun t =>
    match Parser.runParserCategory env `tactic t with
    | .ok stx => some (t, stx)
    | .error _ => none
  let out ← liftTermElabM <| check input tactics
  Refuto.Query.output out

end Refuto.Fuzz.Abstraction
