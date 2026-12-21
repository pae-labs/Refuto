/- Lean API that Refuto's helpers use and toolchains before 4.32 lack, defined only where it is missing.
   refuto.kernel.compat puts this after the imports of a file it runs on such a toolchain. The verifier of
   proofs never gets it. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  unless env.contains `Lean.Level.one do
    elabCommand (← `(def $(mkIdent `_root_.Lean.Level.one) : Lean.Level := Lean.levelOne))
  unless env.contains `Lean.Elab.isAbortException do
    elabCommand (← `(def $(mkIdent `_root_.Lean.Elab.isAbortException) : Lean.Exception → Bool
      | .internal id _ => Lean.Elab.isAbortExceptionId id
      | _ => false))
  -- These toolchains add no `nested` prefix to the kind of a message, so only the contexts are looked through.
  unless env.contains `Lean.MessageData.stripNestedTags do
    elabCommand (← `(def $(mkIdent `_root_.Lean.MessageData.stripNestedTags) (msg : Lean.MessageData) :
      Lean.MessageData := msg))
  unless env.contains `Lean.Name.toStringWithToken do
    let isToken := mkIdent `isToken  -- callers name the argument
    elabCommand (← `(def $(mkIdent `_root_.Lean.Name.toStringWithToken) (n : Lean.Name) ($isToken : String → Bool) :
      String := n.toString true $isToken))
