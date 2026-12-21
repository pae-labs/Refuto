/- The Lean side of refuto.kernel.lean_query: a query command reads its input and writes its one output
   document, both JSON, in the directory of the file Lean elaborates. Diagnostics stay in Lean's log.
   It needs `import Lean`. -/
namespace Refuto.Query
open Lean Elab Command

def file (name : String) : CommandElabM System.FilePath := do
  let batch : System.FilePath := ← getFileName
  return (batch.parent.getD ".") / name

def input : CommandElabM Json := do
  match Json.parse (← IO.FS.readFile (← file "query-input.json")) with
  | .ok j => pure j
  | .error err => throwError "refuto query: invalid input: {err}"

def output (j : Json) : CommandElabM Unit := do
  IO.FS.writeFile (← file "query-output.json") j.compress

end Refuto.Query
