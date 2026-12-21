/-
`#fuzz_statement <name>`: print a `refuto.statement` record with the full name of the
constant and its type, pretty-printed. A name that does not resolve prints
nothing but Lean's error, so a missing record is the outcome for that name.

`#fuzz_statements_end`: print `refuto.statements  end`. It is the last command of a
statement file, so the line shows that Lean read the file to its end.

refuto.kernel.render inlines this text after the imports of a statement file; it needs
`import Lean`.
-/
namespace Refuto.Fuzz.StatementPass

open Lean Elab Command Meta

elab "#fuzz_statement " id:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverload id
  let info ← getConstInfo name
  let type ← liftTermElabM <| ppExpr info.type
  let record := Json.mkObj [("const", toJson name.toString), ("type", toJson (toString type))]
  IO.println s!"refuto.statement\t{record.compress}"

elab "#fuzz_statements_end" : command => IO.println "refuto.statements\tend"

end Refuto.Fuzz.StatementPass
