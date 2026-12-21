/-
The import graph of one Lake package below one module, in one Lean process.

`#refuto_imports "<prefixes>" <module>` follows imports from <module> through
the build output under the colon-separated <prefixes> (the package's
`.lake/build/lib/lean`, and the package's directories in a supplemental build;
a prefix ending in `.olean` names one file) and prints, for each module found
there, one line `refuto.import\t<module>\t<imports>`: its direct imports that
are modules of the package, separated by spaces. Imports
resolved elsewhere on LEAN_PATH (the toolchain, dependency packages) are not
followed. The last line is `refuto.imports.end`. The closures of all modules
then follow from these edges without starting Lean again
(release/edits.py, import_closures).
-/
import Lean
open Lean Elab Command

namespace Refuto.Imports

def inside (libs : List String) (file : System.FilePath) : Bool :=
  libs.any (file.toString.startsWith ·)

partial def visit (libs : List String) (seen : IO.Ref NameSet) (m : Name) : IO Unit := do
  if (← seen.get).contains m then return
  seen.modify (·.insert m)
  let file ← findOLean m
  unless inside libs file do return
  let (data, _) ← readModuleData file
  let mut found : Array Name := #[]
  for i in data.imports do
    let f ← findOLean i.module
    if inside libs f then
      found := found.push i.module
  IO.println s!"refuto.import\t{m}\t{" ".intercalate (found.toList.map toString)}"
  for i in found do
    visit libs seen i

syntax (name := refutoImports) "#refuto_imports " str ident : command

@[command_elab refutoImports] def elabImports : CommandElab
  | `(#refuto_imports $lib:str $m:ident) => liftTermElabM do
    let libs := (lib.getString.splitOn ":").filter (· ≠ "")
    let libs := libs.map fun l => if l.endsWith "/" || l.endsWith ".olean" then l else l ++ "/"
    let seen ← IO.mkRef ({} : NameSet)
    visit libs seen m.getId
    IO.println "refuto.imports.end"
  | _ => throwUnsupportedSyntax

end Refuto.Imports
