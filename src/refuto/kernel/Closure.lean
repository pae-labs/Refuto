/-
List the modules of one Lake package that the named modules need.

usage: lean --run Closure.lean <package lib dir> <module>...

Starting from the named modules, follows imports through the build output
under <package lib dir> (the package's `.lake/build/lib/lean`) and prints each
module found there, one line per module: `<module>\t<olean path>`. Imports
resolved elsewhere on LEAN_PATH (the toolchain, dependency packages) are not
followed. A named module that is not under <package lib dir> is an error.
Use `all` instead of a package directory to include modules from all packages.
Use `graph` to include the file's size, modification time in nanoseconds,
and direct imports as additional tab-separated columns. The two words have no dashes,
because `lean --run` of 4.17 would read them as its own options. Exit 4 if a file
changes while reading the graph.
-/
import Lean
open Lean

private def stamp? (file : System.FilePath) : IO (Option (UInt64 × Int)) := do
  try
    let info ← file.metadata
    return some (info.byteSize, info.modified.sec * 1000000000 + Int.ofNat info.modified.nsec.toNat)
  catch
    | .noFileOrDirectory .. => return none
    | e => throw e

private def moved (file : System.FilePath) : IO Bool := do
  IO.eprintln s!"refuto.closure moved: {file}"
  return false

partial def visit (lib : Option String) (graph : Bool) (seen : IO.Ref NameSet) (m : Name) : IO Bool := do
  if (← seen.get).contains m then return true
  seen.modify (·.insert m)
  let file ← findOLean m
  if let some root := lib then
    unless file.toString.startsWith root do return true
  let before ← if graph then stamp? file else pure none
  if graph && before.isNone then return ← moved file
  let loaded ← (readModuleData file).toBaseIO
  if let some stamp := before then
    unless (← stamp? file) == some stamp do return ← moved file
  let (data, _) ← match loaded with
    | .ok found => pure found
    | .error e => throw e
  if let some (size, mtime) := before then
    let deps := String.join (data.imports.toList.map fun i => s!"\t{i.module}")
    IO.println s!"{m}\t{file}\t{size}\t{mtime}{deps}"
  else
    IO.println s!"{m}\t{file}"
  for i in data.imports do
    unless ← visit lib graph seen i.module do return false
  return true

def main : List String → IO UInt32
  | lib :: mods => do
    initSearchPath (← findSysroot)
    let graph := lib == "graph"
    let lib := if lib == "all" || graph then none else some (if lib.endsWith "/" then lib else lib ++ "/")
    let seen ← IO.mkRef ({} : NameSet)
    for a in mods do
      let file ← findOLean a.toName
      if !(← file.pathExists) || !(lib.all fun root => file.toString.startsWith root) then
        IO.eprintln s!"{a} is not a built module in the requested view: {file}"
        return 1
      unless ← visit lib graph seen a.toName do return 4
    return 0
  | _ => do
    IO.eprintln "usage: lean --run Closure.lean <package lib dir> <module>..."
    return 2
