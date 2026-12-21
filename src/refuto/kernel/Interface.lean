/-
`lean --run Interface.lean <job>`: the `interface` theory of one target, read from the
original build.

The walk is `checks/Uses.lean`'s: start at the target's type and value and follow every constant
they use. It enters constants of the release's own modules, definitions and theorems alike, and
stops at constants of any other module (the toolchain, Lake packages); those are the boundary.
Every non-internal theorem it reaches, the target included, is a member. Internal declarations
(auxiliary lemmas, `match` functions) are walked through but not listed.

It reads `<job>/query-input.json`, a JSON object (`Input`): the target, the module that declares
it, and the modules of the release. It writes one JSON document, `Output`, to
`<job>/query-output.json`:

- `members`: each theorem with its module, sorted by name.
- `boundary`: each constant outside the release that a release constant uses, with its module.
- `unavailable`: release constants whose value the imported build does not carry (an `axiom` or
  `opaque` stand-in, as the module system exports a private body). The walk cannot see what such
  a value uses, so a caller must report `interface` as unsupported for this target when this is
  not empty. A declared `axiom` of the release is listed here too.

The release modules are imported with `import all` where the toolchain has it, so private bodies
are read where the build wrote them.
-/
import Lean
open Lean

namespace Refuto.Interface

structure Input where
  target : Name
  module : Name
  release : Array Name
  deriving FromJson

structure Located where
  name : Name
  module : Name
  deriving ToJson

structure Output where
  target : Name
  members : Array Located
  boundary : Array Located
  unavailable : Array Located
  deriving ToJson

set_option hygiene false in
open Elab Command in
run_cmd do
  if (← getEnv).contains `Lean.Import.importAll then
    elabCommand (← `(def importOf (m : Name) : Import := { module := m, importAll := true }))
  else
    elabCommand (← `(def importOf (m : Name) : Import := { module := m }))

def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some idx => env.header.moduleNames[idx.toNat]!
  | none => env.mainModule

def sorted (xs : Array Located) : Array Located :=
  xs.qsort (·.name.toString < ·.name.toString)

def walk (env : Environment) (release : NameSet) (start : Name) : IO Output := do
  let mut todo : Array Name := #[start]
  let mut seen : NameSet := {}
  let mut members : Array Located := #[]
  let mut boundary : Array Located := #[]
  let mut unavailable : Array Located := #[]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then
      continue
    seen := seen.insert n
    let module := moduleOf env n
    if !release.contains module then
      boundary := boundary.push { name := n, module }
      continue
    let some info := env.find? n
      | throw (.userError s!"Interface: {n} is used but not in the environment")
    match info with
    | .thmInfo _ => unless n.isInternal do members := members.push { name := n, module }
    | .axiomInfo _ | .opaqueInfo _ => unavailable := unavailable.push { name := n, module }
    | _ => pure ()
    for c in info.getUsedConstantsAsSet do
      todo := todo.push c
  return { target := start, members := sorted members, boundary := sorted boundary,
           unavailable := sorted unavailable }

end Refuto.Interface

open Refuto.Interface in
def main (args : List String) : IO UInt32 := do
  let [job] := args
    | IO.eprintln "usage: lean --run Interface.lean <job>"; return 2
  let job : System.FilePath := job
  let path := job / "query-input.json"
  let input : Input ← IO.ofExcept <| (Json.parse (← IO.FS.readFile path)).bind fromJson?
  initSearchPath (← findSysroot)
  unsafe enableInitializersExecution
  let env ← importModules #[importOf input.module] {}
  unless env.contains input.target do
    throw (.userError s!"Interface: {input.target} is not declared in {input.module} or its imports")
  let release := input.release.foldl (·.insert ·) ({} : NameSet)
  IO.FS.writeFile (job / "query-output.json") (toJson (← walk env release input.target)).compress
  return 0
