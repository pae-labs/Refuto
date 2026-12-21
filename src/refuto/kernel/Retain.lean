/-
`lean --run Retain.lean <job>`: compile one Lean file with Lean's own frontend and write its
`.olean` even when some declarations failed.

`lean -o` writes no `.olean` for a file with errors. Lean's elaborator still recovers: a declaration
whose proof fails is added with `sorryAx` as its proof, and one whose statement fails is added with a
synthetic `sorry` in its type or left out. This driver runs the steps of `Lean.Elab.runFrontend` of
the running toolchain: `Language.Lean.process` on the file, the final command state, the lints and
code-quality log that toolchain records, and `writeModule`. It only skips the early return on
errors. It parses and elaborates nothing itself. For a file without errors the `.olean` is the one
`lean -o` writes, and with Lake's setup file the one `lake build` writes. It writes no `.ilean` and
no C file.

It reads `<job>/query-input.json`, a JSON object (`Input`), and writes one JSON document, `Output`,
to `<job>/query-output.json`:

- `status`: `compiled` when Lean reported no error, `recovered` when it reported errors but reached
  the final command state, `stopped` when it did not. A stopped file writes no `.olean`.
- `errors`: one record per error message, with its position and the declarations of this module
  whose declaration range contains it.
- `members`: for each requested name, `present` with its kind and its transitive axioms
  (`collectAxioms`), or `missing`. A proof that failed, or one that uses it, shows `sorryAx`. A
  declaration whose type holds a synthetic `sorry` is `missing`: Lean added it as a placeholder for
  a statement it could not elaborate.

Lean's own messages are not printed. The file runs on every toolchain from 4.17 on: where the API
differs between them, the definition is chosen when this file is elaborated, by asking whether a
constant exists.
-/
import Lean
open Lean Elab Language.Lean

namespace Refuto.Retain

structure Input where
  /-- The `.lean` file to compile. -/
  file : String
  /-- Its module name, as Lake would give it. -/
  module : Name
  /-- Where to write the `.olean`; nothing is written when absent. -/
  olean : Option String := none
  /-- Declarations to report on. -/
  members : Array Name := #[]
  /-- `name=value` pairs, as `lean -D` takes them. -/
  options : Array String := #[]
  /-- The setup file Lake writes for the module and passes to `lean --setup`, if any. -/
  setup : Option String := none
  deriving FromJson

structure DeclError where
  line : Nat
  column : Nat
  message : String
  declarations : Array Name
  deriving ToJson

structure Member where
  name : Name
  status : String
  kind : Option String := none
  axioms : Array Name := #[]
  deriving ToJson

structure Output where
  status : String
  errors : Array DeclError
  members : Array Member
  olean : Option String
  deriving ToJson

/- The API that differs between toolchains. `setup` is what `runFrontend` hands
`Language.Lean.process`: with a setup file, as Lake passes one with `--setup`, its module, package,
imports, artifacts, plugins and options; without one, the file's own header. -/
set_option hygiene false in
open Command in
run_cmd do
  let env ← getEnv
  let withPackage := env.contains `Lean.Language.Lean.SetupImportsResult.package?
  if env.contains `Lean.ModuleSetup.load && withPackage then
    elabCommand (← `(
      def setup (main : Name) (opts : Options) (file : Option System.FilePath) :
          IO (HeaderSyntax → Language.ProcessingT IO
            (Except Language.Lean.HeaderProcessedSnapshot Language.Lean.SetupImportsResult)) := do
        let setup? ← file.mapM ModuleSetup.load
        if let some setup := setup? then
          unless setup.name == main do
            throw (.userError s!"the setup file is for {setup.name}, not {main}")
        return fun stx => do
          if let some setup := setup? then
            let load : IO Unit := setup.dynlibs.forM Lean.loadDynlib
            load
            return .ok {
              package? := setup.package?
              mainModuleName := setup.name
              isModule := strictOr setup.isModule stx.isModule
              imports := setup.imports?.getD stx.imports
              plugins := setup.plugins
              importArts := setup.importArts
              opts := opts.mergeBy (fun _ _ hOpt => hOpt) setup.options.toOptions }
          else
            return .ok { imports := stx.imports, isModule := stx.isModule, mainModuleName := main,
                         opts }))
  else if env.contains `Lean.ModuleSetup.load then
    elabCommand (← `(
      def setup (main : Name) (opts : Options) (file : Option System.FilePath) :
          IO (HeaderSyntax → Language.ProcessingT IO
            (Except Language.Lean.HeaderProcessedSnapshot Language.Lean.SetupImportsResult)) := do
        let setup? ← file.mapM ModuleSetup.load
        if let some setup := setup? then
          unless setup.name == main do
            throw (.userError s!"the setup file is for {setup.name}, not {main}")
        return fun stx => do
          if let some setup := setup? then
            let load : IO Unit := setup.dynlibs.forM Lean.loadDynlib
            load
            return .ok {
              mainModuleName := setup.name
              isModule := strictOr setup.isModule stx.isModule
              imports := setup.imports?.getD stx.imports
              plugins := setup.plugins
              importArts := setup.importArts
              opts := opts.mergeBy (fun _ _ hOpt => hOpt) setup.options.toOptions }
          else
            return .ok { imports := stx.imports, isModule := stx.isModule, mainModuleName := main,
                         opts }))
  else if env.contains `Lean.Language.Lean.SetupImportsResult.imports then
    elabCommand (← `(
      def setup (main : Name) (opts : Options) (file : Option System.FilePath) :
          IO (HeaderSyntax → Language.ProcessingT IO
            (Except Language.Lean.HeaderProcessedSnapshot Language.Lean.SetupImportsResult)) := do
        if file.isSome then throw (.userError "this toolchain reads no setup file")
        return fun stx => return .ok { mainModuleName := main, opts, imports := stx.imports,
                                       isModule := stx.isModule }))
  else
    elabCommand (← `(
      def setup (main : Name) (opts : Options) (file : Option System.FilePath) :
          IO (Syntax → Language.ProcessingT IO
            (Except Language.Lean.HeaderProcessedSnapshot Language.Lean.SetupImportsResult)) := do
        if file.isSome then throw (.userError "this toolchain reads no setup file")
        return fun _ => return .ok { mainModuleName := main, opts }))
  -- `-D` handling: the option's declared type decides how its value is read.
  if env.contains `Lean.Language.Lean.setOption then
    elabCommand (← `(
      def setDeclared (opts : Options) (decl : OptionDecl) (name : Name) (val : String) :
          IO Options :=
        Language.Lean.setOption opts decl name val))
  else
    elabCommand (← `(
      def setDeclared (opts : Options) (decl : OptionDecl) (name : Name) (val : String) :
          IO Options :=
        match decl.defValue with
        | .ofBool _ => match val with
          | "true" => pure (KVMap.setBool opts name true)
          | "false" => pure (KVMap.setBool opts name false)
          | _ => throw (.userError s!"option {name} takes true or false, not {val}")
        | .ofNat _ => match val.toNat? with
          | some n => pure (KVMap.setNat opts name n)
          | none => throw (.userError s!"option {name} takes a natural number, not {val}")
        | _ => pure (KVMap.setString opts name val)))
  -- An option no declaration knows yet stays a string for the elaborator to check.
  if env.contains `Lean.Options.set then
    elabCommand (← `(def setUndeclared (opts : Options) (name : Name) (val : String) : Options :=
      opts.set name val))
  else
    elabCommand (← `(def setUndeclared (opts : Options) (name : Name) (val : String) : Options :=
      KVMap.setString opts name val))
  -- The code-quality log `runFrontend` adds to the environment before writing it.
  if env.contains `Lean.Language.Lean.foldCmdSnaps? then
    elabCommand (← `(
      def codeQuality (snap : Language.Lean.InitialSnapshot) (_ : Command.State)
          (env : Environment) : Environment := Id.run do
        let tasks := Language.Lean.foldCmdSnaps? snap #[]
          (· ++ ·.elabSnap.resultSnap.get.codeQualityEntryTasks) |>.getD #[]
        let mut env := env
        for task in tasks do
          env := Lean.Linter.codeQualityLogExt.modifyState env fun entries => entries ++ task.get
        return env))
  else if env.contains `Lean.Linter.codeQualityLogExt then
    elabCommand (← `(
      def codeQuality (_ : Language.Lean.InitialSnapshot) (cmdState : Command.State)
          (env : Environment) : Environment := Id.run do
        let mut env := env
        for task in cmdState.codeQualityEntryTasks do
          env := Lean.Linter.codeQualityLogExt.modifyState env fun entries => entries ++ task.get
        return env))
  else
    elabCommand (← `(
      def codeQuality (_ : Language.Lean.InitialSnapshot) (_ : Command.State)
          (env : Environment) : Environment := env))
  -- The lints `runFrontend` records, and how it calls `writeModule`. 4.31 records them from one
  -- message log; later toolchains take each command's log and the file map.
  let lintsByCommand := match env.find? `Lean.Linter.recordLints with
    | some info => info.type.bindingDomain!.isConstOf ``FileMap
    | none => false
  if env.contains `Lean.Linter.recordLints && !lintsByCommand then
    elabCommand (← `(
      def write (_ : FileMap) (snaps : Language.SnapshotTree) (finalOpts : Options)
          (env : Environment) (olean : System.FilePath) : IO Unit := do
        let allMessages := snaps.getAll.foldl
          (init := (.empty : MessageLog)) (fun acc s => acc ++ s.diagnostics.msgLog)
        let env ← Linter.recordLints env allMessages
        writeModule (writeIR := !Compiler.compiler.postponeCompile.get finalOpts) env olean))
  else if lintsByCommand then
    elabCommand (← `(
      partial def collectCommandLints (t : Language.SnapshotTree) (cmdStx? : Option Syntax)
          (acc : Array (Option Syntax × MessageLog)) : Array (Option Syntax × MessageLog) :=
        let acc := acc.push (cmdStx?, t.element.diagnostics.msgLog)
        t.children.foldl (init := acc) fun acc child =>
          collectCommandLints child.get (child.stx? <|> cmdStx?) acc))
    elabCommand (← `(
      def write (fileMap : FileMap) (snaps : Language.SnapshotTree) (finalOpts : Options)
          (env : Environment) (olean : System.FilePath) : IO Unit := do
        let env ← Linter.recordLints fileMap env (collectCommandLints snaps none #[])
        writeModule (writeIR := !Compiler.compiler.postponeCompile.get finalOpts) env olean))
  else if env.contains `Lean.Compiler.compiler.postponeCompile then
    elabCommand (← `(
      def write (_ : FileMap) (_ : Language.SnapshotTree) (finalOpts : Options)
          (env : Environment) (olean : System.FilePath) : IO Unit :=
        writeModule (writeIR := !Compiler.compiler.postponeCompile.get finalOpts) env olean))
  else
    elabCommand (← `(
      def write (_ : FileMap) (_ : Language.SnapshotTree) (_ : Options)
          (env : Environment) (olean : System.FilePath) : IO Unit :=
        writeModule env olean))

def setOptions (opts : Options) (args : Array String) : IO Options := do
  let decls ← getOptionDecls
  args.foldlM (init := opts) fun opts arg => do
    match arg.splitOn "=" with
    | name :: rest@(_ :: _) =>
      let name := name.toName
      let val := "=".intercalate rest
      if let some decl := decls.find? name then setDeclared opts decl name val
      else pure (setUndeclared opts name val)  -- as `lean -D` does
    | _ => throw (.userError s!"option {arg} is not name=value")

/-- The declarations of this module whose range contains `pos`. -/
def declarationsAt (pos : Position) : CoreM (Array Name) := do
  let mut found := #[]
  for (name, _) in (← getEnv).constants.map₂.toList do
    if let some ranges ← findDeclarationRanges? name then
      let r := ranges.range
      let after := r.pos.line < pos.line || (r.pos.line == pos.line && r.pos.column ≤ pos.column)
      let before := pos.line < r.endPos.line ||
        (pos.line == r.endPos.line && pos.column ≤ r.endPos.column)
      if after && before then found := found.push name
  return found.qsort (·.toString < ·.toString)

def errorRecord (declarations : Array Name) (m : Message) : BaseIO DeclError := do
  return { line := m.pos.line, column := m.pos.column, message := (← m.data.toString), declarations }

def kindOf : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "definition"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quotient"

/-- A declaration whose statement Lean could not elaborate is added with a synthetic `sorry` in its
type, as a placeholder; it counts as missing. An explicit `sorry` in a statement is not synthetic. -/
def member (name : Name) : CoreM Member := do
  let some info := (← getEnv).find? name | return { name, status := "missing" }
  if info.type.hasSyntheticSorry then return { name, status := "missing" }
  let axioms ← collectAxioms name
  return { name, status := "present", kind := kindOf info,
           axioms := axioms.qsort (·.toString < ·.toString) }

def run (input : Input) : IO Output := do
  let text ← IO.FS.readFile input.file
  let inputCtx := Parser.mkInputContext text input.file
  let mut opts ← setOptions {} input.options
  -- `runFrontend`'s defaults, set only if the input did not set them; 4.19 added the second.
  opts := internal.cmdlineSnapshots.setIfNotSet opts true
  if Lean.version.major > 4 || Lean.version.minor ≥ 19 then
    opts := Elab.async.setIfNotSet opts true
  let setupImports ← setup input.module opts (input.setup.map System.FilePath.mk)
  let snap ← Language.Lean.process setupImports none { inputCtx with }
  let snaps := Language.toSnapshotTree snap
  let messages : Array Message := snaps.getAll.foldl (init := #[]) fun acc s =>
    acc ++ s.diagnostics.msgLog.toArray.filter (·.severity matches .error)
  let some cmdState := Language.Lean.waitForFinalCmdState? snap
    | return { status := "stopped", errors := ← messages.mapM fun m => (errorRecord #[] m : IO _),
               members := #[], olean := none }
  let env := codeQuality snap cmdState cmdState.env
  let finalOpts := cmdState.scopes[0]!.opts
  let ctx : Core.Context := { fileName := input.file, fileMap := inputCtx.fileMap, options := finalOpts }
  let (errors, _) ← (messages.mapM fun (m : Message) => do
      (errorRecord (← declarationsAt m.pos) m : IO _)).toIO ctx { env }
  let (members, _) ← (input.members.mapM member).toIO ctx { env }
  if let some olean := input.olean then
    write inputCtx.fileMap snaps finalOpts env olean
  return { status := if messages.isEmpty then "compiled" else "recovered", errors, members,
           olean := input.olean }

end Refuto.Retain

def main (args : List String) : IO UInt32 := do
  let [job] := args
    | IO.eprintln "usage: lean --run Retain.lean <job>"; return 2
  let job : System.FilePath := job
  let path := job / "query-input.json"
  let input ← IO.ofExcept <| (Json.parse (← IO.FS.readFile path)).bind fromJson?
  initSearchPath (← findSysroot)
  unsafe enableInitializersExecution
  let output ← Refuto.Retain.run input
  IO.FS.writeFile (job / "query-output.json") (toJson output).compress
  return 0
