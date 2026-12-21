/-
`#fuzz_uses Thm Decl`: print `refuto.uses`, the full name of `Thm`, and
`true` or `false`: whether the proof of `Thm` refers to `Decl`.

The walk starts at `Thm`'s type and value and follows every constant declared
in the current file, such as auxiliary lemmas a tactic created. It does not
enter imported constants, so a library lemma that happens to use `Decl` does
not count. `Decl` itself is imported: it is found when the walk reaches it.

refuto.checks.statement_prove inlines this text after the imports; it needs
`import Lean`.
-/
namespace Refuto.Fuzz.Uses

open Lean Elab Command

def usesConst (env : Environment) (start target : Name) : Bool := Id.run do
  let mut todo : Array Name := #[start]
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then
      continue
    seen := seen.insert n
    if n == target then
      return true
    if n != start && (env.getModuleIdxFor? n).isSome then
      continue
    if let some info := env.find? n then
      for c in info.getUsedConstantsAsSet do
        todo := todo.push c
  return false

elab "#fuzz_uses " thm:ident decl:ident : command => do
  let t ← liftCoreM <| realizeGlobalConstNoOverload thm
  let d ← liftCoreM <| realizeGlobalConstNoOverload decl
  let uses := usesConst (← getEnv) t d
  IO.println s!"refuto.uses\t{t}\t{uses}"

end Refuto.Fuzz.Uses
