/-
`#fuzz_shape Claim Decl₁ … Declₖ`: print `refuto.shape` and a JSON record that
says whether `Claim`'s statement is `S ↔ R` (or `R ↔ S`), where `S` is the
statement `type_of% @Declᵢ` of one of the named declarations or one conjunct of
it after splitting nested `∧` (`Reading.readingOf?`). If it is, the record names
the declaration and, for a conjunct, its path (`1` for `.1`, `2` for `.2`) and
its text, and the pass also prints the signature records of the reading `R`
under the name `Claim.reading`, as `#fuzz_signature` would for a declaration
whose statement is `R`.

A match with a whole statement wins over a match with a conjunct, of any of the
named declarations; within each kind the first declaration that matches wins.
Declarations use Lean's global name resolution. Records retain the requested
spelling; an unresolved or ambiguous name is listed under `unknown`.

refuto.kernel.render inlines this text after Reading.lean and Signature.lean; it
needs `import Lean`.
-/
namespace Refuto.Fuzz.Signature

open Lean Elab Command Meta

elab "#fuzz_shape " claim:ident decls:ident* : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverload claim
  let info ← getConstInfo name
  liftTermElabM do
    let mut known : Array (String × Name) := #[]
    let mut unknown : Array Json := #[]
    for d in decls do
      let spelling := match d.raw with
        | .ident _ raw _ _ => raw.toString
        | _ => d.getId.toString
      let declName ← try some <$> resolveGlobalConstNoOverload d catch _ => pure none
      if let some declName := declName then
        known := known.push (spelling, declName)
      else
        unknown := unknown.push (toJson spelling)
    let mut statementOf : Option (String × Expr × Array Nat × Expr) := none
    for whole in [true, false] do
      for (spelling, declName) in known do
        if statementOf.isNone then
          let declType ← inferType (← mkConstWithFreshMVarLevels declName)
          let parts ← if whole then pure #[(#[], declType)] else Refuto.Fuzz.Reading.conjuncts declType
          for (path, part) in parts do
            if statementOf.isNone && (whole || !path.isEmpty) then
              if let some reading ← Refuto.Fuzz.Reading.otherSide? info.type part then
                statementOf := some (spelling, ← instantiateMVars reading, path, ← instantiateMVars part)
    let mut of := Json.null
    let mut conjunct := Json.null
    if let some (d, _, path, part) := statementOf then
      of := toJson d
      if !path.isEmpty then
        let text := toString (← ppExpr part)
        conjunct := Json.mkObj [("path", toJson path), ("statement", toJson text)]
    emit "refuto.shape" [("const", toJson name.toString), ("statement_of", of), ("conjunct", conjunct),
      ("unknown", Json.arr unknown)]
    if let some (_, reading, _, _) := statementOf then
      let universes := (collectLevelParams {} reading).params.size
      emitStatement (Name.str name "reading").toString universes reading

end Refuto.Fuzz.Signature
