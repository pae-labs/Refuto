/- Only this worker parses or elaborates untrusted tactics. -/
namespace Refuto.Checker
open Lean Elab Command Tactic

declare_syntax_cat refutoPatchSeq
syntax tacticSeq : refutoPatchSeq

-- Parser node kinds, not words or a blacklist. Descend through every child,
-- including terms, nested `by` blocks, locations and tactic combinators.
private def supported : NameSet := Id.run do
  let mut out : NameSet := {}
  for k in [
    nullKind, groupKind, numLitKind, strLitKind,
    choiceKind,
    `Lean.Parser.Tactic.tacticSeq, `Lean.Parser.Tactic.tacticSeq1Indented,
    `Lean.Parser.Tactic.tacticSeqBracketed, `Lean.Parser.Tactic.nestedTactic,
    `Lean.Parser.Tactic.intro, `Lean.Parser.Tactic.intros, `Lean.Parser.Tactic.exact,
    `Lean.Parser.Tactic.apply, `Lean.Parser.Tactic.refine, `Lean.Parser.Tactic.assumption,
    `Lean.Parser.Tactic.constructor, `Lean.Parser.Tactic.contradiction,
    `Lean.Parser.Tactic.revert, `Lean.Parser.Tactic.clear, `Lean.Parser.Tactic.change,
    `Lean.Parser.Tactic.subst, `Lean.Parser.Tactic.unfold,
    `Lean.Parser.Tactic.left, `Lean.Parser.Tactic.right, `«tacticBy_cases_:_»,
    `Batteries.Tactic.byContra,
    `Lean.Parser.Tactic.tacticHave__, `Lean.Parser.Tactic.tacticHave,
    `Lean.Parser.Tactic.tacticLet__, `Lean.Parser.Tactic.tacticLet,
    `Mathlib.Linter.HaveILetI.tacticHaveI__, `Mathlib.Linter.HaveILetI.tacticLetI__,
    `Mathlib.Linter.Style.show,
    `Lean.Parser.Tactic.tacticRfl, `Lean.Parser.Tactic.rfl,
    `Lean.Parser.Tactic.tacticTrivial, `Lean.Parser.Tactic.trivial,
    `Lean.Parser.Tactic.decide, `Lean.Parser.Tactic.omega, `Lean.Parser.Tactic.done,
    `Lean.Parser.Tactic.optConfig,
    `Mathlib.Tactic.normNum, `Mathlib.Tactic.RingNF.ring,
    `Lean.Parser.Tactic.pushCast, `Mathlib.Tactic.FieldSimp.fieldSimp,
    `Mathlib.Tactic.linarith, `Mathlib.Tactic.linarithArgsRest,
    `Mathlib.Tactic.LinearCombination.linearCombination,
    `Mathlib.Tactic.Module.tacticModule, `Mathlib.Tactic.Positivity.positivity,
    `Lean.Parser.Tactic.simp, `Lean.Parser.Tactic.simpAll, `Lean.Parser.Tactic.simpa,
    `Lean.Parser.Tactic.simpArgs, `Lean.Parser.Tactic.simpaArgsRest,
    `Lean.Parser.Tactic.simpLemma, `Lean.Parser.Tactic.simpErase, `Lean.Parser.Tactic.simpStar,
    `Lean.Parser.Tactic.rwSeq, `Lean.Parser.Tactic.rewriteSeq,
    `Lean.Parser.Tactic.rwRule, `Lean.Parser.Tactic.rwRuleSeq,
    `Lean.Parser.Tactic.location, `Lean.Parser.Tactic.locationWildcard, `Lean.Parser.Tactic.locationTargets,
    `Lean.Parser.Tactic.locationHyp,
    `Lean.Parser.Tactic.locationType, `token.«⊢»,
    `Lean.Parser.Tactic.first, `Lean.Parser.Tactic.allGoals, `Lean.Parser.Tactic.focus,
    `Lean.Parser.Tactic.«tactic_<;>_», `Lean.Parser.Tactic.«tactic·_»,
    `Lean.cdot, `Lean.cdotTk,
    `Lean.Parser.Tactic.cases, `Lean.Parser.Tactic.elimTarget,
    `Lean.Parser.Tactic.induction, `Lean.Elab.Tactic.finCases,
    `Lean.Elab.Tactic.Ext.ext, `tacticFunext___, `Mathlib.Tactic.filterUpwards,
    `Lean.Parser.Tactic.inductionAlts, `Lean.Parser.Tactic.inductionAlt, `Lean.Parser.Tactic.inductionAltLHS,
    `Lean.Parser.Tactic.rcases, `Lean.Parser.Tactic.obtain, `Lean.Parser.Tactic.rintro,
    `Lean.Parser.Tactic.rcasesPatLo, `Lean.Parser.Tactic.rcasesPatMed,
    `Lean.Parser.Tactic.rcasesPat.one, `Lean.Parser.Tactic.rcasesPat.tuple, `Lean.Parser.Tactic.rcasesPat.paren,
    `Lean.Parser.Tactic.rcasesPat.ignore, `Lean.Parser.Tactic.rcasesPat.clear,
    `Lean.Parser.Tactic.rintroPat.one,
    `Mathlib.Tactic.Choose.tacticChoose!___Using_, `Mathlib.Tactic.Choose.chooseBinder,
    `Lean.Parser.Term.app, `Lean.Parser.Term.paren, `Lean.Parser.Term.explicit,
    `Lean.Parser.Term.hygienicLParen, hygieneInfoKind,
    `Lean.Parser.Term.typeAscription, `Lean.Parser.Term.hole, `Lean.Parser.Term.syntheticHole,
    `Lean.Parser.Term.tuple, `Lean.Parser.Term.match, `Lean.Parser.Term.matchDiscr,
    `Lean.Parser.Term.matchAlt, `Lean.Parser.Term.matchAlts, `Lean.Parser.Term.optEllipsis, `patternIgnore,
    `Lean.Parser.Term.structInst, `Lean.Parser.Term.structInstFields,
    `Lean.Parser.Term.structInstField, `Lean.Parser.Term.structInstFieldDef, `Lean.Parser.Term.structInstLVal,
    `coeNotation, `coeSortNotation,
    `Lean.Parser.Term.byTactic, `Lean.Parser.Term.byTactic', `Lean.Parser.Term.letDecl, `Lean.Parser.Term.letIdDecl,
    `Lean.Parser.Term.letId, `Lean.Parser.Term.letConfig, `Lean.Parser.Term.letOpts,
    `Lean.Parser.Term.typeSpec, `Lean.Parser.Term.optType,
    `Lean.Parser.Term.fun, `Lean.Parser.Term.binderIdent, `Lean.Parser.Term.explicitBinder,
    `Lean.Parser.Term.basicFun, `Lean.Parser.Term.forall, `Lean.Parser.Term.fromTerm, `fieldIdx,
    `Lean.Parser.Term.cdot, `Lean.binderIdent, `Lean.explicitBinders, `Lean.unbracketedExplicitBinders,
    `Lean.«term∀__,_», `Lean.«binderPred∈_», `«term∃_,_»,
    `Lean.«term∃__,_»,
    `Lean.Parser.Term.namedArgument, `Lean.Parser.Term.anonymousCtor,
    `Lean.Parser.Term.proj, `Lean.Parser.Term.show, `Lean.Parser.Term.arrow,
    `Lean.Parser.Term.optConfig,
    `«term_=_», `«term_≠_», `«term_+_», `«term_-_», `«term_*_», `«term_≤_», `«term_<_»,
    `«term_≥_», `«term_>_», `«term‖_‖», `«term_•_», `«term_⊓_»,
    `«term_∧_», `«term_∨_», `«term¬_»,
    `termℕ, `termℤ, `termℚ, `termℝ, `termℂ,
    `«term_^_», `«term-_», `«term_×_», `«term_∈_», `«term∅»,
    `«term_/_», `«term_⁻¹», `«term|___|», `«term_∉_», `«term⊤», `«term⊥»,
    `«term_∩_», `«term_∪_», `«term_\_», `«term_ᶜ», `«term{_}», `Set.«term_⁻¹'_», `Filter.eventuallyEqStx,
    `«term_≃*_», `«term_≃ₗ[_]_», `«term_⧸_», `«term_≡_[MOD_]», `Matrix.matrixNotation,
    `«term_ˣ», `BigOperators.bigsum, `BigOperators.bigOpBinders, `BigOperators.bigOpBinder,
    `Set.«term⋃_,_», `Set.«term⋃₀_», `PSet.«term⋃₀_», `Mathlib.Meta.setBuilder,
    `Mathlib.Meta.SetNotationForOrder.subsetStx',
    `Mathlib.Meta.SetNotationForOrder.ssubsetStx', `Mathlib.Meta.SetNotationForOrder.ssupsetStx',
    `Batteries.ExtendedBinder.extBinder, `Batteries.ExtendedBinder.extBinders,
    -- Standard notation and Mathlib tactics that selector patches used; each still elaborates
    -- to an ordinary proof term that the kernel checks.
    `«term_↔_», `«term_∣_», `«term_%_», `«term_⊔_», `«term[_]», `Nat.«term⌈_⌉₊»,
    `Set.term_''_, `Set.«term⋂_,_», `Filter.«term∀ᶠ_In_,_», `Lean.Elab.Term.CoeImpl.«term(↑)»,
    `Lean.Parser.Term.implicitBinder,
    `Lean.calcTactic, `Lean.calcSteps, `Lean.calcFirstStep, `Lean.calcStep,
    `Lean.Parser.Tactic.case, `Lean.Parser.Tactic.caseArg, `Lean.Parser.Tactic.symm,
    `Lean.Parser.Tactic.tacticInfer_instance, `Mathlib.Tactic.convert, `Mathlib.Tactic.nlinarith,
    `Mathlib.Tactic.Push.push_neg, `Mathlib.Tactic.RingNF.ringNF, `Mathlib.Meta.FunProp.funPropTacStx
  ] do out := out.insert k
  return out

private partial def unsupported : Syntax → Option Name
  | .missing => some `missing
  | .node _ k args => if supported.contains k then args.findSome? unsupported else some k
  | _ => none

private def atBudget (heartbeats : Nat) (act : TacticM α) : TacticM α := do
  let now ← IO.getNumHeartbeats
  withTheReader Core.Context
    (fun c => { c with initHeartbeats := now, maxHeartbeats := heartbeats * 1000 }) act

private def tryPatch (hint : Option (Nat × Syntax) := none) : TacticM Unit := do
  let text ← IO.FS.readFile "/input/tactics.txt"
  match Parser.runParserCategory (← getEnv) `refutoPatchSeq text "patch" with
  | .error detail =>
    respond "rejected" detail
    throwError "invalid tactic sequence"
  | .ok stx =>
    let tactics := stx[0]
    if let some k := unsupported tactics then
      respond "rejected" s!"unsupported syntax: {k}"
      throwError "unsupported tactic syntax"
    if let some (heartbeats, setup) := hint then
      let saved ← saveState
      let succeeded ← tryCatchRuntimeEx
        (atBudget heartbeats do
          evalTactic tactics
          pure (← getUnsolvedGoals).isEmpty)
        (fun e => do
          if e.isRuntime then return false
          if let .error .. := e then return false
          throw e)
      if succeeded then return
      saved.restore
      atBudget heartbeats do
        evalTactic setup
        evalTactic tactics
    else
      evalTactic tactics

elab "refuto_model_patch" : tactic => tryPatch
elab "refuto_model_patch_with " n:num setup:tacticSeq : tactic => tryPatch (some (n.getNat, setup))

private def loggedTacticError : TacticM (Option String) := do
  let log ← Core.getMessageLog
  if !log.hasErrors then return none
  let msg := log.reportedPlusUnreported.toList.find? (·.severity == .error)
  msg.mapM (·.data.toString)

elab "refuto_run " t:tacticSeq : tactic => do
  let saved ← saveState
  let error ← tryCatchRuntimeEx
    (do
      withoutRecover do
        evalTactic t
        -- Resolve nested `by` blocks before leaving the rollback boundary.
        Term.synthesizeSyntheticMVarsNoPostponing
      if let some detail ← loggedTacticError then
        return some ("not-proved", detail)
      if (← getUnsolvedGoals).isEmpty then pure none
      else pure (some ("not-proved", "the tactic left goals unsolved")))
    fun e => do
      if e.isRuntime then pure (some ("interrupted", "the tactic exceeded a Lean resource limit"))
      else if let .error _ msg := e then pure (some ("not-proved", ← msg.toString))
      else if isAbortException e then
        let some detail ← loggedTacticError | throw e
        pure (some ("not-proved", detail))
      else throw e
  if let some (status, detail) := error then
    unless ← (System.FilePath.mk "/out/response.json").pathExists do
      respond status detail
    saved.restore
    (← getUnsolvedGoals).forM fun goal => admitGoal goal
    setGoals []


private def exportProof (base : Environment) : CommandElabM Unit := do
  if ← (System.FilePath.mk "/out/response.json").pathExists then return
  let env ← getEnv
  let some (.thmInfo candidate) := env.find? `Refuto.Checker.candidate |
    throwError "missing proof worker candidate"
  let some expected := base.find? `Refuto.Checker.expected |
    throwError "missing expected type"
  let .const typeName actualLevels := candidate.type |
    throwError "candidate does not reference the expected type"
  unless typeName == `Refuto.Checker.expected do
    throwError "candidate references the wrong expected type"
  let actual ← actualLevels.mapM fun u => do
    let .param n := u | throwError "candidate assigned a universe of the expected type"
    pure n
  let proof := candidate.value.instantiateLevelParams actual (expected.levelParams.map Level.param)
  match encode base env proof with
  | .error detail => respond "rejected" detail
  | .ok expr => respond "candidate" "" [("proof", expr)]

elab "#refuto_capture " candidate:command : command => do
  let base ← getEnv
  -- Linters run after this command, outside its message log, and some run the tactics again. An error they
  -- log would fail the whole invocation although the response is already written.
  lintersRef.set #[]
  let saved := (← get).messages
  modify fun s => { s with messages := {} }
  elabCommand candidate
  let log := (← get).messages
  -- Lean can reject the declaration after the tactics succeed (e.g. an unassigned universe level).
  -- That is a proof miss of this patch, reported in the response, not a failure of the worker.
  modify fun s => { s with messages := saved ++ log.errorsToWarnings }
  if let some msg := log.reportedPlusUnreported.toList.find? (·.severity == .error) then
    unless ← (System.FilePath.mk "/out/response.json").pathExists do
      respond "not-proved" (← msg.data.toString)
    return
  exportProof base

end Refuto.Checker
