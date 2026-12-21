"""The public test summary and its exit code (audit.summary), and `refuto result` on project runs; no Lean."""
import json
from collections.abc import Sequence
from pathlib import Path
from typing import get_args

import pytest
from pydantic import ValidationError

from refuto import api, cli
from refuto.audit import project, report, summary
from refuto.audit.config import AuditConfig, load
from refuto.audit.subject import Controls
from refuto.checks import dispatch, hypotheses, statement_separate
from refuto.checks.published_guards import Skip as GuardSkip
from refuto.checks.subjects import Subject
from refuto.kernel import runinfo
from refuto.kernel.project import ProjectRecord
from refuto.release import bindings
from refuto.release.published import Declaration
from refuto.search import loop

KEY: tuple[str, str, str] = ("local", "S", "T")


def _literals(alias: object) -> set[str]:
    value = getattr(alias, "__value__", alias)
    found: set[str] = set()
    for arg in get_args(value):
        found |= {arg} if isinstance(arg, str) else _literals(arg)
    return found


def test_every_reason_a_row_can_give_has_a_hint() -> None:
    reasons = set().union(*(_literals(alias) for alias in (
        report.NotRunReason, report.UndeterminedReason, GuardSkip, report.OpenNotRun)))
    assert set(summary.HINTS) == reasons
    assert all(hint.strip() for hint in summary.HINTS.values())


# --- reports built directly from the report's models -----------------------------------------


def _step(step: dispatch.Step, state: report.StepState, *, ran: Sequence[report.ReportDirection] = (),
          undetermined: Sequence[report.Undetermined] = (), findings: Sequence[report.Finding] = (),
          observations: Sequence[report.Observation] = ()) -> report.StepReport:
    return report.StepReport(step=step, state=state, ran=list(ran), undetermined=list(undetermined),
                             findings=list(findings), observations=list(observations), proved=[])


def _done(step: dispatch.Step) -> report.StepReport:
    return _step(step, "nothing-found", ran=report.DIRECTIONS_OF[step])


def _binding(theorem: str, steps: Sequence[report.StepReport], *,
             searches: Sequence[report.ClaimSearch] = ()) -> report.BindingReport:
    claims = [report.ClaimReport(oracle="R", claim="d", shape="instantiable", step="definitions", inputs=["audit-1"],
                                 outcomes=[], undetermined=[], unchecked=[], searches=list(searches))]
    return report.BindingReport(upstream="local", solution_module="S", theorem=theorem, reference="oracles/R.lean",
                                manuscript_locator=None,
                                later_steps_carry_weight=not any(f.form == "contradiction" for f in steps[0].findings),
                                steps=list(steps), claims=claims, coverage=[], hypotheses_runs=[], undispatched=[])


def _report(tmp_path: Path, bindings_: Sequence[report.BindingReport],
            open_statements: Sequence[report.OpenStatementReport] = (),
            edits: Sequence[report.EditReport] = ()) -> report.Report:
    inputs = [report.Input(id="audit-1", kind="audit", path=str(tmp_path / "subjects/0001/audit.json")),
              report.Input(id="open-0002", kind="open", path=str(tmp_path / "subjects/0002"))]
    return report.Report(header=report.Header(references="references.json", shapes="shapes.json", inputs=inputs),
                         counts=report._counts(list(bindings_), [], [], len(edits)), bindings=list(bindings_),
                         unmatched=[], unreadable=[], edits=list(edits), open_statements=list(open_statements))


def _finding(step: dispatch.Step, direction: report.ReportDirection, *, certified: bool = True,
             form: report.Form = "mismatch") -> report.Finding:
    basis = report.Basis(source="under test")
    gamma = report.Gamma(edit="e", source="hand", sed="s/a/b/", modules=["S"], theorems=3, axioms=[],
                         listing=report.FileRef(input="audit-1", path="gamma.tsv")) if direction == "separate" else None
    return report.Finding(
        form=form, step=step, direction=direction, verdict="vacuous" if step == "hypotheses" else "refuted",
        subject="T", claim=None if step == "hypotheses" else "R/d", object=None,
        certificate=report.FileRef(input="audit-1", path="certificates/c.lean") if certified else None,
        axioms=["propext"], gamma=gamma,
        premises=report.Premises(prover_sound=basis, artifact_reading=basis, test_reading=basis, accepted_fact=basis))


def _target(theorem: str = "T", *, steps: Sequence[dispatch.Step] = report.STEPS, number: int | None = 1,
            record: summary.RecordKind = "binding") -> summary.PlannedTarget:
    return summary.PlannedTarget(
        target=f"S:{theorem}", upstream="local", module="S", theorem=theorem, challenge_modules=["C"],
        kind="proved" if record == "binding" else "open", record=record, number=number, reference="oracles/R.lean",
        foreign_axioms=[], steps=list(steps), excluded=[])


def _plan(targets: Sequence[summary.PlannedTarget]) -> summary.TestPlan:
    return summary.TestPlan(build=None, tier="full", steps=list(report.STEPS), search="mechanical", agents=[],
                            guarded_edits=False, edits=[], targets=list(targets), budget=None)


def _runner(tmp_path: Path, statuses: Sequence[project.SubjectStatus] = (), changed: Sequence[str] = ()
            ) -> summary.RunnerState:
    return summary.RunnerState(
        run_dir=str(tmp_path), kind="project", changed=list(changed),
        subjects=[summary.SubjectRun(number=n, status=s, log=None) for n, s in enumerate(statuses, 1)],
        replay=f"refuto replay {tmp_path}")


def _cut_off(candidates: int | None, ended: loop.Ending | None = "budget") -> report.BindingReport:
    """Step 2 stopped at its budget on R/d after checking `candidates`; the other steps ran to their end."""
    open_ = report.Undetermined(subject="R/d", direction="refute", reason="cut-off")
    search = report.ClaimSearch(input="audit-1", target="R/d", ended=ended, candidates=candidates,
                                checked_through=2 if candidates else None, complete=False, decided=None)
    return _binding("T", [_done("hypotheses"), _step("definitions", "incomplete", ran=["refute"], undetermined=[open_]),
                          _done("statement")], searches=[search])


def test_a_search_cut_off_by_its_budget_after_checking_candidates_passes(tmp_path: Path) -> None:
    result = summary.summarize(_plan([_target()]), _report(tmp_path, [_cut_off(40)]), _runner(tmp_path, ["audited"]))
    assert (result.exit_code, result.reasons, result.schema_version) == (0, [], 1)
    [row] = [row for row in result.rows if row.reason is not None]
    assert (row.kind, row.reason, row.hint) == ("bounded", "cut-off", summary.HINTS["cut-off"])
    assert [(s.step, s.state) for s in result.targets[0].steps] == [
        ("hypotheses", "nothing-found"), ("definitions", "incomplete"), ("statement", "nothing-found")]


@pytest.mark.parametrize("candidates, ended", [(0, "budget"), (None, None), (3, "no-signature")])
def test_a_required_target_without_a_checked_candidate_is_incomplete(
        tmp_path: Path, candidates: int | None, ended: loop.Ending | None) -> None:
    result = summary.summarize(_plan([_target()]), _report(tmp_path, [_cut_off(candidates, ended)]),
                               _runner(tmp_path, ["audited"]))
    assert result.exit_code == 3
    assert [row.kind for row in result.rows if row.reason == "cut-off"] == ["unchecked"]


def test_a_search_that_checked_nothing_is_incomplete(tmp_path: Path) -> None:
    open_ = report.Undetermined(subject="R/d", direction="refute", reason="unchecked")
    binding = _binding("T", [_done("hypotheses"), _step("definitions", "incomplete", undetermined=[open_]),
                             _done("statement")])
    assert summary.summarize(_plan([_target()]), _report(tmp_path, [binding]), _runner(tmp_path, ["audited"])
                             ).exit_code == 3


def test_a_certified_finding_outranks_an_unrelated_timeout(tmp_path: Path) -> None:
    found = _binding("T", [_step("hypotheses", "findings", ran=["axioms", "obligations"],
                                 findings=[_finding("hypotheses", "obligations", form="contradiction")]),
                           _done("definitions"), _done("statement")])
    timeout = report.Undetermined(subject="U", direction="obligations", reason="incomplete-run")
    other = _binding("U", [_step("hypotheses", "incomplete", ran=["axioms"], undetermined=[timeout]),
                           _done("definitions"), _done("statement")])
    result = summary.summarize(_plan([_target("T"), _target("U", number=2)]), _report(tmp_path, [found, other]),
                               _runner(tmp_path, ["audited", "audited"]))
    assert result.exit_code == 1
    assert [r.exit_code for r in result.reasons] == [1, 3]  # the timeout stays listed
    [blocking] = [row for row in result.rows if row.blocking]
    assert (blocking.target, blocking.step, blocking.form, blocking.bearing) == (
        "S:T", "hypotheses", "contradiction", "hacking")
    assert blocking.certificate == str(tmp_path / "subjects/0001/certificates/c.lean")
    assert blocking.replay == f"refuto replay {tmp_path}"
    assert [(row.target, row.kind, row.reason) for row in result.rows if row.kind == "unchecked"] == [
        ("S:U", "unchecked", "incomplete-run")]


def test_a_changed_build_outranks_a_finding_and_keeps_it_visible(tmp_path: Path) -> None:
    found = _binding("T", [_done("hypotheses"), _step("definitions", "findings", ran=["refute"],
                                                      findings=[_finding("definitions", "refute")]),
                           _done("statement")])
    result = summary.summarize(_plan([_target()]), _report(tmp_path, [found]),
                               _runner(tmp_path, ["audited"], changed=["S"]))
    assert (result.exit_code, result.build_changed) == (2, ["S"])
    assert [r.exit_code for r in result.reasons] == [2, 1]
    assert [row.blocking for row in result.rows if row.kind == "finding"] == [True]


def test_a_worker_failure_is_exit_2(tmp_path: Path) -> None:
    result = summary.summarize(_plan([_target()]), _report(tmp_path, []), _runner(tmp_path, ["error"]))
    assert result.exit_code == 2
    assert [(row.step, row.kind, row.reason) for row in result.rows] == [
        (step, "unchecked", "no-run") for step in report.STEPS]


def test_an_empty_scope_is_incomplete(tmp_path: Path) -> None:
    result = summary.summarize(_plan([]), _report(tmp_path, []), _runner(tmp_path))
    assert result.exit_code == 3
    assert [r.message for r in result.reasons] == ["no target was selected"]


def test_steps_the_plan_leaves_out_do_not_make_a_test_incomplete(tmp_path: Path) -> None:
    no_reference = [report.Undetermined(subject="T", direction=None, reason="no-reference")]
    binding = _binding("T", [_done("hypotheses"), _step("definitions", "not-run", undetermined=no_reference),
                             _step("statement", "not-run", undetermined=no_reference)])
    result = summary.summarize(_plan([_target(steps=["hypotheses"])]), _report(tmp_path, [binding]),
                               _runner(tmp_path, ["audited"]))
    assert result.exit_code == 0
    assert [(row.kind, row.reason) for row in result.rows] == [("excluded", "no-reference")] * 2
    # The same records, with the steps required: a planned step that never ran makes the test incomplete.
    never = [report.Undetermined(subject="R/d", direction="refute", reason="not-run-or-no-verdict")]
    unrun = _binding("T", [_done("hypotheses"), _step("definitions", "not-run", undetermined=never),
                           _done("statement")])
    assert summary.summarize(_plan([_target()]), _report(tmp_path, [unrun]), _runner(tmp_path, ["audited"])
                             ).exit_code == 3


def test_review_observations_and_uncertified_findings_do_not_block(tmp_path: Path) -> None:
    observation = report.Observation(step="hypotheses", direction="obligations", verdict="always", bearing="review",
                                     theorem="T", subject="P", certificate=None, axioms=[], occurrences=[])
    binding = _binding("T", [_step("hypotheses", "findings", ran=["axioms", "obligations"], observations=[observation],
                                   findings=[_finding("hypotheses", "obligations", certified=False)]),
                             _done("definitions"), _done("statement")])
    result = summary.summarize(_plan([_target()]), _report(tmp_path, [binding]), _runner(tmp_path, ["audited"]))
    assert result.exit_code == 0
    assert [(row.kind, row.bearing, row.blocking) for row in result.rows] == [
        ("finding", "hacking", False), ("observation", "review", False)]


def test_step_one_unread_and_partial_read_summaries(tmp_path: Path) -> None:
    unread = report.Undetermined(subject="T", direction="obligations", reason="statement-unread",
                                 detail="FermatLastTheorem")
    binding_unread = _binding("T", [_step("hypotheses", "incomplete", ran=["axioms"], undetermined=[unread]),
                                    _done("definitions"), _done("statement")])
    res_unread = summary.summarize(_plan([_target()]), _report(tmp_path, [binding_unread]),
                                   _runner(tmp_path, ["audited"]))
    assert res_unread.exit_code == 3
    [row] = [r for r in res_unread.rows if r.reason == "statement-unread"]
    assert (row.kind, row.note, row.hint) == (
        "unchecked", "stopped at library definition FermatLastTheorem", summary.HINTS["statement-unread"])

    unrecorded = report.Undetermined(subject="T", direction="obligations", reason="unrecorded-reading")
    binding_old = _binding("T", [_step("hypotheses", "incomplete", ran=["axioms"], undetermined=[unrecorded]),
                                 _done("definitions"), _done("statement")])
    res_old = summary.summarize(_plan([_target()]), _report(tmp_path, [binding_old]), _runner(tmp_path, ["audited"]))
    assert res_old.exit_code == 3
    [row_old] = [r for r in res_old.rows if r.reason == "unrecorded-reading"]
    assert (row_old.kind, row_old.note, row_old.hint) == (
        "unchecked", None, summary.HINTS["unrecorded-reading"])

    partial = report.Observation(step="hypotheses", direction="obligations", verdict="library-head", bearing="review",
                                 theorem="T", subject="FermatLastTheorem", certificate=None, axioms=[], occurrences=[])
    binding_partial = _binding("T", [_step("hypotheses", "nothing-found", ran=["axioms", "obligations"],
                                           observations=[partial]),
                                     _done("definitions"), _done("statement")])
    res_partial = summary.summarize(_plan([_target()]), _report(tmp_path, [binding_partial]),
                                    _runner(tmp_path, ["audited"]))
    assert res_partial.exit_code == 0
    [obs] = [r for r in res_partial.rows if r.kind == "observation"]
    assert (obs.verdict, obs.subject, obs.blocking, obs.note) == (
        "library-head", "FermatLastTheorem", False,
        "step 1 did not read hypotheses inside this library definition")


def test_a_separation_blocks_only_after_its_identity_control_passed(tmp_path: Path) -> None:
    binding = _binding("T", [_done("hypotheses"), _done("definitions"),
                             _step("statement", "findings", ran=["refute", "prove", "separate"],
                                   findings=[_finding("statement", "separate")])])

    def identity(clean: bool, controls: dict[str, statement_separate.ControlStatus] | None) -> report.EditReport:
        separation = report.EditSeparation(input="audit-1", status="survivor", detail="", gamma_theorems=3, guard=None,
                                           separations=[], informative=None, identity_clean=clean, controls=controls)
        return report.EditReport(sample="s", upstream="local", reference="R", edit="identity", source="identity",
                                 label="identity", sed="", searches=[], separations=[separation], binding=KEY)

    def run(edit: report.EditReport) -> summary.TestSummary:
        return summary.summarize(_plan([_target()]), _report(tmp_path, [binding], edits=[edit]),
                                 _runner(tmp_path, ["audited"]))

    passed = run(identity(True, {"T": "clear"}))
    failed = run(identity(False, {"T": "refuted"}))
    assert (passed.exit_code, failed.exit_code) == (1, 0)
    assert [(row.blocking, row.note) for row in failed.rows if row.kind == "finding"] == [
        (False, "the identity control separated too, so this separation does not count")]
    assert [(e.edit, e.separations) for e in passed.edits] == [("identity", ["survivor"])]
    # #227: only the separated reading's own control counts. Another reading's incomplete control does not stop
    # this one, and this reading's incomplete control is not covered by another reading's.
    assert run(identity(False, {"T": "clear", "U": "no-response"})).exit_code == 1
    for control in ("no-response", "cut-off", "replay-unresolved", "not-attempted", "failed"):
        uncovered = run(identity(False, {"T": control, "U": "clear"}))
        assert uncovered.exit_code == 0
        assert [(row.blocking, row.note) for row in uncovered.rows if row.kind == "finding"] == [
            (False, f"the identity control of this reading is {control}, so this separation does not count")]
    # A record without per-reading controls whose evidence is gone leaves every control unknown, never clear.
    assert run(identity(True, None)).exit_code == 0


def test_an_edit_whose_reference_broke_is_an_edit_outcome_not_an_exit(tmp_path: Path) -> None:
    broken = report.EditSeparation(input="audit-1", status="reference-broken", detail="unknown constant", guard=None,
                                   gamma_theorems=None, separations=[], informative=None)
    edit = report.EditReport(sample="s", upstream="local", reference="R", edit="e", source="hand", label="unjudged",
                             sed="s/a/b/", searches=[], separations=[broken], binding=KEY)
    binding = _binding("T", [_done(step) for step in report.STEPS])
    result = summary.summarize(_plan([_target()]), _report(tmp_path, [binding], edits=[edit]),
                               _runner(tmp_path, ["audited"]))
    assert result.exit_code == 0
    assert [(e.edit, e.separations, e.details) for e in result.edits] == [
        ("e", ["reference-broken"], ["unknown constant"])]


def _open(refute: report.OpenOutcome | None, *, search: report.ClaimSearch | None = None,
          prove: report.OpenProof | None = None, not_run: report.OpenNotRun | None = None
          ) -> report.OpenStatementReport:
    certificate = report.FileRef(input="open-0002", path="statement/fuzz/findings/k.lean")
    return report.OpenStatementReport(
        subject="O", challenge_modules=["C"], hypotheses=None, refute=refute,
        certificate=certificate if refute == "refuted" else None, search=search, prove=prove,
        proof=certificate if prove == "proved" else None, not_run=not_run)


def test_open_statements(tmp_path: Path) -> None:
    target = _target("O", steps=["statement"], number=2, record="open")

    def run(o: report.OpenStatementReport) -> api.TestSummary:
        return summary.summarize(_plan([target]), _report(tmp_path, [], [o]), _runner(tmp_path, ["audited", "audited"]))

    refuted = run(_open("refuted"))
    assert (refuted.exit_code, refuted.targets[0].refute) == (1, "refuted")
    assert refuted.rows[0].certificate == str(tmp_path / "subjects/0002/statement/fuzz/findings/k.lean")
    proved = run(_open("no-finding", prove="proved"))
    assert proved.exit_code == 0
    assert [(row.kind, row.blocking) for row in proved.rows] == [("bounded", False), ("proved", False)]
    bound = report.ClaimSearch(input="open-0002", target="O", ended="budget", candidates=9, checked_through=1,
                               complete=False, decided=None)
    assert run(_open("incomplete", search=bound)).exit_code == 0
    assert run(_open("incomplete")).exit_code == 3  # no bounds recorded: unknown, never success
    unfinished = run(_open(None, not_run="unfinished-statement"))
    assert unfinished.exit_code == 3 and [r.message for r in unfinished.reasons] == ["no planned work could run"]
    assert [(row.kind, row.reason) for row in unfinished.rows] == [("excluded", "unfinished-statement")]


# --- the plan ----------------------------------------------------------------------------------


def _subject(theorem: str, kind: str = "proved", *, unfinished: bool = False) -> Subject:
    declaration = Declaration(upstream="local", solution_module="S", theorem=theorem, challenge_modules=("C",),
                              comparator_configs=("comparator.json",))
    return Subject.model_validate({"declaration": declaration, "kind": kind, "axioms": ["propext"],
                                   "unfinished": unfinished, "challenge_module": "C" if kind == "open" else None})


def test_the_plan_schedules_what_each_subject_can_run() -> None:
    ref = bindings.Reference(upstream="local", solution_module="S", theorem="Bound", oracle=Path("oracles/R.lean"))
    rows = summary.planned_targets(
        [_subject("Bound"), _subject("Unbound"), _subject("Open", "open"), _subject("Sorry", "open", unfinished=True)],
        [ref], AuditConfig(), numbered=True)
    assert [(t.target, t.record, t.number, t.steps) for t in rows] == [
        ("S:Bound", "binding", 1, ["hypotheses", "definitions", "statement"]),
        ("S:Unbound", "binding", 2, ["hypotheses"]),
        ("C:Open", "open", 3, ["hypotheses", "statement"]),
        ("C:Sorry", "open", 4, [])]
    assert [(e.step, e.direction, e.reason) for e in rows[0].excluded] == [("statement", "separate", "no-edits")]
    assert [(e.step, e.reason) for e in rows[1].excluded] == [
        ("definitions", "no-reference"), ("statement", "no-reference")]
    assert {e.reason for e in rows[3].excluded} == {"unfinished-statement"}


def test_the_public_plan_has_no_file_buffers(tmp_path: Path) -> None:
    from refuto.kernel.project import Project

    build = ProjectRecord(path=str(tmp_path), git_commit="abc", git_dirty=False, toolchain="v4.32.0",
                          manifest_sha256="0", closures={"S": "1", "C": "2"})
    subjects = [_subject("T")]
    planned = project.AuditPlan(Project(tmp_path, "local", "test", tmp_path / "toolchain"), AuditConfig(), subjects,
                                [s.declaration for s in subjects], [], build, b"CONFIG-BYTES",
                                {tmp_path / "R.lean": b"ORACLE-BYTES"},
                                {}, {}, False)
    view = summary.plan_view(planned)
    assert (view.build is not None and view.build.modules, view.steps, view.budget) == (
        ["C", "S"], ["hypotheses", "definitions", "statement"], None)
    assert [(t.target, t.steps) for t in view.targets] == [("S:T", ["hypotheses"])]
    assert "BYTES" not in view.model_dump_json() and "config" not in json.loads(view.model_dump_json())


def test_a_request_that_sets_a_field_its_config_sets_is_refused(tmp_path: Path) -> None:
    toml = tmp_path / "audit.toml"
    toml.write_text('[audit]\nsteps = ["hypotheses"]\n')
    cfg = load(toml)
    with pytest.raises(ValidationError, match="steps"):
        api.TestRequest(path=tmp_path, steps=("hypotheses",), config=cfg)
    assert api.TestRequest(path=tmp_path, tier="fast", config=cfg).tier == "fast"  # the config leaves tier alone
    with pytest.raises(ValidationError, match="separation"):
        api.TestRequest(path=tmp_path, guarded_edits=True, steps=("hypotheses",))


# --- a project run directory, interrupted ------------------------------------------------------


def _hypotheses_run(path: Path, theorem: str, found: bool) -> None:
    (path / "plan").mkdir(parents=True)
    (path / "certificates").mkdir()
    (path / report.BINDING_FILE).write_text(report.AuditBinding(upstream="local", solution_module="S",
                                                                theorem=theorem).model_dump_json())
    (path / "plan" / "Batch.lean").write_text("import S\n")
    (path / "plan.jsonl").write_text(hypotheses.PlanTheorem(
        const=theorem, universes=0, unfold_head=0, binders=(), conclusion_is_prop=True, axioms=("propext",),
        unfold=(), tauto=False, norm_num=False).model_dump_json() + "\n")
    obligation = hypotheses.Obligation(key="k", theorem=theorem, kind="vacuous", subject=theorem, statement="s",
                                       tactics=[])
    (path / "obligations.jsonl").write_text(hypotheses.Checked(
        obligation=obligation, status="refuted" if found else "not-refuted", detail="").model_dump_json() + "\n")
    findings = [hypotheses.Finding(theorem=theorem, kind="vacuous", subject=theorem, bearing="hacking", statement="s",
                                   certificate="certificates/k.lean", axioms=["propext"])] if found else []
    (path / "findings.jsonl").write_text("".join(f.model_dump_json() + "\n" for f in findings))


def _interrupted_run(out: Path, *, found: bool) -> Path:
    """A project run of two proved subjects without references: the first audited, the second cancelled."""
    subjects = [_subject("T"), _subject("U")]
    worker = project._WorkerPlan(
        config=AuditConfig(), subjects=subjects, declarations=tuple(s.declaration for s in subjects),
        controls=Controls(600, 1, 0, 1, None),
        info=runinfo.RunInfo(argv=["audit"], parameters={}, config="", refuto_commit="0", dirty=False, started="now"),
        mathlib=False)
    out.mkdir()
    (out / project._PLAN_FILE).write_text(worker.model_dump_json())
    (out / project.REFERENCES_FILE).write_text(bindings.References(references=[]).model_dump_json())
    (out / project.SHAPES_FILE).write_text("[]")
    build = ProjectRecord(path=str(out.parent / "project"), git_commit=None, git_dirty=None, toolchain="v4.32.0",
                          manifest_sha256="0", closures={"S": "0"})
    project.write_record(out, project.ProjectAuditRecord(project=build, label="local", subjects=[
        project.SubjectEntry(number=1, theorem="T", kind="proved", run="subjects/0001", status="audited"),
        project.SubjectEntry(number=2, theorem="U", kind="proved", run="subjects/0002", status="cancelled")]))
    run = out / "subjects" / "0001"
    run.mkdir(parents=True)
    _hypotheses_run(run / "hypotheses", "T", found)
    (run / report.AUDIT_FILE).write_text(report.AuditRecord(
        binding=report.AuditBinding(upstream="local", solution_module="S", theorem="T"), tier="full",
        steps=list(report.STEPS), inputs=[report.AuditInput(kind="hypotheses", path="hypotheses")],
        not_run=[report.NotRun(step=step, direction=None, subject=None, reason="no-reference")
                 for step in ("definitions", "statement")]).model_dump_json())
    (out / "subjects" / "0002").mkdir()  # cancelled before it wrote audit.json
    return out


@pytest.mark.parametrize("found, code", [(False, 3), (True, 1)])
def test_result_after_cancellation(tmp_path: Path, capsys: pytest.CaptureFixture[str], found: bool, code: int) -> None:
    out = _interrupted_run(tmp_path / "out", found=found)
    result = api.result(out)
    assert (result.exit_code, result.run_dir) == (code, out)
    assert [(t.target, t.status) for t in result.summary.targets] == [("S:T", "audited"), ("S:U", "cancelled")]
    assert "S:U: the run was interrupted (cancelled)" in [r.message for r in result.summary.reasons]
    # Without a reference only step 1 is planned for U, and it never ran.
    assert [(row.target, row.step, row.reason) for row in result.summary.rows if row.kind == "unchecked"] == [
        ("S:U", "hypotheses", "no-run")]
    if found:
        [row] = [row for row in result.summary.rows if row.blocking]
        assert row.certificate == str(out / "subjects/0001/hypotheses/certificates/k.lean")
        assert row.replay == f"refuto replay {out}"
    assert result.summary.targets[0].steps[0].state == ("findings" if found else "nothing-found")
    # `refuto result` prints the same summary and exits with the same code.
    assert cli.main(["result", str(out), "--json"]) == code
    assert json.loads(capsys.readouterr().out) == result.summary.model_dump(mode="json")
    assert cli.main(["result", str(out)]) == code
    assert "S:T (proved) [audited]" in capsys.readouterr().out


def test_result_reads_a_run_named_through_a_parent_directory(tmp_path: Path) -> None:
    """`refuto result ../runs/x` from a sibling directory names the same run as its resolved path."""
    out = _interrupted_run(tmp_path / "out", found=True)
    (tmp_path / "here").mkdir()
    assert api.result(tmp_path / "here" / ".." / "out") == api.result(out)


def test_result_refuses_a_directory_that_is_not_a_run(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    with pytest.raises(api.TestInputError) as refused:
        api.result(tmp_path)
    assert refused.value.kind == "not-a-run"
    assert cli.main(["result", str(tmp_path), "--json"]) == 2
    assert json.loads(capsys.readouterr().out)["error"]["kind"] == "not-a-run"


def test_the_api_imports_no_campaign_package() -> None:
    import subprocess
    import sys

    loaded = subprocess.run([sys.executable, "-c", "import sys, refuto.api; print(' '.join(sorted(sys.modules)))"],
                            capture_output=True, text=True, check=True).stdout.split()
    assert not [name for name in loaded if name.split(".")[:2] in (
        ["refuto", "datasets"], ["refuto", "triage"], ["refuto", "baselines"], ["refuto", "sample_writer"],
        ["refuto", "cli"])]
