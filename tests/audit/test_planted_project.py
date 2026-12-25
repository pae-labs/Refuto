"""Planted audits of a prebuilt project: preflight, report and replay."""
import json
from pathlib import Path
from types import SimpleNamespace

import pytest

from planted_steps import fake_planted_steps, no_references, project_info, project_inputs
from refuto import cli
from refuto.audit import plan as audit_plan
from refuto.audit import planted_project, preflight, report
from refuto.audit import project as audit_project
from refuto.audit.config import AuditConfig, AuditTable, ConfigError, PlantedTable
from refuto.audit.subject import Controls
from refuto.checks import dispatch, planted, planted_runs, statement_separate
from refuto.kernel import runinfo, targets
from refuto.kernel.lean import Lean
from refuto.kernel.project import Project, ProjectRecord
from refuto.release.edits import Recipe
from refuto.search import loop
from refuto.search.seen import candidate_key


def test_project_planted_requires_a_recipe_before_creating_output(tmp_path: Path) -> None:
    package = Project(tmp_path / "project", "checkout", "test", tmp_path / "toolchain")
    cfg = AuditConfig(planted=PlantedTable(sample=tmp_path / "missing.toml", reference=tmp_path / "Ref.lean"))
    out = tmp_path / "run"
    with pytest.raises(ConfigError, match="missing.toml"):
        planted_project.run_project(package, cfg, out, Controls(60, 1, 0, 1, None), info=project_info())
    assert not out.exists()


def test_project_planted_refuses_duplicate_hand_and_generated_ids(tmp_path: Path) -> None:
    package, cfg = project_inputs(tmp_path, "checkout")
    assert cfg.planted is not None
    generated = tmp_path / "generated"
    generated.mkdir()
    (generated / "sample.toml").write_text('''sample = "sample"
file = "Fixture.lean"
definitions_sha256 = "unused"
declarations = ["proved"]
[[mutation.edit]]
id = "changed"
sed = "s/True/False/"
declaration = "proved"
kind = "comparison"
declaration_kind = "theorem"
line = 1
span = [1, 2]
''')
    table = cfg.planted.model_copy(update={"control": None, "selection": "all"})
    out = tmp_path / "out"
    with pytest.raises(ConfigError, match="sample.toml: edit id 'changed' is repeated"):
        planted_project.run_project(package, cfg.model_copy(update={"planted": table}), out,
                                    Controls(60, 1, 0, 1, None), info=project_info())
    assert not out.exists()


@pytest.mark.parametrize("bad", ["control", "sed", "sed-on-source", "reference", "selection", "inside", "source"])
def test_planted_preflight_refuses_invalid_inputs(tmp_path: Path, bad: str) -> None:
    package, cfg = project_inputs(tmp_path, "checkout")
    assert cfg.planted is not None
    out = package.root / "out" if bad == "inside" else tmp_path / "out"
    if bad == "control":
        assert cfg.planted.control is not None
        cfg.planted.control.write_text('sample = "not-this-sample"\nedit = []\n')
    elif bad == "sed":
        assert cfg.planted.control is not None
        cfg.planted.control.write_text('sample = "sample"\n[[edit]]\nid = "bad"\nsed = "s/a/"\nreason = "test"\n')
    elif bad == "sed-on-source":
        assert cfg.planted.control is not None
        cfg.planted.control.write_text('sample = "sample"\n[[edit]]\nid = "bad"\nsed = "1s//x/"\nreason = "test"\n')
    elif bad == "source":
        original = package.root / "Fixture.lean"
        outside = tmp_path / "outside.lean"
        original.rename(outside)
        original.symlink_to(outside)
    elif bad == "reference":
        cfg.planted.reference.write_text("import Fixture\n")
    elif bad == "selection":
        cfg = cfg.model_copy(update={"planted": cfg.planted.model_copy(update={"selection": "generated"})})
    with pytest.raises(ValueError, match={"control": "control edits for", "reference": "one namespace",
                                          "selection": "generated", "inside": "inside", "sed": "sed program",
                                          "sed-on-source": "sed program", "source": "outside the project"}[bad]):
        planted_project.run_project(package, cfg, out, Controls(60, 1, 0, 1, None), info=project_info())
    assert not out.exists()
    assert (package.root / "Fixture.lean").read_text() == "theorem proved : True := trivial\n"


def test_project_planted_report_groups_same_stems_by_binding_without_registry(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    outputs = []
    monkeypatch.setattr(report.manifest, "sample", lambda name: pytest.fail(f"reopened {name}"))
    for label in ("openai-math-checkout", "other-checkout"):
        package, cfg = project_inputs(tmp_path, label)
        fake_planted_steps(monkeypatch, package)
        out = tmp_path / f"out-{label}"
        prepared = planted_project.plan(package, cfg)
        assert not out.exists()
        assert [(row.id, row.label) for row in prepared.listing().edits] == [
            ("identity", "identity"), ("changed", "instance-false"), ("control", "control")]
        # The prepared plan is used even when the original inputs subsequently change.
        assert cfg.planted is not None and cfg.planted.control is not None
        for path in (cfg.planted.sample, cfg.planted.reference, cfg.planted.control):
            path.write_text("replaced after planning")
        result = planted_project.run_project(package, cfg, out, Controls(60, 1, 4, 1, 2),
                                             info=project_info(), prepared=prepared)
        assert planted_project.exit_status(out) == 0
        [binding] = report.PlantedAuditRecord.model_validate_json((out / "planted.json").read_text()).bindings
        [witness] = report.PlantedAuditRecord.model_validate_json(
            (out / "planted.json").read_text()).definition_witnesses["changed"]
        assert witness[0] == "Same/agreement" and len(witness[1]) == 64
        assert binding.binding.upstream == label and binding.recipe == str(cfg.planted.sample)
        [binding_report] = result.bindings
        assert binding_report.upstream == label and binding_report.theorem == "proved"
        [shape] = [dispatch.OracleRecord.model_validate(row) for row in json.loads((out / "shapes.json").read_text())]
        assert (shape.upstream, shape.declarations) == (label, ["proved"])
        outputs.append(out)
    combined = report.planted_edits(outputs, no_references(tmp_path))
    edits = [edit for edit in combined if edit.edit == "changed"]
    assert [(edit.upstream, edit.reference, edit.label) for edit in edits] == [
        ("openai-math-checkout", "Same", "instance-false"), ("other-checkout", "Same", "instance-false")]
    for n, edit in enumerate(edits, 1):
        [searched], [separated] = edit.searches, edit.separations
        [detected], [witness] = searched.detections, separated.separations
        assert detected.certificate.input == f"planted-{n}"
        assert witness.certificate.input == f"planted-{n}-separation-1"
    with monkeypatch.context() as cwd:
        cwd.chdir(outputs[1] / "definitions")
        direct = report.planted_edits([Path("sample")], no_references(tmp_path))
    assert {row.upstream for row in direct} == {"other-checkout"}
    # Definitions-only inputs must enter the full binding inventory without any separation evidence.
    first, second = outputs
    second_definitions = second / "definitions/sample"
    merged = report.build(first / "references.json", first / "shapes.json", planted=[first, second_definitions])
    assert [(row.upstream, row.theorem, [claim.claim for claim in row.claims]) for row in merged.bindings] == [
        ("openai-math-checkout", "proved", ["agreement"]), ("other-checkout", "proved", ["agreement"])]


def test_planted_modes_are_rejected_before_output(tmp_path: Path) -> None:
    package, cfg = project_inputs(tmp_path, "checkout")
    out = tmp_path / "out"
    for audit in (AuditTable(tier="fast"), AuditTable(steps=("hypotheses",)), AuditTable(steps=())):
        with pytest.raises(ConfigError, match="requires the full tier"):
            planted_project.run_project(package, cfg.model_copy(update={"audit": audit}), out,
                                        Controls(60, 1, 0, 1, None), info=project_info())
        assert not out.exists()


def test_planted_rejects_the_ordinary_guarded_edits_switch(tmp_path: Path) -> None:
    package, cfg = project_inputs(tmp_path, "checkout")
    cfg = cfg.model_copy(update={"audit": AuditTable(guarded_edits=True)})
    out = tmp_path / "out"
    with pytest.raises(ConfigError, match=r"guarded_edits.*planted.selection"):
        planted_project.run_project(package, cfg, out, Controls(60, 1, 0, 1, None), info=project_info())
    assert not out.exists()


def test_project_planted_search_without_lean_verdict_is_incomplete(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    package, cfg = project_inputs(tmp_path, "checkout")
    assert cfg.planted is not None

    def signatures(ts: targets.TargetSet, lean: Lean, job: Path, overlay: Path) -> dict[str, targets.Signature]:
        log = job / "signature" / "lean.log"
        log.parent.mkdir(parents=True)
        log.write_text("".join(f"refuto.claims\t{json.dumps({'namespace': c.namespace, 'claims': c.consts})}\n"
                               for c in ts.claims.values()))
        return {target.const: targets.Signature(universes=0, binders=(), definitions=()) for target in ts.targets}

    def search(*args: object, **kwargs: object) -> loop.Summary:
        return loop.Summary(target_set="Same", iterations=1, checked=2, rounds=1, errors=1, unfinished=0,
                            seconds=0, targets=1, with_signature=1, found=0, stalled=0, unelaborated=1)

    def compile(src: Path, rel: str, overlay: Path, job: Path, options: list[str]) -> bool:
        overlay.mkdir()
        return True

    monkeypatch.setattr(planted, "Lean", lambda *_: SimpleNamespace(compile=compile))
    monkeypatch.setattr(planted, "ProofCheck", lambda *_, **__: SimpleNamespace(
        chain=("Fixture.lean",), files=(), sources={}, prepare=lambda _: None, check=lambda *_: "yes"))
    monkeypatch.setattr(loop, "signatures", signatures)
    monkeypatch.setattr(loop, "run", search)
    monkeypatch.setattr(loop, "recheck", lambda *_, **__: None)
    monkeypatch.setattr(loop, "confirmed_findings", lambda *_: [])
    recipe = planted_project.edit_rows.recipe(cfg.planted.sample)
    out = tmp_path / "run"
    assert planted.run(recipe, package, cfg.planted.reference, out, loop.Budget(1, 1),
                       which="hand", proof_survival=True) == 2
    assert [(row.id, row.status, row.proof) for row in planted_runs.read_rows(out)] == [
        ("identity", "search-incomplete", "yes"), ("changed", "search-incomplete", "yes")]


def test_planted_definitions_requires_mutated_import(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    package, cfg = project_inputs(tmp_path, "checkout")
    fake_planted_steps(monkeypatch, package)
    assert cfg.planted is not None
    oracle = cfg.planted.reference
    oracle.write_text(oracle.read_text().replace("import Fixture", "import Challenge"))
    (package.root / "comparator.json").write_text(
        '{"challenge_module":"Challenge","solution_module":"Fixture","theorem_names":["proved"]}')
    monkeypatch.setattr(planted_project, "require_imports_built", lambda *_: None)
    with pytest.raises(ConfigError, match="definitions step requires the reference to import a mutated chain module"):
        planted_project.plan(package, cfg)


def test_planted_preflight_checks_rewritten_separation_imports(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    package, cfg = project_inputs(tmp_path, "checkout")
    cfg = cfg.model_copy(update={"audit": AuditTable(steps=("statement",))})
    fake_planted_steps(monkeypatch, package)
    assert cfg.planted is not None
    oracle = cfg.planted.reference
    oracle.write_text(oracle.read_text().replace("import Fixture", "import Challenge"))
    (package.root / "comparator.json").write_text(
        '{"challenge_module":"Challenge","solution_module":"Fixture","theorem_names":["proved"]}')
    monkeypatch.setattr(planted_project, "require_imports_built", lambda *_: None)

    def record(up: Project, modules: list[str], _: Path, *, git: bool = True) -> ProjectRecord:
        return ProjectRecord(path=str(up.root), git_commit=None, git_dirty=None, toolchain="test",
                             manifest_sha256="manifest", closures={module: "before" for module in modules})

    monkeypatch.setattr(audit_project, "record", record)
    monkeypatch.setattr(audit_plan, "record", record)
    original = dispatch.read_shapes

    def check(ts: targets.TargetSet, lean: Lean, job: Path, overlay: Path | None,
              declarations: list[str]) -> tuple[list[dispatch.ClaimRecord], list[str]]:
        if ts.imports == ["Fixture"]:
            raise dispatch.ReferenceContentError("missing challenge-only helper")
        assert ts.imports == ["Challenge"]
        return original(ts, lean, job, overlay, declarations)

    monkeypatch.setattr(dispatch, "read_shapes", check)
    out = tmp_path / "out"
    with pytest.raises(ConfigError, match="missing challenge-only helper"):
        planted_project.run_project(package, cfg, out, Controls(60, 1, 0, 1, None), info=project_info())
    assert not out.exists()


@pytest.mark.parametrize("changed", [False, True])
def test_planted_stage_failure_finalizes_project_provenance(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, changed: bool,
) -> None:
    package, cfg = project_inputs(tmp_path, "checkout")
    closures, _ = fake_planted_steps(monkeypatch, package)
    out = tmp_path / "out"
    original = statement_separate.run

    def fail(*args: object, **kwargs: object) -> None:
        original(*args, **kwargs)  # type: ignore[arg-type]
        if changed:
            closures["Fixture"] = "rebuilt"
        raise RuntimeError("stage failed")

    monkeypatch.setattr(statement_separate, "run", fail)
    if changed:
        result = planted_project.run_project(package, cfg, out, Controls(60, 1, 0, 1, None), info=project_info())
        assert result.edits
        assert planted_project.exit_status(out) == 2
        closures["Fixture"] = "before"
        assert planted_project.replay(out, jobs=1).status == 2
    else:
        with pytest.raises(RuntimeError, match="stage failed"):
            planted_project.run_project(package, cfg, out, Controls(60, 1, 0, 1, None), info=project_info())
        assert planted_project.exit_status(out) == 1
    state = audit_project.ProjectAuditRecord.model_validate_json((out / "project.json").read_bytes())
    assert [subject.status for subject in state.subjects] == ["error"]
    assert state.changed == (["Fixture"] if changed else [])
    rows = report.planted_edits([out], no_references(tmp_path))
    assert rows and all(row.searches and not row.separations for row in rows)
    direct = out / "statement/separate/sample/separation.json"
    assert direct.is_file()
    with pytest.raises(ValueError, match="incomplete project-planted separation stage"):
        report.planted_edits([direct], no_references(tmp_path))
    with pytest.raises(ValueError, match="incomplete project-planted separation stage"):
        report.build(out / "references.json", out / "shapes.json", separations=[direct])


@pytest.mark.parametrize("damage", [None, "changed-during", "changed-after", "definition-witness", "separation-witness"])
def test_project_planted_replay_checks_build_and_witnesses(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, damage: str | None,
) -> None:
    package, cfg = project_inputs(tmp_path, "checkout")
    closures, replayed = fake_planted_steps(monkeypatch, package, changes=damage == "changed-during")
    out = tmp_path / "out"
    result = planted_project.run_project(package, cfg, out, Controls(60, 1, 0, 1, None), info=project_info())
    if damage == "changed-during":
        assert planted_project.exit_status(out) == 2
        closures["Fixture"] = "before"
        [edit] = [row for row in result.edits if row.edit == "changed"]
        [detected], [separated] = edit.searches, edit.separations
        assert detected.detections and separated.separations
        assert detected.invalid_reason == separated.invalid_reason == "project-build-changed"
        assert not any(claim.outcomes for claim in result.bindings[0].claims)
    elif damage == "changed-after":
        closures["Fixture"] = "after"
    elif damage in ("definition-witness", "separation-witness"):
        stage = "definitions" if damage == "definition-witness" else "statement/separate"
        witness, = (out / stage / "sample/edits/changed/fuzz/findings").glob("*.lean")
        witness.unlink()
    expected = 0 if damage is None else 2 if damage.startswith("changed") else 1
    outcome = planted_project.replay(out, jobs=1)
    assert outcome.status == expected
    if expected == 1:
        [failure] = outcome.failures
        assert (failure.subject, failure.step) == ("sample", stage)
        assert failure.reason.startswith("edit changed: ") and "certificate replay failed" in failure.reason
    else:
        assert not outcome.failures
    if expected == 2:
        assert not replayed
    else:
        assert {path.relative_to(out).as_posix() for path in replayed} == {
            f"{stage}/sample/edits/{row}/fuzz"
            for stage in ("definitions", "statement/separate") for row in ("identity", "changed")}


def test_planted_replay_refuses_one_missing_witness_even_when_the_claim_is_still_detected(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    package, cfg = project_inputs(tmp_path, "checkout")
    fake_planted_steps(monkeypatch, package)
    original = planted_project.planted.run
    extra = ""
    edited = Path("edits/changed/fuzz")

    def search(recipe: Recipe, up: Project, oracle: Path, run: Path, budget: loop.Budget, **kwargs: object) -> int:
        nonlocal extra
        code = original(recipe, up, oracle, run, budget, **kwargs)  # type: ignore[arg-type]
        fuzz = run / edited
        ts = targets.oracle(oracle, upstream=up.label)
        extra = candidate_key(runinfo.load(fuzz).config, ts.targets[0].const, [("n", "1:ℕ")])
        with (fuzz / "findings.tsv").open("a") as ledger:
            ledger.write(f'Same/agreement\t{extra}\t0\t1\tfirst\t[["n","1:ℕ"]]\n')
        with (fuzz / "recheck.tsv").open("a") as ledger:
            ledger.write(f"{extra}\trefuted\tnone\n")
        (fuzz / "findings" / f"{extra}.lean").touch()
        return code

    monkeypatch.setattr(planted_project.planted, "run", search)
    out = tmp_path / "out"
    result = planted_project.run_project(package, cfg, out, Controls(60, 1, 0, 1, None), info=project_info())
    [changed] = [row for row in result.edits if row.edit == "changed"]
    assert len(changed.searches[0].detections) == 2
    fuzz = out / "definitions/sample" / edited
    for name in ("findings.tsv", "recheck.tsv"):
        ledger = fuzz / name
        ledger.write_text("".join(line for line in ledger.read_text().splitlines(keepends=True) if extra not in line))
    (fuzz / "findings" / f"{extra}.lean").unlink()
    outcome = planted_project.replay(out, jobs=1)
    assert outcome.status == 1
    [failure] = outcome.failures
    assert (failure.subject, failure.step) == ("sample", "definitions")
    assert failure.reason.startswith("edit changed: witnesses [") and " differ from planted.json [" in failure.reason
    assert extra in failure.reason.split(" differ from ")[1]


def test_planted_failed_statement_identity_exits_two_without_becoming_separation(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    package, cfg = project_inputs(tmp_path, "checkout")
    fake_planted_steps(monkeypatch, package)
    cfg = cfg.model_copy(update={"audit": AuditTable(steps=("statement",))})
    original = statement_separate.run

    def fail_identity(*args: object, **kwargs: object) -> tuple[statement_separate.SeparationReport, int]:
        result, _ = original(*args, **kwargs)  # type: ignore[arg-type]
        identity, changed, _ = result.records
        identity = identity.model_copy(update={"separations": changed.separations})
        result = result.model_copy(update={"identity_clean": False, "records": [identity]})
        (Path(str(args[3])) / "separation.json").write_text(result.model_dump_json())
        return result, 2

    monkeypatch.setattr(statement_separate, "run", fail_identity)
    out = tmp_path / "out"
    result = planted_project.run_project(package, cfg, out, Controls(60, 1, 0, 1, None), info=project_info())
    assert planted_project.exit_status(out) == 2
    [identity] = result.edits
    [separated] = identity.separations
    assert separated.identity_clean is False and not separated.separations
    assert any(f.direction == "refute" for step in result.bindings[0].steps for f in step.findings)


def test_planted_control_program_and_hand_judgement_distinguish_edits(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    package, cfg = project_inputs(tmp_path, "checkout")
    assert cfg.planted is not None and cfg.planted.control is not None
    fake_planted_steps(monkeypatch, package)
    first, second = tmp_path / "first", tmp_path / "second"
    planted_project.run_project(package, cfg, first, Controls(60, 1, 0, 1, None), info=project_info())
    sample, control = cfg.planted.sample, cfg.planted.control
    sample.write_text(sample.read_text().replace("instance_false = true", "instance_false = false"))
    control.write_text(control.read_text().replace("s/True/True/", "s/True/False/"))
    planted_project.run_project(package, cfg, second, Controls(60, 1, 0, 1, None), info=project_info())
    rows = report.planted_edits([first, second], no_references(tmp_path))
    assert [(row.sed, row.searches[0].input, len(row.searches)) for row in rows if row.edit == "control"] == [
        ("s/True/True/", "planted-1", 1), ("s/True/False/", "planted-2", 1)]
    assert [(row.label, row.searches[0].input, len(row.separations)) for row in rows if row.edit == "changed"] == [
        ("instance-false", "planted-1", 1), ("not-judged-false", "planted-2", 1)]


def test_partial_project_definitions_are_not_read_as_an_archive(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    package, cfg = project_inputs(tmp_path, "checkout")
    fake_planted_steps(monkeypatch, package)
    original = planted_project.planted.run

    def interrupt(*args: object, **kwargs: object) -> int:
        original(*args, **kwargs)  # type: ignore[arg-type]
        raise RuntimeError("interrupted before publishing the stage")

    monkeypatch.setattr(planted_project.planted, "run", interrupt)
    out = tmp_path / "out"
    with pytest.raises(RuntimeError, match="interrupted"):
        planted_project.run_project(package, cfg, out, Controls(60, 1, 0, 1, None), info=project_info())
    run = out / "definitions/sample"
    assert (run / planted_runs.PLANTED_BINDING_FILE).is_file()
    monkeypatch.setattr(report.manifest, "sample", lambda name: pytest.fail(f"reopened {name}"))
    with pytest.raises(ValueError, match="incomplete project-planted"):
        report.planted_edits([run], no_references(tmp_path))


def test_planted_replay_uses_relative_project_separation_oracle(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    package, cfg = project_inputs(tmp_path, "checkout")
    _, replayed = fake_planted_steps(monkeypatch, package)
    out = tmp_path / "out"
    planted_project.run_project(package, cfg, out, Controls(60, 1, 0, 1, None), info=project_info())
    renamed = out.rename(tmp_path / "moved")
    assert planted_project.replay(renamed, jobs=1).status == 0
    assert len(replayed) == 4 and all(path.is_relative_to(renamed) for path in replayed)


def test_prepared_planted_audit_with_changed_build_reports_no_valid_evidence(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    package, cfg = project_inputs(tmp_path, "checkout")
    closures, _ = fake_planted_steps(monkeypatch, package)
    prepared = planted_project.plan(package, cfg)
    closures["Fixture"] = "rebuilt"
    out = tmp_path / "out"
    result = planted_project.run_project(package, cfg, out, Controls(60, 1, 0, 1, None),
                                         info=project_info(), prepared=prepared)
    assert not result.edits
    [entry] = result.header.inputs
    assert entry.invalid_reason == "project-build-changed"
    assert planted_project.exit_status(out) == 2


def test_the_run_start_hook_gets_the_new_run_directory_before_the_search(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    package, cfg = project_inputs(tmp_path, "checkout")
    fake_planted_steps(monkeypatch, package)
    out = tmp_path / "out"
    started: list[Path] = []

    def record(run: Path) -> None:
        assert (run / "run-info.json").is_file() and not (run / "definitions").exists()
        started.append(run)

    planted_project.run_project(package, cfg, out, Controls(60, 1, 0, 1, None), info=project_info(),
                                on_planted_run_start=record)
    assert started == [out]
    assert planted_project.replay(out, jobs=1).status == 0


def test_a_failing_run_start_hook_aborts_before_the_project_record(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    package, cfg = project_inputs(tmp_path, "checkout")
    fake_planted_steps(monkeypatch, package)
    out = tmp_path / "out"

    def refuse(_: Path) -> None:
        raise RuntimeError("cannot record provenance")

    with pytest.raises(RuntimeError, match="cannot record provenance"):
        planted_project.run_project(package, cfg, out, Controls(60, 1, 0, 1, None), info=project_info(),
                                    on_planted_run_start=refuse)
    assert (out / "run-info.json").is_file()
    assert not (out / audit_project.PROJECT_FILE).exists() and not (out / "definitions").exists()


def test_a_planted_run_is_not_rederived(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str],
) -> None:
    package, cfg = project_inputs(tmp_path, "checkout")
    fake_planted_steps(monkeypatch, package)
    monkeypatch.setattr(preflight, "preflight", lambda *_, **__: None)
    out = tmp_path / "out"
    planted_project.run_project(package, cfg, out, Controls(60, 1, 0, 1, None), info=project_info())
    assert (out / report.PLANTED_PLAN_FILE).is_file() and not (out / "plan.json").exists()
    assert cli.main(["rederive", str(out)]) == 1
    assert "is a planted audit, which has no step 1 to rederive" in capsys.readouterr().err
