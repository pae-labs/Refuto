"""`refuto test` and `refuto.api.plan`/`run`: one planner with `audit`, explicit target selection, exit codes."""
import json
import shutil
from pathlib import Path
from types import SimpleNamespace
from typing import Any

import pytest
from pydantic import ValidationError
from typer.testing import CliRunner

from conftest import FIXTURES, STAGE0_ELAN, lake_build
from refuto import api, cli
from refuto.audit import project
from refuto.audit import plan as audit_plan
from refuto.audit.config import AuditConfig, AuditTable, SubjectsTable
from refuto.checks.subjects import SubjectError, TargetError, discover, same_name, split_target
from refuto.kernel.project import Project, ProjectRecord
from refuto.kernel.supplemental_build import CompileStale

FIXTURE: Path = FIXTURES / "project"


@pytest.fixture(autouse=True)
def _no_preflight(monkeypatch: pytest.MonkeyPatch) -> None:
    """tests/kernel/test_runtime.py checks the real preflight."""
    from refuto.audit import preflight

    monkeypatch.setattr(preflight, "preflight", lambda *args, **kwargs: None)


def _fixture_project() -> Project:
    return Project(FIXTURE.resolve(), "fixture", "test", FIXTURE / "toolchain")


def _found() -> list[Any]:
    return discover(FIXTURE, "fixture", ["comparator.json"], [], [])


# --- target selection ---


def test_no_target_selects_every_discovered_declaration() -> None:
    assert audit_plan.select(_fixture_project(), _found(), []) == _found()


@pytest.mark.parametrize("target", ["Fixture.Solution:Fixture.add_zero'", "Fixture.Challenge:Fixture.add_zero'",
                                    "Fixture.add_zero'"])
def test_a_target_selects_its_comparator_entry_and_leaves_out_the_others(target: str) -> None:
    [selected] = audit_plan.select(_fixture_project(), _found(), [target])
    assert selected.theorem == "Fixture.add_zero'" and selected.comparator_configs == ("comparator.json",)


def test_a_target_outside_the_comparator_is_an_explicit_declaration() -> None:
    [selected] = audit_plan.select(_fixture_project(), _found(), ["Fixture.Other:Fixture.extra"])
    assert (selected.solution_module, selected.theorem, selected.challenge_modules) == (
        "Fixture.Other", "Fixture.extra", ("Fixture.Other",))


def test_targets_keep_their_order_and_repeat_once() -> None:
    names = ["Fixture.add_zero'", "Fixture.false_claim", "Fixture.Solution:Fixture.add_zero'"]
    assert [d.theorem for d in audit_plan.select(_fixture_project(), _found(), names)] == [
        "Fixture.add_zero'", "Fixture.false_claim"]


@pytest.mark.parametrize(("target", "message"), [
    ("Fixture.missing", "unknown target"), (":Fixture.add_zero'", "invalid target"), ("Fixture.Solution:", "invalid")])
def test_an_unknown_or_malformed_target_is_refused(target: str, message: str) -> None:
    with pytest.raises(SubjectError, match=message):
        audit_plan.select(_fixture_project(), _found(), [target])


def test_a_bare_theorem_in_two_modules_is_ambiguous() -> None:
    found = [*_found(), *discover(FIXTURE, "fixture", [], ["Fixture.Other:Fixture.add_zero'"], [])]
    with pytest.raises(SubjectError, match="ambiguous target"):
        audit_plan.select(_fixture_project(), found, ["Fixture.add_zero'"])


@pytest.mark.parametrize(("target", "split"), [
    ("Foo.«a:b»", (None, "Foo.«a:b»")),
    ("M:Foo.«a:b»", ("M", "Foo.«a:b»")),
    ("M.«x:y»:Foo.t", ("M.«x:y»", "Foo.t")),
    ("M:Foo:t", ("M", "Foo:t")),
    ("«:»:«:»", ("«:»", "«:»")),
])
def test_a_target_splits_at_its_first_colon_outside_quotes(target: str, split: tuple[str | None, str]) -> None:
    assert split_target(target) == split


@pytest.mark.parametrize(("first", "second", "same"), [
    ("Foo.«bar»", "Foo.bar", True), ("«Foo».«bar»", "Foo.bar", True), ("Foo.«a.b»", "Foo.a.b", False),
    ("Foo.«a:b»", "Foo.«a:b»", True), ("Foo.bar", "bar", False)])
def test_names_compare_as_lean_names(first: str, second: str, same: bool) -> None:
    assert same_name(first, second) is same


def _quoted_found() -> list[Any]:
    """The fixture's comparator entries and one explicit declaration whose theorem name holds a colon."""
    return [*_found(), *discover(FIXTURE, "fixture", [], ["Fixture.Solution:Fixture.«a:b»"], [])]


@pytest.mark.parametrize("target", ["Fixture.«a:b»", "Fixture.Solution:Fixture.«a:b»",
                                    "«Fixture».Solution:«Fixture».«a:b»"])
def test_a_quoted_theorem_with_a_colon_is_one_target(target: str) -> None:
    [selected] = audit_plan.select(_fixture_project(), _quoted_found(), [target])
    assert (selected.solution_module, selected.theorem) == ("Fixture.Solution", "Fixture.«a:b»")


def test_a_target_in_both_spellings_is_selected_once() -> None:
    names = ["Fixture.«add_zero'»", "Fixture.Solution:Fixture.add_zero'", "«Fixture».Challenge:Fixture.add_zero'"]
    [selected] = audit_plan.select(_fixture_project(), _found(), names)
    assert selected.theorem == "Fixture.add_zero'"


def test_an_explicit_target_in_both_spellings_is_selected_once() -> None:
    names = ["Fixture.Other:Fixture.extra", "Fixture.«Other»:«Fixture».extra"]
    [selected] = audit_plan.select(_fixture_project(), _found(), names)
    assert (selected.solution_module, selected.theorem) == ("Fixture.Other", "Fixture.extra")


def test_a_short_name_never_selects_a_qualified_theorem() -> None:
    with pytest.raises(SubjectError, match="unknown target add_zero'"):
        audit_plan.select(_fixture_project(), _found(), ["add_zero'"])


def test_one_theorem_name_in_two_modules_is_ambiguous_bare_and_one_target_qualified() -> None:
    found = [*_found(), *discover(FIXTURE, "fixture", [], ["Fixture.Other:Fixture.«add_zero'»"], [])]
    with pytest.raises(SubjectError, match="ambiguous target Fixture.add_zero'"):
        audit_plan.select(_fixture_project(), found, ["Fixture.add_zero'"])
    [selected] = audit_plan.select(_fixture_project(), found, ["Fixture.Other:Fixture.add_zero'"])
    assert selected.solution_module == "Fixture.Other"


def test_a_target_that_is_no_lean_name_is_refused() -> None:
    with pytest.raises(SubjectError, match="invalid target"):
        audit_plan.select(_fixture_project(), _found(), ["Fixture.«a:b"])


# --- the request as an audit config ---


def test_a_request_sets_its_fields_on_the_config_it_names(tmp_path: Path) -> None:
    recipe = tmp_path / "recipe.toml"
    base = AuditConfig(audit=AuditTable(search="mechanical"))
    request = api.TestRequest(path=tmp_path, steps=("statement", "hypotheses"), tier="fast", guarded_edits=True,
                              edits=(Path(recipe.name),), reference=Path("ref.lean"), config=base)
    cfg = api._config(request)
    assert cfg.audit.steps == ("hypotheses", "statement")  # in pipeline order
    assert (cfg.audit.tier, cfg.audit.guarded_edits) == ("fast", True)
    assert cfg.subjects.references == Path("ref.lean").absolute()
    assert [entry.sample for entry in cfg.edits] == [Path(recipe.name).absolute()]
    assert api._config(api.TestRequest(path=tmp_path)) == AuditConfig()


def test_a_field_set_by_a_flag_and_in_the_config_is_a_conflict(tmp_path: Path) -> None:
    with pytest.raises(ValueError, match="set both in the request and in its config: targets"):
        api.TestRequest(path=tmp_path, targets=("A:b",), config=AuditConfig(
            subjects=SubjectsTable.model_validate({"only": ["b"]})))


# --- the command ---


def _main(argv: list[str], capsys: pytest.CaptureFixture[str]) -> tuple[int, str, str]:
    """The exit status of `refuto ARGV...`, as the console script gives it, and what it printed."""
    try:
        code = cli.main(argv)
    except SystemExit as stop:
        code = stop.code if isinstance(stop.code, int) else 1
    printed = capsys.readouterr()
    return code, printed.out, printed.err


def _prepared(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> list[dict[str, Any]]:
    """Replace the planner; each call's config and targets are recorded."""
    calls: list[dict[str, Any]] = []

    def prepare(directory: Path, cfg: AuditConfig, *, config_bytes: bytes | None,
                selected: tuple[str, ...] = (), module: str | None = None,
                artifacts: audit_plan.Artifacts | None = None,
                compile_stale: CompileStale | None = None) -> SimpleNamespace:
        calls.append({"directory": directory, "config": cfg, "config_bytes": config_bytes, "selected": selected,
                      "module": module, "artifacts": artifacts, "compile_stale": compile_stale})
        return SimpleNamespace(
            subjects=[], references=[], config=cfg, project=SimpleNamespace(label="fixture", root=directory),
            provenance=ProjectRecord(path=str(directory), git_commit=None, git_dirty=None, toolchain="t",
                                     manifest_sha256="m", closures={}))
    monkeypatch.setattr(audit_plan, "prepare", prepare)
    return calls


def test_dry_run_prints_the_plan_and_creates_nothing(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    calls = _prepared(monkeypatch, tmp_path)
    directory = tmp_path / "project"
    directory.mkdir()
    out = tmp_path / "out"
    result = CliRunner().invoke(cli._app, [
        "test", str(directory), "--target", "M:t", "--steps", "statement,hypotheses", "--tier", "fast",
        "--run-dir", str(out), "--dry-run", "--json"])
    assert result.exit_code == 0, result.output
    plan = api.TestPlan.model_validate_json(result.stdout)
    assert (plan.steps, plan.tier, plan.search, plan.targets) == (["hypotheses", "statement"], "fast", "mechanical", [])
    assert plan.budget is not None and plan.budget.max_total_time == api.DEFAULT_SECONDS
    [call] = calls
    assert call["selected"] == ("M:t",) and call["config_bytes"] is None
    assert not out.exists()


def test_a_flag_that_conflicts_with_the_config_is_an_input_error(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str],
) -> None:
    calls = _prepared(monkeypatch, tmp_path)
    config = tmp_path / "audit.toml"
    config.write_text('[audit]\ntier = "full"\n')
    code, out, _ = _main(["test", str(tmp_path), "--config", str(config), "--tier", "fast", "--dry-run", "--json"],
                         capsys)
    assert code == 2
    error = json.loads(out)["error"]
    assert error["kind"] == "invalid-request" and "tier" in error["message"]
    assert not calls


def test_an_unknown_step_is_a_usage_error(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    code, _, err = _main(["test", str(tmp_path), "--steps", "hypotheses,proofs", "--dry-run"], capsys)
    assert code == 2 and "--steps" in err


def test_a_missing_project_is_an_input_error(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    code, out, _ = _main(["test", str(tmp_path / "missing"), "--dry-run", "--json"], capsys)
    assert code == 2 and json.loads(out)["error"]["kind"] == "invalid-project"



# --- artifact builds and module input (#243) ---


@pytest.mark.parametrize(("fields", "message"), [
    ({"import_dirs": (Path("deps"),)}, "needs a toolchain"),
    ({"toolchain": "leanprover/lean4:v4.34.1", "reference": Path("ref.lean")}, "has no sources"),
    ({"toolchain": "leanprover/lean4:v4.34.1", "guarded_edits": True}, "has no sources"),
    ({"module": "M", "targets": ("N:t",)}, "outside module M"),
    ({"module": "M", "targets": ("M.«x:y»:t",)}, "outside module M"),
])
def test_an_artifact_or_module_request_that_contradicts_itself_is_refused(
    tmp_path: Path, fields: dict[str, Any], message: str,
) -> None:
    with pytest.raises(ValueError, match=message):
        api.TestRequest(path=tmp_path, **fields)


def test_a_module_matches_its_targets_as_a_lean_name(tmp_path: Path) -> None:
    request = api.TestRequest(path=tmp_path, module="Foo.«Bar»", targets=("Foo.Bar:t", "x.«a:b»"))
    assert request.targets == ("Foo.Bar:t", "x.«a:b»")


def test_module_input_qualifies_bare_targets_and_artifacts_reach_the_planner(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    calls = _prepared(monkeypatch, tmp_path)
    deps = tmp_path / "deps"
    deps.mkdir()
    result = CliRunner().invoke(cli._app, [
        "test", str(tmp_path), "--module", "M", "--target", "t", "--target", "M:u", "--target", "M.«a:b»",
        "--toolchain", "pin",
        "--import-dir", str(deps), "--dry-run", "--json"])
    assert result.exit_code == 0, result.output
    [call] = calls
    assert call["selected"] == ("M:t", "M:u", "M:M.«a:b»") and call["module"] == "M"
    assert call["artifacts"] == audit_plan.Artifacts(toolchain="pin", import_dirs=(deps,))


# --- a project .lean file as PATH (#287) ---


def _lake(tmp_path: Path) -> Path:
    """A Lake root with a source file `Pkg/Mod.lean` and a lakefile; nothing is built."""
    lake = tmp_path / "lake"
    (lake / "Pkg").mkdir(parents=True)
    (lake / "lakefile.toml").write_text('name = "pkg"\n')
    (lake / "Pkg" / "Mod.lean").write_text("theorem t : True := trivial\n")
    return lake


def test_a_source_file_is_its_module_under_the_one_root_that_holds_it(tmp_path: Path) -> None:
    lake = _lake(tmp_path).resolve()
    file = lake / "Pkg" / "Mod.lean"
    assert api.source_module(file, [lake]) == "Pkg.Mod"
    assert api.source_module(file, [lake / "Other", lake]) == "Pkg.Mod"
    with pytest.raises(api.TestInputError, match="several source roots"):
        api.source_module(file, [lake, lake / "Pkg"])
    with pytest.raises(api.TestInputError, match="outside every source root"):
        api.source_module(file, [lake / "Other"])
    with pytest.raises(api.TestInputError, match="quoted component"):
        api.source_module(lake / "Pkg" / "2d.lean", [lake])


def test_a_source_file_plans_as_its_lake_root_with_its_module(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    lake = _lake(tmp_path)
    calls = _prepared(monkeypatch, tmp_path)
    monkeypatch.setattr(api, "_source_roots", lambda root, label: [root.resolve()])
    file = str(lake / "Pkg" / "Mod.lean")
    result = CliRunner().invoke(cli._app, ["test", file, "--target", "t", "--target", "Pkg.Mod:u", "--dry-run",
                                           "--json"])
    assert result.exit_code == 0, result.output
    api.plan(api.TestRequest(path=Path(file), module="Pkg.Mod"))
    [command, python] = calls
    assert command["directory"] == python["directory"] == lake.resolve()
    assert (command["module"], command["selected"]) == ("Pkg.Mod", ("Pkg.Mod:t", "Pkg.Mod:u"))
    assert (python["module"], python["selected"]) == ("Pkg.Mod", ())


@pytest.mark.parametrize(("flags", "kind", "message"), [
    (["--module", "Pkg.Other"], "invalid-request", "is not the module of"),
    (["--target", "Pkg.Other:t"], "invalid-request", "outside module Pkg.Mod"),
    (["--toolchain", "pin"], "invalid-request", "not an artifact build"),
])
def test_a_source_file_with_another_module_or_a_toolchain_is_refused(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str], flags: list[str], kind: str,
    message: str,
) -> None:
    lake = _lake(tmp_path)
    calls = _prepared(monkeypatch, tmp_path)
    monkeypatch.setattr(api, "_source_roots", lambda root, label: [root.resolve()])
    code, out, _ = _main(["test", str(lake / "Pkg" / "Mod.lean"), *flags, "--dry-run", "--json"], capsys)
    error = json.loads(out)["error"]
    assert code == 2 and error["kind"] == kind and message in error["message"]
    assert not calls


def test_a_file_outside_a_lake_project_or_not_lean_is_an_input_error(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str],
) -> None:
    calls = _prepared(monkeypatch, tmp_path)
    loose = tmp_path / "loose"
    loose.mkdir()
    (loose / "A.lean").write_text("theorem t : True := trivial\n")
    (_lake(tmp_path) / "README.md").write_text("not Lean\n")
    for path, message in ((loose / "A.lean", "not inside a Lake project"),
                          (tmp_path / "lake" / "README.md", "not a .lean file")):
        code, out, _ = _main(["test", str(path), "--dry-run", "--json"], capsys)
        error = json.loads(out)["error"]
        assert code == 2 and error["kind"] == "invalid-project" and message in error["message"]
    assert not calls


def test_without_sources_a_proved_target_runs_step_1_only() -> None:
    from refuto.audit.summary import planned_targets
    from refuto.checks.subjects import Subject

    [declaration] = discover(FIXTURE, "fixture", [], ["Fixture:Fixture.add_zero'"], [])
    subjects = [Subject(declaration=declaration, kind="proved", axioms=())]
    for sources, reason in ((True, "no-reference"), (False, "no-source")):
        [target] = planned_targets(subjects, [], AuditConfig(), numbered=True, sources=sources)
        assert target.steps == ["hypotheses"]
        assert {(e.step, e.reason) for e in target.excluded} == {("definitions", reason), ("statement", reason)}


def test_a_lake_record_keeps_its_format_and_an_artifact_record_has_no_manifest() -> None:
    lake = ProjectRecord(path="/p", git_commit=None, git_dirty=None, toolchain="t", manifest_sha256="m", closures={})
    assert list(json.loads(lake.model_dump_json())) == [
        "path", "git_commit", "git_dirty", "toolchain", "manifest_sha256", "closures"]
    built = ProjectRecord(path="/a", git_commit=None, git_dirty=None, toolchain="t", closures={},
                          import_dirs=["/a", "/b"])
    assert "manifest_sha256" not in json.loads(built.model_dump_json())
    assert ProjectRecord.model_validate_json(built.model_dump_json()) == built

# --- the retained theory (#235): one setting for test, audit, TOML and Python ---


def test_a_request_sets_the_theory_and_the_config_default_is_module(tmp_path: Path) -> None:
    assert api._config(api.TestRequest(path=tmp_path)).audit.theory == "module"
    assert api._config(api.TestRequest(path=tmp_path, theory="main")).audit.theory == "main"
    configured = AuditConfig(audit=AuditTable(theory="interface"))
    assert api._config(api.TestRequest(path=tmp_path, config=configured)).audit.theory == "interface"
    with pytest.raises(ValueError, match="set both in the request and in its config: theory"):
        api.TestRequest(path=tmp_path, theory="main", config=configured)


@pytest.mark.parametrize("theory", ["main", "interface", "module"])
def test_test_and_audit_take_the_same_theory(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str], theory: str,
) -> None:
    calls = _prepared(monkeypatch, tmp_path)
    directory = tmp_path / "project"
    directory.mkdir()
    config = tmp_path / "audit.toml"
    config.write_text(f'[audit]\ntheory = "{theory}"\n')
    empty = tmp_path / "empty.toml"
    empty.write_text("")
    runs = [["test", str(directory), "--theory", theory], ["test", str(directory), "--config", str(config)],
            ["audit", str(directory), "--config", str(empty), "--theory", theory, "--run-dir", str(tmp_path / "a")],
            ["audit", str(directory), "--config", str(config), "--run-dir", str(tmp_path / "a")]]
    for argv in runs:
        code, out, err = _main([*argv, "--dry-run", *(["--json"] if argv[0] == "test" else [])], capsys)
        assert code == 0, err
        assert json.loads(out)["theory"] == theory
    assert [call["config"].audit.theory for call in calls] == [theory] * len(runs)


def test_a_theory_set_twice_or_unknown_is_refused(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str],
) -> None:
    calls = _prepared(monkeypatch, tmp_path)
    directory = tmp_path / "project"
    directory.mkdir()
    config = tmp_path / "audit.toml"
    config.write_text('[audit]\ntheory = "module"\n')
    code, out, _ = _main(["test", str(directory), "--config", str(config), "--theory", "main", "--dry-run", "--json"],
                         capsys)
    assert code == 2 and "theory" in json.loads(out)["error"]["message"]
    audit = ["audit", str(directory), "--config", str(config), "--run-dir", str(tmp_path / "out")]
    code, _, err = _main([*audit, "--theory", "main", "--dry-run"], capsys)
    assert code == 2 and "both set" in err
    for command in (["test", str(directory)], audit):
        code, _, err = _main([*command, "--theory", "file", "--dry-run"], capsys)
        assert code == 2 and "--theory" in err
    assert not calls


def test_a_planning_failure_is_an_input_error_with_a_hint(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str],
) -> None:
    def prepare(*_: object, **__: object) -> None:
        raise SubjectError("unknown target X")
    monkeypatch.setattr(audit_plan, "prepare", prepare)
    code, _, err = _main(["test", str(tmp_path), "--target", "X", "--dry-run"], capsys)
    assert code == 2
    assert "unknown target X" in err and "hint:" in err


@pytest.mark.parametrize(("error", "hint"), [
    (TargetError("no declaration main in module M", "give the full name"), "give the full name"),
    (SubjectError("an unclassified subject"), "build the project (`lake build`) and check the targets and inputs"),
])
def test_a_target_error_carries_the_hint_that_names_its_fix(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str], error: SubjectError,
    hint: str,
) -> None:
    def prepare(*_: object, **__: object) -> None:
        raise error
    monkeypatch.setattr(audit_plan, "prepare", prepare)
    code, out, _ = _main(["test", str(tmp_path), "--target", "M:main", "--dry-run", "--json"], capsys)
    assert code == 2 and json.loads(out) == {"error": {"kind": "invalid-project", "message": str(error),
                                                       "hint": hint}}


@pytest.mark.parametrize(("target", "hint"), [
    ("Fixture.missing", "give it as Module:Theorem"),
    ("Fixture.Solution:", "full Lean name"),
])
def test_an_unknown_or_malformed_target_hints_at_its_full_name(target: str, hint: str) -> None:
    with pytest.raises(TargetError) as raised:
        audit_plan.select(_fixture_project(), _found(), [target])
    assert hint in raised.value.hint


def test_an_ambiguous_target_hints_at_a_module() -> None:
    found = [*_found(), *discover(FIXTURE, "fixture", [], ["Fixture.Other:Fixture.add_zero'"], [])]
    with pytest.raises(TargetError) as raised:
        audit_plan.select(_fixture_project(), found, ["Fixture.add_zero'"])
    assert "Module:Theorem" in raised.value.hint


def test_an_invalid_request_reports_the_validators_sentence(
    tmp_path: Path, capsys: pytest.CaptureFixture[str],
) -> None:
    reference = tmp_path / "R.lean"
    reference.touch()
    code, out, err = _main(["test", str(tmp_path), "--toolchain", "pin", "--target", "M:T", "--reference",
                            str(reference), "--dry-run", "--json"], capsys)
    assert code == 2 and not err
    assert json.loads(out)["error"] == {
        "kind": "invalid-request", "message": "an artifact build has no sources: a reference and edits need a Lake "
                                              "project", "hint": "fix the flags or the config"}


def test_a_field_error_names_the_field() -> None:
    with pytest.raises(ValidationError) as raised:
        api.TestRequest(path=Path("p"), jobs=0)
    assert api.validation_message(raised.value) == "jobs: Input should be greater than or equal to 1"


@pytest.mark.parametrize("argv", [["--theory", "bogus"], ["--steps", "nosuch"], ["--no-such-flag"]])
def test_with_json_a_usage_error_is_one_json_document(
    tmp_path: Path, capsys: pytest.CaptureFixture[str], argv: list[str],
) -> None:
    code, out, _ = _main(["test", str(tmp_path), *argv, "--dry-run", "--json"], capsys)
    error = json.loads(out)["error"]
    assert code == 2 and error["kind"] == "invalid-request" and error["hint"] == "see `refuto test --help`"
    code, out, err = _main(["test", str(tmp_path), *argv, "--dry-run"], capsys)
    assert code == 2 and not out and "Usage:" in err


@pytest.mark.parametrize("where", ["exists", "inside"])
def test_a_dry_run_refuses_a_run_directory_the_run_would_refuse(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str], where: str,
) -> None:
    _prepared(monkeypatch, tmp_path)
    directory = tmp_path / "project"
    directory.mkdir()
    out = tmp_path / "out" if where == "exists" else directory / "out"
    if where == "exists":
        out.mkdir()
    code, printed, _ = _main(["test", str(directory), "--run-dir", str(out), "--dry-run", "--json"], capsys)
    error = json.loads(printed)["error"]
    assert code == 2 and error["kind"] == "invalid-request" and "fresh --run-dir" in error["hint"]


def test_a_run_passes_the_request_and_no_toml_to_the_supervisor(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str],
) -> None:
    _prepared(monkeypatch, tmp_path)
    directory = tmp_path / "project"
    directory.mkdir()
    out = tmp_path / "out"
    seen: dict[str, Any] = {}

    def run(directory: Path, config: Path | None, out: Path, controls: Any, **kwargs: Any) -> int:
        seen.update(config=config, out=out, seconds=controls.seconds, **kwargs)
        return 0
    monkeypatch.setattr(project, "run", run)
    summary = SimpleNamespace(model_dump_json=lambda **_: '{"summary": true}')
    monkeypatch.setattr(api, "result", lambda out: api.TestResult.model_construct(
        exit_code=1, run_dir=out, summary=summary))
    code, printed, err = _main(["test", str(directory), "-t", "2m", "--run-dir", str(out), "--json"], capsys)
    assert code == 1, err
    assert json.loads(printed) == {"summary": True}
    assert err.splitlines()[0] == f"run: {out.resolve()}"
    assert seen["config"] is None and seen["seconds"] == 120 and seen["out"] == out.resolve()
    request = api.TestRequest.model_validate_json(seen["request"])
    assert request.path == directory and request.max_total_time == 120
    assert seen["info"].parameters["cmd"] == "test" and seen["info"].argv[0] == "test"


def test_an_interrupted_run_prints_what_it_recorded(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str],
) -> None:
    out = tmp_path / "out"

    def run(request: api.TestRequest, **_: object) -> api.TestResult:
        raise api.Cancelled(out)
    monkeypatch.setattr(api, "run", run)
    summary = SimpleNamespace(model_dump_json=lambda **_: "{}")
    monkeypatch.setattr(api, "result", lambda out: api.TestResult.model_construct(
        exit_code=3, run_dir=out, summary=summary))
    code, _, err = _main(["test", str(tmp_path), "--json"], capsys)
    assert code == 3 and "was cancelled" in err


def test_the_default_run_directory_is_under_the_work_path(tmp_path: Path) -> None:
    out = api.default_run_dir(tmp_path, "fixture")
    assert out.parent == tmp_path / "runs" and out.name.startswith("fixture-")


# --- the fixture project, in Lean ---


def _reference_project(tmp_path: Path) -> tuple[Path, Path]:
    """The fixture with the core-only stubs its prove jobs import, built, and a `.lean` reference of add_zero'."""
    directory = tmp_path / "project"
    shutil.copytree(FIXTURE, directory)
    (directory / "lakefile.toml").write_text(
        'name = "fixture"\n\n[[lean_lib]]\nname = "Fixture"\n\n[[lean_lib]]\nname = "Mathlib"\n\n'
        '[[lean_lib]]\nname = "Aesop"\n')
    (directory / "Mathlib" / "Tactic").mkdir(parents=True)
    (directory / "Mathlib" / "Tactic" / "Tauto.lean").write_text("-- stub for core-only test\n")
    (directory / "Aesop.lean").write_text("-- stub for core-only test\n")
    lake_build(directory, "Mathlib.Tactic.Tauto", "Aesop")
    oracle = tmp_path / "AddRef.lean"
    oracle.write_text("import Fixture.Challenge\nnamespace Refuto.Fuzz.Oracle.AddRef\n"
                      "theorem add_zero_contract : (type_of% @Fixture.add_zero') ↔ (∀ n : Nat, n + 0 = n) := sorry\n"
                      "end Refuto.Fuzz.Oracle.AddRef\n")
    return directory, oracle


@pytest.mark.lean
def test_test_and_audit_plan_alike_and_a_test_run_is_an_audit_run(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str],
) -> None:
    monkeypatch.setenv("ELAN_HOME", str(STAGE0_ELAN))
    directory, oracle = _reference_project(tmp_path)
    target = "Fixture.Solution:Fixture.add_zero'"
    flags = ["--target", target, "--reference", str(oracle), "--tier", "fast", "--steps", "statement"]

    # The same audit, by hand in TOML: the plans agree on every target, step and direction left out.
    refs = tmp_path / "references.json"
    refs.write_text(json.dumps({"references": [
        {"upstream": "project", "solution_module": "Fixture.Solution", "theorem": "Fixture.add_zero'",
         "oracle": str(oracle)}]}))
    config = tmp_path / "audit.toml"
    config.write_text(f'[subjects]\nonly = ["Fixture.add_zero\'"]\nreferences = "{refs}"\n'
                      '[audit]\ntier = "fast"\nsteps = ["statement"]\n')
    tested = _main(["test", str(directory), *flags, "--dry-run", "--json"], capsys)
    audited = _main(["audit", str(directory), "--config", str(config), "--run-dir", str(tmp_path / "unused"),
                     "--dry-run"], capsys)
    assert tested[0] == 0 and audited[0] == 0, [*tested, *audited]
    test_plan, audit_plan = json.loads(tested[1]), json.loads(audited[1])
    for key in ("build", "tier", "steps", "search", "agents", "guarded_edits", "edits", "targets", "theory"):
        assert test_plan[key] == audit_plan[key], key
    [planned] = test_plan["targets"]
    assert planned["target"] == target and planned["steps"] == ["statement"]
    assert {(e["step"], e["direction"], e["reason"]) for e in planned["excluded"]} >= {
        ("statement", "separate", "fast-tier")}

    # A bare `test` without --target would also take false_claim from the comparator.
    everything = _main(["test", str(directory), "--dry-run", "--json"], capsys)
    assert {t["theorem"] for t in json.loads(everything[1])["targets"]} == {
        "Fixture.false_claim", "Fixture.add_zero'"}

    out = tmp_path / "out"
    code, printed, err = _main(["test", str(directory), *flags, "-t", "30s", "--run-dir", str(out), "--json"], capsys)
    summary = api.TestSummary.model_validate_json(printed)
    assert code == summary.exit_code, err
    assert (out / project.REQUEST_FILE).is_file() and not (out / project.CONFIG_FILE).exists()
    record = project.ProjectAuditRecord.model_validate_json((out / project.PROJECT_FILE).read_bytes())
    assert record.config is None and [s.theorem for s in record.subjects] == ["Fixture.add_zero'"]
    assert json.loads((out / "run-info.json").read_text())["parameters"]["max_total_time"] == 30
    proved = [row for row in summary.rows if row.kind == "proved"]
    assert [row.step for row in proved] == ["statement"]

    # The run directory is an audit run: `result` gives the same summary, and `replay` checks the proof.
    again = api.result(out)
    assert (again.exit_code, again.summary) == (summary.exit_code, summary)
    replayed = _main(["replay", str(out)], capsys)
    assert replayed[0] == 0, replayed[2]


@pytest.mark.lean
def test_api_run_matches_the_command(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str],
) -> None:
    monkeypatch.setenv("ELAN_HOME", str(STAGE0_ELAN))
    from conftest import built_fixture

    directory = built_fixture(tmp_path)
    request = api.TestRequest(path=directory, targets=("Fixture.false_claim",), tier="fast",
                              run_dir=tmp_path / "api", max_total_time=30)
    from_python = api.run(request)
    code, printed, err = _main(["test", str(directory), "--target", "Fixture.false_claim", "--tier", "fast",
                                "-t", "30s", "--run-dir", str(tmp_path / "cli"), "--json"], capsys)
    from_cli = api.TestSummary.model_validate_json(printed)
    assert code == from_python.exit_code == 1, err  # the open statement is refuted
    assert [(r.target, r.step, r.direction, r.verdict, r.blocking) for r in from_cli.rows] == [
        (r.target, r.step, r.direction, r.verdict, r.blocking) for r in from_python.summary.rows]
    assert [t.target for t in from_cli.targets] == ["Fixture.Challenge:Fixture.false_claim"]
