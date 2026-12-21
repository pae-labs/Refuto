from pathlib import Path

import pytest

from conftest import FIXTURES
from refuto.checks import definitions, dispatch, reference, research, statement_refute
from refuto.kernel import runinfo, targets
from refuto.kernel.lean import Lean, LeanResult
from refuto.kernel.project import Project
from refuto.release.published import Declaration
from refuto.search import loop

PUBLISHED = "Refuto.Fuzz.WholeFixture.published"
SHAPES: dict[str, dispatch.ClaimShape] = {
    "published": "instantiable", "wrong_reading": "whole-statement", "right_reading": "whole-statement",
    "flipped": "whole-statement", "closed_fact": "closed",
}
WHOLE: list[str] = ["wrong_reading", "right_reading", "flipped"]


def _records() -> list[dispatch.ClaimRecord]:
    no_binders = dispatch.Binders(binders=[], instantiable=False)
    return [dispatch.ClaimRecord(claim=name, shape=shape,
                                 statement_of=PUBLISHED if shape == "whole-statement" else None,
                                 signature=no_binders, reading=no_binders if shape == "whole-statement" else None)
            for name, shape in SHAPES.items()]


def _declaration(upstream: str = "openai-math") -> Declaration:
    return Declaration(upstream=upstream, solution_module="S", theorem=PUBLISHED,
                       challenge_modules=("Mathlib.Data.Nat.Basic",), comparator_configs=())


def _ids(ts: targets.TargetSet) -> list[str]:
    return [target.id.removeprefix(f"{ts.name}/") for target in ts.targets]


def test_the_two_steps_split_the_claims_of_a_reference() -> None:
    ts = targets.oracle(FIXTURES / "WholeStatement.lean")
    definitions.select(ts, _records())
    assert _ids(ts) == ["published", "closed_fact"]
    assert "WholeStatement#readings" not in ts.blocks

    ts = targets.oracle(FIXTURES / "WholeStatement.lean")
    config = loop.search_config(ts, loop.DEFAULT_HEARTBEATS)
    statement_refute.select(ts, _records(), PUBLISHED)
    assert _ids(ts) == [*WHOLE, *(f"{name}{targets.READING_SUFFIX}" for name in WHOLE)]
    assert loop.search_config(ts, loop.DEFAULT_HEARTBEATS) != config


class _Calls:
    """Stands in for reference.prepare, read_shapes and search; records what reaches the search."""

    def __init__(self, monkeypatch: pytest.MonkeyPatch) -> None:
        self.searched: list[tuple[list[str], str]] = []
        self.shape_passes = 0
        self.prepares = 0
        monkeypatch.setattr(reference, "prepare", self.prepare)
        monkeypatch.setattr(reference, "read_shapes", self.read_shapes)
        monkeypatch.setattr(reference, "search", self.search)

    def prepare(self, ts: targets.TargetSet, solution: str, theorem: str, out: Path) -> reference.Release:
        self.prepares += 1
        return reference.Release(Lean.__new__(Lean), out / "overlay", _declaration())

    def read_shapes(self, ts: targets.TargetSet, release: reference.Release, out: Path,
                    theorem: str) -> list[dispatch.ClaimRecord]:
        self.shape_passes += 1
        return _records()

    def search(self, ts: targets.TargetSet, release: reference.Release, out: Path, theorem: str,
               budget: loop.Budget, *, batch_size: int, seed: int, info: runinfo.RunInfo, **options: object) -> loop.Summary:
        self.searched.append((_ids(ts), info.config))
        return loop.Summary(target_set=ts.name, iterations=0, checked=0, rounds=0, errors=0, unfinished=0,
                            seconds=0, targets=len(ts.targets), with_signature=len(ts.targets), found=0, stalled=0)


def _info(ts: targets.TargetSet) -> runinfo.RunInfo:
    return runinfo.RunInfo(argv=[], parameters={}, config=loop.search_config(ts, loop.DEFAULT_HEARTBEATS),
                           refuto_commit="c", dirty=False, started="t")


@pytest.mark.parametrize("readings", [False, True])
def test_research_searches_every_selected_claim_in_one_loop(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, readings: bool,
) -> None:
    calls = _Calls(monkeypatch)
    ts = targets.oracle(FIXTURES / "WholeStatement.lean")
    info = _info(ts)
    research.run_reference(ts, "S", PUBLISHED, tmp_path / "run", loop.Budget(seconds=1), batch_size=8, seed=0,
                           info=info, readings=readings)
    claims = list(SHAPES)
    if readings:
        # The readings follow the claims, and the recorded configuration covers them.
        [(searched, config)] = calls.searched
        assert searched == [*claims, *(f"{name}{targets.READING_SUFFIX}" for name in WHOLE)]
        assert config == loop.search_config(ts, loop.DEFAULT_HEARTBEATS) != info.config
    else:
        assert calls.searched == [(claims, info.config)]
    assert calls.shape_passes == int(readings)
    assert calls.prepares == 1


def test_each_step_searches_only_its_own_claims(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    calls = _Calls(monkeypatch)
    ts = targets.oracle(FIXTURES / "WholeStatement.lean")
    info = _info(ts)
    release = reference.Release(Lean.__new__(Lean), None, _declaration())
    assert definitions.run(ts, release, tmp_path / "d", loop.Budget(seconds=1), batch_size=8, seed=0,
                           info=info) is not None
    ts = targets.oracle(FIXTURES / "WholeStatement.lean")
    assert statement_refute.run(ts, release, tmp_path / "s", loop.Budget(seconds=1), batch_size=8, seed=0,
                                info=info) is not None
    assert calls.searched == [
        (["published", "closed_fact"], info.config),
        ([*WHOLE, *(f"{name}{targets.READING_SUFFIX}" for name in WHOLE)],
         loop.search_config(ts, loop.DEFAULT_HEARTBEATS)),
    ]

    # A reference with no claim for a step: the step does not apply, and nothing is searched.
    ts = targets.oracle(FIXTURES / "WholeStatement.lean")
    ts.targets = [t for t in ts.targets if t.id.endswith("/closed_fact")]
    assert statement_refute.run(ts, release, tmp_path / "none", loop.Budget(seconds=1), batch_size=8,
                                seed=0, info=info) is None
    assert len(calls.searched) == 2
    assert calls.prepares == 0


def test_prepare_project_writes_declaration_without_a_registry_pin(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(Lean, "_timed", lambda *a, **kw: LeanResult("/work/project/lib", 0, 0))
    monkeypatch.setattr(Lean, "source_roots", lambda *a, **kw: [])
    ts = targets.oracle(FIXTURES / "WholeStatement.lean", upstream="proj")
    project = Project(tmp_path / "project", "proj", "toolchain", tmp_path / "toolchain")
    declaration = _declaration(project.label)
    out = tmp_path / "out"
    release = reference.prepare_project(ts, project, declaration, out)
    assert release.lean.up is project and release.overlay is None and release.declaration is declaration
    assert Declaration.model_validate_json((out / "published.json").read_text()) == declaration
    assert not (out / "upstream-commit.txt").exists()

    with pytest.raises(ValueError, match="must import"):
        reference.prepare_project(ts, project, declaration.model_copy(update={"challenge_modules": ("Other",)}),
                                  tmp_path / "invalid")


@pytest.mark.parametrize("orphan", [False, True])
def test_prepare_project_checks_reference_only_vendored_imports(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, orphan: bool,
) -> None:
    root = tmp_path / "project"
    helper = root / "vendor" / "helper"
    src = helper / "src"
    artifacts = helper / "custom-build" / "lib"
    src.mkdir(parents=True)
    artifacts.mkdir(parents=True)
    if not orphan:
        (src / "Helper.lean").touch()
    (artifacts / "Helper.olean").touch()
    project = Project(root, "proj", "toolchain", tmp_path / "toolchain")
    toolchain_artifacts = project.toolchain_dir / "lib" / "lean"
    toolchain_artifacts.mkdir(parents=True)
    (toolchain_artifacts / "Init.olean").touch()
    ts = targets.oracle(FIXTURES / "WholeStatement.lean", upstream="proj")
    ts.imports.extend(("Init", "Helper"))

    def timed(lean: Lean, job: Path, mounts: list[str], script: str, log: str, **kwargs: object) -> LeanResult:
        paths = {
            "lake env printenv LEAN_PATH": "/work/project/vendor/helper/custom-build/lib:/toolchain/lib/lean",
            "lake env printenv LEAN_SRC_PATH": "/work/project/vendor/helper/src",
        }
        return LeanResult(paths[script], 0, 0)

    checked: list[str] = []

    def build_current(lean: Lean, job: Path, module: str) -> bool:
        checked.append(module)
        return False

    monkeypatch.setattr(Lean, "_timed", timed)
    monkeypatch.setattr(Lean, "build_current", build_current)
    reason = "has no source; rebuild the project" if orphan else "build the project first: lake build Helper"
    with pytest.raises(ValueError, match=reason):
        reference.prepare_project(ts, project, _declaration("proj"), tmp_path / "out")
    assert checked == ([] if orphan else ["Helper"])


@pytest.mark.parametrize("mathlib", [False, True])
def test_the_open_target_is_the_imported_challenge_theorem(mathlib: bool) -> None:
    d = Declaration(upstream="proj", solution_module="S", theorem="Fixture.false_claim",
                    challenge_modules=("Fixture.Challenge",), comparator_configs=("comparator.json",))
    ts = statement_refute.open_target_set("proj", d, mathlib=mathlib)
    imports = ["Mathlib", "Fixture.Challenge"] if mathlib else ["Fixture.Challenge"]
    assert (ts.name, ts.upstream, ts.imports, ts.blocks["open"]) == ("proj", "proj", imports, "")
    [target] = ts.targets
    assert (target.id, target.const, target.block) == ("proj/Fixture.false_claim", "Fixture.false_claim", "open")
    assert target.support == (() if mathlib else ("core-numbers",))
    assert (ts.close_extra, ts.prove_extra) == (
        (targets.MATHLIB_CLOSE, targets.MATHLIB_PROVE) if mathlib else ([], []))
