"""A small planted project, and stand-ins for the Lean steps of its audit."""
from pathlib import Path
from types import SimpleNamespace

import pytest

from refuto.audit import plan as audit_plan
from refuto.audit import planted_project
from refuto.audit import project as audit_project
from refuto.audit import replay as audit_replay
from refuto.audit.config import AuditConfig, AuditTable, PlantedTable, SearchTable
from refuto.checks import dispatch, planted, planted_runs, statement_separate
from refuto.checks.subjects import Subject
from refuto.kernel import runinfo, targets
from refuto.kernel.lean import Lean
from refuto.kernel.project import Project, ProjectRecord
from refuto.release import bindings
from refuto.release.edits import Edit, Recipe
from refuto.release.published import Declaration
from refuto.search import loop
from refuto.search.seen import candidate_key


def no_references(tmp_path: Path) -> Path:
    """An empty binding manifest: a project planted run carries its own reference."""
    path = tmp_path / "no-references.json"
    path.write_text(bindings.References(references=[]).model_dump_json())
    return path


def project_info() -> runinfo.RunInfo:
    return runinfo.RunInfo(argv=["audit"], parameters={}, config="test", refuto_commit="0" * 40,
                           dirty=False, started="t")


def project_inputs(tmp_path: Path, label: str) -> tuple[Project, AuditConfig]:
    directory = tmp_path / label
    directory.mkdir(parents=True)
    (directory / "Fixture.lean").write_text("theorem proved : True := trivial\n")
    recipe = tmp_path / "sample.toml"
    recipe.write_text('''upstream = "not-a-registered-release"
[solution]
module = "Fixture"
declaration = "proved"
[mutation]
chain = ["Fixture.lean"]
[[mutation.edit]]
id = "changed"
sed = "s/True/False/"
instance_false = true
''')
    oracle = tmp_path / "Same.lean"
    oracle.write_text("-- fuzz-upstream: another-label\nimport Fixture\nnamespace Same\n"
                      "theorem agreement : True := sorry\nend Same\n")
    control = tmp_path / "control.toml"
    control.write_text('sample = "sample"\n[[edit]]\nid = "control"\nsed = "s/True/True/"\nreason = "control"\n')
    return Project(directory, label, "test", tmp_path / "toolchain"), AuditConfig(
        audit=AuditTable(steps=("definitions", "statement")),
        planted=PlantedTable(sample=recipe, reference=oracle, control=control, selection="hand",
                             guided=True, lean_options=("autoImplicit=false",)),
        search=SearchTable(heartbeats=123, random_arm=False, strong_steps=True, batch=3, stall_after=7))


class FakeProofCheck:
    """edits.ProofCheck without Lean: a compiled module is its source in the overlay, and the proof always survives."""

    def __init__(self, *_: object) -> None:
        self.chain: tuple[str, ...] = ("Fixture.lean",)
        self.files: tuple[str, ...] = ()

    def source(self, rel: str) -> str:
        return rel

    def prepare(self, overlay: Path) -> None:
        pass

    def compile(self, src: Path, rel: str, overlay: Path, log: Path) -> bool:
        (overlay / rel).with_suffix(".olean").write_bytes((src / rel).read_bytes())
        return True

    def check(self, e: Edit, src: Path, overlay: Path, mdir: Path) -> str:
        return "yes"


def fake_planted_steps(monkeypatch: pytest.MonkeyPatch, package: Project, *, changes: bool = False,
                        detected: tuple[str, ...] = ("changed",)) -> tuple[dict[str, str], list[Path]]:
    closures = {"Fixture": "before"}
    replayed: list[Path] = []

    def fake_lean(up: Project, cache: Path) -> SimpleNamespace:
        return SimpleNamespace(up=up, cache=cache)

    monkeypatch.setattr(audit_plan, "Lean", fake_lean)
    monkeypatch.setattr(audit_replay, "Lean", fake_lean)
    monkeypatch.setattr(planted_project, "Lean", fake_lean)

    def record(up: Project, modules: list[str], _: Path, *, git: bool = True) -> ProjectRecord:
        assert up.label == package.label and modules == ["Fixture"]
        return ProjectRecord(path=str(up.root), git_commit=None, git_dirty=None, toolchain="test",
                             manifest_sha256="manifest", closures={m: closures[m] for m in modules})

    monkeypatch.setattr(audit_project, "open_project", lambda *_: package)
    monkeypatch.setattr(audit_plan, "open_project", lambda *_: package)
    monkeypatch.setattr(audit_project, "record", record)
    monkeypatch.setattr(audit_plan, "record", record)
    monkeypatch.setattr(planted_project, "require_built", lambda *_: None)
    monkeypatch.setattr(planted_project.edit_rows, "ProofCheck", FakeProofCheck)

    def classify(_: Lean, _job: Path, declarations: list[Declaration]) -> list[Subject]:
        [declaration] = declarations
        assert (declaration.upstream, declaration.solution_module, declaration.theorem) == (
            package.label, "Fixture", "proved")
        return [Subject(declaration=declaration, kind="proved", axioms=())]

    def shapes(ts: targets.TargetSet, _lean: Lean, _job: Path, _overlay: Path | None,
               declarations: list[str]) -> tuple[list[dispatch.ClaimRecord], list[str]]:
        assert declarations == ["proved"]
        assert ts.upstream == package.label
        return [dispatch.ClaimRecord(claim="agreement", shape="closed", statement_of=None,
                                     signature=dispatch.Binders(binders=[], instantiable=False), reading=None)], []

    def search(oracle: Path, run: Path, info: runinfo.RunInfo, found: bool) -> tuple[loop.Summary, str, str]:
        fuzz = run / "fuzz"
        (run / "overlay").mkdir(parents=True)
        (fuzz / "findings").mkdir(parents=True)
        ts = targets.oracle(oracle, upstream=package.label)
        [target] = ts.targets
        config = loop.search_config(ts, 123, False, True)
        key = candidate_key(config, target.const, [])
        bound = loop.TargetBound(target=target.id, ended="found" if found else "exhausted", candidates=1,
                                 checked_through=None, complete=not found, decided=None)
        (fuzz / loop.BOUNDS).write_text(loop.Bounds(targets=[bound]).model_dump_json())
        (fuzz / "findings.tsv").write_text(f"{target.id}\t{key}\t0\t1\tfirst\t[]\n" if found else "")
        (fuzz / "recheck.tsv").write_text(f"{key}\trefuted\tnone\n" if found else "")
        if found:
            (fuzz / "findings" / f"{key}.lean").touch()
        summary = loop.Summary(target_set="Same", iterations=1, checked=1, rounds=1, errors=0, unfinished=0,
                               seconds=0, targets=1, with_signature=1, found=int(found), stalled=0)
        (fuzz / "summary.json").write_text(summary.model_dump_json())
        runinfo.write(fuzz, info.model_copy(update={"config": config}))
        return summary, config, key

    def planned_rows(budget: loop.Budget, options: dict[str, object], selected: tuple[Edit, ...]) -> None:
        assert budget.stall_after == 7
        assert tuple(row.id for row in selected) == ("identity", "changed", "control")
        assert options["which"] == "hand" and options["batch_size"] == 3
        assert options["heartbeats"] == 123 and options["random_arm"] is False and options["strong_steps"] is True
        assert options["lean_options"] == ("autoImplicit=false",)

    def definitions(recipe: Recipe, up: Project, oracle: Path, run: Path, budget: loop.Budget, *,
                    info: runinfo.RunInfo, selected: tuple[Edit, ...], agents: planted.EditAgents | None,
                    **options: object) -> int:
        """planted.run: the loop searches each edit but the duplicate control, or in agent mode the arms work it."""
        assert recipe.path.name == "sample.toml" and up == package
        assert options["guided"] is True and options["proof_survival"] is True
        planned_rows(budget, options, selected)
        rows = []
        for edit in selected:
            if agents is not None and edit.id != "control":
                overlay = run / "edits" / edit.id / "overlay"
                overlay.mkdir(parents=True)
                certified = agents(edit.id, overlay)
                found = bool(certified)
            else:
                found = edit.id in detected
                if edit.id != "control":
                    search(oracle, run / "edits" / edit.id, info, found)
            incomplete = agents is not None and edit.id != "control" and certified is None
            rows.append(planted_runs.PlantedRow(id=edit.id, source=edit.source, judged=edit.judged,
                status="detected" if found else "duplicate" if edit.id == "control"
                else "search-incomplete" if incomplete else "undetected",
                claims="agreement" if found else "=identity" if edit.id == "control" else "-",
                seconds_to_first="0" if found else "-", iterations=1, proof="yes"))
        (run / planted_runs.PLANTED_FILE).write_text(planted_runs.HEADER + "".join(row.line() for row in rows))
        return 2 if any(planted.unclean_identity(row, proof=True) for row in rows) else 0

    def separate(recipe: Recipe, up: Project, oracle: Path, run: Path, budget: loop.Budget, *,
                 info: runinfo.RunInfo, declaration: Declaration, selected: tuple[Edit, ...], oracle_record: Path,
                 agents: statement_separate.SurvivorAgents | None, **options: object
                 ) -> tuple[statement_separate.SeparationReport, int]:
        """statement_separate.run: every edit but the control survives; the loop searches it, or in agent mode
        the arms work its goals."""
        planned_rows(budget, options, selected)
        assert up == package and options.get("reuse") is None
        rows = []
        gamma = statement_separate.Gamma(modules=["Fixture"], theorems=1, axioms=[], listing="edits/changed/gamma.tsv")
        for edit in selected:
            found = edit.id == "changed"
            hits: list[statement_separate.Found] = []
            summary = config = None
            if agents is not None and edit.id != "control":
                out = run / "edits" / edit.id
                (out / "overlay").mkdir(parents=True)
                arms = [arm.model_copy(update={"path": f"edits/{edit.id}/{arm.path}", "certificates": [
                    f"edits/{edit.id}/{c}" for c in arm.certificates]})
                        for arm in agents(targets.oracle(oracle, upstream=package.label), out / "overlay", out)]
                hits = [statement_separate.Found(claim=claim, key=None, assignment=None, certificate=c, by=arm.name)
                        for arm in arms for claim, c in zip(arm.certified, arm.certificates, strict=True)]
                rows.append(statement_separate.EditRecord(
                    id=edit.id, source=edit.source, sed=edit.prog, detail="", gamma=gamma, searched=["Same/agreement"],
                    separations=hits, summary=None, status="survivor", judged=edit.judged,
                    search_targets=["Same/agreement"], agents=arms))
                continue
            if edit.id != "control":
                summary, config, key = search(oracle, run / "edits" / edit.id, info, found)
                if found:
                    hits.append(statement_separate.Found(claim="Same/agreement", key=key, assignment="[]",
                        certificate=f"edits/changed/fuzz/findings/{key}.lean"))
            rows.append(statement_separate.EditRecord(id=edit.id, source=edit.source, sed=edit.prog, detail="",
                gamma=gamma if found else None, searched=["Same/agreement"] if summary else [], separations=hits,
                summary=summary, status="survivor" if summary else "duplicate", judged=edit.judged,
                search_targets=["Same/agreement"] if summary else None, search_config=config))
        sep = statement_separate.SeparationReport(sample=recipe.name, oracle=oracle_record.as_posix(),
            declaration=declaration.theorem, mode="copy", against="recompiled-modules", identity_clean=True,
            counts=statement_separate.Counts(edits=2, compiled=1, survivors=1, with_separation=1), records=rows,
            binding=(up.label, "Fixture", "proved"), recipe_path=str(recipe.path))
        (run / "separation.json").write_text(sep.model_dump_json())
        if changes:
            closures["Fixture"] = "after"
        return sep, 0

    def recheck(run: Path, _lean: Lean, overlay: Path, jobs: int, *, target_set: targets.TargetSet,
                same_version: bool) -> None:
        # The edit compiled again for the replay, never the build output the run left.
        assert overlay.is_dir() and not overlay.is_relative_to(run.parent) and jobs == 1 and same_version
        assert [t.id for t in target_set.targets] == ["Same/agreement"]
        if any((run / "findings").glob("*.lean")):
            edit = run.parent.name
            assert overlay.parent.name == edit
            assert (overlay / "Fixture.olean").read_text().count("False") == (edit == "changed")
        replayed.append(run)
        (run / "recheck.tsv").write_text("".join(
            f"{cert.stem}\trefuted\tnone\n" for cert in (run / "findings").glob("*.lean")))

    monkeypatch.setattr(planted_project, "classify", classify)
    monkeypatch.setattr(dispatch, "read_shapes", shapes)
    monkeypatch.setattr(planted_project.planted, "run", definitions)
    monkeypatch.setattr(statement_separate, "run", separate)
    monkeypatch.setattr(loop, "recheck", recheck)
    return closures, replayed
