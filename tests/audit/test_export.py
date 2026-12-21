"""The export record (audit/export.py), without Lean; tests/cli/test_minimal_fixture.py replays one."""
from __future__ import annotations

from importlib.metadata import version
from pathlib import Path

import pytest
from pydantic import ValidationError

from refuto.audit import export
from refuto.audit.project import ProjectAuditRecord
from refuto.kernel.project import ProjectRecord


def _manifest(**update: object) -> export.ExportManifest:
    found = export.ExportManifest(
        refuto=version("refuto"), toolchain="leanprover/lean4:v4.34.1", sandbox="bwrap", label="minimal",
        lean_path="/work/project/.lake/build/lib/lean", source_path="/work/project/./.",
        closures=[export.ExportedClosure(module="Minimal.Solution", identity="abc", files={
            "Init": "/toolchain/lib/lean/Init.olean",
            "Minimal.Solution": "/work/project/.lake/build/lib/lean/Minimal/Solution.olean"})],
        sources=["Minimal/Defs.lean"], claims={"obligations": 2, "refute": 1, "prove": 3, "separate": 2},
        run=export.ExportSize(files=10, bytes=2_500), build=export.ExportSize(files=3, bytes=1_200_000))
    return found.model_copy(update=update)


def test_the_manifest_round_trips_and_refuses_unknown_fields() -> None:
    manifest = _manifest()
    assert export.ExportManifest.model_validate_json(manifest.model_dump_json()) == manifest
    with pytest.raises(ValidationError):
        export.ExportManifest.model_validate({**manifest.model_dump(), "extra": 1})
    with pytest.raises(ValidationError):
        export.ExportManifest.model_validate({**manifest.model_dump(), "export_format": 2})


def test_the_summary_gives_the_size_and_the_prerequisites() -> None:
    line = _manifest().summary()
    # One compiled module of the project; the toolchain's Init is the local toolchain's.
    assert line.startswith("Export: 13 files, 1.2 MB (the run: 10 files, 2.5 KB; the build: 1 compiled modules and "
                           "1 sources, 1.2 MB).")
    assert f"refuto {version('refuto')}" in line and "leanprover/lean4:v4.34.1" in line


def test_a_manifest_of_another_refuto_version_is_refused(tmp_path: Path) -> None:
    (tmp_path / export.EXPORT_FILE).write_text(_manifest(refuto="0.0.0-other").model_dump_json())
    assert export.is_export(tmp_path)
    with pytest.raises(export.ExportError, match="exported by refuto 0.0.0-other"):
        export.read_manifest(tmp_path)
    (tmp_path / export.EXPORT_FILE).write_text(_manifest().model_dump_json())
    assert export.read_manifest(tmp_path) == _manifest()


def test_the_run_files_leave_out_replay_scratch_and_links_out_of_the_run(tmp_path: Path) -> None:
    out = tmp_path / "out"
    (out / "subjects" / "0001" / "hypotheses").mkdir(parents=True)
    (out / "project.json").write_text("{}")
    (out / "subjects" / "0001.log").write_text("log")
    (out / "subjects" / "0001" / "hypotheses" / "obligations.jsonl").write_text("")
    (out / "provenance-x1" / "lean").mkdir(parents=True)  # a replay in progress
    (out / "provenance-x1" / "lean" / "lean.log").write_text("")
    (out / "subjects" / "0001" / "link.json").symlink_to(out / "project.json")
    assert set(export.run_files(out)) == {Path("project.json"), Path("subjects/0001.log"),
                                          Path("subjects/0001/hypotheses/obligations.jsonl"),
                                          Path("subjects/0001/link.json")}
    (tmp_path / "secret").write_text("outside")
    (out / "subjects" / "leak").symlink_to(tmp_path / "secret")
    with pytest.raises(export.ExportError, match="links outside the run"):
        export.run_files(out)


def test_write_copies_the_planned_files_then_the_manifest(tmp_path: Path) -> None:
    source = tmp_path / "certificate.lean"
    source.write_text("theorem t : True := trivial\n")
    planned = export.ExportPlan(manifest=_manifest(), files={Path("run/subjects/0001/c.lean"): source})
    dest = export.write(planned, tmp_path / "export")
    assert (dest / "run/subjects/0001/c.lean").read_text() == source.read_text()
    assert export.read_manifest(dest) == _manifest()
    assert sorted(path.name for path in tmp_path.iterdir()) == ["certificate.lean", "export"]
    with pytest.raises(export.ExportError, match="exists"):
        export.write(planned, dest)
    # A failed copy leaves nothing at the destination, and no staging directory.
    broken = export.ExportPlan(manifest=_manifest(), files={Path("run/missing"): tmp_path / "missing"})
    with pytest.raises(FileNotFoundError):
        export.write(broken, tmp_path / "other")
    assert sorted(path.name for path in tmp_path.iterdir()) == ["certificate.lean", "export"]


def test_an_export_without_the_toolchain_it_names_opens_no_build(tmp_path: Path) -> None:
    state = ProjectAuditRecord(project=ProjectRecord(
        path="/elsewhere", git_commit=None, git_dirty=None, toolchain="leanprover/lean4:v4.34.1", manifest_sha256="0",
        closures={"Minimal.Solution": "abc"}), subjects=[], label="minimal")
    build = export.ExportedBuild(tmp_path, _manifest(), tmp_path / "no-elan")
    assert build.root == tmp_path.resolve() / export.BUILD_DIR
    opened = build.open(state, tmp_path / "cache")
    assert (opened.project, opened.changed) == (None, ["Minimal.Solution"])
    assert "is not installed" in opened.reason
    other = export.ExportedBuild(tmp_path, _manifest(toolchain="leanprover/lean4:v4.0.0"), tmp_path / "no-elan")
    opened = other.open(state, tmp_path / "cache")
    assert (opened.project, opened.changed) == (None, ["Minimal.Solution"])
    assert "not the recorded leanprover/lean4:v4.34.1" in opened.reason
