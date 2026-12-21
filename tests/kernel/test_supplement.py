"""The supplemental build's keys, store and freshness check, without Lean.

The Lean runs of `--compile-stale` on the minimal Lake fixture are in tests/cli/test_compile_stale.py.
"""
from __future__ import annotations

import shutil
import threading
from pathlib import Path

import pytest

from refuto import api, cli
from refuto.audit import plan as audit_plan
from refuto.audit.config import AuditConfig, ConfigError
from refuto.kernel.supplement import (CompiledModule, LakeModule, Supplement, SupplementChanged, artifact_digests,
                                      closure_digest, combined_digest, file_sha256)
from refuto.kernel import supplemental_build
from refuto.kernel.supplemental_build import (CompileStale, PruneReport, Store, StoreEntry, StoreError, link_view,
                                              module_key, module_name)

TOOLCHAIN: str = "leanprover/lean4:v4.34.1"
LEAN: str = "0" * 64
BASE: dict[str, object] = {"toolchain": TOOLCHAIN, "lean_sha256": LEAN, "module": "Minimal.Solution",
                           "source_sha256": "1" * 64, "options": ("autoImplicit=false",),
                           "imports": {"Minimal.Defs": "2" * 64}}


def _key(**changes: object) -> str:
    fields = {**BASE, **changes}
    return module_key(str(fields["toolchain"]), str(fields["lean_sha256"]), str(fields["module"]),
                      str(fields["source_sha256"]), fields["options"], fields["imports"])  # type: ignore[arg-type]


# --- keys ---------------------------------------------------------------------------------------------------------


def test_the_same_inputs_give_the_same_key() -> None:
    assert _key() == _key() and len(_key()) == 64


@pytest.mark.parametrize("change", [
    {"source_sha256": "3" * 64},  # the source
    {"imports": {"Minimal.Defs": "4" * 64}},  # an import's artifacts
    {"imports": {"Minimal.Defs": "2" * 64, "Minimal.Other": "5" * 64}},  # an import more
    {"toolchain": "leanprover/lean4:v4.35.0"},  # the toolchain
    {"lean_sha256": "6" * 64},  # its Lean executable
    {"options": ("autoImplicit=true",)},  # an option
    {"options": ()},
    {"module": "Minimal.Challenge"},  # the module name
], ids=["source", "import", "import-added", "toolchain", "executable", "option", "no-option", "module"])
def test_each_input_change_misses(change: dict[str, object]) -> None:
    assert _key(**change) != _key()


def test_module_names_from_source_paths_quote_what_is_not_an_identifier() -> None:
    assert module_name(["Minimal", "Defs"]) == "Minimal.Defs"
    assert module_name(["Project", "2d"]) == "Project.«2d»"
    assert module_name(["A", "b'", "c_d"]) == "A.b'.c_d"


# --- the store ------------------------------------------------------------------------------------------------------


def _compiled(directory: Path, module: str = "Minimal.Defs", text: bytes = b"olean") -> Path:
    olean = directory / (module.replace(".", "/") + ".olean")
    olean.parent.mkdir(parents=True, exist_ok=True)
    olean.write_bytes(text)
    return olean


def _entry(olean: Path, key: str, module: str = "Minimal.Defs") -> StoreEntry:
    return StoreEntry(module=module, key=key, toolchain=TOOLCHAIN, source="Minimal/Defs.lean",
                      source_sha256="1" * 64, options=(), imports={}, closure={}, artifacts=artifact_digests(olean),
                      seconds=0.5)


def test_a_stored_entry_is_found_by_its_key_and_checked(tmp_path: Path) -> None:
    store = Store(tmp_path / "store")
    olean = _compiled(tmp_path / "work")
    key = _key()
    assert store.lookup(key, "Minimal.Defs") is None
    store.put(_entry(olean, key), olean)
    found = store.lookup(key, "Minimal.Defs")
    assert found is not None and found.artifacts == artifact_digests(olean)
    # An entry is never looked up by module name alone.
    with pytest.raises(StoreError):
        store.lookup(key, "Minimal.Other")
    stored = store.olean(key, "Minimal.Defs")
    stored.chmod(0o644)
    stored.write_bytes(b"changed")
    with pytest.raises(StoreError, match="not those"):
        store.lookup(key, "Minimal.Defs")


def test_concurrent_runs_leave_one_complete_entry(tmp_path: Path) -> None:
    store = Store(tmp_path / "store")
    key = _key()
    compiled: list[int] = []
    barrier = threading.Barrier(4)

    def run(n: int) -> None:
        barrier.wait()
        with store.lock(key):
            if store.lookup(key, "Minimal.Defs") is None:
                olean = _compiled(tmp_path / f"work-{n}")
                compiled.append(n)
                store.put(_entry(olean, key), olean)

    threads = [threading.Thread(target=run, args=(n,)) for n in range(4)]
    for thread in threads:
        thread.start()
    for thread in threads:
        thread.join()
    assert len(compiled) == 1
    assert sorted(path.name for path in store.root.iterdir()) == [f".{key}.lock", key]
    assert store.lookup(key, "Minimal.Defs") is not None


def test_a_cancelled_compile_leaves_nothing_the_next_run_reads(tmp_path: Path) -> None:
    store = Store(tmp_path / "store")
    key = _key()
    olean = _compiled(tmp_path / "work")
    with pytest.raises(KeyboardInterrupt), store.lock(key):
        if store.lookup(key, "Minimal.Defs") is None:
            raise KeyboardInterrupt  # interrupted while compiling, before the entry is put
    assert store.lookup(key, "Minimal.Defs") is None
    assert not [path for path in store.root.iterdir() if path.name.startswith(".tmp-")]
    with store.lock(key):  # the lock was released
        store.put(_entry(olean, key), olean)
    assert store.lookup(key, "Minimal.Defs") is not None


# --- the freshness of a mixed build ----------------------------------------------------------------------------------


def _mixed(tmp_path: Path) -> tuple[Supplement, Path, Path]:
    """A project whose `Minimal.Solution` Refuto compiled against Lake's current `Minimal.Defs` and `Other.Base`;
    `Other.Base` imports `Other.Deep`."""
    root = tmp_path / "project"
    (root / "Minimal").mkdir(parents=True)
    source = root / "Minimal" / "Solution.lean"
    source.write_text("import Minimal.Defs\n")
    lake = root / ".lake" / "build" / "lib" / "lean"
    defs, base = _compiled(lake, "Minimal.Defs", b"defs"), _compiled(lake, "Other.Base", b"base")
    deep = _compiled(lake, "Other.Deep", b"deep")
    digest = {name: combined_digest(artifact_digests(path))
              for name, path in (("Minimal.Defs", defs), ("Other.Base", base), ("Other.Deep", deep))}
    view = tmp_path / "view"
    solution = _compiled(view, "Minimal.Solution", b"solution")
    _compiled(view, "Minimal.Defs", b"defs")
    supplement = Supplement(dir=view, toolchain=TOOLCHAIN, modules={
        "Minimal.Solution": CompiledModule(
            key=_key(), source="Minimal/Solution.lean", source_sha256=file_sha256(source), options=(),
            imports={"Minimal.Defs": closure_digest({"Minimal.Defs": digest["Minimal.Defs"]}),
                     "Other.Base": closure_digest({n: digest[n] for n in ("Other.Base", "Other.Deep")})},
            closure=digest,
            artifacts=artifact_digests(solution), store="miss", seconds=1.0),
        "Minimal.Defs": LakeModule(path=".lake/build/lib/lean/Minimal/Defs.olean", artifacts=artifact_digests(defs)),
    })
    return supplement, root, lake


def test_a_compiled_module_is_current_while_its_inputs_are(tmp_path: Path) -> None:
    supplement, root, lake = _mixed(tmp_path)

    def lake_file(module: str) -> Path | None:
        path = lake / (module.replace(".", "/") + ".olean")
        return path if path.is_file() else None

    # Lake is asked about the Lake modules it rests on: the copied one and the one outside its package.
    assert sorted(supplement.lake_targets("Minimal.Solution", root, TOOLCHAIN, lake_file)) == [
        "Minimal.Defs", "Other.Base"]
    # Outside the supplemental packages, a module is Lake's alone.
    assert supplement.lake_targets("Other.Base", root, TOOLCHAIN, lake_file) == ["Other.Base"]
    # A module of a supplemental package that the build lacks is not found by Lean there.
    with pytest.raises(SupplementChanged, match="not in the supplemental build"):
        supplement.lake_targets("Minimal.Challenge", root, TOOLCHAIN, lake_file)
    with pytest.raises(SupplementChanged, match="compiled with"):
        supplement.lake_targets("Minimal.Solution", root, "leanprover/lean4:v4.35.0", lake_file)

    (lake / "Other" / "Base.olean").write_bytes(b"rebuilt")  # an import changed
    with pytest.raises(SupplementChanged, match="Other.Base, which it imports, changed"):
        supplement.lake_targets("Minimal.Solution", root, TOOLCHAIN, lake_file)
    (lake / "Other" / "Base.olean").write_bytes(b"base")
    # A dependency below a direct import changed while the import's own bytes did not: an `.olean` holds only its
    # own declarations, so the compiled module may no longer hold under it.
    (lake / "Other" / "Deep.olean").write_bytes(b"deeper")
    with pytest.raises(SupplementChanged, match="Other.Deep, which it imports, changed"):
        supplement.lake_targets("Minimal.Solution", root, TOOLCHAIN, lake_file)
    (lake / "Other" / "Deep.olean").write_bytes(b"deep")
    assert supplement.lake_targets("Minimal.Solution", root, TOOLCHAIN, lake_file)
    (root / "Minimal" / "Solution.lean").write_text("import Minimal.Defs\n-- edited\n")  # its source changed
    with pytest.raises(SupplementChanged, match="source"):
        supplement.lake_targets("Minimal.Solution", root, TOOLCHAIN, lake_file)


def test_a_run_links_its_own_copy_of_the_view(tmp_path: Path) -> None:
    supplement, _, _ = _mixed(tmp_path)
    (tmp_path / "run").mkdir()
    copied = link_view(supplement, tmp_path / "run" / "supplement")
    assert copied.dir == tmp_path / "run" / "supplement" and copied.modules == supplement.modules
    assert (copied.dir / "Minimal" / "Solution.olean").read_bytes() == b"solution"


# --- requests --------------------------------------------------------------------------------------------------------


def test_a_compile_timeout_needs_the_opt_in_and_an_artifact_build_refuses_it(tmp_path: Path) -> None:
    with pytest.raises(ValueError, match="compile timeout is for --compile-stale"):
        api.TestRequest(path=tmp_path, compile_timeout=60)
    with pytest.raises(ValueError, match="artifact build is tested as supplied"):
        api.TestRequest(path=tmp_path, toolchain=TOOLCHAIN, compile_stale=True)
    assert api.TestRequest(path=tmp_path, compile_stale=True, compile_timeout=60).compile_timeout == 60


def test_compile_stale_refuses_an_artifact_build_only(tmp_path: Path) -> None:
    with pytest.raises(ConfigError, match="artifact build"):
        audit_plan.prepare(tmp_path, AuditConfig(), config_bytes=None, compile_stale=CompileStale(),
                           artifacts=audit_plan.Artifacts(toolchain=TOOLCHAIN))


def test_options_come_from_lake_setup_only_while_it_is_newer_than_the_lakefile(tmp_path: Path) -> None:
    import os

    from refuto.kernel.project import module_options

    (tmp_path / "lakefile.toml").write_text('name = "p"\nleanOptions = { autoImplicit = false }\n')
    setup = tmp_path / ".lake" / "build" / "ir" / "P" / "A.setup.json"
    setup.parent.mkdir(parents=True)
    setup.write_text('{"name": "P.A", "options": {"autoImplicit": true}}')
    assert module_options(tmp_path, "P.A") == ("autoImplicit=true",)
    # The lakefile changed after Lake last compiled the module: its setup may hold the old options.
    later = setup.stat().st_mtime_ns + 10**9
    os.utime(tmp_path / "lakefile.toml", ns=(later, later))
    assert module_options(tmp_path, "P.A") == ("autoImplicit=false",)


def test_without_a_setup_only_the_libraries_that_hold_the_module_count(tmp_path: Path) -> None:
    """goldbach-proofs (#208): extra Lean arguments of another library do not stop a module of `Conjectures` from
    compiling with the package's options; those of its own library do."""
    from refuto.kernel.project import module_options

    (tmp_path / "lakefile.toml").write_text(
        'name = "p"\nleanOptions = { autoImplicit = false }\n'
        '[[lean_lib]]\nname = "Conjectures"\nglobs = ["Conjectures.+"]\n'
        '[[lean_lib]]\nname = "Core"\nglobs = ["Core.*"]\n'
        '[[lean_lib]]\nname = "GRH"\nroots = ["Main"]\nmoreLeanArgs = ["--tstack=400000"]\n'
        '[lean_lib.leanOptions]\nmaxHeartbeats = 4000000\n')
    assert module_options(tmp_path, "Conjectures.Cuts.A") == ("autoImplicit=false",)
    assert module_options(tmp_path, "Core") == module_options(tmp_path, "Core.B") == ("autoImplicit=false",)
    assert module_options(tmp_path, "Conjectures") is None  # `Conjectures.+` holds the submodules only
    assert module_options(tmp_path, "Main") is None  # its library passes arguments Refuto cannot reproduce
    assert module_options(tmp_path, "Other.C") is None  # in no library


# --- pruning the store ---------------------------------------------------------------------------------------------


def _laid_out(store: Store, key: str, module: str, run: Path) -> Supplement:
    """A view of the entry `key` in the store, linked into `run/supplement/` and registered, as a run lays it out."""
    entry = store.lookup(key, module)
    assert entry is not None
    view = store.root / "views" / f"view-{key[:8]}"
    linked = view / (module.replace(".", "/") + ".olean")
    linked.parent.mkdir(parents=True)
    linked.hardlink_to(store.olean(key, module))
    compiled = CompiledModule(key=key, source=entry.source, source_sha256=entry.source_sha256, options=(),
                              imports={}, closure={}, artifacts=entry.artifacts, store="miss", seconds=0.5)
    supplement = Supplement(dir=view, toolchain=TOOLCHAIN, modules={module: compiled})
    run.mkdir()
    link_view(supplement, run / "supplement")
    store.register(run, supplement)
    return supplement


def test_prune_keeps_what_a_recorded_run_references_and_deletes_the_rest(
        tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]) -> None:
    store = Store(tmp_path / "store")
    kept, dropped = _key(), _key(module="Minimal.Challenge")
    for key, module, text in ((kept, "Minimal.Defs", b"defs" * 1000), (dropped, "Minimal.Challenge", b"c" * 3000)):
        olean = _compiled(tmp_path / f"work-{key[:8]}", module, text)
        store.put(_entry(olean, key, module), olean)
        (store.root / "logs" / key).mkdir(parents=True)
    _laid_out(store, kept, "Minimal.Defs", tmp_path / "live")
    _laid_out(store, dropped, "Minimal.Challenge", tmp_path / "gone")
    # A view's hard link is the entry's file: it counts once.
    records = sum(path.stat().st_size for path in store.root.rglob("*.json"))
    assert store.total() == 4000 + 3000 + records
    shutil.rmtree(tmp_path / "gone")

    planned = store.prune(dry_run=True)
    assert (planned.kept, planned.removed, planned.runs) == ([kept], [dropped], [(tmp_path / "live").resolve()])
    assert planned.removed_views == [f"view-{dropped[:8]}"] and planned.forgotten_runs == 1
    assert planned.bytes_freed >= 3000 and store.lookup(dropped, "Minimal.Challenge") is not None

    monkeypatch.setattr(supplemental_build, "store_root", lambda: store.root)
    assert cli.main(["cache", "prune", "--dry-run", "--json"]) in (0, None)
    assert PruneReport.model_validate_json(capsys.readouterr().out) == planned

    done = store.prune()
    assert done.model_copy(update={"dry_run": True}) == planned
    assert store.lookup(dropped, "Minimal.Challenge") is None and not (store.root / "logs" / dropped).exists()
    assert store.lookup(kept, "Minimal.Defs") is not None and (store.root / "views" / f"view-{kept[:8]}").is_dir()
    assert len(list((store.root / "runs").glob("*.json"))) == 1
    # The live run keeps its own copy whatever the store holds; once it is gone, nothing is kept.
    shutil.rmtree(tmp_path / "live")
    again = store.prune()
    assert again.removed == [kept] and again.runs == [] and store.total() == 0


def test_views_share_one_copy_of_each_lake_file_and_prune_drops_it_with_the_last_link(tmp_path: Path) -> None:
    from refuto.kernel.project import ProjectError
    from refuto.kernel.supplemental_build import RunLink

    store = Store(tmp_path / "store")
    lake = tmp_path / "lake" / "M.olean"
    lake.parent.mkdir()
    lake.write_bytes(b"lake" * 500)
    digest = file_sha256(lake)
    copy = store.lake_copy(lake, digest)
    assert store.lake_copy(lake, digest) == copy and copy.read_bytes() == lake.read_bytes()
    assert copy.stat().st_ino != lake.stat().st_ino  # a copy, never Lake's own file
    with pytest.raises(ProjectError, match="changed while it was copied"):
        store.lake_copy(lake, "0" * 64)
    for name in ("live", "gone"):
        linked = store.root / "views" / name / "M.olean"
        linked.parent.mkdir(parents=True)
        linked.hardlink_to(copy)
    # Two views and the store's copy are one file on disk.
    assert store.total() == 2000
    # A live run keeps its view, and its own supplement/ links the copy too.
    run = tmp_path / "run"
    (run / "supplement").mkdir(parents=True)
    (run / "supplement" / "M.olean").hardlink_to(copy)
    (store.root / "runs").mkdir()
    (store.root / "runs" / "live.json").write_text(RunLink(run=run, keys=(), view="live").model_dump_json())
    kept = store.prune()
    assert kept.removed_views == ["gone"] and kept.removed_lake_copies == 0 and kept.bytes_freed == 0
    assert copy.is_file()
    # Once the run is gone, its view and the copy go with it.
    shutil.rmtree(run)
    planned = store.prune(dry_run=True)
    assert planned.removed_views == ["live"] and planned.removed_lake_copies == 1 and planned.bytes_freed == 2000
    store.prune()
    assert not copy.exists() and store.total() == 0
