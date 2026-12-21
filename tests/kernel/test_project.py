import json
import os
import shlex
import shutil
import subprocess
from collections.abc import Callable
from pathlib import Path
from unittest.mock import MagicMock

import pytest
from pydantic import ValidationError

from conftest import FIXTURES, STAGE0_ELAN, built_fixture, lake_build
from refuto.kernel import lean as lean_module
from refuto.kernel import project as project_module
from refuto.kernel import proof_view
from refuto.kernel import proof as proof_module
from refuto.kernel.lean import STARTED, Lean
from refuto.kernel.project import (ProjectError, ProjectRecord, ProjectRef, changed, open_artifacts, open_project, record,
                                   require_built)
from refuto.kernel.proof import ProofChecker, refute_job
from refuto.kernel.proof_view import ProofView
from refuto.kernel.resources import sandbox_command
from refuto.kernel.targets import Binder, FixedType, Signature, Target, TargetSet

TOOLCHAIN = "leanprover/lean4:v4.34.1"


def _project(tmp_path: Path, packages: list[dict[str, str]] | None = None) -> tuple[Path, Path]:
    root, elan = tmp_path / "proj", tmp_path / "elan"
    root.mkdir()
    (root / "lean-toolchain").write_text(TOOLCHAIN + "\n")
    (root / "lakefile.toml").write_text('name = "proj"\n')
    (root / "lake-manifest.json").write_text(json.dumps(
        {"version": "1.1.0", "packagesDir": ".lake/packages", "packages": packages or [], "name": "proj"}))
    lean = elan / "toolchains" / "leanprover--lean4---v4.34.1" / "bin" / "lean"
    lean.parent.mkdir(parents=True)
    lean.touch()
    return root, elan


def test_a_project_resolves_its_toolchain_and_label(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.delenv("REFUTO_LAKE_CACHE", raising=False)
    root, elan = _project(tmp_path)
    p = open_project(root, elan=elan)
    assert (p.label, p.toolchain, p.pin, p.inside) == ("proj", TOOLCHAIN, None, "/work/project")
    assert p.roots() == {"/work/project": root.resolve(), "/toolchain": p.toolchain_dir}


def test_a_project_reference_opens_a_lake_project_or_an_artifact_build(tmp_path: Path,
                                                                       monkeypatch: pytest.MonkeyPatch) -> None:
    """A Lake project's reference records what it did before #288; an artifact build's adds its import directories
    and pin, and opens the same build again."""
    monkeypatch.delenv("REFUTO_LAKE_CACHE", raising=False)
    root, elan = _project(tmp_path)
    lake = open_project(root, elan=elan)
    ref = ProjectRef.of(lake, elan)
    assert json.loads(ref.model_dump_json()) == {"root": str(root), "label": "proj", "elan": str(elan),
                                                 "lake_cache": None}
    assert ref.open() == lake
    lib, deps = tmp_path / "lib", tmp_path / "deps"
    lib.mkdir()
    deps.mkdir()
    build = open_artifacts([lib, deps], TOOLCHAIN, elan=elan)
    artifacts = ProjectRef.of(build, elan)
    assert json.loads(artifacts.model_dump_json()) == {
        "root": str(lib), "label": "lib", "elan": str(elan), "lake_cache": None,
        "import_dirs": [str(lib), str(deps)], "toolchain": TOOLCHAIN}
    assert ProjectRef.model_validate_json(artifacts.model_dump_json()) == artifacts
    assert artifacts.open() == build
    for broken in ({"toolchain": None}, {"import_dirs": None}, {"root": deps}, {"lake_cache": tmp_path}):
        with pytest.raises(ValidationError) as refused:
            ProjectRef.model_validate({**artifacts.model_dump(), **broken})
        assert "artifact build" in str(refused.value)


@pytest.mark.parametrize("label", ["project\talias", "project\nalias", "project\u2028alias"])
def test_project_labels_cannot_split_search_records(tmp_path: Path, label: str) -> None:
    root, elan = _project(tmp_path)
    with pytest.raises(ProjectError, match="invalid project label"):
        open_project(root, label, elan=elan)


@pytest.mark.parametrize(("change", "message"), [
    (lambda root, elan: (root / "lakefile.toml").unlink(), "lakefile"),
    (lambda root, elan: __import__("shutil").rmtree(elan / "toolchains"), "elan toolchain install"),
])
def test_an_unusable_directory_is_refused_with_what_to_do(
    tmp_path: Path, change: Callable[[Path, Path], None], message: str,
) -> None:
    root, elan = _project(tmp_path)
    change(root, elan)
    with pytest.raises(ProjectError, match=message):
        open_project(root, elan=elan)


def test_a_dependency_outside_the_directory_is_refused(tmp_path: Path) -> None:
    (tmp_path / "elsewhere").mkdir()
    root, elan = _project(tmp_path, [{"type": "path", "name": "dep", "dir": "../elsewhere"}])
    with pytest.raises(ProjectError, match="dep"):
        open_project(root, elan=elan)


def test_stale_modules_are_all_named(tmp_path: Path) -> None:
    class Stale:
        def build_current(self, job: Path, module: str) -> bool:
            return module == "A"

    with pytest.raises(ProjectError, match="lake build B C"):
        require_built(Stale(), tmp_path, ["A", "B", "C"])  # type: ignore[arg-type]


@pytest.mark.lean
def test_provenance_reads_git_when_there_is_one(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    for key in [key for key in os.environ if key.startswith("GIT_")]:
        monkeypatch.delenv(key)
    monkeypatch.setenv("GIT_CONFIG_GLOBAL", "/dev/null")
    monkeypatch.setenv("GIT_CONFIG_NOSYSTEM", "1")
    root, elan = _project(tmp_path)
    monkeypatch.setattr(ProofView, "measure_project", lambda project, cache, modules: {m: f"id-{m}" for m in modules})
    absent = record(open_project(root, elan=elan), ["M"], tmp_path / "c")
    assert (absent.git_commit, absent.git_dirty) == (None, None)
    subprocess.run(["git", "init", "-q", str(root)], check=True)
    unborn = record(open_project(root, elan=elan), ["M"], tmp_path / "c")
    assert (unborn.git_commit, unborn.git_dirty) == (None, True)
    subprocess.run(["git", "-C", str(root), "add", "-A"], check=True)
    subprocess.run(["git", "-C", str(root), "-c", "user.email=a@b", "-c", "user.name=a", "commit", "-qm", "x"],
                   check=True)
    clean = record(open_project(root, elan=elan), ["M"], tmp_path / "c")
    assert clean.git_commit is not None and clean.git_dirty is False
    (root / "new.lean").touch()
    r = record(open_project(root, elan=elan), ["M"], tmp_path / "c")
    assert r.git_commit == clean.git_commit and r.git_dirty is True and r.closures == {"M": "id-M"}


@pytest.mark.lean
def test_git_provenance_uses_the_linked_index_and_only_the_nested_project(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    main = tmp_path / "main"
    main.mkdir()
    root, elan = _project(main)

    def git(cwd: Path, *args: str) -> str:
        return subprocess.check_output(["git", "-C", str(cwd), "-c", "user.email=a@b",
                                        "-c", "user.name=a", *args], text=True).strip()

    (main / "sibling").write_text("main\n")
    (main / ".gitignore").write_text("/proj/ignore-me\n")
    (main / ".gitattributes").write_text("/proj/notes text\n")
    (root / "notes").write_text("tracked notes\n")
    git(main, "init", "-q")
    git(main, "add", "proj", "sibling", ".gitignore", ".gitattributes")
    git(main, "commit", "-qm", "initial")
    linked = tmp_path / "linked"
    git(main, "worktree", "add", "-qb", "linked", str(linked))
    git(linked, "commit", "--allow-empty", "-qm", "linked HEAD")
    package = open_project(linked / root.name, elan=elan)
    calls: list[tuple[list[str], dict[str, object]]] = []
    run = subprocess.run

    def sandbox_run(command: list[str], **kwargs: object) -> subprocess.CompletedProcess[str]:
        calls.append((command, kwargs))
        return run(command, **kwargs)  # type: ignore[call-overload]

    main_head, linked_head = git(main, "rev-parse", "HEAD"), git(linked, "rev-parse", "HEAD")
    monkeypatch.setenv("REFUTO_TEST_HOST_SECRET", "not for the sandbox")
    monkeypatch.setattr(lean_module.subprocess, "run", sandbox_run)
    (linked / "sibling").write_text("not part of the Lake project\n")
    (package.root / "ignore-me").touch()
    clean = record(package, [], tmp_path / "cache")
    assert clean.git_commit == linked_head != main_head
    assert clean.git_dirty is False
    assert calls
    for argv, options in calls:
        assert argv[:4] == [*sandbox_command(), "none", "/checkout/proj"]
        mounts = argv[4:argv.index("--")]
        assert all(arg.startswith("ro:") for arg in mounts)
        assert not any(arg.startswith((f"ro:{linked}:", f"ro:{main}:")) for arg in mounts)
        assert f"ro:{linked / '.gitattributes'}:/checkout/.gitattributes" in mounts
        assert f"ro:{main / '.git'}:/git" in mounts
        assert options["stdin"] == subprocess.DEVNULL
        assert "REFUTO_TEST_HOST_SECRET" not in options["env"]  # type: ignore[operator]
    with monkeypatch.context() as real_git:
        real_git.setattr(lean_module.subprocess, "run", run)
        git(linked, "rm", "--cached", "-q", "proj/notes")
    assert record(package, [], tmp_path / "cache").git_dirty is True


def test_a_sandboxed_metadata_command_that_times_out_is_tried_once_more(monkeypatch: pytest.MonkeyPatch) -> None:
    """#384: on a loaded host one try of a sandboxed metadata command can time out; the next one finishes."""
    pauses: list[float] = []
    tries: list[list[str]] = []

    def run(command: list[str], **kwargs: object) -> subprocess.CompletedProcess[str]:
        tries.append(command)
        if len(tries) == 1:
            raise subprocess.TimeoutExpired(command, lean_module.METADATA_TIMEOUT)
        return subprocess.CompletedProcess(command, 0, "out", "")

    monkeypatch.setattr(lean_module.subprocess, "run", run)
    monkeypatch.setattr(lean_module.time, "sleep", pauses.append)
    assert lean_module.run_metadata(["git", "status"], env={}).stdout == "out"
    assert tries == [["git", "status"]] * 2 and pauses == list(lean_module.METADATA_BACKOFF)


def test_git_provenance_that_times_out_on_every_try_names_the_command(tmp_path: Path,
                                                                      monkeypatch: pytest.MonkeyPatch) -> None:
    """#384: the sandboxed Git provenance of an audit's project gives up with SandboxTimeout, naming the command
    and the time spent, not with a bare TimeoutExpired."""
    root = tmp_path / "checkout"
    (root / ".git").mkdir(parents=True)

    def run(command: list[str], **kwargs: object) -> subprocess.CompletedProcess[str]:
        raise subprocess.TimeoutExpired(command, lean_module.METADATA_TIMEOUT)

    monkeypatch.setattr(lean_module.subprocess, "run", run)
    monkeypatch.setattr(lean_module, "METADATA_BACKOFF", (0.0,))
    with pytest.raises(lean_module.SandboxTimeout, match="timed out 2 times") as failure:
        project_module._git_provenance(root)
    assert "git" in str(failure.value) and "rev-parse --verify --quiet HEAD" in str(failure.value)


def test_changed_names_the_modules_whose_closure_moved() -> None:
    base = ProjectRecord(path="/p", git_commit=None, git_dirty=None, toolchain=TOOLCHAIN, manifest_sha256="m",
                         closures={"A": "1", "B": "2"})
    assert changed(base, base.model_copy(update={"closures": {"A": "1", "B": "3"}})) == ["B"]


@pytest.mark.parametrize(("lake_exit", "expected"), [(3, proof_view.BuildUnavailable), (1, lean_module.LeanInvocationError)])
def test_only_lake_out_of_date_classifies_the_project_build_as_unavailable(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, lake_exit: int, expected: type[Exception],
) -> None:
    root, elan = _project(tmp_path)
    package = open_project(root, elan=elan)
    closure = "toolchain\tLean (version test)\nFixture\t/work/project/.lake/build/lib/lean/Fixture.olean\n"
    results = iter([(0, closure, ""), (lake_exit, "", "Lake or sandbox diagnostic")])

    def run(command: list[str], **kwargs: object) -> subprocess.CompletedProcess[str]:
        code, stdout, stderr = next(results)
        return subprocess.CompletedProcess(command, code, stdout, stderr)

    monkeypatch.setattr(proof_view.subprocess, "run", run)
    with pytest.raises(expected) as failure:
        ProofView.prepare(package, tmp_path / "cache", ("Fixture",), (), None)
    assert type(failure.value) is expected


@pytest.mark.parametrize(("started", "diagnostic", "expected"), [
    (True, "refuto.closure moved: /work/project/M.olean\n", proof_view.BuildUnavailable),
    (True, "other launch error\n", lean_module.LeanInvocationError),
    (False, "refuto.closure moved: /work/project/M.olean\n", lean_module.LeanInvocationError),
])
def test_only_a_graph_read_move_with_a_started_runner_indicates_a_changed_build(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, started: bool, diagnostic: str, expected: type[Exception],
) -> None:
    root, elan = _project(tmp_path)
    package = open_project(root, elan=elan)
    result = subprocess.CompletedProcess([], 4, "toolchain\tLean (version test)\n" if started else "", diagnostic)
    monkeypatch.setattr(proof_view.subprocess, "run", lambda *_, **__: result)
    with pytest.raises(expected) as failure:
        ProofView.measure_project(package, tmp_path / "cache", ("M",))
    assert type(failure.value) is expected


def test_source_changed_during_hash_is_typed_as_unavailable(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    root, elan = _project(tmp_path)
    package = open_project(root, elan=elan)
    artifact = root / "Fixture.olean"
    artifact.write_bytes(b"original")
    digest = proof_view.hashlib.file_digest

    def change(stream, algorithm):  # type: ignore[no-untyped-def]
        result = digest(stream, algorithm)
        artifact.write_bytes(b"rebuilt during hashing")
        return result

    monkeypatch.setattr(proof_view, "_closure", lambda *_: {})
    monkeypatch.setattr(proof_view, "_inputs", lambda *_: {Path("Fixture.olean"): artifact})
    monkeypatch.setattr(proof_view.hashlib, "file_digest", change)
    with pytest.raises(proof_view.BuildUnavailable, match="changed while hashing"):
        ProofView.prepare(package, tmp_path / "cache", ("Fixture",), (), None)


def test_hash_only_measure_rechecks_already_hashed_input(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    root, elan = _project(tmp_path)
    package = open_project(root, elan=elan)
    artifact, lean_artifact = root / "Fixture.olean", root / "Lean.olean"
    artifact.write_bytes(b"original")
    lean_artifact.touch()
    inputs = {Path("lib/lean/Lean.olean"): lean_artifact, Path("lib/lean/Fixture.olean"): artifact}
    digest = proof_view._digest

    def closure(up: object, toolchain: Path, imports: tuple[str, ...], overlay: None,
                graph: proof_view._Graph) -> dict[str, str]:
        for path in inputs.values():
            info = path.stat()
            graph[path.stem] = info.st_size, info.st_mtime_ns, []
        return {path.stem: str(path) for path in inputs.values()}

    def change(path: Path, stamp: proof_view.Stamp) -> bytes:
        result = digest(path, stamp)
        if path == artifact:
            path.write_bytes(b"rebuilt after hashing")
        return result

    monkeypatch.setattr(proof_view, "_closure", closure)
    monkeypatch.setattr(proof_view, "_inputs", lambda *_: inputs)
    monkeypatch.setattr(proof_view, "_digest", change)
    with pytest.raises(proof_view.BuildUnavailable, match="changed while measuring"):
        ProofView.measure_project(package, tmp_path / "cache", ("Fixture",))


def test_measuring_each_closure_names_the_one_whose_input_vanished(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    root, elan = _project(tmp_path)
    package = open_project(root, elan=elan)
    files = {name: root / f"{name}.olean" for name in ("Lean", "A", "B")}
    for name in ("Lean", "A"):
        files[name].write_bytes(name.encode())

    def closure(up: object, toolchain: Path, imports: tuple[str, ...], overlay: None,
                graph: proof_view._Graph) -> dict[str, str]:
        for name, path in files.items():
            info = path.stat() if path.exists() else None
            graph[name] = (info.st_size, info.st_mtime_ns, []) if info else (0, 0, [])
        return {name: str(path) for name, path in files.items()}

    def inputs(modules: dict[str, str], *_: object) -> dict[Path, Path]:
        return {Path(f"lib/lean/{name}.olean"): files[name] for name in modules}

    monkeypatch.setattr(proof_view, "_closure", closure)
    monkeypatch.setattr(proof_view, "_inputs", inputs)
    identities, failures = ProofView.measure_each(package, tmp_path / "cache", ("A", "B"))
    assert list(identities) == ["A"] and list(failures) == ["B"]
    assert failures["B"] == f"cannot read {files['B']}: No such file or directory"
    with pytest.raises(FileNotFoundError):
        ProofView.measure_project(package, tmp_path / "cache", ("A", "B"))


def test_a_dependency_inside_the_directory_is_a_package(tmp_path: Path) -> None:
    root, elan = _project(tmp_path, [{"type": "git", "name": "batteries"}])
    (root / ".lake" / "packages" / "batteries").mkdir(parents=True)
    p = open_project(root, elan=elan)
    assert project_module.has_package(p, "batteries") and not project_module.has_package(p, "mathlib")


def test_a_git_dependency_is_checked_out_under_its_unescaped_name(tmp_path: Path) -> None:
    root, elan = _project(tmp_path, [{"type": "git", "name": "«doc-gen4»"}])
    (root / ".lake" / "packages" / "doc-gen4").mkdir(parents=True)
    assert project_module.has_package(open_project(root, elan=elan), "«doc-gen4»")


def test_a_git_dependency_without_its_subdirectory_is_refused(tmp_path: Path) -> None:
    root, elan = _project(tmp_path, [{"type": "git", "name": "mathlib", "subDir": "Mathlib4"}])
    (root / ".lake" / "packages" / "mathlib").mkdir(parents=True)
    with pytest.raises(ProjectError, match="mathlib"):
        open_project(root, elan=elan)
    (root / ".lake" / "packages" / "mathlib" / "Mathlib4").mkdir()
    open_project(root, elan=elan)


def test_lean_runs_in_the_project_with_its_own_toolchain(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.delenv("REFUTO_LAKE_CACHE", raising=False)
    root, elan = _project(tmp_path)
    p = open_project(root, elan=elan)
    seen: list[tuple[list[str], dict[str, object]]] = []
    lean = object.__new__(Lean)
    lean.base, lean.up, lean.cache = "/lib", p, tmp_path / "cache"
    lean.cache.mkdir()
    child = MagicMock()
    child.__enter__.return_value = child
    child.communicate.return_value = (f"{STARTED}\n", "")
    child.returncode = 0
    monkeypatch.setenv("REFUTO_TEST_HOST_SECRET", "not for the sandbox")
    monkeypatch.setenv("REFUTO_STAGE0_RUNTIME", "docker")
    monkeypatch.setenv("REFUTO_STAGE0_IMAGE", "test-stage0:custom")
    monkeypatch.setattr(lean_module.subprocess, "Popen", lambda cmd, **kw: seen.append((cmd, kw)) or child)
    lean._timed(tmp_path, [], "true", "x.log")
    argv, kwargs = seen[0]
    assert argv[:9] == [*sandbox_command(), "none", "/work/project",
                        f"ro:{root.resolve()}:/work/project", f"ro:{p.toolchain_dir}:/toolchain",
                        f"rw:{tmp_path}/cache/home:/work/home", f"rw:{tmp_path}:/job", "--"]
    assert argv[-1] == f"echo {shlex.quote(STARTED)}; export PATH=/toolchain/bin:$PATH; true"
    assert kwargs["stdin"] == subprocess.DEVNULL
    assert kwargs["env"] == {"PATH": os.defpath, "LANG": "C.UTF-8", "REFUTO_STAGE0_NO_HOST_TLS": "1",
                             "REFUTO_STAGE0_RUNTIME": "docker", "REFUTO_STAGE0_IMAGE": "test-stage0:custom"}


def test_a_project_proof_key_names_its_toolchain(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    root, elan = _project(tmp_path)
    p = open_project(root, elan=elan)
    binder = Binder(name="n", info="explicit", is_prop=False, type="Nat", type_spec=FixedType(name="Nat"))
    target = Target("fixture", "Fixture.claim", "fixture")
    ts = TargetSet("fixture", "proj", [], {"fixture": "theorem claim : ∀ n : Nat, n = 0 := sorry"}, [target])
    job = refute_job(ts, target, Signature(universes=0, binders=(binder,), definitions=()), catalog_context="c")
    c = ProofChecker(job, p, tmp_path / "views")
    monkeypatch.setattr(c, "_open_view", lambda: (ProofView(tmp_path, "identity"), proof_module.LeanWork()))
    assert c._input_key == proof_module._key("refuto.proof.inputs.v2", "proj", ["project", TOOLCHAIN],
                                             "identity", list(job.imports), [])


@pytest.mark.lean
def test_provenance_measures_the_real_view_without_snapshotting_and_checks_custom_build_dir(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    modules = ["Fixture.Challenge", "Fixture.Solution"]
    root = tmp_path / "project"
    shutil.copytree(FIXTURES / "project", root)
    lakefile = root / "lakefile.toml"
    lakefile.write_text('buildDir = "custom-build"\n' + lakefile.read_text())
    lake_build(root)
    p = open_project(root, elan=STAGE0_ELAN)
    lean = Lean(p, tmp_path / "cache")
    require_built(lean, tmp_path / "job", modules)
    before = record(p, modules, tmp_path / "views")
    assert not (tmp_path / "views").exists()
    view = ProofView.prepare(p, tmp_path / "snapshots", ("Lean", "Fixture.Solution"), (), None)
    assert before.closures["Fixture.Solution"] == view.identity and view.root.is_dir()
    assert record(p, modules, tmp_path / "views").closures == before.closures
    resolve = proof_view._closure

    def move_after_resolving(*args: object) -> dict[str, str]:
        paths = resolve(*args)  # type: ignore[arg-type]
        artifact = p.root / Path(paths["Fixture.Solution"]).relative_to(p.inside)
        before = artifact.stat()
        os.utime(artifact, ns=(before.st_atime_ns, before.st_mtime_ns + 1))
        return paths

    with monkeypatch.context() as patch:
        patch.setattr(proof_view, "_closure", move_after_resolving)
        with pytest.raises(proof_view.BuildUnavailable, match="changed after resolving its imports"):
            record(p, modules, tmp_path / "views")
    solution = p.root / "Fixture" / "Solution.lean"
    solution.write_text(solution.read_text() + "theorem Fixture.extra : True := trivial\n")
    with pytest.raises(ProjectError) as stale:
        require_built(lean, tmp_path / "job", modules)
    assert str(stale.value) == "build the project first: lake build Fixture.Solution"
    with pytest.raises(proof_view.BuildUnavailable):
        record(p, modules, tmp_path / "views")
    lake_build(p.root)
    assert changed(before, record(p, modules, tmp_path / "views")) == ["Fixture.Solution"]


def test_a_project_mounts_the_lake_cache_named_in_the_environment(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    root, elan = _project(tmp_path)
    cache = tmp_path / "lake-cache"
    cache.mkdir()
    monkeypatch.setenv("REFUTO_LAKE_CACHE", str(cache))
    p = open_project(root, elan=elan)
    assert p.lake_cache == cache.resolve()
    assert p.roots()["/lake-cache"] == cache.resolve()
    assert cache.resolve() in p.protected()


def test_a_lake_cache_that_is_not_a_directory_is_refused(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    root, elan = _project(tmp_path)
    monkeypatch.setenv("REFUTO_LAKE_CACHE", str(tmp_path / "absent"))
    with pytest.raises(ProjectError, match="lake cache"):
        open_project(root, elan=elan)


def test_the_sandbox_names_the_lake_cache(tmp_path: Path) -> None:
    root, elan = _project(tmp_path)
    cache = tmp_path / "lake-cache"
    cache.mkdir()
    p = open_project(root, elan=elan, lake_cache=cache)
    lean_cache = tmp_path / "lean-cache"
    lean_cache.mkdir()
    (lean_cache / f"lean_path.{p.cache_key}").write_text("/work/project/lib\n")
    script = Lean(p, lean_cache).script("lake build --no-build")
    assert "LAKE_CACHE_DIR=/lake-cache" in script
    assert "PATH=/toolchain/bin:$PATH" in script


@pytest.mark.lean
def test_the_sandbox_sees_the_lake_cache(tmp_path: Path) -> None:
    root = built_fixture(tmp_path)
    cache = tmp_path / "lake-cache"
    (cache / "artifacts").mkdir(parents=True)
    p = open_project(root, elan=STAGE0_ELAN, lake_cache=cache)
    lean = Lean(p, tmp_path / "lean-cache")
    job = tmp_path / "job"
    job.mkdir()
    res = lean._timed(job, [], "lake env printenv LAKE_CACHE_DIR", "cache.log")
    assert res.returncode == 0
    assert res.output.strip() == "/lake-cache"
