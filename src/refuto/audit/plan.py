"""Plan an audit of a prebuilt Lake project: resolve and validate its inputs without writing to the project or the
run directory; audit/project.py supervises the planned audit."""
from __future__ import annotations

import tempfile
from collections import defaultdict
from collections.abc import Collection, Sequence
from dataclasses import dataclass
from pathlib import Path

from pydantic import BaseModel, ConfigDict, TypeAdapter

from .. import manifest
from ..checks import dispatch, reference, statement_prove
from ..checks.subjects import FULL_NAME_HINT, Subject, SubjectError, TargetError, classify, discover, name_parts
from ..checks.subjects import split_target
from ..checks.megatheorems import cited_result, is_megatheorem_subject
from ..kernel import targets
from ..kernel.lean import Lean
from ..kernel.project import ArtifactBuild, Project, ProjectError, ProjectRecord, open_artifacts, open_project, record
from ..kernel.project import require_built, require_compiled, require_imports_built
from ..kernel.proof_view import BuildUnavailable
from ..kernel.supplemental_build import CompileStale, Supplementer
from ..kernel.retain import Theory
from ..release import bindings, edits
from ..release.published import Declaration, Inventory
from . import subject
from .config import AuditConfig, ConfigError, EditsTable, load, with_theory

REFERENCES_FILE: str = "references.json"
SHAPES_FILE: str = "shapes.json"
_SHAPES = TypeAdapter(list[dispatch.OracleRecord])


class Artifacts(BaseModel):
    """An artifact build's inputs beside its first directory: the elan toolchain it was compiled with, and the further
    import directories, searched in order after the first."""

    model_config = ConfigDict(extra="forbid", frozen=True)

    toolchain: str
    import_dirs: tuple[Path, ...] = ()


@dataclass(frozen=True)
class AuditPlan:
    project: Project
    config: AuditConfig
    subjects: list[Subject]
    declarations: list[Declaration]
    references: list[bindings.Reference]
    provenance: ProjectRecord
    config_bytes: bytes | None  # the TOML the plan was read from; None when the config was built from flags
    oracle_bytes: dict[Path, bytes]
    recipe_files: dict[Path, bytes]
    dispatch_files: dict[Path, bytes]
    mathlib: bool


def target_modules(declarations: Sequence[Declaration]) -> list[str]:
    """The deduplicated Lake targets, in declaration order."""
    return list(dict.fromkeys(m for d in declarations for m in (*d.challenge_modules, d.solution_module)))


def scratch(project: Project) -> tempfile.TemporaryDirectory[str]:
    """Keep preflight and provenance probes out of the audited directory even under TMPDIR."""
    tmp = Path(tempfile.gettempdir()).resolve()
    parent = project.root.parent if tmp.is_relative_to(project.root) else tmp
    return tempfile.TemporaryDirectory(prefix="refuto-audit-", dir=parent)


def _missing_input(project: Project, error: OSError) -> bool:
    if error.filename is None:
        return False
    missing = Path(error.filename).absolute()
    inputs = project.protected() if isinstance(project, ArtifactBuild) else (project.root, project.toolchain_dir)
    return any(missing.is_relative_to(path) for path in inputs)


def _recipes(cfg: AuditConfig, lean: Lean, work: Path) -> tuple[AuditConfig, dict[Path, bytes], list[str]]:
    """Resolve recipes and their selected evidence against a private copy before creating OUT."""
    files: dict[Path, bytes] = {}
    modules: list[str] = []
    resolved: list[EditsTable] = []
    for n, entry in enumerate(cfg.edits, 1):
        root = Path("recipes") / f"{n:04d}"
        name = entry.sample.name

        def copy(source: Path, destination: Path) -> None:
            data = source.read_bytes()
            files[destination] = data
            path = work / destination
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)

        try:
            copy(entry.sample, root / name)
            recipe = edits.recipe(work / root / name)
            generated = Path("generated") / f"{entry.sample.stem}.toml"
            guarded = Path("generated/guarded") / generated.name
            if entry.selection in ("all", "generated", "folded"):
                try:
                    copy(entry.sample.parent / generated, root / generated)
                except FileNotFoundError:
                    # Standalone hand recipes need no generated catalog. An explicit selection is strict.
                    if "selection" in entry.model_fields_set or not recipe.hand:
                        raise
                    entry = entry.model_copy(update={"selection": "hand"})
            resolved.append(entry)
            selections = {entry.selection}
            if cfg.audit.guarded_edits:
                selections.add("guarded")
            if selections & {"guarded", "folded"} and (entry.sample.parent / guarded).is_file():
                copy(entry.sample.parent / guarded, root / guarded)
            for selection in sorted(selections):
                edits.validate_edit_ids(edits.edits_of(recipe, selection))
            for source in recipe.chain:
                if not edits.package_source(lean.up, source).is_file():
                    raise ValueError(f"missing project source {source}")
            chain, _ = edits.chain_layout(lean, work / "recipe-builds", recipe.chain)
            modules.extend(path.removesuffix(".lean").replace("/", ".") for path in chain)
        except (FileNotFoundError, NotADirectoryError, manifest.Bad, ValueError) as exc:
            raise ConfigError(f"{entry.sample}: {exc}") from exc
    return cfg.model_copy(update={"edits": tuple(resolved)}), files, modules


def plan(directory: Path, config: Path, *, source: bytes | None = None, theory: Theory | None = None,
         compile_stale: CompileStale | None = None) -> AuditPlan:
    """Resolve and validate the audit inputs of a TOML config, with the `theory` and `compile_stale` flags give,
    without writing to the project or destination."""
    config = config.absolute()
    try:
        config_bytes = config.read_bytes() if source is None else source
    except OSError as exc:
        raise ConfigError(f"{config}: {exc}") from exc
    return prepare(directory, with_theory(load(config, source=config_bytes), theory), config_bytes=config_bytes,
                   compile_stale=compile_stale)


def _split_target(target: str) -> tuple[tuple[str, ...] | None, tuple[str, ...]]:
    """A target's module and theorem as Lean names (`name_parts`), split at the first colon outside «» quotes."""
    module, theorem = split_target(target)
    if module is not None and (not module or not theorem):
        raise TargetError(f"invalid target {target!r}: expected Module:Theorem or Theorem", FULL_NAME_HINT)
    try:
        return (None if module is None else name_parts(module)), name_parts(theorem)
    except SubjectError as exc:
        raise TargetError(f"invalid target {target!r}: {exc}", FULL_NAME_HINT) from exc


def _declaration_key(declaration: Declaration) -> tuple[tuple[str, ...], tuple[str, ...]]:
    return name_parts(declaration.solution_module), name_parts(declaration.theorem)


def select(project: Project, found: Sequence[Declaration], names: Sequence[str]) -> list[Declaration]:
    """The declarations the targets `names` name, in target order; with no targets, all of `found`.

    `Module:Theorem` names a discovered declaration whose solution or challenge module is `Module`, or else the
    theorem in that module as an explicit declaration; a bare `Theorem` names the one discovered declaration of that
    theorem. Targets split at the first colon outside «» quotes and compare as Lean names, so `Foo.«bar»` and
    `Foo.bar` are one target; a theorem is never matched by a suffix of its name. An explicit target selects only
    itself: the comparator's other entries are left out."""
    if not names:
        return list(found)
    selected: list[Declaration] = []
    keys: set[tuple[tuple[str, ...], tuple[str, ...]]] = set()
    for target in names:
        module, theorem = _split_target(target)
        matches = [d for d in found if name_parts(d.theorem) == theorem
                   and (module is None
                        or module in (name_parts(m) for m in (d.solution_module, *d.challenge_modules)))]
        if not matches and module is not None:
            matches = discover(project.root, project.label, (), (target,), ())
        if not matches:
            raise TargetError(f"unknown target {target}: no comparator entry has this theorem",
                              "give it as Module:Theorem, with the theorem's full Lean name (`Foo.Basic:"
                              "Foo.main`), or name a theorem of the comparator file")
        if len(matches) > 1:
            raise TargetError(f"ambiguous target {target}: "
                              f"{', '.join(f'{d.solution_module}:{d.theorem}' for d in matches)}",
                              "give it as Module:Theorem with one of these modules")
        if _declaration_key(matches[0]) not in keys:
            keys.add(_declaration_key(matches[0]))
            selected.append(matches[0])
    return selected


def _lean_reference(path: Path, project: Project, selected: Sequence[Declaration], work: Path) -> Path:
    """A one-entry binding manifest that binds the `.lean` reference `path` to the one selected target."""
    if len(selected) != 1:
        raise TargetError(f"{path}: a .lean reference binds one target, and {len(selected)} are selected",
                          "select one target with --target, or give a JSON binding manifest for several")
    [declaration] = selected
    manifest_path = work / "lean-reference.json"
    manifest_path.write_text(bindings.References(references=[bindings.Reference(
        upstream=project.label, solution_module=declaration.solution_module, theorem=declaration.theorem,
        oracle=path.absolute())]).model_dump_json(indent=2) + "\n")
    return manifest_path


def prepare(directory: Path, cfg: AuditConfig, *, config_bytes: bytes | None,
            selected: Sequence[str] = (), module: str | None = None, artifacts: Artifacts | None = None,
            compile_stale: CompileStale | None = None) -> AuditPlan:
    """Resolve and validate the inputs of `cfg`, with paths already resolved, for the `selected` targets.

    `audit` reads `cfg` from TOML (`plan`); `test` and the Python API build it from flags. `module` restricts the
    targets to those of one module. With `artifacts`, `directory` is not a Lake project but the first of the compiled
    import directories (`ArtifactBuild`): no source is read, so a reference or edits are refused, and steps 2 and 3 of
    each proved target are left out with the reason `no-source`. With `compile_stale`, the targets, oracle imports
    and proof imports that Lake finds stale are compiled once into Refuto's store (kernel/supplemental_build.py),
    and the plan's project searches them first; without it a stale build is refused (`StaleBuild`). Nothing is
    written to the project or the destination."""
    if cfg.planted is not None:
        raise ConfigError("[planted] requires the planted audit runner")
    if compile_stale is not None:
        if artifacts is not None:
            raise ConfigError("--compile-stale is for a Lake project: an artifact build is tested as supplied")
    if artifacts is None:
        project = open_project(directory, cfg.project.name)
    else:
        project = open_artifacts([directory, *artifacts.import_dirs], artifacts.toolchain, cfg.project.name)
        # Reading a reference resolves its imports against the sources, and an edit rebuilds a source module.
        if cfg.subjects.references is not None or cfg.edits or cfg.audit.guarded_edits:
            raise ConfigError("an artifact build has no sources: a reference and edits need a Lake project")
        if cfg.protection:
            raise ConfigError("an artifact build has no sources: a protection run compiles its interface against a "
                              "Lake project")
    selection = cfg.subjects
    all_declarations = discover(project.root, project.label, selection.comparator, selection.declarations, (),
                                required=not selected)
    known = {d.theorem for d in all_declarations}
    missing = set(selection.only) - known
    if missing:
        raise SubjectError(f"unknown theorem(s) in only: {', '.join(sorted(missing))}")
    found = select(project, [d for d in all_declarations if not selection.only or d.theorem in selection.only],
                   selected)
    if module is not None:
        try:
            wanted = name_parts(module)
        except SubjectError as exc:
            raise TargetError(f"invalid module {module!r}: {exc}", "give --module a Lean module name") from exc
        found = [d for d in found if wanted in (name_parts(m) for m in (d.solution_module, *d.challenge_modules))]
        if not found:
            raise TargetError(f"no target in module {module}",
                              "name one with --target and the theorem's full Lean name, or give another --module")
    all_declarations = [*all_declarations, *(d for d in found if d not in all_declarations)]
    modules = target_modules(found)
    with scratch(project) as tmp:
        work = Path(tmp)
        supplementer = (Supplementer(project, work / "supplement", compile_stale) if compile_stale is not None
                        else None)

        def supplemented(needed: Sequence[str]) -> tuple[Project, Lean]:
            """The project and its Lean once the stale modules of `needed` are compiled; as they were without
            --compile-stale."""
            if supplementer is None:
                return project, lean
            found = supplementer.ensure(needed)
            return found, (lean if found == project else Lean(found, work / "cache"))

        lean = Lean(project, work / "cache")
        if isinstance(project, ArtifactBuild):
            require_compiled(project, modules)
        else:
            project, lean = supplemented(modules)
            require_built(lean, work / "builds", modules)
        initial = _capture(project, modules, work)
        subjects = classify(lean, work / "classify", found)
        subjects = [row.model_copy(update={"citation": cited_result(project.root, row.declaration.solution_module,
                                                                    row.declaration.theorem)})
                    if is_megatheorem_subject(row.declaration.theorem, row.foreign_axioms) else row
                    for row in subjects]
        refs: list[bindings.Reference] = []
        sources: dict[Path, bytes] = {}
        eligible = {_key(row.declaration) for row in subjects
                    if row.kind == "proved" or (bool(row.foreign_axioms) and not row.unfinished)}
        if selection.references is not None:
            manifest_path = (_lean_reference(selection.references, project, found, work)
                             if selection.references.suffix == ".lean" else selection.references)
            inventory = Inventory(release_commits={project.label: ""}, declarations=all_declarations)
            try:
                refs, sources = bindings.read_references(manifest_path, inventory, subset=True,
                                                         label=project.label, active=eligible)
            except (FileNotFoundError, NotADirectoryError, ValueError) as exc:
                raise SubjectError(f"{selection.references}: {exc}") from exc
        referenced = {ref.key() for ref in refs}
        mathlib = ("statement" in cfg.audit.steps
                   and any(not _uses_binding_audit(row, referenced) for row in subjects)
                   and subject.open_uses_mathlib(project, lean))
        oracle_imports = [m for path, data in sources.items()
                          for m in targets.oracle(path, text=data.decode(), upstream=project.label).imports]
        cfg, recipe_files, recipe_imports = _recipes(cfg, lean, work)
        imports = [m for m in dict.fromkeys([*oracle_imports, *recipe_imports, *(["Mathlib"] if mathlib else [])])
                   if m not in modules]
        if imports:
            project, lean = supplemented(imports)
            require_imports_built(lean, work / "imports", imports)
        provenance = _capture(project, [*modules, *imports], work)
        _same_build(initial, provenance, modules)

        saved_refs = write_references(work, refs, sources)
        dispatch_files = dispatch_references(work, project, [row.declaration for row in subjects], saved_refs)
        if saved_refs and "statement" in cfg.audit.steps:
            inventory = Inventory(release_commits={project.label: ""}, declarations=all_declarations)
            tactic_imports = tuple(m for m in statement_prove.TACTIC_IMPORTS if subject.compiled_import(project, lean, m))
            jobs = statement_prove.jobs_of(work / REFERENCES_FILE, work / SHAPES_FILE, inventory,
                                           subset=True, label=project.label, tactic_imports=tactic_imports)
            extra = list(dict.fromkeys(m for job in jobs for m in statement_prove.file_imports(job, label=project.label)
                                       if m not in provenance.closures))
            if extra:
                project, lean = supplemented(extra)
                require_imports_built(lean, work / "proof-imports", extra)
        else:
            extra = []
        if saved_refs:
            try:
                checked = _capture(project, [*modules, *imports, *extra], work)
            except ProjectError as exc:
                if not extra:
                    raise
                raise ProjectError(f"build the project and install the statement proof imports "
                                   f"({', '.join(extra)}) before auditing: {exc}") from exc
            _same_build(provenance, checked, [*modules, *imports])
            provenance = checked
    return AuditPlan(project, cfg, subjects, all_declarations, refs, provenance, config_bytes,
                     sources, recipe_files, dispatch_files, mathlib)


def _capture(project: Project, modules: Sequence[str], work: Path) -> ProjectRecord:
    try:
        return record(project, modules, work / "provenance")
    except (BuildUnavailable, FileNotFoundError, NotADirectoryError) as exc:
        if isinstance(exc, OSError) and not _missing_input(project, exc):
            raise
        raise ProjectError(str(exc)) from exc


def _same_build(before: ProjectRecord, after: ProjectRecord, modules: Sequence[str]) -> None:
    moved = [module for module in modules if before.closures.get(module) != after.closures.get(module)]
    if moved or (before.toolchain, before.manifest_sha256) != (after.toolchain, after.manifest_sha256):
        raise ProjectError(f"project build changed during preflight: {', '.join(moved or modules)}")


def _key(declaration: Declaration) -> tuple[str, str, str]:
    return declaration.upstream, declaration.solution_module, declaration.theorem


def _uses_binding_audit(selected: Subject, referenced: Collection[tuple[str, str, str]]) -> bool:
    """Proved subjects, and foreign-axiom subjects bound in `referenced`, run the binding audit."""
    return selected.kind == "proved" or (
        bool(selected.foreign_axioms) and not selected.unfinished and _key(selected.declaration) in referenced)


def write_references(out: Path, references: Sequence[bindings.Reference], sources: dict[Path, bytes]
                     ) -> list[bindings.Reference]:
    """Snapshot oracle bytes and write the corresponding OUT-relative binding manifest."""
    paths: dict[Path, Path] = {}
    for n, (oracle, source) in enumerate(sources.items(), 1):
        relative = Path("oracles") / f"{n:04d}" / oracle.name
        path = out / relative
        path.parent.mkdir(parents=True)
        path.write_bytes(source)
        paths[oracle] = relative
    refs = [r.model_copy(update={"oracle": paths[r.oracle]}) for r in references]
    (out / REFERENCES_FILE).write_text(bindings.References(references=refs).model_dump_json(indent=2) + "\n")
    return refs


def dispatch_references(out: Path, project: Project, declarations: Sequence[Declaration],
                        refs: Sequence[bindings.Reference], *, planted: bool = False) -> dict[Path, bytes]:
    by_key = {_key(row): row for row in declarations}
    oracles: dict[Path, list[Declaration]] = defaultdict(list)
    for ref in refs:
        oracles[ref.oracle].append(by_key[ref.key()])
    shapes: list[dispatch.OracleRecord] = []
    files: dict[Path, bytes] = {}
    for n, (oracle, rows) in enumerate(oracles.items(), 1):
        destination = out / "dispatch" / f"{n:04d}"
        ts = targets.oracle(out / oracle, upstream=project.label)
        if planted:
            # A planted oracle may import the recipe's chain directly, without a Comparator challenge.
            destination.mkdir(parents=True)
            (destination / "published.json").write_text(rows[0].model_dump_json(indent=2) + "\n")
            release = reference.Release(Lean(project, destination / "cache"), None, rows[0])
        else:
            release = reference.prepare_project(ts, project, rows[0], destination)
        try:
            shapes.append(dispatch.oracle_record(ts, release, destination, [d.theorem for d in rows], oracle.as_posix()))
        except dispatch.ReferenceContentError as exc:
            log = destination / "shape" / "lean.log"
            details = log.read_text() if log.is_file() else str(exc)
            raise SubjectError(f"{oracle}: reference claim did not elaborate\n{details}") from exc
        for relative in ("published.json", "shape/Batch.lean", "shape/lean.log"):
            path = destination / relative
            if path.is_file():
                files[path.relative_to(out)] = path.read_bytes()
    data = _SHAPES.dump_json(shapes, indent=2) + b"\n"
    (out / SHAPES_FILE).write_bytes(data)
    files[Path(SHAPES_FILE)] = data
    return files
