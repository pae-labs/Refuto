"""Edits of one upstream definition, and whether the upstream proof still compiles under one.

An edit is a `sed --sandbox` program from a sample's manifest: the hand-picked
`[[mutation.edit]]` entries and the generated ones of samples/generated/,
after an `identity` row without any edit. The planted dataset
(datasets/planted.py) and the separation direction of the statement step
(checks/statement_separate.py) apply them to the first file of
`[mutation].chain`.

Guarded edits (`guarded`, samples/generated/guarded/<sample>.toml, written by
`mutate.py guarded`) change a predicate at one value of its first explicit
natural-number parameter only: `if p = v then True else <body>` (accept) or
`False` (reject), at a value v that no source file of the release applies the
predicate to as a literal. They are a selection of their own: `all` stays the
hand-picked and generated edits, as the archived runs read them.

With `ProofCheck`, the upstream proof is compiled under the edit too:
  import  the solution imports the edited module (openai/math): the modules
          between them are recompiled on the overlay, imports first, and the
          build output of the other modules the solution needs is copied there;
  copy    the solution carries its own copy of the definitions
          (openai/ten-proofs): the edit is applied to that copy, on the one
          line equal to the line it changed in the chain file, and the
          solution file is compiled alone; `n/a` if that line is not unique.
The solution's import graph comes from one Lean process (Imports.lean,
`read_imports`); asking Lean once per module took about two seconds a module,
half an hour for a development of 800 modules before the first edit.

`duplicate_of` finds an edit that gives a definition file byte-identical to
the one of an earlier row (some generated edits repeat a hand edit).
"""
from __future__ import annotations

import hashlib
import shutil
import subprocess
import tomllib
from collections.abc import Sequence
from concurrent.futures import FIRST_COMPLETED, Future, ThreadPoolExecutor, wait
from dataclasses import dataclass
from pathlib import Path
from typing import Literal, Protocol, Self

from pydantic import BaseModel, ConfigDict, Field, PrivateAttr, field_validator, model_validator

from .. import manifest
from ..data_paths import generated_dir, samples_dir
from ..kernel.lean import (SUPPLEMENT_INSIDE, Lean, LeanInvocationError, Package, Upstream, artifact_files,
                           module_file, reached)
from ..kernel.supplement import package_of

type EditSelection = Literal["none", "hand", "generated", "all", "guarded", "folded"]
type GuardReplacement = Literal["accept", "reject"]
# The parameter types a guard can select a value of: numbers by their type, collections by their former.
type GuardDomain = Literal["Nat", "Int", "Rat", "Real", "Finset", "Set", "List"]
# The parameters a specialization witness (checks/witness_guards.py) selects a catalog object of: a type variable, a
# function space, a structure.
type WitnessKind = Literal["type", "function", "structure"]
IMPORTS = Path(__file__).with_name("Imports.lean")
IMPORTS_END: str = "refuto.imports.end"


class _Model(BaseModel):
    model_config = ConfigDict(extra="forbid", frozen=True)


class GuardChoice(_Model):
    """The value a guard selects on a parameter beyond `Nat`: the same object in the edit, the premise
    filter, the search and the guard-use diagnostic.

    `slot` names the value independently of how Lean prints it (`neg-one`, `half`, `empty`), and the
    edit's identifier uses it. `term` is the literal in the edit, typed by the parameter (`-1`,
    `1/2`, `∅`, `[]`). `key` is the catalog's key for the object in an attempted assignment
    (`-1:ℤ`, `1/2:ℝ`, `{}`, `List.nil()`); `number` is its exact value, None for a collection.

    A specialization witness selects a catalog object of a type variable, a function space or a structure (its
    `WitnessKind` is the domain): `slot` is its rank among the witnesses (`w0`), or `card-<n>` for a size guard on
    `α : Type u` (`Nat.card α = n`, recording the first pool type of that size), `term` and `key` the catalog's
    term and key (`Fin 2`), and `number` is None."""

    domain: GuardDomain | WitnessKind
    slot: str
    term: str
    key: str
    number: tuple[int, int] | None


# The boundary a semantic edit moves (checks/boundary_guards.py): a comparison's relation (`threshold`, `sign`
# against `0` or the predicate on a negative half-line), a cardinality's literal, a range's emptiness.
type BoundaryKind = Literal["threshold", "sign", "cardinality", "range"]
# How it moves: a relation made strict or non-strict, a literal one less or one more, or the predicate made
# True (accept) or False (reject) where the boundary condition holds.
type BoundaryMutation = Literal["strict", "nonstrict", "minus-one", "plus-one", "accept", "reject"]


class Boundary(_Model):
    """Which boundary slot of a predicate's body an edit changes, and how. `slot` is the identifier Lean gives
    the slot (`l12c30`, the line and column of its first character; `l12p1` for the negative half-line of the
    parameter at index 1 of a body starting on line 12); `parameters` are the predicate's parameters it names."""

    kind: BoundaryKind
    slot: str = Field(min_length=1)
    mutation: BoundaryMutation
    parameters: tuple[str, ...]


# What a drop edit (checks/drop_guards.py) deletes: a premise of an implication or a conjunct of a predicate's term
# body, or a proposition field of a structure a predicate takes.
type DropKind = Literal["premise", "conjunct", "field"]


class Drop(_Model):
    """What a drop edit deletes. `slot` is the identifier Lean gives the deleted hypothesis or field binder
    (`l12c30`, the line and column of its first character in the changed file); `parameters` are the predicate's
    parameters a premise or conjunct names, or those of the structure type for a field; `predicate` is, for a
    field, the reached predicate that takes the structure."""

    kind: DropKind
    slot: str = Field(min_length=1)
    parameters: tuple[str, ...]
    predicate: str | None = None


class Guard(_Model):
    """What a guarded edit changes: `declaration` at `parameter` = the chosen value becomes True (accept) or
    False (reject).

    A `Nat` guard (`if p = value then True/False else body`) records its value in `value` and has no
    `choice`; a record without `choice`, including every legacy one, is such a guard. A guard on another
    domain (`p = v ∨ (body)` / `p ≠ v ∧ (body)`) records the value in `choice` and has no `value`.

    A boundary edit records its slot in `boundary`, has no `value` and no `replacement` (the mutation says
    how it changes), and `parameter` is the first parameter the slot names. Its `choice`, of any domain, is the
    one value at which it changes the predicate (`p < 3` and `p ≤ 3` differ at `p = 3`), when there is one.

    A drop edit records what it deletes in `drop` and has no `value`, `replacement` or `choice`. For a premise or
    conjunct `declaration` is the predicate and `parameter` the first parameter the hypothesis names (else the
    predicate's first reached parameter); for a field `declaration` is the structure and `parameter` the field."""

    declaration: str
    parameter: str
    value: int | None
    replacement: GuardReplacement | None
    choice: GuardChoice | None = Field(default=None, exclude_if=lambda value: value is None)
    boundary: Boundary | None = Field(default=None, exclude_if=lambda value: value is None)
    drop: Drop | None = Field(default=None, exclude_if=lambda value: value is None)

    @model_validator(mode="after")
    def _one_value(self) -> Self:
        if self.drop is not None:
            if (self.value, self.replacement, self.choice, self.boundary) != (None, None, None, None):
                raise ValueError("a drop edit has no value, replacement, choice or boundary")
            return self
        if self.boundary is not None:
            if self.value is not None or self.replacement is not None:
                raise ValueError("a boundary edit has no Nat value and no replacement")
            return self
        if self.replacement is None:
            raise ValueError("a value guard accepts or rejects")
        if (self.value is None) == (self.choice is None):
            raise ValueError("a guard has a Nat value or a choice in another domain, not both")
        if self.choice is not None and self.choice.domain == "Nat":
            raise ValueError("a Nat guard records its value in `value`")
        return self

    @property
    def domain(self) -> GuardDomain | WitnessKind | None:
        """The domain of the guard's value; None for a boundary edit without one and for a drop."""
        if self.choice is not None:
            return self.choice.domain
        return "Nat" if self.value is not None else None

    def key(self) -> str | None:
        """The candidate-key text of the guard's object at the parameter (search.catalog); None for a boundary
        edit that changes the predicate at more than one value, and for a drop."""
        if self.choice is not None:
            return self.choice.key
        return f"{self.value}:ℕ" if self.value is not None else None


class GuardedEdit(_Model):
    """One [[edit]] of samples/generated/guarded/<sample>.toml."""

    id: str
    sed: str
    kind: Literal["guard"]
    declaration: str
    declaration_kind: str
    line: int
    span: tuple[int, int]
    parameter: str
    value: int
    replacement: GuardReplacement
    instantiated: list[int]  # the literal values the release's sources apply the declaration to


class GuardedEdits(_Model):
    sample: str
    file: str  # the first file of the sample's chain
    definitions_sha256: str
    declarations: list[str]  # the predicates with a natural-number first parameter that were guarded
    # The declarations of the file that no proof the target depends on works from by a named equation
    # lemma, field, constructor or recursor (definitions.tsv; a lower bound, since unfolding by
    # definitional equality leaves no trace in a proof term).
    folded: list[str]
    edit: list[GuardedEdit] = []


type CompileStatus = Literal["invalid", "duplicate", "broken", "support-broken", "compiled"]
COMPILED_FILE: str = "compiled.json"  # in edits/<id>/ of a planted or separation run


class CompileRecord(_Model):
    """edits/<id>/compiled.json: what compiling one edit gave, so that a later run can reuse it.

    `proof` is ProofCheck.check's answer (yes, no:<file>, n/a), or None when the
    proof was not compiled under the edit."""

    id: str
    sed: str
    lean_options: list[str]
    status: CompileStatus
    detail: str
    proof: str | None


def reusable(earlier: Path | None, e: Edit, options: Sequence[str]) -> CompileRecord | None:
    """The record of the same edit, with the same Lean options, in the earlier run directory, if any."""
    if earlier is None:
        return None
    path = earlier / "edits" / e.id / COMPILED_FILE
    if not path.is_file():
        return None
    record = CompileRecord.model_validate_json(path.read_text())
    return record if record.sed == e.prog and record.lean_options == list(options) else None


@dataclass(frozen=True)
class Edit:
    id: str
    source: str
    judged: str
    prog: str
    declaration: str | None = None  # the declaration a generated or guarded edit changes
    guard: Guard | None = None

    def __post_init__(self) -> None:
        if (not self.id or self.id in {".", ".."} or self.id.splitlines() != [self.id]
                or any(c in self.id for c in "/\\\t")):
            raise ValueError(f"unsafe edit id: {self.id!r}")


def validate_edit_ids(rows: Sequence[Edit]) -> None:
    """Each row owns one directory, across the recipe and any caller-supplied edits."""
    seen: set[str] = set()
    for row in rows:
        if row.id in seen:
            raise ValueError(f"edit id {row.id!r} is repeated")
        seen.add(row.id)


def relative_file(file: str) -> Path:
    path = Path(file)
    if not path.parts or path.is_absolute() or ".." in path.parts or "\\" in file:
        raise ValueError(f"expected a package-relative file: {file!r}")
    return path


def package_source(up: Package, file: str) -> Path:
    """The original source, with symlinks checked for user projects."""
    source = up.host_dir / relative_file(file)
    if not isinstance(up, Upstream) and not source.resolve().is_relative_to(up.host_dir.resolve()):
        raise ValueError(f"{source}: source is outside the project")
    return source


def chain_layout(lean: Lean, job: Path, chain: Sequence[str]) -> tuple[tuple[str, ...], dict[str, str]]:
    """Map package-relative recipe sources to their module-relative overlay paths."""
    if isinstance(lean.up, Upstream):
        return tuple(chain), {}
    return _project_chain(lean.up, lean.source_roots(job), chain)


def _project_chain(up: Package, roots: Sequence[Path], chain: Sequence[str]) -> tuple[tuple[str, ...], dict[str, str]]:
    sources: dict[str, str] = {}
    for file in chain:
        path = package_source(up, file)
        if path.suffix != ".lean":
            raise ValueError(f"{path}: the chain source must be a Lean file")
        names = {path.relative_to(root).as_posix() for root in roots if path.is_relative_to(root)}
        if len(names) > 1:
            libs = [up.host_dir / ".lake" / "build" / "lib" / "lean",
                    *([up.supplement.dir] if up.supplement is not None else [])]
            names = {name for name in names if any((lib / name).with_suffix(".olean").is_file() for lib in libs)}
        if len(names) != 1:
            raise ValueError(f"{path}: expected one Lake module path for the chain source")
        name = names.pop()
        if name in sources or _project_source(up, roots, name) != path:
            raise ValueError(f"{path}: ambiguous Lake chain source")
        sources[name] = file
    return tuple(sources), sources


def _project_source(up: Package, roots: Sequence[Path], file: str) -> Path:
    rel = relative_file(file)
    paths = {root / rel for root in roots if (root / rel).is_file()}
    if len(paths) != 1:
        raise ValueError(f"{file}: expected one source in the Lake source roots")
    path = paths.pop()
    if not path.resolve().is_relative_to(up.host_dir.resolve()):
        raise ValueError(f"{path}: source is outside the project")
    return path


class _HandEdit(BaseModel):
    model_config = ConfigDict(frozen=True)
    id: str
    sed: str
    instance_false: bool = Field(strict=True)


class _Mutation(BaseModel):
    chain: tuple[str, ...] = Field(min_length=1)
    edit: tuple[_HandEdit, ...] = ()

    @field_validator("chain")
    @classmethod
    def valid_chain(cls, chain: tuple[str, ...]) -> tuple[str, ...]:
        for file in chain:
            relative_file(file)
        if len(set(chain)) != len(chain):
            raise ValueError("chain files must be distinct")
        return chain


class _Solution(BaseModel):
    module: str = Field(min_length=1)
    declaration: str = Field(min_length=1)


class _RecipeDocument(BaseModel):
    upstream: str = Field(min_length=1)
    mutation: _Mutation
    solution: _Solution


class Recipe(_Model):
    path: Path
    name: str
    upstream: str
    chain: tuple[str, ...]
    solution_module: str
    solution_declaration: str
    hand: tuple[_HandEdit, ...] = ()
    _registry_generated: Path | None = PrivateAttr(default=None)

    @property
    def generated_dir(self) -> Path:
        return self._registry_generated or self.path.parent / "generated"


def recipe(path: Path) -> Recipe:
    """Read the recipe tables, independently of the upstream registry and evidence files."""
    doc = _RecipeDocument.model_validate(manifest.load_toml(path))
    relative_file(_module_file(doc.solution.module))
    return Recipe(path=path, name=path.stem, upstream=doc.upstream, chain=doc.mutation.chain,
                  solution_module=doc.solution.module, solution_declaration=doc.solution.declaration,
                  hand=doc.mutation.edit)


def recipe_named(sample: str) -> Recipe:
    if relative_file(sample).parts != (sample,):
        raise ValueError(f"expected a sample name: {sample!r}")
    spec = recipe(samples_dir() / f"{sample}.toml")
    spec._registry_generated = generated_dir()
    return spec


def _guarded_file(spec: Recipe) -> Path:
    return spec.generated_dir / "guarded" / f"{spec.name}.toml"


def _guarded_edits(spec: Recipe) -> GuardedEdits | None:
    path = _guarded_file(spec)
    if not path.is_file():
        return None
    doc = GuardedEdits.model_validate(tomllib.loads(path.read_text()))
    if doc.sample != spec.name or doc.file != spec.chain[0]:
        raise manifest.Bad(f"{path}: not the guarded edits of the first chain file of {spec.name}")
    return doc


def _guarded_rows(doc: GuardedEdits) -> list[Edit]:
    return _edit_rows([
        Edit(e.id, "guarded", "-", e.sed, e.declaration,
             Guard(declaration=e.declaration, parameter=e.parameter, value=e.value, replacement=e.replacement))
        for e in doc.edit])


def _edit_rows(rows: list[Edit]) -> list[Edit]:
    seen = {"identity"}
    for row in rows:
        if row.id in seen:
            raise manifest.Bad(f"edit id {row.id!r} is reserved or repeated")
        if not row.prog or "\n" in row.prog or "\t" in row.prog:
            raise manifest.Bad(f"{row.id}: sed program must be one line, no tabs")
        seen.add(row.id)
    return rows


class _GeneratedEdit(BaseModel):
    id: str
    sed: str
    declaration: str
    kind: str
    declaration_kind: str
    line: int = Field(strict=True)
    span: list[int]


class _GeneratedMutation(BaseModel):
    edit: list[_GeneratedEdit]


class _Generated(BaseModel):
    sample: str
    file: str
    definitions_sha256: str
    declarations: list[str]
    mutation: _GeneratedMutation | None = None


def _generated_rows(spec: Recipe) -> list[Edit]:
    path = spec.generated_dir / f"{spec.name}.toml"
    doc = _Generated.model_validate(manifest.load_toml(path))
    if doc.sample != spec.name or doc.file != spec.chain[0]:
        raise manifest.Bad(f"{path}: not the generated edits of the first chain file of {spec.name}")
    return _edit_rows([Edit(e.id, "generated", "-", e.sed, e.declaration)
                       for e in doc.mutation.edit]) if doc.mutation is not None else []


def edits_of(recipe: Recipe, which: EditSelection) -> list[Edit]:
    """The identity row, then the selected edits, in archive order."""
    rows = [Edit("identity", "identity", "-", "")]
    if which in ("hand", "all"):
        rows += _edit_rows([Edit(e.id, "hand", "instance_false" if e.instance_false else "-", e.sed)
                            for e in recipe.hand])
    if which in ("generated", "all"):
        rows += _generated_rows(recipe)
    if which in ("guarded", "folded"):
        doc = _guarded_edits(recipe)
        if doc is None:
            if which == "folded":
                raise manifest.Bad(f"{recipe.name}: no {_guarded_file(recipe)}; run `mutate.py guarded {recipe.name}`")
            return rows
        guarded = _guarded_rows(doc)
        if which == "guarded":
            rows += guarded
        else:
            keep = set(doc.folded)
            rows += [e for e in [*_generated_rows(recipe), *guarded] if e.declaration in keep]
    return rows


def topological(modules: list[str], closures: dict[str, set[str]], first: str) -> list[str]:
    """The modules that need `first`, imports before importers (a closure contains its imports' closures)."""
    between = [m for m in modules if m != first and first in closures[m]]
    return sorted(between, key=lambda m: (len(closures[m]), m))


def changed_lines(before: list[str], after: list[str]) -> list[int]:
    """0-based indices of the lines that differ. The edits never add or remove lines."""
    if len(before) != len(after):
        raise ValueError("an edit added or removed lines")
    return [i for i, (a, b) in enumerate(zip(before, after)) if a != b]


def pinned(prog: str, lines: list[str], original: str) -> str | None:
    """The `sed` program restricted to the one line equal to `original`, or None."""
    hits = [i for i, line in enumerate(lines) if line == original]
    return f"{hits[0] + 1}{prog}" if len(hits) == 1 else None


def duplicate_of(edited: bytes, earlier: dict[str, str], id: str) -> str | None:
    """The id of an earlier row whose edit gave the same file, or None; records this one."""
    digest = hashlib.sha256(edited).hexdigest()
    if digest in earlier:
        return earlier[digest]
    earlier[digest] = id
    return None


def _module_file(module: str) -> str:
    return module.replace(".", "/") + ".lean"


def parse_imports(output: str) -> dict[str, list[str]]:
    """The edges `#refuto_imports` printed: each package module and its direct imports in the package, in order."""
    edges: dict[str, list[str]] = {}
    for line in output.splitlines():
        tag, _, rest = line.partition("\t")
        if tag == "refuto.import":
            module, _, imports = rest.partition("\t")
            edges[module] = imports.split()
    return edges


def import_closures(edges: dict[str, list[str]]) -> dict[str, list[str]]:
    """Per module, the package modules it needs, itself first, depth first in import order (as Closure.lean lists them)."""
    closures: dict[str, list[str]] = {}
    for start in edges:
        seen: dict[str, None] = {}
        stack = [start]
        while stack:
            m = stack.pop()
            if m in seen:
                continue
            seen[m] = None
            stack.extend(reversed(edges.get(m, [])))
        closures[start] = list(seen)
    return closures


def package_libs(up: Package) -> list[str]:
    """Where, inside the sandbox, Lean finds the package's own modules: its Lake build directory and, with a
    supplemental build (kernel/supplement.py), each of the package's directories there (a root module is one file)."""
    libs = [f"{up.inside}/.lake/build/lib/lean/"]
    if up.supplement is not None:
        for package in sorted(up.supplement.own_packages()):
            libs += [f"{SUPPLEMENT_INSIDE}/{package}/", f"{SUPPLEMENT_INSIDE}/{package}.olean"]
    return libs


def package_artifact(lean: Lean, module: str) -> Path | None:
    """The host `.olean` Lean reads for `module` of the package itself (`package_libs`), or None: a module of the
    toolchain or a dependency, or one with no build output."""
    up = lean.up
    lib = up.host_dir / ".lake" / "build" / "lib" / "lean"
    if up.supplement is None:
        olean = lib / module_file(module, ".olean")
        return olean if olean.is_file() else None
    found = lean.artifact(module)
    if found is None:
        return None
    if found.is_relative_to(up.supplement.dir):
        return found if package_of(module) in up.supplement.own_packages() else None
    return found if found.is_relative_to(lib) else None


def read_imports(lean: Lean, job: Path, module: str) -> dict[str, list[str]]:
    """The package's import graph below `module`, from one Lean process."""
    libs = ":".join(package_libs(lean.up))
    body = IMPORTS.read_text().partition("import Lean\n")[2]
    res = lean.run(job, f"import Lean\n{body}\n#refuto_imports \"{libs}\" {module}\n")
    if not reached(res, f"{IMPORTS_END}\n", job / "lean.log") or res.returncode != 0:
        raise LeanInvocationError(f"the import pass did not finish (exit status {res.returncode}); see {job}")
    return parse_imports(res.output)


def sed(prog: str, path: Path) -> None:
    subprocess.run(["sed", "--sandbox", "-i", "-e", prog, str(path)], check=True)


class Compiler(Protocol):
    """Compile src/rel to overlay/<rel>.olean with the overlay before the build; whether the edit's module counts
    as compiled. `Lean.compile` is `lean -o`; kernel/retain.py's `RetainCompiler` keeps a file with unrelated
    declaration errors."""

    def __call__(self, src: Path, rel: str, overlay: Path, log_dir: Path, options: Sequence[str] = ()) -> bool: ...


class ProofCheck:
    """Whether the upstream proof still compiles under an edit.

    With `jobs` above 1, the recompiled modules of import mode are compiled
    that many at a time, each once the modules it imports are done; after the
    first module that does not compile no new one starts, and the result names
    the first failed module in import order."""

    def __init__(self, lean: Lean, up: Package, solution: str, chain: Sequence[str], run_dir: Path,
                 options: Sequence[str], jobs: int = 1, *, graph: dict[str, list[str]] | None = None,
                 sources: dict[str, str] | None = None, module_options: dict[str, tuple[str, ...]] | None = None,
                 compiler: Compiler | None = None) -> None:
        self.lean, self.up, self.options, self.jobs = lean, up, options, jobs
        self.compiler = compiler  # None: `Lean.compile`
        roots: Sequence[Path] | None = None
        if sources is None and not isinstance(up, Upstream):
            roots = lean.source_roots(run_dir / "layout")
            chain, sources = _project_chain(up, roots, chain)
        self.chain = tuple(chain)
        self.sources = sources or {}
        self.module_options = module_options or {}
        self.lib = up.host_dir / ".lake" / "build" / "lib" / "lean"
        self.untouched: list[str] = []
        self.needs: dict[str, set[str]] = {}  # per recompiled file, the recompiled files it imports
        for file in chain:
            relative_file(file)
        relative_file(_module_file(solution))
        first_module = chain[0][: -len(".lean")].replace("/", ".")
        # A solution with no build output in the workspace (openai/ten-proofs) cannot be asked
        # for its imports. It is taken to carry its own definitions; the identity row tells
        # if that is wrong, because the file then does not compile alone.
        if graph is None:
            built = package_artifact(lean, solution) is not None
            graph = import_closures(read_imports(lean, run_dir / "closure", solution)) if built else {}
        mods = graph.get(solution, [])
        if first_module in mods:
            self.mode = "import"
            closures = {m: set(graph[m]) for m in mods}
            between = topological(mods, closures, first_module)
            self.files = [_module_file(m) for m in between if _module_file(m) not in chain]
            files = set(self.files)
            self.needs = {_module_file(m): {_module_file(n) for n in closures[m] if n != m} & files
                          for m in between if _module_file(m) in files}
            # Lean takes every module of a package from the first search-path entry that holds
            # the package's directory: with the overlay in front, from the overlay. So the modules
            # the edit does not reach must be there as well; their build output is copied.
            self.untouched = [_module_file(m) for m in mods
                              if m not in between and _module_file(m) not in chain]
        else:
            self.mode = "copy"
            self.files = [_module_file(solution)]
        if roots is not None:
            for f in self.files:
                self.sources[f] = _project_source(up, roots, f).relative_to(up.host_dir).as_posix()
        (run_dir / "proof-check.txt").write_text(self.mode + "\n" + "".join(f"{f}\n" for f in self.files))

    def prepare(self, overlay: Path) -> None:
        """Make original artifacts available for the imports that the edit cannot reach."""
        for f in self.untouched:
            olean = f[: -len(".lean")] + ".olean"
            if (overlay / olean).is_file():
                continue
            # Lake's build output, or the supplemental build's when the module is there (--compile-stale).
            source = package_artifact(self.lean, f[: -len(".lean")].replace("/", "."))
            if source is None:
                raise FileNotFoundError(f"{f}: the build output of an untouched import is missing")
            (overlay / olean).parent.mkdir(parents=True, exist_ok=True)
            # A module of the module system (`module`, `public import`) is read from the `.olean` and the
            # sidecars beside it, its compiled code (`.ir`) included: an importer's code may reuse a
            # specialization the module exports.
            for _, item in artifact_files(source):
                shutil.copyfile(item, overlay / Path(olean).with_name(item.name))

    def source(self, rel: str) -> str:
        return self.sources.get(rel, rel)

    def compile(self, src: Path, rel: str, overlay: Path, log: Path) -> bool:
        options = (*self.module_options.get(rel, ()), *self.options)
        if self.compiler is None:
            return self.lean.compile(src, rel, overlay, log, options)
        return self.compiler(src, rel, overlay, log, options)

    def check(self, e: Edit, src: Path, overlay: Path, mdir: Path) -> str:
        if self.mode == "copy" and e.prog:
            original = package_source(self.up, self.source(self.chain[0])).read_text().splitlines()
            edited = (src / self.chain[0]).read_text().splitlines()
            idx = changed_lines(original, edited)
            solution = src / self.files[0]
            before = solution.read_text().splitlines()
            prog = pinned(e.prog, before, original[idx[0]]) if len(idx) == 1 else None
            if prog is None:
                return "n/a"
            sed(prog, solution)
            if len(changed_lines(before, solution.read_text().splitlines())) != 1:
                return "n/a"
        self.prepare(overlay)
        if self.jobs == 1 or len(self.files) == 1:
            for f in self.files:
                if not self.compile(src, f, overlay, mdir):
                    return "no:" + f
            return "yes"
        failed = self._compile_parallel(src, overlay, mdir)
        return "yes" if failed is None else "no:" + failed

    def _compile_parallel(self, src: Path, overlay: Path, mdir: Path) -> str | None:
        """Compile self.files in dependency order, `jobs` at a time; the first failed file in order, or None."""
        done: set[str] = set()
        failed: set[str] = set()
        running: dict[Future[bool], str] = {}
        waiting = list(self.files)
        with ThreadPoolExecutor(max_workers=self.jobs) as pool:
            while waiting or running:
                if not failed:
                    ready = [f for f in waiting if self.needs.get(f, set()) <= done]
                    for f in ready[: self.jobs - len(running)]:
                        waiting.remove(f)
                        running[pool.submit(self.compile, src, f, overlay, mdir)] = f
                if not running:
                    break
                finished, _ = wait(running, return_when=FIRST_COMPLETED)
                for future in finished:
                    f = running.pop(future)
                    (done if future.result() else failed).add(f)
        return next((f for f in self.files if f in failed), None)
