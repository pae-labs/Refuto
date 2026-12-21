"""Discover the declarations selected for an audit and classify their axiom reports."""
from __future__ import annotations

from collections import defaultdict
from collections.abc import Sequence
from pathlib import Path
from stat import S_ISREG
from typing import Literal

from pydantic import BaseModel, ConfigDict, TypeAdapter, ValidationError

from ..kernel.axioms import ALLOWED
from ..kernel.lean import Lean, LeanInvocationError, reached
from ..release.published import Declaration, read_configs

type SubjectKind = Literal["open", "proved"]

_QUERY: str = "refuto.subject.query."
_MEGA: str = "refuto.subject.megatheorem."
_QUERY_RECORD = TypeAdapter(list[str])
_MEGA_RECORD = TypeAdapter(tuple[str, str, str])
# Use the same collector as `#print axioms`, but encode each name separately
# and report lookup failures explicitly instead of inferring them from exit 1.
_PROBE: str = f"""import Lean
open Lean Elab Command in
syntax (name := refutoSubjectProbe) "#refuto_subjects " "[" sepBy(ident, ",") "]" : command
open Lean Elab Command in
@[command_elab refutoSubjectProbe]
unsafe def elabRefutoSubjectProbe : CommandElab := fun stx => do
  let `(#refuto_subjects [$queries,*]) := stx | throwUnsupportedSyntax
  -- The script's own environment: a declaration of a module-system module is in its kernel
  -- environment, not in the constant map of the re-imported one.
  let scriptEnv ← getEnv
  -- Drop only the final `import Lean`, then resolve all queries in the target
  -- environment so probe declarations and aliases cannot shadow project names.
  let imports := scriptEnv.header.imports.pop
  enableInitializersExecution
  let targetEnv ← importModules imports (← getOptions) (loadExts := true)
  -- A PaperLib megatheorem backs its theorem with an axiom `<theorem>.megatheoremAx`, usually a
  -- private one. Report the theorem and the module that declares it: the statement is a premise of
  -- whatever uses it, and must be audited rather than trusted like a library definition.
  let reportMegatheorems := fun (axioms : Array Name) (index : Nat) => do
    for ax in axioms do
      if ax.toString.endsWith ".megatheoremAx" then
        let base := ax.getPrefix
        let thm := (privateToUserName? base).getD base
        if (scriptEnv.find? thm).isSome || (scriptEnv.checked.get.find? thm).isSome then
          match scriptEnv.getModuleIdxFor? thm with
          | some idx =>
            match scriptEnv.header.moduleNames[idx.toNat]? with
            | some module =>
              logInfo s!"{_MEGA}{{index}} {{(toJson #[ax.toString, thm.toString, module.toString]).compress}}"
            | none => pure ()
          | none => pure ()
  for (ident, index) in queries.getElems.toList.zipIdx do
    let result ← withEnv targetEnv do
      -- Like `#print axioms`, realize reserved names (e.g. equation lemmas).
      let candidates ← liftCoreM <| realizeGlobalName ident.getId
      let names := (candidates.filter fun (_, fields) => fields.isEmpty).map (·.1)
      match names with
      | [] =>
        -- A module-system declaration is not in the target environment's constant map; the
        -- script's own kernel environment holds it, with its axioms. That environment also holds
        -- the probe's own `import Lean`, so accept only a declaration of a module the target imports.
        let owner := (scriptEnv.getModuleIdxFor? ident.getId).bind
          fun idx => scriptEnv.header.moduleNames[idx.toNat]?
        let visible := owner.any targetEnv.header.moduleNames.contains
        match (if visible then scriptEnv.checked.get.find? ident.getId else none) with
        | some decl =>
          if ← liftTermElabM (Meta.isProp decl.type) then
            let axioms ← withEnv scriptEnv do collectAxioms ident.getId
            reportMegatheorems axioms index
            let spelling := ident.getId.toStringWithToken (isToken := fun _ => true)
            pure (#["axioms", ident.getId.toString, spelling] ++ (axioms.qsort Name.lt).map Name.toString)
          else pure #["not-prop"]
        | none => pure #["missing"]
      | [name] => do
        let decl ← getConstInfo name
        if ← liftTermElabM (Meta.isProp decl.type) then
          let axioms ← collectAxioms name
          reportMegatheorems axioms index
          -- Quote against any parser table: later imports or the search's own notation may add tokens.
          let spelling := name.toStringWithToken (isToken := fun _ => true)
          -- A definition with the statement as its value uses what the statement uses, and nothing of the proof.
          let unfinished ← if !axioms.contains ``sorryAx then pure false else do
            let statement := `Refuto.Subjects.statement
            liftCoreM <| addDecl (.defnDecl {{
              name := statement, levelParams := decl.levelParams, type := mkSort .zero, value := decl.type,
              hints := .abbrev, safety := .safe }})
            let used ← collectAxioms statement
            pure (used.contains ``sorryAx)
          let tag := if unfinished then "unfinished" else "axioms"
          pure (#[tag, name.toString, spelling] ++ (axioms.qsort Name.lt).map Name.toString)
        else pure #["not-prop"]
      | _ => pure #["ambiguous"]
    logInfo s!"{_QUERY}{{index}} {{(toJson result).compress}}"
"""


class Subject(BaseModel):
    model_config = ConfigDict(frozen=True, extra="forbid")

    declaration: Declaration
    kind: SubjectKind
    axioms: tuple[str, ...]
    constant: str | None = None  # Lean's resolved name, as emitted by hypotheses and signatures
    spelling: str | None = None  # parser-safe form when it differs from the canonical name
    challenge_module: str | None = None  # the open variant selected during classification
    unfinished: bool = False  # the statement itself contains `sorry`, as `answer(sorry)` does; only for open subjects
    # An open subject whose proof is complete but uses axioms outside the permitted list: those axioms. Its statement
    # is audited and its proof is not trusted.
    foreign_axioms: tuple[str, ...] = ()
    # A megatheorem's own subject: the result PaperLib says it cites, for the reference layer.
    citation: str | None = None


class DeclarationReport(BaseModel):
    model_config = ConfigDict(frozen=True, extra="forbid")

    constant: str
    axioms: tuple[str, ...]
    spelling: str | None = None
    unfinished: bool = False  # the statement itself depends on `sorryAx`


class SubjectError(ValueError):
    """An invalid audit declaration or one Refuto cannot classify."""


class TargetError(SubjectError):
    """A target that names no declaration, or not exactly one; `hint` says how to name it."""

    def __init__(self, message: str, hint: str) -> None:
        super().__init__(message)
        self.hint: str = hint


# The fix for a target that names no declaration: the full Lean name, which a short or namespace-less name is not.
FULL_NAME_HINT: str = ("give the theorem's full Lean name, with its namespace, as Module:Theorem; with --module, "
                       "--target takes that full name without the module (`Foo.main`, not `main`)")


def _is_id_first(char: str) -> bool:
    # Lean 4.34.1 Init.Meta.Defs: isIdFirst and isLetterLike.
    cp = ord(char)
    return ((char.isascii() and char.isalpha()) or char == "_"
            or (0x03B1 <= cp <= 0x03C9 and char != "λ")
            or (0x0391 <= cp <= 0x03A9 and char not in "ΠΣ")
            or 0x03CA <= cp <= 0x03FB
            or 0x1F00 <= cp <= 0x1FFE
            or 0x2100 <= cp <= 0x214F
            or 0x1D49C <= cp <= 0x1D59F
            or (0x00C0 <= cp <= 0x00FF and char not in "×÷")
            or 0x0100 <= cp <= 0x017F)


def _is_id_rest(char: str) -> bool:
    # isIdRest adds ASCII digits, suffix punctuation, and isSubScriptAlnum.
    cp = ord(char)
    return (_is_id_first(char) or "0" <= char <= "9" or char in "'!?"
            or 0x2080 <= cp <= 0x2089 or 0x2090 <= cp <= 0x209C
            or 0x1D62 <= cp <= 0x1D6A or cp == 0x2C7C)


def name_parts(name: str) -> tuple[str, ...]:
    """The components of a Lean name, each without its «» quotes: `Foo.«bar»` and `Foo.bar` are one name, and
    `Foo.«a.b»` has two components. Dots inside guillemets do not split."""
    if name.splitlines() != [name] or "\0" in name:
        raise SubjectError(f"invalid Lean name {name!r}")
    parts: list[str] = []
    pos = 0
    while pos < len(name):
        start = name[pos]
        if start == "«":
            close = name.find("»", pos + 1)
            if close < 0 or close == pos + 1:
                break
            parts.append(name[pos + 1:close])
            pos = close + 1
        elif _is_id_first(start):
            end = pos + 1
            while end < len(name) and _is_id_rest(name[end]):
                end += 1
            parts.append(name[pos:end])
            pos = end
        else:
            break
        if pos == len(name):
            return tuple(parts)
        if name[pos] != ".":
            break
        pos += 1
    raise SubjectError(f"invalid Lean name {name!r}")


def same_name(first: str, second: str) -> bool:
    """Whether two spellings name one Lean name (a quoted and an unquoted spelling of a component agree)."""
    return name_parts(first) == name_parts(second)


def _check_name(name: str) -> None:
    name_parts(name)


def split_target(target: str) -> tuple[str | None, str]:
    """`Module:Theorem` split at its first colon outside «» quotes, or `(None, Theorem)` for a target without one.
    The parts are not checked here: either may be empty or not a Lean name."""
    quoted = False
    for index, char in enumerate(target):
        if not quoted and char == ":":
            return target[:index], target[index + 1:]
        if char == "«" and not quoted:
            quoted = True
        elif char == "»" and quoted:
            quoted = False
    return None, target


def _split_declaration(entry: str) -> tuple[str, str]:
    module, theorem = split_target(entry)
    if module is None:
        raise SubjectError(f"invalid declaration {entry!r}: expected Module:Theorem")
    return module, theorem


def _check_declaration(row: Declaration) -> None:
    for name in (row.theorem, row.solution_module, *row.challenge_modules):
        _check_name(name)


def _config_files(root: Path, patterns: Sequence[str]) -> list[str]:
    files: set[str] = set()
    for pattern in patterns:
        if not pattern or "\0" in pattern or Path(pattern).is_absolute():
            raise SubjectError(f"invalid Comparator glob {pattern!r}: expected a relative pattern")
        try:
            matches = list(root.glob(pattern))
        except ValueError as exc:
            raise SubjectError(f"invalid Comparator glob {pattern!r}: {exc}") from exc
        for match in matches:
            resolved = match.resolve()
            if not resolved.is_relative_to(root):
                continue
            try:
                regular = S_ISREG(resolved.stat().st_mode)
            except (FileNotFoundError, NotADirectoryError):
                continue
            if regular:
                files.add(resolved.relative_to(root).as_posix())
    return sorted(files)


def discover(root: Path, label: str, comparator: Sequence[str], declarations: Sequence[str],
             only: Sequence[str], *, required: bool = True) -> list[Declaration]:
    """Read Comparator declarations and explicit targets, then select by theorem name.

    With `required`, finding nothing is an error; a caller that names its targets itself passes False."""
    root = root.resolve()
    files = _config_files(root, comparator)
    try:
        found = read_configs(label, root, files) if files else []
    except ValueError as exc:
        raise SubjectError(str(exc)) from exc
    for entry in declarations:
        module, theorem = _split_declaration(entry)
        try:
            found.append(Declaration(upstream=label, solution_module=module, theorem=theorem,
                                     challenge_modules=(module,), comparator_configs=(),
                                     permitted_axioms=tuple(sorted(ALLOWED))))
        except ValidationError as exc:
            raise SubjectError(f"invalid declaration {entry!r}: expected Module:Theorem ({exc})") from exc
    for row in found:
        _check_declaration(row)
    selected = set(only)
    unknown = selected.difference(row.theorem for row in found)
    if unknown:
        raise SubjectError(f"unknown theorem(s) in only: {', '.join(sorted(unknown))}")
    if not found and required:
        raise SubjectError(f"{root}: no audit subjects for {label}; specify Comparator files or Module:Theorem")
    return [row for row in found if not selected or row.theorem in selected]


def _read_report(line: str, index: int, module: str, theorem: str, log: Path, *,
                 allow_ineligible: bool) -> DeclarationReport | None:
    marker, _, payload = line.partition(" ")
    if marker != f"{_QUERY}{index}":
        raise LeanInvocationError(f"unexpected axiom query record for {theorem} in {module}; see {log}")
    try:
        record = _QUERY_RECORD.validate_json(payload, strict=True)
    except ValidationError as exc:
        raise LeanInvocationError(f"invalid axiom query record for {theorem} in {module}; see {log}") from exc
    match record:
        case ["axioms" | "unfinished" as tag, constant, spelling, *axioms] if constant and spelling:
            return DeclarationReport(constant=constant, axioms=tuple(axioms), unfinished=tag == "unfinished",
                                     spelling=spelling if spelling != constant else None)
        case ["missing"]:
            return None
        case ["not-prop"]:
            if allow_ineligible:
                return None
            raise SubjectError(f"{theorem} in {module} does not have a proposition type")
        case ["ambiguous"]:
            if allow_ineligible:
                return None
            raise SubjectError(f"{theorem} in {module} is ambiguous")
        case _:
            raise LeanInvocationError(f"invalid axiom query record for {theorem} in {module}; see {log}")


class MegatheoremUse(BaseModel):
    """A megatheorem axiom a declaration depends on, and the theorem and module that state it."""

    model_config = ConfigDict(frozen=True, extra="forbid")

    axiom: str
    theorem: str
    module: str


def query_declarations(lean: Lean, job: Path, module: str | Sequence[str], names: Sequence[str], *,
                       overlay: Path | None = None,
                       allow_ineligible: bool = False,
                       megatheorems: list[MegatheoremUse] | None = None) -> dict[str, DeclarationReport | None]:
    """Resolve named propositions and read their axiom reports in one import environment."""
    modules = (module,) if isinstance(module, str) else tuple(module)
    if not modules:
        raise ValueError("at least one module is required")
    for name in (*modules, *names):
        _check_name(name)
    queries = ",\n  ".join(names)
    imports = "\n".join(f"import {name}" for name in modules)
    label = module if isinstance(module, str) else "+".join(modules)
    text = (f"{imports}\n{_PROBE}#refuto_subjects [\n  {queries}\n]\n"
            f'#eval IO.println "{_QUERY}end"\n')
    log = job / "lean.log"
    result = lean.run(job, text) if overlay is None else lean.run(job, text, overlay)
    if not reached(result, f"{_QUERY}end\n", log):
        raise LeanInvocationError(f"axiom query for {label} was stopped (exit status {result.returncode}); see {log}")
    if result.returncode != 0:
        raise LeanInvocationError(f"axiom query for {label} failed (exit status {result.returncode}); see {log}")
    records = [line for line in result.output.splitlines() if line.startswith(_QUERY)]
    if len(records) != len(names) + 1 or records[-1] != f"{_QUERY}end":
        raise LeanInvocationError(f"unexpected number of axiom query records for {label}; see {log}")
    if megatheorems is not None:
        for line in result.output.splitlines():
            if not line.startswith(_MEGA):
                continue
            _, _, payload = line.partition(" ")
            try:
                axiom, theorem, declared_in = _MEGA_RECORD.validate_json(payload, strict=True)
            except ValidationError as exc:
                raise LeanInvocationError(f"invalid megatheorem record for {label}; see {log}") from exc
            megatheorems.append(MegatheoremUse(axiom=axiom, theorem=theorem, module=declared_in))
    return {name: _read_report(line, i, label, name, log, allow_ineligible=allow_ineligible)
            for i, (name, line) in enumerate(zip(names, records[:-1], strict=True))}


def query_axioms(lean: Lean, job: Path, module: str, names: Sequence[str], *,
                 overlay: Path | None = None, allow_ineligible: bool = False) -> dict[str, tuple[str, ...] | None]:
    """Read axiom reports for the named propositions in one import environment."""
    return {name: row.axioms if row is not None else None for name, row in
            query_declarations(lean, job, module, names, overlay=overlay, allow_ineligible=allow_ineligible).items()}


def classify(lean: Lean, job: Path, found: Sequence[Declaration]) -> list[Subject]:
    """Run one axiom batch per module, including modules used in both roles.

    A theorem proved with a megatheorem axiom is open, and the megatheorem itself is appended as a
    subject: its statement gets the same hypotheses obligations as any other statement under audit,
    rather than being trusted like a library definition. A caller that wants exactly one subject per
    declaration takes the first one, which is always the declaration's own."""
    batches: dict[str, set[str]] = defaultdict(set)
    for row in found:
        _check_declaration(row)
        for module in (*row.challenge_modules, row.solution_module):
            batches[module].add(row.theorem)

    megatheorems: list[MegatheoremUse] = []
    reports = {module: query_declarations(lean, job / f"axioms-{index}", module, sorted(theorems),
                                          megatheorems=megatheorems)
               for index, (module, theorems) in enumerate(batches.items())}

    subjects: list[Subject] = []
    for row in found:
        solution = reports[row.solution_module][row.theorem]
        if solution is not None and set(solution.axioms).issubset(row.permitted_axioms):
            subjects.append(Subject(declaration=row, kind="proved", axioms=solution.axioms,
                                    constant=solution.constant, spelling=solution.spelling))
            continue
        challenges = {module: reports[module][row.theorem] for module in row.challenge_modules}
        for module, challenge in challenges.items():
            if challenge is not None and "sorryAx" in challenge.axioms:
                subjects.append(Subject(declaration=row, kind="open", axioms=challenge.axioms,
                                        constant=challenge.constant, spelling=challenge.spelling, challenge_module=module,
                                        unfinished=challenge.unfinished))
                break
        else:
            complete = next(((module, r) for module, r in challenges.items() if r is not None), None)
            if complete is not None:
                module, found_there = complete
                subjects.append(Subject(declaration=row, kind="open", axioms=found_there.axioms,
                                        constant=found_there.constant, spelling=found_there.spelling, challenge_module=module,
                                        foreign_axioms=tuple(a for a in found_there.axioms if a not in row.permitted_axioms)))
                continue
            if solution is None and all(r is None for r in challenges.values()):
                modules = ", ".join(dict.fromkeys((row.solution_module, *row.challenge_modules)))
                raise TargetError(f"no declaration {row.theorem} in module {modules}", FULL_NAME_HINT)
            challenge_axioms = {module: r.axioms if r is not None else None for module, r in challenges.items()}
            raise SubjectError(f"{row.theorem} is neither open nor proved: challenge axioms {challenge_axioms}; "
                               f"{row.solution_module} solution axioms "
                               f"{solution.axioms if solution is not None else 'unavailable'}")
    if megatheorems and found:
        known = {subject.declaration.theorem for subject in subjects}
        extra: list[Declaration] = []
        for use in sorted(megatheorems, key=lambda use: use.theorem):
            if use.theorem in known:
                continue
            known.add(use.theorem)
            extra.append(Declaration(upstream=found[0].upstream, solution_module=use.module, theorem=use.theorem,
                                     challenge_modules=(use.module,), comparator_configs=(),
                                     permitted_axioms=tuple(sorted(ALLOWED))))
        if extra:
            subjects.extend(classify(lean, job / "megatheorems", extra))
    return subjects
