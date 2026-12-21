"""The dispatch: classify reference claims by the statement Lean reports for them, and send each to a step.

The search instantiates a prefix of a claim's leading variables with objects
the generators derive from the binder types (catalog.assignments). The shape of
a claim says what that can reach:

  instantiable     some leading variable gets an object: a search
  uninstantiable   it has leading binders, but no generator fills any of
                   them: the only candidate is the claim itself, so one check
  whole-statement  no binders; the statement is `(type_of% @Decl) ↔ R` for a
                   published declaration `Decl`: one check. As `Decl` is
                   proved, a certificate means that the reading `R` is false
  conjunct         no binders; the statement is `C ↔ R`, where `C` is one
                   conjunct of `type_of% @Decl` after splitting nested `∧`,
                   such as `GaussianReplicaBlock` of `source_main : … ∧
                   GaussianReplicaBlock ∧ …`: one check. `C` is proved too
                   (a projection of `Decl`), so a certificate means that the
                   manuscript's reading `R` of that clause is false
  closed           no binders and none of the above, such as
                   `Fintype.card binaryPath.Edge = 8`: one check

Whole-statement and conjunct claims are the statement claims. For a statement
claim the pass also reads the binders of `R` alone (Shape.lean): `instantiable`
there says whether a search on the reading (targets.add_readings) would pass
generated objects. Shape.lean decides both shapes in Lean: one side of the
claim's `↔` is the declaration's statement, or one of its conjuncts, up to
reducible unfolding. The whole statement is tried first, on every named
declaration, then the conjuncts. A record written before `conjunct` existed
has no `conjunct` field and reads as before; such a claim is `closed` there.

`step_of` sends a claim to the step that tests it (docs/theory-en.md). A
statement claim compares a proved statement, or a proved clause of it, with
the manuscript's reading of it: the statement step. Every other claim compares
a definition of the release with the reference on concrete objects: the
definitions step. A conjunct claim may do both, as `UniformFiniteBalls
VertexUnion ↔ R` applies a definition to one published object; it goes to the
statement step, because its left side is proved and a certificate then refutes
the reading of a proved clause.
"""
from __future__ import annotations

import json
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import TYPE_CHECKING, Literal

from pydantic import BaseModel, ConfigDict, Field, model_validator

from ..kernel import render, targets
from ..kernel.lean import LeanInvocationError, load_upstream, reached
from ..data_paths import display_path
from ..kernel.targets import Signature, TargetSet, reference_broken
from ..release import bindings, published
from ..search import catalog, loop

if TYPE_CHECKING:
    from .reference import Release


type ClaimShape = Literal["instantiable", "uninstantiable", "whole-statement", "conjunct", "closed"]
type BindingShape = Literal["search", "single-checks"]
type Step = Literal["hypotheses", "definitions", "statement"]  # docs/theory-en.md, in order
type ClaimStep = Literal["definitions", "statement"]  # the steps that test a reference claim
type Projection = Literal[1, 2]  # `.1` or `.2` of a proof of `A ∧ B`
SHAPES: tuple[ClaimShape, ...] = ("instantiable", "uninstantiable", "whole-statement", "conjunct", "closed")
# The claims `S ↔ R` whose side `S` is a published statement or one conjunct of it.
STATEMENT_SHAPES: frozenset[ClaimShape] = frozenset({"whole-statement", "conjunct"})


def step_of(shape: ClaimShape) -> ClaimStep:
    """The step that tests a claim of this shape. Step 1 (hypotheses) reads no reference claim."""
    return "statement" if shape in STATEMENT_SHAPES else "definitions"


class _Record(BaseModel):
    model_config = ConfigDict(extra="forbid", frozen=True)


class Conjunct(_Record):
    """The conjunct of a published statement that a claim compares, as Shape.lean found it."""

    path: list[Projection] = Field(min_length=1)  # from the statement, after splitting nested `∧`
    statement: str  # the conjunct, as Lean prints it

    def projection(self) -> str:
        """The path as projections: `.2.2.1` for the third conjunct of `A ∧ B ∧ C ∧ D`."""
        return "".join(f".{step}" for step in self.path)

    def proof(self, declaration: str) -> str:
        """The term that proves the conjunct from the published proof, such as `(@Decl).2.2.1`."""
        return f"(@{declaration}){self.projection()}"


class _ShapeLine(_Record):
    const: str
    statement_of: str | None
    conjunct: Conjunct | None = None
    unknown: list[str]


class Binders(_Record):
    """A statement's binders as Lean reports them, and whether a generator fills any."""

    binders: list[str]  # `name : type`, for reading
    instantiable: bool


class ClaimRecord(_Record):
    claim: str
    shape: ClaimShape
    statement_of: str | None  # the declaration a statement claim states, whole or one conjunct of it; else None
    signature: Binders
    reading: Binders | None  # the binders of `R` for a statement claim
    conjunct: Conjunct | None = None  # set exactly for a `conjunct` claim; records before #80 have no such field
    universes: int = Field(default=0, ge=0, exclude_if=lambda n: n == 0)

    @model_validator(mode="after")
    def _conjunct_iff_shape(self) -> ClaimRecord:
        if (self.shape == "conjunct") != (self.conjunct is not None):
            raise ValueError(f"{self.claim}: a conjunct is recorded exactly for a `conjunct` claim")
        return self


class OracleRecord(_Record):
    oracle: str  # as the manifest names it
    upstream: str
    declarations: list[str]  # the published declarations bound to it, tried as `Decl`
    unknown: list[str]  # those Lean could not find
    claims: list[ClaimRecord]


class BindingRecord(_Record):
    upstream: str
    solution_module: str
    theorem: str
    oracle: str
    claims: dict[str, ClaimShape]
    shape: BindingShape  # `search` if some claim is instantiable
    shape_with_readings: BindingShape  # also `search` if a reading of this declaration is instantiable


class Counts(_Record):
    claims: dict[ClaimShape, int]
    readings_instantiable: int  # statement claims whose reading is instantiable
    bindings: dict[BindingShape, int]
    bindings_with_readings: dict[BindingShape, int]
    bindings_by_claim_shapes: dict[str, int]  # the sorted set of shapes of a binding's claims


class ShapeReport(_Record):
    manifest: str
    oracles: int
    claims: int  # distinct (oracle, claim) pairs named in the manifest
    bindings: int
    counts: Counts
    records: list[BindingRecord]


def instantiable(sig: Signature) -> bool:
    """Do the generators pass an object for some binder? Whether they do depends on no random draw."""
    return any(choice is not catalog.PROVE for _, choice in catalog.first_assignment(sig))


def binders(sig: Signature) -> Binders:
    return Binders(binders=[f"{b.name} : {b.type}" for b in sig.binders], instantiable=instantiable(sig))


def classify(sig: Signature, statement_of: str | None, conjunct: Conjunct | None = None) -> ClaimShape:
    if instantiable(sig):
        return "instantiable"
    if any(b.info != "inst" for b in sig.binders):
        return "uninstantiable"
    if statement_of is None:
        return "closed"
    return "whole-statement" if conjunct is None else "conjunct"


def parse_shapes(output: str) -> dict[str, _ShapeLine]:
    rows: dict[str, _ShapeLine] = {}
    for line in output.split("\n"):
        tag, _, payload = line.partition("\t")
        if tag == "refuto.shape":
            row = _ShapeLine.model_validate_json(payload)
            if row.const in rows:
                raise ValueError(f"{row.const}: duplicate shape record")
            rows[row.const] = row
    return rows

class ReferenceContentError(ValueError):
    """A reference claim failed to elaborate in a completed shape pass."""



def read_shapes(ts: TargetSet, lean: loop.Runner, job: Path, overlay: Path | None,
                declarations: list[str]) -> tuple[list[ClaimRecord], list[str]]:
    """Run the shape pass on every target of `ts`. A claim that does not elaborate is an error."""
    if any(t.support for t in ts.targets):
        raise ValueError(f"{ts.name}: read shapes before adding readings")
    res = lean.run(job, render.render_shapes(ts, declarations, [m.term for m in catalog.CATALOG.pool]), overlay)
    log = job / "lean.log"
    if not reached(res, f"{render.SIGNATURES_END}\n", log):
        raise LeanInvocationError(f"the shape pass was stopped (exit status {res.returncode}); see {log}")
    sigs = targets.parse_signatures(res.output)
    shapes = parse_shapes(res.output)
    if reference_broken(sigs, ts, log.read_text()) or any(t.const not in shapes for t in ts.targets):
        raise ReferenceContentError(f"{ts.name}: a claim did not elaborate; see {log}")
    records: list[ClaimRecord] = []
    unknown: set[str] = set()
    for t in ts.targets:
        line = shapes[t.const]
        unknown.update(line.unknown)
        reading = sigs.get(f"{t.const}{targets.READING_SUFFIX}") if line.statement_of else None
        if line.statement_of is not None and reading is None:
            raise ReferenceContentError(f"{t.id}: no signature for its reading; see {log}")
        shape = classify(sigs[t.const], line.statement_of, line.conjunct)
        records.append(ClaimRecord(
            claim=targets.claim_name(ts, t), shape=shape, statement_of=line.statement_of,
            signature=binders(sigs[t.const]), reading=binders(reading) if reading is not None else None,
            conjunct=line.conjunct if shape == "conjunct" else None, universes=sigs[t.const].universes))
    return records, sorted(unknown)


def statement_of(records: list[ClaimRecord], ts: TargetSet, declaration: str) -> dict[str, str]:
    """The target ids of the statement claims that state `declaration` or a conjunct of it, mapped to it."""
    return {f"{ts.name}/{r.claim}": declaration for r in records
            if r.shape in STATEMENT_SHAPES and r.statement_of == declaration}


def _oracle_record(path: Path, name: str, rows: list[published.Declaration], out: Path) -> OracleRecord:
    from .reference import Release

    ts = targets.oracle(path)
    up = load_upstream(ts.upstream)
    commit = published.pinned(up)
    challenges = sorted({mod for row in rows for mod in row.challenge_modules if mod in ts.imports})
    if not challenges:
        raise ValueError(f"{path}: imports none of its published challenges")
    out.mkdir(parents=True, exist_ok=False)
    lean, overlay = published.build_release(up, commit, ts, challenges, out)
    declarations = sorted({row.theorem for row in rows})
    return oracle_record(ts, Release(lean, overlay, rows[0]), out, declarations, name)


def oracle_record(ts: TargetSet, release: Release, job: Path, declarations: list[str], oracle: str) -> OracleRecord:
    """Read the claims in a prepared context, retaining the target set's upstream label."""
    records, unknown = read_shapes(ts, release.lean, job / "shape", release.overlay, declarations)
    return OracleRecord(oracle=oracle, upstream=ts.upstream, declarations=declarations, unknown=unknown,
                        claims=records)


def _binding_shape(shapes: list[ClaimShape]) -> BindingShape:
    return "search" if "instantiable" in shapes else "single-checks"


def _claims(ref: bindings.Reference, oracle: OracleRecord) -> list[ClaimRecord]:
    by_claim = {r.claim: r for r in oracle.claims}
    return [by_claim[c] for c in ref.claims] if ref.claims is not None else list(oracle.claims)


def report(manifest: Path, references: list[bindings.Reference], oracles: dict[Path, OracleRecord]
           ) -> ShapeReport:
    """Count claims once per (reference file, claim) and bindings once per published declaration."""
    records: list[BindingRecord] = []
    claim_counts: Counter[ClaimShape] = Counter()
    seen: set[tuple[Path, str]] = set()
    readings = 0
    for ref in references:
        oracle = oracles[ref.oracle]
        selected = _claims(ref, oracle)
        for r in selected:
            if (ref.oracle, r.claim) not in seen:
                seen.add((ref.oracle, r.claim))
                claim_counts[r.shape] += 1
                readings += r.reading is not None and r.reading.instantiable
        shapes = [r.shape for r in selected]
        read = any(r.statement_of == ref.theorem and r.reading is not None and r.reading.instantiable
                   for r in selected)
        records.append(BindingRecord(
            upstream=ref.upstream, solution_module=ref.solution_module, theorem=ref.theorem,
            oracle=oracle.oracle, claims={r.claim: r.shape for r in selected},
            shape=_binding_shape(shapes), shape_with_readings="search" if read else _binding_shape(shapes)))
    binding_shapes: tuple[BindingShape, ...] = ("search", "single-checks")
    counts = Counts(
        claims={s: claim_counts[s] for s in SHAPES},
        readings_instantiable=readings,
        bindings={s: sum(r.shape == s for r in records) for s in binding_shapes},
        bindings_with_readings={s: sum(r.shape_with_readings == s for r in records) for s in binding_shapes},
        bindings_by_claim_shapes=dict(sorted(Counter(
            " + ".join(sorted(set(r.claims.values()))) for r in records).items())),
    )
    name = display_path(manifest)
    return ShapeReport(manifest=name, oracles=len({r.oracle for r in records}), claims=len(seen),
                       bindings=len(records), counts=counts, records=records)


def run(manifest: Path, out: Path, jobs: int, subset: bool = False) -> ShapeReport:
    """Read the shape of every claim the manifest names, one Lean pass per reference file.

    Each file's record is written to `out/oracles/<n>/shape.json` as soon as it is
    read, so an interrupted pass shows what it covered."""
    inventory = published.inventory()
    references = bindings.checked_references(manifest, inventory, subset)
    declarations = {(d.upstream, d.solution_module, d.theorem): d for d in inventory.declarations}
    rows: dict[Path, list[published.Declaration]] = defaultdict(list)
    for ref in references:
        rows[ref.oracle].append(declarations[ref.key()])
    out.mkdir(parents=True, exist_ok=False)
    paths = sorted(rows)
    base = manifest.parent.resolve()
    names = {path: path.relative_to(base).as_posix() if path.is_relative_to(base) else str(path) for path in paths}
    (out / "oracles.json").write_text(json.dumps([names[p] for p in paths], indent=2, ensure_ascii=False) + "\n")

    def one(numbered: tuple[int, Path]) -> OracleRecord:
        number, path = numbered
        work = out / "oracles" / f"{number:04d}"
        record = _oracle_record(path, names[path], rows[path], work)
        (work / "shape.json").write_text(record.model_dump_json(indent=2) + "\n")
        return record

    with ThreadPoolExecutor(jobs) as pool:
        oracles = dict(zip(paths, pool.map(one, enumerate(paths, 1))))
    result = report(manifest, references, oracles)
    (out / "shapes.json").write_text(result.model_dump_json(indent=2) + "\n")
    return result
