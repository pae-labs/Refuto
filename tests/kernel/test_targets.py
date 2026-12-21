import dataclasses
import json
from pathlib import Path

import pytest
from pydantic import ValidationError

from conftest import FIXTURES
from refuto.kernel.render import candidate_name, render_batch
from refuto.kernel import targets
from refuto.kernel.targets import (
    Binder, ClassType, FixedType, Signature, SortType, UnknownType, add_readings, oracle, parse_signatures,
)


def test_oracle_reads_claims_and_directives():
    ts = oracle(FIXTURES / "Claims.lean")
    assert ts.upstream == "openai-math"
    assert ts.imports == ["Mathlib.Data.Nat.Basic"]
    assert [t.id for t in ts.targets] == ["Claims/small", "Claims/add_zero'", "Claims/rel_symm"]
    assert ts.targets[0].const == "Refuto.Fuzz.Fixture.small"
    assert "import" not in ts.blocks["Claims"] and "fuzz-upstream" not in ts.blocks["Claims"]


def test_oracle_rejects_a_proved_theorem(tmp_path):
    f = tmp_path / "Bad.lean"
    f.write_text("-- fuzz-upstream: openai-math\nimport Lean\nnamespace X\n"
                 "theorem a : True := trivial\ntheorem b : 1 = 2 := sorry\nend X\n")
    with pytest.raises(ValueError):
        oracle(f)


HEADER: str = "-- fuzz-upstream: up\nimport Mathlib\nnamespace X\n"


def test_oracle_reads_a_statement_that_contains_assignments(tmp_path: Path) -> None:
    text = (HEADER + "theorem a : f (n := 1) = let y := 2; y := sorry\n"
            "/-- A doc comment. -/\ntheorem b' :\n    True :=\n  sorry\nprivate theorem helper : True := trivial\nend X\n")
    ts = oracle(tmp_path / "R.lean", text=text)
    assert [t.const for t in ts.targets] == ["X.a", "X.b'"]


def test_oracle_reads_every_directive(tmp_path: Path) -> None:
    text = ("-- fuzz-upstream:  up \n-- fuzz-open: A B\n-- fuzz-open: C\n-- fuzz-close: (simp; done)\n"
            "-- fuzz-prove: decide\nimport Mathlib\nimport Foo.Bar\nnamespace X\ntheorem a : True := sorry\nend X\n")
    ts = oracle(tmp_path / "R.lean", text=text)
    assert (ts.upstream, ts.imports, ts.opens) == ("up", ["Mathlib", "Foo.Bar"], ["A", "B", "C"])
    assert (ts.close_extra, ts.prove_extra) == (["(simp; done)"], ["decide"])
    assert ts.blocks["R"] == "namespace X\ntheorem a : True := sorry\nend X\n"


@pytest.mark.parametrize("text", [
    # A claim the format does not read is an error, not a silently missing target.
    HEADER + "@[simp] theorem a : True := sorry\nend X\n",
    HEADER + "/-- doc -/ theorem a : True := sorry\nend X\n",
    HEADER + "lemma a : True := sorry\nend X\n",
    HEADER + "private theorem a :\n    True := sorry\nend X\n",
    HEADER + "section\n  theorem a : True := sorry\nend\nend X\n",
    HEADER + "theorem a : True := by sorry\nend X\n",
    HEADER + "theorem a : True := trivial\ntheorem b : True := sorry\nend X\n",
    HEADER + "theorem\n  a : True := sorry\nend X\n",
    # Imports, namespaces and directives outside the format.
    HEADER + "import Foo -- trailing comment\ntheorem a : True := sorry\nend X\n",
    HEADER + "import Foo Bar\ntheorem a : True := sorry\nend X\n",
    HEADER + "section\nnamespace Y\ntheorem a : True := sorry\nend Y\nend\nend X\n",
    "-- fuzz-upstream: up\nnamespace\n  X\ntheorem a : True := sorry\n",
    HEADER + "-- fuzz-opne: A\ntheorem a : True := sorry\nend X\n",
    HEADER + "-- fuzz-open:   \ntheorem a : True := sorry\nend X\n",
    "-- fuzz-upstream: up\n-- fuzz-upstream: other\nnamespace X\ntheorem a : True := sorry\nend X\n",
])
def test_oracle_rejects_text_outside_its_format(tmp_path: Path, text: str) -> None:
    with pytest.raises(ValueError):
        oracle(tmp_path / "R.lean", text=text)


UNIVERSES: str ='refuto.univ\t{"const":"A.c","universes":1}'


def binder_record(index: int, name: str, info: str, is_prop: bool, ty: str, type_spec: dict[str, object]) -> str:
    return "refuto.sig\t" + json.dumps({"const": "A.c", "index": index, "binder": {
        "name": name, "info": info, "is_prop": is_prop, "type": ty, "type_spec": type_spec,
    }}, ensure_ascii=False)


def test_parse_signatures() -> None:
    output = "\n".join([
        UNIVERSES,
        binder_record(0, "G", "implicit", False, "Type u_1", {"kind": "sort", "is_prop": False}),
        binder_record(1, "inst._@._hyg.3", "inst", False, "Group G", {"kind": "class", "name": "Group", "index": 0}),
        binder_record(2, "h\u2028x", "explicit", True, "x  *\n   y = 1", {"kind": "unknown"}),
        "noise",
        'refuto.univ\t{"const":"A.no_binders","universes":0}',
    ])
    sigs = parse_signatures(output)
    s = sigs["A.c"]
    assert s.universes == 1
    assert s.binders[0] == Binder(name="G", info="implicit", is_prop=False, type="Type u_1",
                                 type_spec=SortType(is_prop=False))
    assert s.binders[1].type_spec == ClassType(name="Group", index=0)
    assert not s.binders[1].nameable
    assert (s.binders[2].name, s.binders[2].is_prop, s.binders[2].type) == ("h\u2028x", True, "x * y = 1")
    assert sigs["A.no_binders"].binders == () and s.definitions == ()


def test_parse_signatures_reads_definitions_classes_and_joint_instances() -> None:
    joint = binder_record(2, "inst✝", "inst", False, "Module F V", {"kind": "unknown"})
    payload = json.loads(joint.split("\t", 1)[1])
    payload["binder"] |= {"class_name": "Module", "joint": {"binders": [0, 1], "members": [[0, 0], [3, 3]]}}
    output = "\n".join([
        UNIVERSES, 'refuto.defs\t{"const":"A.c","definitions":["A.small"]}',
        binder_record(0, "F", "explicit", False, "Type", {"kind": "sort", "is_prop": False}),
        binder_record(1, "V", "explicit", False, "Type", {"kind": "sort", "is_prop": False}),
        "refuto.sig\t" + json.dumps(payload),
    ])
    s = parse_signatures(output)["A.c"]
    assert s.definitions == ("A.small",)
    assert s.binders[2].class_name == "Module" and s.binders[2].joint is not None
    assert s.binders[2].joint.members == ((0, 0), (3, 3))
    with pytest.raises(ValueError, match="out of place"):
        parse_signatures('refuto.defs\t{"const":"A.c","definitions":[]}\n' + UNIVERSES)
    payload["binder"]["joint"] = {"binders": [0, 2], "members": [[0, 0]]}  # a binder that does not precede it
    with pytest.raises(ValueError, match="does not precede"):
        parse_signatures("\n".join([UNIVERSES, *output.splitlines()[2:4], "refuto.sig\t" + json.dumps(payload)]))


@pytest.mark.parametrize("line", [
    "refuto.univ\tA.c\t0",
    "refuto.sig\tA.c\t0\tx\texplicit\tfalse\tFin 3",
    'refuto.univ\t{"const":"A.c","universes":"1"}',
    binder_record(0, "x", "not a binder kind", False, "Nat", {"kind": "fixed", "name": "Nat"}),
    binder_record(0, "x", "explicit", False, "Nat", {}),
    binder_record(0, "x", "explicit", False, "Nat", {"kind": "typo"}),
    binder_record(0, "p", "explicit", False, "Prop", {"kind": "sort"}),
    binder_record(0, "x", "explicit", False, "Fin 3", {"kind": "fin", "size": {"kind": "literal", "value": -1}}),
    binder_record(0, "x", "explicit", False, "Fin 3", {"kind": "fin", "size": {"kind": "literal", "value": True}}),
])
def test_parse_signatures_rejects_malformed_records(line: str) -> None:
    with pytest.raises(ValidationError):
        parse_signatures(f"{UNIVERSES}\n{line}")


def test_parse_signatures_rejects_an_out_of_order_binder() -> None:
    with pytest.raises(ValueError, match="binder 1 out of order"):
        parse_signatures(f"{UNIVERSES}\n{binder_record(1, 'x', 'explicit', False, 'Unit', {'kind': 'unknown'})}")


def test_parse_signatures_rejects_a_reference_to_a_non_earlier_binder() -> None:
    record = binder_record(0, "x", "explicit", False, "Fin n", {"kind": "fin", "size": {"kind": "bound", "index": 0}})
    with pytest.raises(ValidationError, match="does not precede"):
        parse_signatures(f"{UNIVERSES}\n{record}")


def test_parse_signatures_rejects_a_binder_without_universes() -> None:
    with pytest.raises(ValueError, match="binder before universe record"):
        parse_signatures(binder_record(0, "x", "explicit", False, "Unit", {"kind": "unknown"}))


def test_parse_signatures_rejects_duplicate_universe_records() -> None:
    with pytest.raises(ValueError, match="duplicate universe record"):
        parse_signatures(f"{UNIVERSES}\n{UNIVERSES}")


def test_readings_are_targets_of_their_own_after_the_reference() -> None:
    ts = oracle(FIXTURES / "WholeStatement.lean")
    claims = list(ts.targets)
    config = ts.config("v")
    [reading] = add_readings(ts, {"WholeStatement/flipped": "Refuto.Fuzz.WholeFixture.published"})
    assert ts.targets == [*claims, reading]
    assert (reading.id, reading.const) == ("WholeStatement/flipped.reading", "Refuto.Fuzz.WholeFixture.flipped.reading")
    assert reading.blocks == ("WholeStatement", "refuto.kernel.Reading", "WholeStatement#readings")
    assert all(t.blocks == ("WholeStatement",) for t in claims)
    assert ts.blocks["refuto.kernel.Reading"].count('elab "reading_of% "') == 1
    block = ts.blocks["WholeStatement#readings"]
    assert ("theorem flipped.reading : reading_of% (@flipped) (@Refuto.Fuzz.WholeFixture.published) := sorry"
            in block)
    assert ts.config("v") != config  # the hash covers the reading declarations
    text = render_batch(ts, [(claims[0], candidate_name("ab" * 32), "-- a\n"),
                             (reading, candidate_name("cd" * 32), "-- b\n")])
    assert text.count("namespace Refuto.Fuzz.WholeFixture\n") == 2  # the reference, then its readings
    assert text.count('elab "reading_of% "') == 1
    assert text.index("theorem published") < text.index("reading_of% (@flipped)")
    with pytest.raises(ValueError, match="added already"):
        add_readings(ts, {"WholeStatement/flipped": "Refuto.Fuzz.WholeFixture.published"})


def test_readings_need_a_claim_of_the_reference() -> None:
    ts = oracle(FIXTURES / "WholeStatement.lean")
    with pytest.raises(ValueError, match="no claim WholeStatement/typo"):
        add_readings(ts, {"WholeStatement/typo": "D"})


def test_no_whole_statement_claim_leaves_the_configuration_alone() -> None:
    ts = oracle(FIXTURES / "Claims.lean")
    config = ts.config("v")
    assert add_readings(ts, {}) == []
    assert ts.config("v") == config and len(ts.targets) == 3


def _claims_record(namespace: str, claims: list[str]) -> str:
    return f"refuto.claims\t{json.dumps({'namespace': namespace, 'claims': claims})}\n"


def _confirmed(ts: targets.TargetSet) -> str:
    """The claims records of a signature pass in which Lean agrees with the reader."""
    return "".join(_claims_record(c.namespace, list(c.consts)) for c in ts.claims.values())


def test_reference_broken() -> None:
    ts = targets.oracle(FIXTURES / "Claims.lean")
    number = Binder(name="n", info="explicit", is_prop=False, type="ℕ", type_spec=FixedType(name="Nat"))
    ok = Signature(universes=0, binders=(number,))
    sigs = {t.const: ok for t in ts.targets}
    assert not targets.reference_broken(sigs, ts, "warning: declaration uses 'sorry'\n" + _confirmed(ts))
    assert targets.reference_broken(sigs, ts, "Batch.lean:3:0: error: unknown identifier 'x'\n")
    # Lean 4.34 prints the name of an error that has one.
    assert targets.reference_broken(sigs, ts, "Batch.lean:3:0: error(lean.unknownIdentifier): Unknown constant `x`\n")
    for non_error in (
        'refuto.sig\t{"type":"field: errorType"}\n',
        'refuto.sig\t{"type":"field:4:0: error(lean.fake): signature data"}\n',
        "Batch.lean:3: error(lean.unknownIdentifier): Missing column\n",
        "Batch.lean:3:0: errorType\n",
        "Batch.lean:3:0: error(): Missing name\n",
        "Batch.lean:3:0: error(lean.unknownIdentifier) Missing colon\n",
    ):
        assert not targets.reference_broken(sigs, ts, non_error + _confirmed(ts))
    assert targets.reference_broken(dict(list(sigs.items())[1:]), ts, "")
    proof = Binder(name="h", info="explicit", is_prop=True, type="sorry = sorry", type_spec=UnknownType())
    bad = Signature(universes=0, binders=(proof,))
    assert targets.reference_broken({**sigs, ts.targets[0].const: bad}, ts, "")


def test_reference_broken_requires_lean_to_confirm_the_claims() -> None:
    ts = targets.oracle(FIXTURES / "Claims.lean")
    namespace = ts.claims["Claims"].namespace
    consts = [t.const for t in ts.targets]
    sigs = {c: Signature(universes=0, binders=()) for c in consts}
    with pytest.raises(targets.ClaimsMismatch, match="no claims record"):
        targets.reference_broken(sigs, ts, "")
    hidden = f"{namespace}.hidden"
    with pytest.raises(targets.ClaimsMismatch) as missed:
        targets.reference_broken(sigs, ts, _claims_record(namespace, [*consts, hidden]))
    assert f"only Lean: {hidden}" in str(missed.value) and consts[0] in str(missed.value)
    with pytest.raises(targets.ClaimsMismatch, match=f"only reader: {consts[0]}"):
        targets.reference_broken(sigs, ts, _claims_record(namespace, consts[1:]))
    # A broken reference is an outcome before its claims are compared.
    assert targets.reference_broken(sigs, ts, "Batch.lean:3:0: error: unknown identifier 'x'\n")
    # Readings Refuto adds are not the reference's claims; a target subset still needs every claim.
    readings = [f"{c}{targets.READING_SUFFIX}" for c in consts]
    subset = dataclasses.replace(ts, targets=ts.targets[:1])
    assert not targets.reference_broken(sigs, subset, _claims_record(namespace, [*consts, *readings]))
    with pytest.raises(targets.ClaimsMismatch):
        targets.reference_broken(sigs, subset, _claims_record(namespace, consts[:1]))


def test_only_oracle_blocks_are_confirmed() -> None:
    ts = targets.TargetSet("fixture", "openai-math", [], {"fixture": "namespace F\ntheorem c : True := sorry\nend F\n"},
                           [targets.Target("fixture/c", "F.c", "fixture")])
    assert not ts.claims
    assert not targets.reference_broken({"F.c": Signature(universes=0, binders=())}, ts, "")


def test_an_audit_label_replaces_the_directive(tmp_path: Path) -> None:
    text = "import Mathlib\nnamespace R\ntheorem c : True ↔ True := sorry\nend R\n"
    assert oracle(tmp_path / "R.lean", text=text, upstream="proj").upstream == "proj"
    assert oracle(tmp_path / "R.lean", text="-- fuzz-upstream: other\n" + text, upstream="proj").upstream == "proj"
