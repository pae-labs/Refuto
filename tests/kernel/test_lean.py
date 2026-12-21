import shlex
from pathlib import Path
from unittest.mock import MagicMock, patch

import pytest

from refuto.kernel import render
from conftest import mathlib_project, FIXTURES
from refuto.kernel import lean as lean_module
from refuto.kernel.lean import STARTED, Lean, LeanInvocationError, LeanResult, Upstream, ending, reached
from refuto.kernel.resources import sandbox_command
from refuto.kernel.targets import (
    ArrowType, BoundSize, BoundType, ClassType, Constructor, ConstructorField, FinsetType, FinType, FixedType,
    GraphType, InductiveParam, InductiveType, LiteralSize, SortType, Target, TargetSet, UnknownType, oracle, parse_signatures,
    ClaimsMismatch, reference_broken,
)


@pytest.mark.lean
def test_fixture_signatures(tmp_path):
    ts = oracle(FIXTURES / "Claims.lean")
    lean = Lean(mathlib_project(), tmp_path / "cache")
    res = lean.run(tmp_path / "sig", render.render_signatures(ts))
    assert render.SIGNATURES_END in res.output.splitlines()
    sigs = parse_signatures(res.output)
    small = sigs["Refuto.Fuzz.Fixture.small"]
    assert [(b.name, b.info, b.is_prop, b.type) for b in small.binders] == [
        ("n", "explicit", False, "ℕ"), ("hn", "explicit", True, "2 ≤ n")]
    rel = sigs["Refuto.Fuzz.Fixture.rel_symm"]
    assert [b.type for b in rel.binders[:5]] == ["ℕ", "Fin n → Fin n → Prop", "DecidableRel r", "Fin n", "Fin n"]
    assert rel.binders[2].info == "inst"
    # Lean lists the same claims as the oracle reader.
    assert not reference_broken(sigs, ts, res.output)


@pytest.mark.lean
def test_signature_pass_finds_a_claim_the_line_reader_does_not(tmp_path: Path) -> None:
    # Each of these closes a statement by `sorry` in a form the restricted reader accepts as a proved helper.
    hidden = """
private theorem hidden_private : 1 = 2 := by sorry

@[simp] theorem hidden_attribute : (2 : ℕ) = 3 := by
  sorry

  theorem hidden_indented : (4 : ℕ) = 5 := by sorry

private theorem proved_helper : (1 : ℕ) = 1 := rfl

end Refuto.Fuzz.Fixture
"""
    text = (FIXTURES / "Claims.lean").read_text().replace("end Refuto.Fuzz.Fixture\n", hidden)
    ts = oracle(FIXTURES / "Hidden.lean", text=text)
    reader = sorted(t.const for t in ts.targets)
    assert reader == ["Refuto.Fuzz.Fixture.add_zero'", "Refuto.Fuzz.Fixture.rel_symm", "Refuto.Fuzz.Fixture.small"]
    res = Lean(mathlib_project(), tmp_path / "cache").run(tmp_path / "sig", render.render_signatures(ts))
    assert render.SIGNATURES_END in res.output.splitlines(), res.output
    with pytest.raises(ClaimsMismatch) as mismatch:
        reference_broken(parse_signatures(res.output), ts, res.output)
    message = str(mismatch.value)
    hidden_names = [f"Refuto.Fuzz.Fixture.hidden_{n}" for n in ("attribute", "indented", "private")]
    assert f"only Lean: {', '.join(hidden_names)}\n" in message, message
    assert f"reader: {', '.join(reader)}\n" in message, message
    assert message.endswith("only reader: (none)"), message


@pytest.mark.lean
def test_equality_solution_roundtrips_nested_structure(tmp_path: Path) -> None:
    block = """
namespace SolutionFixture
structure Box where
  value : Nat
axiom Carrier {α : Type} (members : List α) : Type
axiom claim (R : Type) (h : R = Carrier [Box.mk 7]) : True
end SolutionFixture
"""
    target = Target("claim", "SolutionFixture.claim", "fixture")
    ts = TargetSet("fixture", "openai-math", [], {"fixture": block}, [target])
    lean = Lean(mathlib_project(), tmp_path / "cache")
    scan = lean.run(tmp_path / "sig", render.render_signatures(ts))
    assert scan.returncode == 0, scan.output
    solution = parse_signatures(scan.output)[target.const].binders[1].solves
    assert solution is not None
    source = f"import Lean\n{block}\ndef recovered : Type := {solution.term}\n"
    check = lean.run(tmp_path / "readback", f"{source}example : recovered = SolutionFixture.Carrier [SolutionFixture.Box.mk 7] := rfl")
    assert check.returncode == 0, check.output


@pytest.mark.lean
def test_signature_types_use_elaborated_identities_and_binder_positions(tmp_path: Path) -> None:
    block = """
namespace SignatureFixture
namespace Shadow
axiom Fin : ℕ → Type
end Shadow

local notation "Size" => _root_.Nat
local notation "Vertex" => _root_.Fin
local notation "Carrier" => _root_.Group

theorem edge {α : Sort u} {G : Type v} [Carrier G] [DecidableEq G] (g : G) (a : α)
    (n m : Size) (f : Vertex n) (l : Vertex 3) (r : Vertex n → Vertex n → Prop)
    [DecidableRel r] (s : Finset (Vertex 3)) (graph : SimpleGraph (Vertex n))
    (unequal : Vertex n → Vertex m → Prop) (mixed : Vertex n → Vertex 0 → Prop)
    (implicit : {a : Vertex 3} → Vertex 3 → Prop)
    (computed : Vertex (n + 1)) (shadowed : Shadow.Fin 3) (p : Prop)
    (literalRel : Vertex 3 → Vertex 3 → Prop) : True := trivial

theorem numbers (n : _root_.Nat) (z : Int) (q : Rat) (r : Real) (c : Complex)
    (f : Nat → Nat) (g : Nat → Real) (h : Real → Real) : True := trivial

theorem algebra {R : Type} [Semiring R] [IsDomain R] : True := trivial
end SignatureFixture
set_option pp.notation false
"""
    ts = TargetSet("fixture", "openai-math", ["Mathlib"], {"fixture": block}, [
        Target(name, f"SignatureFixture.{name}", "fixture") for name in ("edge", "numbers", "algebra")
    ])
    res = Lean(mathlib_project(), tmp_path / "cache").run(tmp_path / "sig", render.render_signatures(ts))
    assert res.returncode == 0, res.output
    sigs = parse_signatures(res.output)
    edge = sigs["SignatureFixture.edge"]
    assert edge.universes == 2
    fin_n, fin_m, fin_3 = (FinType(size=BoundSize(index=6)), FinType(size=BoundSize(index=7)),
                           FinType(size=LiteralSize(value=3)))
    prop = SortType(is_prop=True)

    def relation(left: FinType, right: FinType) -> ArrowType:
        return ArrowType(domain=left, codomain=ArrowType(domain=right, codomain=prop))

    # `Fin (n + 1)` has no size Lean reports as a number or a binder: it is described as the structure it is,
    # its parameter `n + 1`, a number rather than a type, by name only.
    computed = InductiveType(name="Fin", params=(InductiveParam(name="n", type_spec=UnknownType()),),
                             constructors=(Constructor(name="Fin.mk", fields=(
        ConstructorField(name="val", info="explicit", is_prop=False, type_spec=FixedType(name="Nat")),
        ConstructorField(name="isLt", info="explicit", is_prop=True, type_spec=None))),))
    assert [b.type_spec for b in edge.binders] == [
        SortType(is_prop=False), SortType(is_prop=False),
        ClassType(name="Group", index=1), ClassType(name="DecidableEq", index=1),
        BoundType(index=1), BoundType(index=0), FixedType(name="Nat"), FixedType(name="Nat"),
        fin_n, fin_3, relation(fin_n, fin_n), ClassType(name="DecidableRel", index=10),
        FinsetType(element=fin_3), GraphType(vertex=fin_n),
        relation(fin_n, fin_m), relation(fin_n, FinType(size=LiteralSize(value=0))), UnknownType(), computed,
        UnknownType(), prop, relation(fin_3, fin_3),
    ]
    numbers = sigs["SignatureFixture.numbers"]
    assert numbers.binders[0].type == "Nat"  # Candidate generation must not depend on the `ℕ` notation.
    assert [b.type_spec for b in numbers.binders] == [
        FixedType(name="Nat"), FixedType(name="Int"), FixedType(name="Rat"), FixedType(name="Real"),
        FixedType(name="Complex"), ArrowType(domain=FixedType(name="Nat"), codomain=FixedType(name="Nat")),
        ArrowType(domain=FixedType(name="Nat"), codomain=FixedType(name="Real")),
        ArrowType(domain=FixedType(name="Real"), codomain=FixedType(name="Real")),
    ]
    assert [b.type_spec for b in sigs["SignatureFixture.algebra"].binders] == [
        SortType(is_prop=False), ClassType(name="Semiring", index=0), ClassType(name="IsDomain", index=0),
    ]


@pytest.mark.lean
def test_instance_search_says_which_pool_members_fit_a_type_variable(tmp_path: Path) -> None:
    block = """
namespace PoolFixture
theorem t {G : Type u} [Group G] [Fintype G] {R : Type v} [CommRing R] [NoZeroDivisors R] (V : Type)
    [AddCommGroup V] [Module R V] : True := trivial
end PoolFixture
"""
    ts = TargetSet("fixture", "openai-math", ["Mathlib"], {"fixture": block}, [Target("t", "PoolFixture.t", "fixture")])
    pool = ["ZMod 4", "Multiplicative (ZMod 4)", "Equiv.Perm (Fin 3)", "ℤ", "NoSuchFormer 3", "ZMod 2 × ZMod 2"]
    res = Lean(mathlib_project(), tmp_path / "cache").run(tmp_path / "sig", render.render_signatures(ts, pool))
    assert res.returncode == 0, res.output  # a member that does not elaborate is left out without an error
    g, r, v = (b.type_spec for b in parse_signatures(res.output)["PoolFixture.t"].binders if b.info != "inst")
    assert g == SortType(is_prop=False, fits=(1, 2))  # groups with a Fintype instance
    assert r == SortType(is_prop=False, fits=(3,))  # ZMod 4 has zero divisors, and so has the product
    # `Module R V` mentions R as well: it is not asked of V alone, so every additive group fits.
    assert v == SortType(is_prop=False, fits=(0, 3, 5))


def test_ending_reads_the_exit_status(tmp_path: Path) -> None:
    log = tmp_path / "lean.log"
    assert ending(LeanResult("", 0, 0.0), log) == "exited"
    assert ending(LeanResult("", 1, 0.0), log) == "exited"
    assert ending(LeanResult("", 124, 0.0), log) == "stopped"  # `timeout`
    assert ending(LeanResult("", 137, 0.0), log) == "stopped"  # SIGKILL
    for status in (2, 125, 126, 127, 128, -9):
        with pytest.raises(LeanInvocationError, match="lean.log"):
            ending(LeanResult("", status, 0.0), log)


def test_reached_needs_the_marker_of_a_lean_that_ended_by_itself(tmp_path: Path) -> None:
    log = tmp_path / "lean.log"
    assert reached(LeanResult("a\nEND\n", 1, 0.0), "END", log)
    assert not reached(LeanResult("", 124, 0.0), "END", log)
    assert not reached(LeanResult("a\nEND\n", 124, 0.0), "END", log)
    # Lean exits 1 without reading any command when an import fails.
    with pytest.raises(LeanInvocationError, match="before the end of its file"):
        reached(LeanResult("Batch.lean:1:0: error: unknown module prefix 'X'\n", 1, 0.0), "END", log)
    with pytest.raises(LeanInvocationError, match="was not run"):
        reached(LeanResult("", 127, 0.0), "END", log)


@pytest.mark.parametrize(("marker", "output", "found"), [
    ("END\t", "END\tpayload\n", True),
    ("END\t", "noise\nEND\tpayload\n", True),
    ("END\t", "noise END\tpayload\n", False),
    ("END\n", "noise\nEND\n", True),
    ("END\n", "noise END\n", False),
    ("END\n", "END extra\n", False),
    ("END\n", "END", False),
])
def test_reached_matches_line_prefix(tmp_path, marker, output, found):
    result = LeanResult(output, 0, 0.0)
    if found:
        assert reached(result, marker, tmp_path / "lean.log")
    else:
        with pytest.raises(LeanInvocationError, match="before the end of its file"):
            reached(result, marker, tmp_path / "lean.log")


def sandbox_returning(
    monkeypatch: pytest.MonkeyPatch, returncode: int, stdout: str, stderr: str,
) -> Lean:
    """Replace the sandbox subprocess without starting it in `Lean.__init__`."""
    lean = object.__new__(Lean)
    lean.base = "/lib"
    lean.up = Upstream("test", Path("/work"), "test", ".")
    # Mimic the context-managed child; only the subprocess boundary is substituted.
    child = MagicMock()
    child.__enter__.return_value = child
    child.communicate.return_value = (stdout, stderr)
    child.returncode = returncode
    monkeypatch.setattr(lean_module.subprocess, "Popen", lambda *args, **kwargs: child)
    # The fixture upstream has no toolchain to stamp: ask Lake every time (test_lake_current covers the record).
    monkeypatch.setattr(lean_module, "lake_current", lambda up, targets, check, log=None: check())
    return lean


def test_a_sandbox_that_does_not_start_its_command_is_not_a_lean_result(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    # bwrap exits 1 when it cannot set the sandbox up: the same status as a Lean error.
    lean = sandbox_returning(monkeypatch, 1, "", "bwrap: Can't find source path /work/home\n")
    with pytest.raises(LeanInvocationError, match="did not start its command"):
        lean._timed(tmp_path, [], "true", "lean.log")
    assert "bwrap" in (tmp_path / "lean.log").read_text()


def test_a_started_sandbox_keeps_the_marker_in_its_log(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    lean = sandbox_returning(monkeypatch, 1, f"{STARTED}\nout\n", "err\n")
    res = lean._timed(tmp_path, [], "true", "lean.log")
    assert (res.output, res.returncode) == ("out\nerr\n", 1)
    assert (tmp_path / "lean.log").read_text() == f"{STARTED}\nout\nerr\n"


def test_output_cut_in_the_middle_of_a_character_still_reads(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    # A Lean process killed at its timeout can stop inside a multibyte character, here the first byte of `ℕ`.
    lean = object.__new__(Lean)
    lean.up = Upstream("test", tmp_path, "test", ".")
    sandbox = tmp_path / "sandbox.sh"
    sandbox.write_text(f"#!/bin/sh\necho '{STARTED}'\nprintf 'n : \\342'\n")
    sandbox.chmod(0o755)
    monkeypatch.setattr(lean_module, "sandbox_command", lambda: [str(sandbox)])
    res = lean._timed(tmp_path, [], "true", "lean.log")
    assert res.output == "n : \ufffd"


def test_missing_sandbox_executable_is_logged(tmp_path, monkeypatch):
    lean = object.__new__(Lean)
    lean.up = Upstream("test", tmp_path, "test", ".")
    sandbox = tmp_path / "missing-sandbox"
    monkeypatch.setattr(lean_module, "sandbox_command", lambda: [str(sandbox)])
    with pytest.raises(LeanInvocationError, match="lean.log") as exc:
        lean._timed(tmp_path, [], "true", "lean.log")
    assert isinstance(exc.value.__cause__, FileNotFoundError)
    assert str(sandbox) in (tmp_path / "lean.log").read_text()


def test_child_io_error_is_not_a_spawn_failure(tmp_path: Path) -> None:
    lean = object.__new__(Lean)
    lean.up = Upstream("test", tmp_path, "test", ".")
    with patch.object(lean_module.subprocess, "Popen") as spawn:
        spawn.return_value.communicate.side_effect = OSError("read failed")
        with pytest.raises(OSError, match="read failed"):
            lean._timed(tmp_path, [], "true", "lean.log")


@pytest.mark.parametrize(("returncode", "stdout"), [(1, ""), (0, "\n")])
def test_failed_lean_path_setup_logs_stderr(tmp_path, monkeypatch, returncode, stdout):
    sandbox_returning(monkeypatch, returncode, f"{STARTED}\n{stdout}", "lake diagnostic\n")
    with pytest.raises(LeanInvocationError, match=r"lean_path\.test\.log"):
        Lean(Upstream("test", tmp_path, "test", "."), tmp_path)
    assert "lake diagnostic" in (tmp_path / "lean_path.test.log").read_text()
    assert not (tmp_path / "lean_path.test").exists()


def test_lean_path_setup_caches_stdout_only(tmp_path, monkeypatch):
    sandbox_returning(monkeypatch, 0, f"{STARTED}\n/lib\n", "lake diagnostic\n")
    lean = Lean(Upstream("test", tmp_path, "test", "."), tmp_path)
    assert lean.base == "/lib"
    assert "lake diagnostic" in (tmp_path / "lean_path.test.log").read_text()


@pytest.mark.parametrize(("returncode", "built"), [(0, True), (1, False)])
def test_compile_tells_a_built_module_from_one_with_errors(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, returncode: int, built: bool,
) -> None:
    diagnostic = "A/B.lean:1:0: error: unknown module prefix 'X'\n" if not built else ""
    lean = sandbox_returning(monkeypatch, returncode, f"{STARTED}\n{diagnostic}", "")
    assert lean.compile(tmp_path, "A/B.lean", tmp_path / "overlay", tmp_path) is built


@pytest.mark.parametrize("returncode", [124, 137, 127])
def test_a_compile_that_was_stopped_or_never_ran_is_raised(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, returncode: int,
) -> None:
    lean = sandbox_returning(monkeypatch, returncode, f"{STARTED}\n", "")
    with pytest.raises(LeanInvocationError, match="build.A.B.lean.log"):
        lean.compile(tmp_path, "A/B.lean", tmp_path / "overlay", tmp_path)


@pytest.mark.parametrize(("returncode", "current"), [(0, True), (lean_module.LAKE_OUT_OF_DATE, False)])
def test_build_current_reads_lakes_exit_status(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, returncode: int, current: bool,
) -> None:
    lean = sandbox_returning(monkeypatch, returncode, f"{STARTED}\n", "")
    assert lean.build_current(tmp_path, "Solution.Main") is current


@pytest.mark.parametrize("returncode", [1, 2])
def test_build_current_without_an_answer_raises(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, returncode: int,
) -> None:
    lean = sandbox_returning(monkeypatch, returncode, f"{STARTED}\n", "")
    with pytest.raises(LeanInvocationError, match="lake-no-build.Solution.Main.log"):
        lean.build_current(tmp_path, "Solution.Main")


def test_a_registry_upstream_keeps_its_sandbox_argv(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    seen: list[list[str]] = []
    lean = object.__new__(Lean)
    lean.base, lean.up = "/lib", Upstream("openai-math", tmp_path, "ws", "lean")
    child = MagicMock()
    child.__enter__.return_value = child
    child.communicate.return_value = (f"{STARTED}\n", "")
    child.returncode = 0
    monkeypatch.setattr(lean_module.subprocess, "Popen", lambda cmd, **_: seen.append(cmd) or child)
    lean._timed(tmp_path, [], "true", "x.log")
    assert seen[0][:8] == [*sandbox_command(), "none", "/work/upstream/ws/lean",
                           f"ro:{tmp_path}/upstream:/work/upstream", f"ro:{tmp_path}/home:/work/home",
                           f"rw:{tmp_path}:/job", "--"]
    assert seen[0][-1] == f"echo {shlex.quote(STARTED)}; true"
