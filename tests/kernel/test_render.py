import pytest

from conftest import fixture_project

from refuto.kernel.choice import PROVE, Choice
from refuto.kernel.render import (
    CORE_CLOSE, NOT_PROVED, NOT_REFUTED, OBJECTS, PROOF_EXPR, STEP, candidate_name, objects_line, proved_instance,
    render_batch, render_candidate, render_candidate_extract, render_candidate_verify, render_holds, version,
)
from refuto.kernel.targets import Binder, FixedType, Signature, SortType, Target, TargetSet, UnknownType


def tset(**kw):
    return TargetSet("t", "openai-math", ["Mathlib"], {"b": "namespace X\ntheorem c : True := sorry\nend X\n"},
                     [Target("t/c", "X.c", "b")], **kw)


def test_candidate_text():
    ts = tset(close_extra=["(norm_num; done)"], prove_extra=["positivity"], opens=["X"])
    sig = Signature(universes=1, binders=(
        Binder(name="n", info="explicit", is_prop=False, type="Nat", type_spec=FixedType(name="Nat")),
        Binder(name="hn", info="explicit", is_prop=True, type="2 ≤ n", type_spec=UnknownType()),
    ))
    a = [(sig.binders[0], Choice("(3 : ℕ)", "3:ℕ", value=3)), (sig.binders[1], PROVE)]
    text = render_candidate(ts, ts.targets[0], sig, a, "ab" * 32, heartbeats=1000)
    # one budget outside the steps, 7 closing steps (`tauto` last, under Mathlib), and 8 proving steps for
    # the one hypothesis: `infer_instance` first, `fun_prop` and `tauto` last
    assert text.startswith("set_option maxHeartbeats 16000 in\nopen X in\n")
    assert f"theorem {candidate_name('ab' * 32)} : (type_of% @X.c.{{0}}) → False := by" in text
    prove = ["infer_instance", "positivity", "decide", "(simp; done)", "omega", "rfl", "fun_prop", "tauto"]
    chain = " | ".join([*(f"fuzz_step 1000 ({t})" for t in prove), NOT_PROVED])
    assert f"have hc := h (n := (3 : ℕ)) (hn := (by first | {chain}))\n" in text
    alts = [line.strip()[2:] for line in text.splitlines() if line.strip().startswith("| ")]
    assert alts == [f"fuzz_step 1000 ({t})" for t in ["(norm_num; done)", *CORE_CLOSE, "tauto"]] + [NOT_REFUTED]
    # Without Mathlib, no `fun_prop` and no `tauto`.
    core = TargetSet("t", "openai-math", [], ts.blocks, ts.targets)
    plain = render_candidate(core, core.targets[0], sig, a, "ab" * 32, heartbeats=1000)
    assert "fun_prop" not in plain and "tauto" not in plain and "(infer_instance)" in plain
    # The definitions of the statement's own file are unfolded by a last close step.
    own = sig.model_copy(update={"definitions": ("X.small", "X.«odd name»")})
    unfold = render_candidate(ts, ts.targets[0], own, [(own.binders[0], a[0][1]), (own.binders[1], PROVE)], "ab" * 32,
                              heartbeats=1000)
    assert [line.strip()[2:] for line in unfold.splitlines() if line.strip().startswith("| ")][-2:] == [
        "fuzz_step 1000 ((simp_all [_root_.X.small, _root_.X.«odd name»]; done))", NOT_REFUTED]
    strong = render_candidate(ts, ts.targets[0], sig, a, "ab" * 32, heartbeats=1000, strong=True)
    # grind and, as this target set imports Mathlib, aesop, each at a fifth of the step budget
    assert [line.strip()[2:] for line in strong.splitlines() if line.strip().startswith("| ")][-3:] == [
        "fuzz_step 200 (grind)", "fuzz_step 200 ((aesop (config := { terminal := true })))", NOT_REFUTED]


def test_a_repeated_binder_name_passes_the_objects_by_position():
    ts = tset()
    nat = FixedType(name="Nat")
    sig = Signature(universes=0, binders=(
        Binder(name="s", info="explicit", is_prop=False, type="ℕ", type_spec=nat),
        Binder(name="hs", info="explicit", is_prop=True, type="s < 3", type_spec=UnknownType()),
        Binder(name="s", info="explicit", is_prop=False, type="ℕ", type_spec=nat),
        Binder(name="inst✝", info="inst", is_prop=False, type="Fact (s < 5)", type_spec=UnknownType()),
        Binder(name="x", info="explicit", is_prop=False, type="X", type_spec=UnknownType()),
        Binder(name="y", info="explicit", is_prop=False, type="ℕ", type_spec=nat),
        Binder(name="inst✝", info="inst", is_prop=False, type="Fact (y < 5)", type_spec=UnknownType()),
    ))
    # Applications, as a pool type `Fin 1` is: by position each goes in parentheses.
    one, two, three = (Choice(f"Nat.succ {n}", f"{n + 1}:ℕ") for n in (0, 1, 2))
    b = sig.binders
    full = [(b[0], one), (b[1], PROVE), (b[2], two), (b[5], three)]
    text = render_candidate(ts, ts.targets[0], sig, full, "ab" * 32, heartbeats=1000)
    [line] = [ln for ln in text.splitlines() if ln.startswith(OBJECTS)]
    proof = line.split("(Nat.succ 0) ", 1)[1].split(" (Nat.succ 1)", 1)[0]
    assert proof.startswith("(by first | fuzz_step 1000 (infer_instance)") and proof.endswith(f"| {NOT_PROVED})")
    # The binder `x` is left quantified; the instances after `y` are Lean's, as named arguments would be.
    assert line == f"{OBJECTS}fun refuto_x4 => @h (Nat.succ 0) {proof} (Nat.succ 1) _ refuto_x4 (Nat.succ 2) _"
    assert text.splitlines().index(line) == objects_line(text)
    holds = render_holds(ts, ts.targets[0], sig, full, "ab" * 32, heartbeats=1000)
    # The hypothesis stays a premise.
    assert "type_of% (fun refuto_x1 refuto_x4 => @X.c (Nat.succ 0) refuto_x1 (Nat.succ 1) _ refuto_x4 (Nat.succ 2) _)" in holds
    # A prefix ends at its last object, with the instances right after it.
    short = render_holds(ts, ts.targets[0], sig, [(b[0], one), (b[1], PROVE), (b[2], two)], "ab" * 32)
    assert "type_of% (fun refuto_x1 => @X.c (Nat.succ 0) refuto_x1 (Nat.succ 1) _)" in short
    assert "type_of% (@X.c (Nat.succ 0))" in render_holds(ts, ts.targets[0], sig, [(b[0], one), (b[1], PROVE)], "ab" * 32)
    assert "type_of% (@X.c)" in render_holds(ts, ts.targets[0], sig, [], "ab" * 32)
    # Binders are told apart by identity, not by value: an equal copy is not the signature's.
    with pytest.raises(ValueError, match="not in the signature"):
        render_candidate(ts, ts.targets[0], sig, [(b[0].model_copy(), one)], "ab" * 32)


def test_an_instance_binder_about_a_generated_object_is_proved_by_the_chain():
    ts = tset()
    nat = FixedType(name="Nat")
    sig = Signature(universes=0, binders=(
        Binder(name="G", info="explicit", is_prop=False, type="Type", type_spec=SortType(is_prop=False), deps=()),
        Binder(name="inst✝", info="inst", is_prop=False, type="Group G", type_spec=UnknownType(), deps=(0,),
               class_name="Group"),
        Binder(name="p", info="explicit", is_prop=False, type="ℕ", type_spec=nat, deps=()),
        Binder(name="inst✝¹", info="inst", is_prop=True, type="Fact p.Prime", type_spec=UnknownType(), deps=(2,),
               class_name="Fact"),
        Binder(name="inst✝²", info="inst", is_prop=False, type="DecidableEq G", type_spec=UnknownType(), deps=(0,),
               class_name="DecidableEq"),
        Binder(name="r", info="explicit", is_prop=False, type="ℕ → Prop", type_spec=UnknownType(), deps=()),
        Binder(name="inst✝³", info="inst", is_prop=False, type="DecidablePred r", type_spec=UnknownType(), deps=(5,),
               class_name="DecidablePred"),
        Binder(name="x", info="explicit", is_prop=False, type="G", type_spec=UnknownType(), deps=(0,)),
    ))
    b = sig.binders
    assert [i for i in range(len(b)) if proved_instance(sig, i)] == [3]  # not types, not decidability
    group, two = Choice("ZMod 3", "ZMod 3"), Choice("(2 : ℕ)", "2:ℕ")
    text = render_candidate(ts, ts.targets[0], sig, [(b[0], group), (b[2], two)], "ab" * 32, heartbeats=1000)
    [line] = [ln for ln in text.splitlines() if ln.startswith(OBJECTS)]
    proved = line.split("((2 : ℕ)) ", 1)[1].removesuffix(" _")
    # By position, as instance search would otherwise fill it; the decidability instance after it is Lean's.
    assert line == f"{OBJECTS}@h (ZMod 3) _ ((2 : ℕ)) {proved} _"
    assert proved.startswith("(by first | fuzz_step 1000 (infer_instance)")
    assert "maxHeartbeats 14000" in text  # 1 + 6 close steps + 7 prove steps for the obligation
    # The companion keeps it a premise.
    holds = render_holds(ts, ts.targets[0], sig, [(b[0], group), (b[2], two)], "ab" * 32)
    assert "type_of% (@X.c (ZMod 3) _ ((2 : ℕ)))" in holds


def test_a_named_instance_choice_preserves_an_omitted_default_argument() -> None:
    ts = tset()
    sig = Signature(universes=0, binders=(
        Binder(name="n", info="explicit", is_prop=False, type="ℕ", type_spec=FixedType(name="Nat"), deps=()),
        Binder(name="m", info="explicit", is_prop=False, type="optParam ℕ 3", type_spec=UnknownType(),
               deps=(), default=True),
        Binder(name="i", info="inst", is_prop=True, type="Fact (n = 2)", type_spec=UnknownType(),
               deps=(0,), class_name="Fact"),
    ))
    [n, _, i] = sig.binders
    chosen = [(n, Choice("(2 : ℕ)", "2:ℕ")), (i, Choice("⟨rfl⟩", "fact"))]
    text = render_candidate(ts, ts.targets[0], sig, chosen, "ab" * 32)
    assert f"{OBJECTS}h (n := (2 : ℕ)) (i := ⟨rfl⟩)\n" in text
    assert "type_of% (X.c (n := (2 : ℕ)) (i := ⟨rfl⟩))" in render_holds(ts, ts.targets[0], sig, chosen, "ab" * 32)


def test_an_assignment_that_stops_before_an_implicit_binder_leaves_it_quantified():
    ts = tset()
    nat = FixedType(name="Nat")
    sig = Signature(universes=0, binders=(
        Binder(name="n", info="explicit", is_prop=False, type="ℕ", type_spec=nat, deps=()),
        Binder(name="f", info="implicit", is_prop=False, type="(k : ℕ) → Fin (k + 1)", type_spec=UnknownType(),
               deps=()),
        Binder(name="m", info="explicit", is_prop=False, type="ℕ", type_spec=nat, deps=()),
    ))
    two = Choice("(2 : ℕ)", "2:ℕ")
    text = render_candidate(ts, ts.targets[0], sig, [(sig.binders[0], two)], "ab" * 32)
    # By name Lean would instantiate `f` and could not fill it.
    assert f"{OBJECTS}@h ((2 : ℕ))\n" in text
    assert "type_of% (@X.c ((2 : ℕ)))" in render_holds(ts, ts.targets[0], sig, [(sig.binders[0], two)], "ab" * 32)
    # Nothing assigned: the whole statement, not `h` with `f` instantiated.
    implicit_first = Signature(universes=0, binders=sig.binders[1:])
    assert f"{OBJECTS}@h\n" in render_candidate(ts, ts.targets[0], implicit_first, [], "ab" * 32)
    # Lean fills an explicit binder with a default value by itself, and goes on to the implicit one.
    default = Binder(name="g", info="explicit", is_prop=False, type="optParam ℕ 3", type_spec=UnknownType(), deps=(),
                     default=True)
    with_default = Signature(universes=0, binders=(sig.binders[0], default, sig.binders[1]))
    assert f"{OBJECTS}@h ((2 : ℕ))\n" in render_candidate(ts, ts.targets[0], with_default,
                                                         [(with_default.binders[0], two)], "ab" * 32)
    # An implicit binder after an explicit one left quantified is no reason: Lean stops at the explicit one.
    later = Signature(universes=0, binders=(sig.binders[0], sig.binders[2], sig.binders[1]))
    assert f"{OBJECTS}h (n := (2 : ℕ))\n" in render_candidate(ts, ts.targets[0], later, [(later.binders[0], two)],
                                                               "ab" * 32)


def test_candidate_without_arguments():
    ts = tset()
    text = render_candidate(ts, ts.targets[0], Signature(universes=0, binders=()), [], "cd" * 32)
    assert "  have hc := h\n" in text and "(type_of% @X.c) → False :=" in text


def test_batch_has_imports_step_blocks_queries():
    ts = tset()
    name = candidate_name("ef" * 32)
    text = render_batch(ts, [(ts.targets[0], name, "-- candidate\n")])
    assert text.startswith("import Lean\nimport Mathlib\n")
    assert text.count('elab "fuzz_step "') == 1 and text.count("namespace X") == 1
    assert f"#print axioms {name}" in text and f'["{name}"]' in text


def test_version_is_stable():
    assert version() == version() and len(version()) == 64


def test_replay_extract_and_verify_check_frame_and_dedupe_expr_helper():
    ts = tset()
    target = ts.targets[0]
    name = candidate_name("ef" * 32)
    body = f"theorem {name} : (type_of% @X.c) → False := by sorry\n"
    cert = render_batch(ts, [(target, name, body)])

    extract = render_candidate_extract(ts, target, name, cert)
    assert f"#refuto_replay_capture {name}\n{body}\n#refuto_replay_end\n" in extract
    assert extract.count("namespace Refuto.Checker") == 1

    verify = render_candidate_verify(ts, target, name, "ab12")
    assert f"#refuto_replay_verify {name} X.c \"ab12\"\n#print axioms {name}\n" in verify
    assert body not in verify and verify.count("namespace Refuto.Checker") == 1

    # Reject a tampered reference block or a body attempting to break out of the capture block.
    with pytest.raises(ValueError, match="not the certificate"):
        render_candidate_extract(ts, target, name, cert.replace("theorem c : True", "theorem c : False"))
    escaped = render_batch(ts, [(target, name, body + "#refuto_replay_end\n")])
    with pytest.raises(ValueError, match="reserved replay delimiter"):
        render_candidate_extract(ts, target, name, escaped)

    # Frozen-reading blocks already inline ProofExpr.lean; replay must not duplicate `Refuto.Checker`.
    frozen_ts = TargetSet("t", "openai-math", ["Mathlib"],
                          {"b": "namespace X\ntheorem c : True := sorry\nend X\n", "frozen": PROOF_EXPR.read_text()},
                          [Target("t/c", "X.c", "b", ("frozen",))])
    frozen_cert = render_batch(frozen_ts, [(frozen_ts.targets[0], name, body)])
    assert render_candidate_extract(frozen_ts, frozen_ts.targets[0], name, frozen_cert).count("namespace Refuto.Checker") == 1
    assert render_candidate_verify(frozen_ts, frozen_ts.targets[0], name, "ab12").count("namespace Refuto.Checker") == 1


@pytest.mark.lean
def test_a_step_that_hits_a_resource_limit_does_not_end_the_chain(tmp_path):
    from refuto.kernel.axioms import kernel_query, verdict
    from refuto.kernel.lean import Lean

    # `decide` runs into the recursion limit on this statement; `omega` proves it.
    body = ("theorem {name} : ∀ a b c : Fin 200, a.val + b.val + c.val < 600 := by\n"
            "  first\n    | {decide}\n    | {omega}\n    | fail \"no step closed the goal\"\n")
    text = ("import Lean\n" + STEP.read_text()
            + body.format(name="bare", decide="decide", omega="omega")
            + body.format(name="guarded", decide="fuzz_step 400 (decide)", omega="fuzz_step 400 (omega)")
            + "#print axioms bare\n#print axioms guarded\n" + kernel_query(["bare", "guarded"]))
    out = Lean(fixture_project(tmp_path), tmp_path / "cache").run(tmp_path / "job", text).output
    assert verdict(out, "bare")[0] == "not-refuted"  # `omega` never ran: Lean closed the proof with `sorry`
    assert verdict(out, "guarded")[0] == "refuted"   # the verdict's word for: proved, standard axioms only
