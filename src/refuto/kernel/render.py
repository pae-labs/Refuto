"""Lean text of signature passes, candidates and batches."""
from __future__ import annotations

import hashlib
from collections.abc import Sequence
from pathlib import Path

from . import archived
from .axioms import kernel_query
from .choice import PROVE, PROVE_HOLE, Choice
from .targets import Binder, Signature, SortType, Target, TargetSet

SIGNATURE = Path(__file__).with_name("Signature.lean")
# Not part of `version`: the claims it lists are checked against the reader's, never searched.
CLAIMS = Path(__file__).with_name("Claims.lean")
# Printed by `#fuzz_signatures_end`, the last command of a signature file.
SIGNATURES_END: str = "refuto.signatures\tend"


def _head(ts: TargetSet, block_ids: list[str], extra: str = "") -> str:
    imports = "".join(f"import {m}\n" for m in ["Lean", *ts.imports])
    blocks = "\n".join(ts.blocks[b] for b in dict.fromkeys(block_ids))
    return imports + "\n" + extra + "\n" + blocks + "\n"


def _claims(ts: TargetSet) -> str:
    """`#fuzz_claims` for the namespace of every rendered reference block whose claims the reader listed."""
    blocks = dict.fromkeys(b for t in ts.targets for b in t.blocks)
    return "".join(f"#fuzz_claims {ts.claims[b].namespace}\n" for b in blocks if b in ts.claims)


def render_signatures(ts: TargetSet, pool: Sequence[str] = ()) -> str:
    """Render the pass that emits JSON binder records, the claims of each reference, and a completion marker.

    `pool` lists the closed types for a type variable (search.catalog); with it, each type
    variable's record says which of them have the instances the statement asks of it."""
    commands = "".join(f"#fuzz_signature {t.source}\n" for t in ts.targets)
    extra = SIGNATURE.read_text() + CLAIMS.read_text()
    return (_head(ts, [b for t in ts.targets for b in t.blocks], extra) + _pool(pool) + commands
            + _claims(ts) + "#fuzz_signatures_end\n")


STATEMENT = Path(__file__).with_name("Statement.lean")
# Printed by `#fuzz_statements_end`, the last command of a statement file.
STATEMENTS_END: str = "refuto.statements\tend"


def render_statements(ts: TargetSet) -> str:
    """Render the pass that prints the type of each target's declaration and a completion marker."""
    commands = "".join(f"#fuzz_statement {t.source}\n" for t in ts.targets)
    return (_head(ts, [b for t in ts.targets for b in t.blocks], STATEMENT.read_text()) + commands
            + "#fuzz_statements_end\n")


DEFINITIONS = Path(__file__).with_name("Definitions.lean")


def render_definitions(ts: TargetSet) -> str:
    """Render the pass that prints the project's own definitions each target's statement uses, and the marker."""
    commands = "".join(f"#fuzz_definitions {t.source}\n" for t in ts.targets)
    return (_head(ts, [b for t in ts.targets for b in t.blocks], STATEMENT.read_text() + DEFINITIONS.read_text())
            + commands + "#fuzz_statements_end\n")


SHAPE = Path(__file__).with_name("Shape.lean")
READING = Path(__file__).with_name("Reading.lean")


def _pool(pool: Sequence[str]) -> str:
    return "".join(f"#fuzz_pool {i} ({term})\n" for i, term in enumerate(pool))


def render_shapes(ts: TargetSet, declarations: list[str], pool: Sequence[str] = ()) -> str:
    """Render the pass that emits each claim's signature, its shape, and the signature of its reading.

    `declarations` are the full names of the published declarations a claim may
    state whole; see Shape.lean. `pool` is as for `render_signatures`."""
    names = " ".join(declarations)
    commands = "".join(f"#fuzz_signature {t.source}\n#fuzz_shape {t.source} {names}\n" for t in ts.targets)
    extra = READING.read_text() + SIGNATURE.read_text() + CLAIMS.read_text() + SHAPE.read_text()
    return (_head(ts, [b for t in ts.targets for b in t.blocks], extra) + _pool(pool) + commands
            + _claims(ts) + "#fuzz_signatures_end\n")


STEP = Path(__file__).with_name("Step.lean")

# Core tactics only: a target set that imports Mathlib adds its own (targets.py).
# The whole chain is rendered into every candidate as one `first | ... | fail`,
# each step inside `fuzz_step` (Step.lean). `first` turns off error recovery in
# its alternatives, so an `exact` whose proof fails throws instead of closing
# the goal with `sorry`. `fuzz_step` makes a step that runs into a recursion or
# heartbeat limit fail in the same way; `first` alone would stop there.
# Extending a tactic with `macro_rules` gives neither guarantee.
CORE_PROVE = ["decide", "(simp; done)", "omega", "rfl"]
# The prove chain starts with instance synthesis, which settles a class-valued hypothesis (`T1Space X`,
# an instance binder about a generated object) at once and fails at once on any other goal; under
# Mathlib it ends with `fun_prop` (function properties: `Continuous`, `DifferentiableAt`) and `tauto`.
PROVE_FIRST: tuple[str, ...] = ("infer_instance",)
MATHLIB_PROVE_LATE: tuple[str, ...] = ("fun_prop", "tauto")
CORE_CLOSE = ["decide", "(simp; done)", "omega", "(intro hc; simp_all; done)",
              "(rintro ⟨⟩; repeat (first | (rename_i h; revert h)); decide)"]
# After the core close steps: under Mathlib `tauto`; and, where the statement mentions definitions of
# its own file (`Signature.definitions`), `simp_all` with them unfolded.
MATHLIB_CLOSE_LATE: tuple[str, ...] = ("tauto",)
UNFOLD_CLOSE: str = "(simp_all [{definitions}]; done)"
# Instance binders that instance search is left to, whatever they mention: the decidability classes,
# whose instances the generators make by construction (a predicate as membership in a list).
DECIDABILITY: frozenset[str] = frozenset({"Decidable", "DecidableEq", "DecidablePred", "DecidableRel"})
NOT_REFUTED: str = 'fail "refuto: not refuted"'
# The last step of the prove chain, so that its failure has a message of its own.
NOT_PROVED_MESSAGE: str = "refuto: not proved"
NOT_PROVED: str = f'fail "{NOT_PROVED_MESSAGE}"'
# Passed by position (`_apply`), a binder left quantified before the last object is bound as this
# prefix and its position.
FRESH: str = "refuto_x"
# An object passed by position, in parentheses: a term such as a pool type `Fin 1` is an application.
POSITIONAL: str = "({term})"

# The line that passes the objects: an error on it that is not the prove chain's is an object that
# does not elaborate.
OBJECTS: str = "  have hc := "
# `→ False` rather than `¬`: 14 ProofNet statements are `def`s whose conclusion
# is data, and `¬` takes a proposition only.
_REFUTE_TYPE: str = "(type_of% @{const}{univ}) → False"
_TEMPLATE = ("set_option maxHeartbeats {total} in\n{opens}"
             "theorem {name} : " + _REFUTE_TYPE + " := by\n"
             "  intro h\n" + OBJECTS + "{objects}\n  revert hc\n  first\n{alts}")


# The companion of a candidate: whether `decide` proves the statement at the candidate's objects.
# Its data arguments are those of the candidate; a hypothesis stays a premise of the statement.
DECIDE: str = "decide"
NOT_DECIDED: str = 'fail "refuto: not decided"'
_HOLDS = ("set_option maxHeartbeats {total} in\n{opens}"
          "theorem {name} : type_of% ({objects}) := by\n  first\n{alts}")


def version() -> str:
    """Changes with the Lean text a search writes or reads: the chains, the templates, the helpers,
    and the signature pass whose binder types the generators are derived from."""
    parts = (CORE_PROVE, PROVE_FIRST, MATHLIB_PROVE_LATE, CORE_CLOSE, MATHLIB_CLOSE_LATE, UNFOLD_CLOSE,
             sorted(DECIDABILITY), NOT_REFUTED, NOT_PROVED, FRESH, POSITIONAL, _TEMPLATE, STEP.read_text(), DECIDE,
             NOT_DECIDED, _HOLDS, SIGNATURE.read_text(), STRONG_CLOSE, STRONG_MATHLIB_CLOSE, STRONG_SHARE)
    return hashlib.sha256(repr(parts).encode()).hexdigest()


def candidate_name(key: str) -> str:
    return f"Refuto.Fuzz.Cand.c{key[:24]}"


def holds_name(key: str) -> str:
    """The companion theorem of a candidate: the statement proved by `decide` at its objects."""
    return f"{candidate_name(key)}.holds"


def _steps(tactics: list[str], heartbeats: int) -> list[str]:
    return [f"fuzz_step {heartbeats} ({t})" for t in tactics]


# The stronger close steps, on request (`strong`): general provers, which search until their budget
# runs out where a decision procedure fails at once. Each gets a fifth of a step's budget, so that a
# batch of 40 candidates that no step closes stays within its timeout; `aesop` only where the target
# set imports Mathlib.
STRONG_CLOSE: tuple[str, ...] = ("grind",)
STRONG_MATHLIB_CLOSE: tuple[str, ...] = ("(aesop (config := { terminal := true }))",)
STRONG_SHARE: int = 5


def _close(ts: TargetSet, sig: Signature, heartbeats: int, strong: bool) -> list[str]:
    """The close chain of a candidate, with the stronger steps at its end when asked for."""
    mathlib = "Mathlib" in ts.imports
    late = [*(MATHLIB_CLOSE_LATE if mathlib else ())]
    if sig.definitions:
        late.append(UNFOLD_CLOSE.format(definitions=", ".join(f"_root_.{d}" for d in sig.definitions)))
    extra = [*STRONG_CLOSE, *(STRONG_MATHLIB_CLOSE if mathlib else ())] if strong else []
    return [*_steps([*ts.close_extra, *CORE_CLOSE, *late], heartbeats), *_steps(extra, heartbeats // STRONG_SHARE)]


def _proved(ts: TargetSet, heartbeats: int) -> tuple[str, int]:
    """The term that proves a hypothesis, a proof field or an instance with the prove chain, and its steps."""
    late = MATHLIB_PROVE_LATE if "Mathlib" in ts.imports else ()
    prove = _steps([*PROVE_FIRST, *ts.prove_extra, *CORE_PROVE, *late], heartbeats)
    return "(by first | " + " | ".join([*prove, NOT_PROVED]) + ")", len(prove)


def proved_instance(sig: Signature, i: int) -> bool:
    """Is instance binder `i` an obligation for the prove chain rather than for Lean's instance search?

    So it is when its type mentions an earlier binder that is a generated object, neither a type
    variable nor an instance (`(H.subgroupOf K).Normal`, `Fintype ↥S`, `CharP F p`): instance search
    cannot be expected to decide a property of a particular object (it fails, or runs out of time, where
    the property holds), and the prove chain, which starts with `infer_instance`, at least decides it
    within its budget. The decidability classes stay with instance search (`DECIDABILITY`)."""
    b = sig.binders[i]
    if b.info != "inst" or b.deps is None or b.class_name in DECIDABILITY:
        return False
    return any(sig.binders[k].info != "inst" and not isinstance(sig.binders[k].type_spec, SortType) for k in b.deps)


def repeats_a_name(sig: Signature) -> bool:
    """Do two binders that a named argument could reach share a name? Then a named argument
    cannot reach the earlier one ("Argument … was already set"), and the objects go by position."""
    names = [b.name for b in sig.binders if b.nameable]
    return len(names) != len(set(names))


def _positions(sig: Signature, assignment: list[tuple[Binder, Choice]]) -> dict[int, Choice]:
    """The position of each assigned binder in the signature. The assignment lists the signature's
    own binders, in order; two binders equal as values are told apart by identity."""
    positions: dict[int, Choice] = {}
    rest = iter(enumerate(sig.binders))
    for binder, choice in assignment:
        for i, b in rest:
            if b is binder:
                positions[i] = choice
                break
        else:
            raise ValueError(f"binder {binder.name} is not in the signature, or out of order")
    return positions


def _named_ends_badly(sig: Signature, passed: set[int]) -> bool:
    """With named arguments, after the last supplied binder, would Lean have to fill a binder
    it cannot? It instantiates the implicit and instance binders right after the last named argument,
    and the explicit ones with a default value among them, and an instance binder before it: an
    implicit binder there has nothing to fix it ("don't know how to synthesize implicit argument"),
    and an obligation (`proved_instance`) is not for instance search."""
    k = max(passed, default=-1) + 1
    while k < len(sig.binders) and (sig.binders[k].info in ("implicit", "inst") or sig.binders[k].default):
        if sig.binders[k].info == "implicit":
            return True
        k += 1
    return any(i not in passed and proved_instance(sig, i) for i in range(k))


def _apply(sig: Signature, assignment: list[tuple[Binder, Choice]], proved: str, hypotheses: bool,
           head: str, bare: str) -> tuple[str, int]:
    """The statement at the candidate's objects, and how many proofs the prove chain gives in it.

    With `hypotheses`, a hypothesis, and an instance binder that is an obligation (`proved_instance`),
    is proved by the prove chain; without, it stays a premise. The objects are named arguments of
    `head`, in binder order, unless two binders share a name (`repeats_a_name`), a supplied binder
    has no usable name, or Lean would have to fill a binder it cannot (`_named_ends_badly`).
    Then they are arguments of `@head` by position: an instance argument not supplied is `_`,
    which Lean's instance search fills. A binder left quantified before the last object is bound by
    a `fun` of a fresh name. The call extends past the last object through the instance arguments
    Lean can fill. The remaining binders stay quantified. Positions keep Lean's shadowing: a later
    binder of a name hides the earlier one only in the types after it. With no argument the result
    is `bare` by name and `@head` by position."""
    positions = _positions(sig, assignment)
    passed = {i for i, c in positions.items() if hypotheses or c is not PROVE}
    if (not any(not sig.binders[i].nameable for i in passed) and not repeats_a_name(sig)
            and not _named_ends_badly(sig, passed)):
        out, proofs = "", 0
        for b, c in assignment:
            if c is PROVE:
                if hypotheses:
                    out += f" ({b.name} := {proved})"
                    proofs += 1
                continue
            out += f" ({b.name} := {c.term.replace(PROVE_HOLE, proved)})"
            proofs += c.term.count(PROVE_HOLE)
        return (head + out if out else bare), proofs
    # Per binder: its argument and the proofs in it; None for a binder left quantified.
    slots: list[tuple[str, int] | None] = []
    objects: list[int] = []  # the binders that get an object or, with `hypotheses`, a proof
    for i, binder in enumerate(sig.binders):
        given = positions.get(i)
        if given is not None and given is not PROVE:
            term = POSITIONAL.format(term=given.term.replace(PROVE_HOLE, proved))
            slots.append((term, given.term.count(PROVE_HOLE)))
            objects.append(i)
        elif (given is PROVE or proved_instance(sig, i)) and hypotheses:
            slots.append((proved, 1))
            if given is PROVE:
                objects.append(i)
        elif binder.info == "inst" and not proved_instance(sig, i):
            slots.append(("_", 0))
        else:
            slots.append(None)
    # Up to the last object, and the instance arguments right after it, as named arguments
    # would have Lean fill them.
    end = max(objects, default=-1) + 1
    while end and end < len(slots) and sig.binders[end].info == "inst" and slots[end] is not None:
        end += 1
    if not end:
        return f"@{head}", 0
    bound = [f"{FRESH}{i}" for i in range(end) if slots[i] is None]
    args = "".join(f" {slot[0]}" if slot is not None else f" {FRESH}{i}" for i, slot in enumerate(slots[:end]))
    proofs = sum(slot[1] for slot in slots[:end] if slot is not None)
    binders = f"fun {' '.join(bound)} => " if bound else ""
    return f"{binders}@{head}{args}", proofs


def _universes(sig: Signature) -> str:
    return ".{" + ", ".join(["0"] * sig.universes) + "}" if sig.universes else ""


def refute_type(target: Target, sig: Signature) -> str:
    """The complete refutation type, independent of any supplied assignment."""
    return _REFUTE_TYPE.format(const=target.source, univ=_universes(sig))


def render_candidate(ts: TargetSet, target: Target, sig: Signature,
                     assignment: list[tuple[Binder, Choice]], key: str, heartbeats: int = 50000,
                     strong: bool = False) -> str:
    """`heartbeats` is the budget of one step, in the unit of Lean's `maxHeartbeats` option;
    `strong` adds the stronger close steps."""
    proved, prove_steps = _proved(ts, heartbeats)
    close = _close(ts, sig, heartbeats, strong)
    objects, proofs = _apply(sig, assignment, proved, True, "h", "h")
    # Heartbeats add up over the whole theorem: one budget for every step that
    # may run, and one more for the elaboration outside the steps.
    total = heartbeats * (1 + len(close) + proofs * prove_steps)
    opens = f"open {' '.join(ts.opens)} in\n" if ts.opens else ""
    alts = "".join(f"    | {a}\n" for a in [*close, NOT_REFUTED])
    return _TEMPLATE.format(total=total, opens=opens, name=candidate_name(key),
                            const=target.source, univ=_universes(sig), objects=objects, alts=alts)


def objects_line(text: str) -> int:
    """The line of a candidate's text (0-based) that passes its objects."""
    return text[:text.index(f"\n{OBJECTS}")].count("\n") + 1


def render_holds(ts: TargetSet, target: Target, sig: Signature,
                 assignment: list[tuple[Binder, Choice]], key: str, heartbeats: int = 50000) -> str:
    """The companion theorem: the statement at the candidate's objects, proved by `decide` alone.

    If the kernel accepts it, the candidate's objects are no counterexample, whatever the
    close chain did; hypotheses stay premises, so `decide` decides them too. With no
    object to pass, the statement is stated whole (`@`); with objects, Lean fills the
    instance arguments as it does in the candidate."""
    proved, prove_steps = _proved(ts, heartbeats)
    statement = f"{target.source}{_universes(sig)}"
    objects, proofs = _apply(sig, assignment, proved, False, statement, f"@{statement}")
    total = heartbeats * (2 + proofs * prove_steps)
    opens = f"open {' '.join(ts.opens)} in\n" if ts.opens else ""
    alts = "".join(f"    | {a}\n" for a in [*_steps([DECIDE], heartbeats), NOT_DECIDED])
    return _HOLDS.format(total=total, opens=opens, name=holds_name(key), objects=objects, alts=alts)


def render_batch(ts: TargetSet, items: list[tuple[Target, str, str]]) -> str:
    """items: (target, candidate name, candidate text). Needs at least one item.

    A certificate is the batch of one candidate."""
    names = [name for _, name, _ in items]
    body = "\n".join(text for _, _, text in items)
    queries = "".join(f"#print axioms {n}\n" for n in names)
    head = _head(ts, [b for t, _, _ in items for b in t.blocks], STEP.read_text())
    return head + body + "\n" + queries + kernel_query(names)


def render_check(ts: TargetSet, items: list[tuple[Target, str, str, str]]) -> str:
    """items: (target, candidate name, candidate text, companion text). Needs at least one item.

    The file the search checks: each candidate and its companion (`render_holds`), then the
    axioms and the kernel's verdict on both, the companion last. So the last kernel row is
    the last companion's."""
    names = [n for _, name, _, _ in items for n in (name, f"{name}.holds")]
    body = "\n".join(f"{text}\n{holds}" for _, _, text, holds in items)
    queries = "".join(f"#print axioms {n}\n" for n in names)
    head = _head(ts, [b for t, _, _, _ in items for b in t.blocks], STEP.read_text())
    return head + body + "\n" + queries + kernel_query(names)


PROOF_EXPR = Path(__file__).with_name("ProofExpr.lean")
CANDIDATE_EXTRACT = Path(__file__).with_name("CandidateExtract.lean")
CANDIDATE_VERIFY = Path(__file__).with_name("CandidateVerify.lean")


def _expr_helper(head: str) -> str:
    """`ProofExpr.lean` unless `head` already inlines it (as frozen-reading blocks do)."""
    text = PROOF_EXPR.read_text()
    return "" if text in head else f"{text}\n"


def candidate_text(ts: TargetSet, target: Target, name: str, certificate: str) -> str:
    """The candidate theorem of a standalone certificate, checked by rendering the certificate again.

    An archived certificate is compared, and its candidate returned, as `archived.current` reads it."""
    certificate = archived.current(certificate)
    head = _head(ts, list(target.blocks), STEP.read_text())
    tail = f"\n#print axioms {name}\n" + kernel_query([name])
    if not certificate.startswith(head) or not certificate.endswith(tail):
        raise ValueError(f"{name}: not the certificate of {target.id} in this target set")
    text = certificate[len(head):len(certificate) - len(tail)]
    if render_batch(ts, [(target, name, text)]) != certificate:
        raise ValueError(f"{name}: not the certificate of {target.id} in this target set")
    return text


def render_candidate_extract(ts: TargetSet, target: Target, name: str, certificate: str) -> str:
    """Extract the kernel proof term of `certificate` into `/job/proof.json` after validating its frame.

    The certificate's code runs in this process, so neither the capture block nor the check for its closing
    delimiter protects anything: they keep the framing well formed. What the process leaves is untrusted, and
    `render_candidate_verify` decides."""
    body = candidate_text(ts, target, name, certificate)
    if "#refuto_replay_end" in body:
        raise ValueError(f"{name}: certificate body contains reserved replay delimiter")
    head = _head(ts, list(target.blocks), STEP.read_text())
    return (f"{head}\nset_option Elab.async false\n{_expr_helper(head)}{CANDIDATE_EXTRACT.read_text()}\n"
            f"#refuto_replay_capture {name}\n{body}\n#refuto_replay_end\n")


def render_candidate_verify(ts: TargetSet, target: Target, name: str, nonce: str) -> str:
    """Verify `/job/proof.json` in a clean Lean process against the host-rebuilt negation of `target`, and write the
    verdict to `/job/verified.json` with `nonce`, a random hexadecimal text of this invocation.

    No code of the certificate runs here. The reference blocks of `ts` and the imported project do: they state the
    goal, so they are trusted."""
    head = _head(ts, list(target.blocks))
    return (f"{head}\nset_option Elab.async false\n{_expr_helper(head)}{CANDIDATE_VERIFY.read_text()}\n"
            f"#refuto_replay_verify {name} {target.source} \"{nonce}\"\n#print axioms {name}\n" + kernel_query([name]))


_PROOF = ("set_option maxHeartbeats {total} in\n{opens}"
          "theorem {name} : type_of% @{const} := by\n  first\n{alts}")


def render_proofs(ts: TargetSet, items: list[tuple[Target, str]], tactics: list[str], heartbeats: int) -> str:
    """One file that tries to prove each target's statement with `tactics`, then reports axioms and the kernel.

    items: (target, theorem name). A proof counts only if its axioms are standard and the kernel has it."""
    steps = _steps(tactics, heartbeats)
    alts = "".join(f"    | {a}\n" for a in [*steps, 'fail "refuto: not proved"'])
    opens = f"open {' '.join(ts.opens)} in\n" if ts.opens else ""
    total = heartbeats * (1 + len(steps))
    body = "\n".join(_PROOF.format(total=total, opens=opens, name=name, const=t.source, alts=alts) for t, name in items)
    names = [name for _, name in items]
    head = _head(ts, [b for t, _ in items for b in t.blocks], STEP.read_text())
    return head + body + "\n" + "".join(f"#print axioms {n}\n" for n in names) + kernel_query(names)
