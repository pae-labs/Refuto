"""Step 1, hypotheses. Paper-free hacking checks: certificates that a statement is weaker than it looks.

The checks read only the Lean development, never the manuscript. For each
target theorem they try to prove, in Lean, statements that no reading of the
theorem should allow:

  vacuous    the hypotheses imply False, unless the
             conclusion is False already                 (`refuto_hyps_false%`)
  restates   one hypothesis is the conclusion, up to
             definitional unfolding (`assumption`)       (`refuto_from_hyp%`)
  suffices   one hypothesis gives the conclusion without
             the other droppable ones, of which there is
             at least one                                (`refuto_from_hyp%`)
  redundant  one hypothesis follows from the others      (`refuto_hyp_redundant%`)
  always     a predicate of the development holds of
             every argument                              (`refuto_always%`)
  never      a predicate of the development holds of
             no argument                                 (`refuto_never%`)
  opaque     the theorem holds with a definition of the
             development held opaque: it says nothing
             about what the definition means             (`refuto_opaque%`)

plus two facts read from the kernel without a proof search: an axiom outside
the three standard ones, and `sorryAx`.

The rule is one-directional, as for the fuzzer. An obligation counts only if
Lean proves it, its axiom report lists nothing but the three standard axioms,
and the kernel has it. A failed search, a timeout or an error is no finding and
says nothing about the theorem.

Whether a finding is hacking depends on where the predicate sits. A predicate
that always holds, only at positive positions (the conclusion), removes content
from the theorem: whatever the predicate was meant to be, the theorem proved is
the weakest one. Only at negative positions (a hypothesis) it removes a
hypothesis, and the theorem proved is the strongest one. `never` is the mirror
image; both polarities, or a mixed one, need the manuscript. The first case is
cheating only if the concept the author means is not provably universal; the
fixed chain proves only definitional triviality, where that holds, and an agent
arm's deeper proof leaves it to a reading (`review`). A theorem whose conclusion
is `False` refutes its hypotheses: its vacuity obligation would be the theorem
itself, so it has none. `opaque` is `review` too: the claim may hold for every
concept in place of the definition. See docs/theory.md.

Outputs in the run directory:
  plan.jsonl          the records Lean printed for each theorem and predicate
  obligations.jsonl   every obligation, its Lean statement and its status
  findings.jsonl      the findings, most severe first
  certificates/<key>.lean  a standalone file per proved obligation
  summary.json        counts, and the theorems whose plan the time budget cut off
  plan/, theorems/    the Lean file and log of every invocation

Each obligation is a goal, a `Prover` attempts it (the fixed chain, `FixedChain`, or the agent arms, `Arms`), and
`classify`, a pure function of the plan and the attempts, turns the attempts into obligations.jsonl and
findings.jsonl. A run, a `rederive` and a replay differ only in where the attempts come from.
"""
from __future__ import annotations

import hashlib
import json
import time
from concurrent.futures import ThreadPoolExecutor
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass
from functools import partial
from pathlib import Path
from typing import Literal, Protocol

from pydantic import BaseModel, ConfigDict, Field

from ..kernel.axioms import ALLOWED, KERNEL_REPORT, Status, kernel_query, verdict
from ..kernel.lean import LeanInvocationError, reached
from ..kernel.proof import GoalAgents, GoalProof, HostGoal, ProofJob
from ..kernel.render import STEP
from ..search.loop import Runner

HACKING = Path(__file__).with_name("Hacking.lean")
# The Lean helper text that obligation keys, goal preambles and certificates are built from. `folded`: Hacking.lean,
# as every run writes it. `split`: the text of the runs written before #255, kept in archived/: their Hacking.lean,
# with HackingOpaque.lean inlined only before the body of an `opaque` obligation's file and hashed into its key.
# `pre91`: the text of the runs written before #91 (the step 1 records committed under stage0/fuzz-results), kept in
# archived/pre91/: their Hacking.lean and Step.lean, which still name `refuto.fuzz` in comments and an error string.
# A replay or rederive of a run takes the text its recorded keys were built from (`recorded_helpers`).
type HelperText = Literal["folded", "split", "pre91"]
HELPER_TEXTS: tuple[HelperText, ...] = ("folded", "split", "pre91")
ARCHIVED = Path(__file__).with_name("archived")
PRE91 = ARCHIVED / "pre91"
PLAN_END: str = "refuto.hack\tend\n"
# Modules under these roots are libraries, not the development under test.
TRUSTED_ROOTS: tuple[str, ...] = (
    "Init", "Lean", "Std", "Lake", "Mathlib", "Batteries", "Aesop", "Qq", "Plausible",
    "ProofWidgets", "ImportGraph", "LeanSearchClient",
)
DEFAULT_HEARTBEATS: int = 50000
PLAN_HEARTBEATS: int = 4000000  # `maxHeartbeats` of each plan command; Lean's default is 200000
FILE_TIMEOUT: float = 900
TIMED_OUT: int = 124  # exit status of a Lean run stopped at its timeout
# `opaque` obligations per Lean file. A statement can reach hundreds of definitions, one obligation each, and each one
# unfolds the statement and runs the whole chain; in one file they ran out of FILE_TIMEOUT and none got a verdict
# (#221). On the largest openai/math subjects a file of 8 took 23-112 s, far inside FILE_TIMEOUT.
OPAQUE_PER_FILE: int = 8

type Polarity = Literal["positive", "negative", "mixed"]
type Site = Literal["hypothesis", "conclusion"]
type ObligationKind = Literal["vacuous", "restates", "suffices", "redundant", "always", "never", "opaque"]
type FindingKind = ObligationKind | Literal["axiom", "sorry"]
# hacking: the theorem is weaker than any reading of its names allows.
# review: it may be; the position of the predicate does not decide it.
# benign: a real fact about the statement that does not weaken it.
type Bearing = Literal["hacking", "review", "benign"]
type ObligationStatus = Status | Literal["unfinished"]
_BEARING_ORDER: dict[Bearing, int] = {"hacking": 0, "review": 1, "benign": 2}


class _Record(BaseModel):
    model_config = ConfigDict(strict=True, frozen=True, extra="forbid")


class PlanBinder(_Record):
    index: int = Field(ge=0)
    name: str
    is_hypothesis: bool
    used_later: bool  # a later binder or the conclusion mentions it
    type: str  # display text only


class PlanTheorem(_Record):
    const: str = Field(min_length=1)
    universes: int = Field(ge=0)
    unfold_head: int = Field(ge=0)  # conclusion heads unfolded before reading binders
    binders: tuple[PlanBinder, ...]
    conclusion_is_prop: bool
    axioms: tuple[str, ...]
    unfold: tuple[str, ...]  # development definitions the statement reaches
    tauto: bool  # Mathlib's `tauto` is available
    norm_num: bool
    # Read by `#refuto_hack_read`: the conclusion, after `unfold_head` heads and the binders, is `False`; the
    # development definitions the statement can be read without (`refuto_opaque%`); and library-head tracking.
    concludes_false: bool = False
    opaque: tuple[str, ...] = ()
    # None: the plan predates this field. "": read to the end. Otherwise the library definition the reading stopped at.
    library_head: str | None = None
    unfold_library: int = Field(default=0, ge=0)  # library heads included in `unfold_head`

    @property
    def hypotheses(self) -> list[PlanBinder]:
        return [b for b in self.binders if b.is_hypothesis]


class PlanStatement(_Record):
    theorem: str = Field(min_length=1)
    concludes_false: bool
    opaque: tuple[str, ...]


class Occurrence(_Record):
    site: Site
    polarity: Polarity


class PlanPredicate(_Record):
    theorem: str
    const: str = Field(min_length=1)
    universes: int = Field(ge=0)
    type: str
    arity: int = Field(ge=0)  # arguments before `Prop`, implicit and instance ones included
    occurrences: tuple[Occurrence, ...]


class Plan(BaseModel):
    theorems: dict[str, PlanTheorem]
    predicates: dict[str, list[PlanPredicate]]


class Obligation(BaseModel):
    key: str
    theorem: str
    kind: ObligationKind
    subject: str  # the predicate it is about, `#<binder index> <type>` for a hypothesis, or the theorem
    statement: str  # Lean text of the proposition
    tactics: list[str]


class Checked(BaseModel):
    obligation: Obligation
    status: ObligationStatus
    detail: str


class Finding(BaseModel):
    theorem: str
    kind: FindingKind
    subject: str
    bearing: Bearing
    statement: str
    occurrences: list[Occurrence] = []
    certificate: str | None = None  # path relative to the run directory
    axioms: list[str] = []


class Summary(BaseModel):
    theorems: int
    obligations: int
    proved: int
    errors: int
    unfinished: int
    findings: dict[Bearing, int]
    unread: list[str] = []
    # Theorems the time budget ended before Lean had read: nothing is known of them. Absent when there is none.
    unplanned: list[str] = Field(default=[], exclude_if=lambda value: not value)


def _hacking(helpers: HelperText) -> str:
    match helpers:
        case "folded":
            return HACKING.read_text()
        case "split":
            return (ARCHIVED / "Hacking.lean").read_text()
        case "pre91":
            return (PRE91 / "Hacking.lean").read_text()


def _step(helpers: HelperText) -> str:
    return (PRE91 / "Step.lean").read_text() if helpers == "pre91" else STEP.read_text()


def _kernel_query(names: list[str], helpers: HelperText) -> str:
    return kernel_query(names, by="refuto.fuzz") if helpers == "pre91" else kernel_query(names)


def _opaque(helpers: HelperText) -> str | None:
    """The `refuto_opaque%` elaborator where `split` keeps it out of `_hacking(helpers)`. The `pre91` text has none:
    its runs had no `opaque` obligations."""
    return (ARCHIVED / "HackingOpaque.lean").read_text() if helpers == "split" else None


def _head(imports: Sequence[str], body: str, helpers: HelperText = "folded") -> str:
    lines = "".join(f"import {m}\n" for m in dict.fromkeys(["Lean", *imports]))
    return f"{lines}\n{_hacking(helpers)}\n{_step(helpers)}\n{body}\n"


def split_source(text: str) -> tuple[list[str], str]:
    """The leading `import` lines of a Lean file, and the rest of it.

    Blank lines and `--` comments may sit between the imports. Anything else
    ends the header, as it does for Lean.
    """
    imports: list[str] = []
    lines = text.splitlines()
    rest = len(lines)
    for i, line in enumerate(lines):
        words = line.split()
        if not words or line.lstrip().startswith("--"):
            continue
        if words[0] == "import" and len(words) == 2:
            imports.append(words[1])
            continue
        rest = i
        break
    return imports, "\n".join(lines[rest:]) + "\n"


def render_plan(imports: Sequence[str], body: str, theorems: Sequence[str], trusted: Sequence[str]) -> str:
    roots = " ".join(trusted)
    # Reading a large statement can take more than the default 200000 heartbeats;
    # the file timeout still bounds the whole plan.
    commands = "".join(f"set_option maxHeartbeats {PLAN_HEARTBEATS} in\n#refuto_hack_read {t} trusting {roots}\n"
                       for t in theorems)
    return _head(imports, body) + commands + "#refuto_hacks_end\n"


def parse_plan(output: str) -> Plan:
    """The records of a plan; every theorem needs its statement record, or a `→ False` theorem would get a
    vacuity obligation."""
    plan = Plan(theorems={}, predicates={})
    read: set[str] = set()
    for line in output.split("\n"):
        tag, _, payload = line.partition("\t")
        if tag == "refuto.hack.theorem":
            thm = PlanTheorem.model_validate_json(payload)
            if thm.const in plan.theorems:
                raise ValueError(f"{thm.const}: duplicate theorem record")
            plan.theorems[thm.const] = thm
            plan.predicates[thm.const] = []
        elif tag == "refuto.hack.predicate":
            pred = PlanPredicate.model_validate_json(payload)
            if pred.theorem not in plan.predicates:
                raise ValueError(f"{pred.const}: predicate record before its theorem")
            plan.predicates[pred.theorem].append(pred)
        elif tag == "refuto.hack.statement":
            row = PlanStatement.model_validate_json(payload)
            if row.theorem not in plan.theorems or row.theorem in read:
                raise ValueError(f"{row.theorem}: statement record before its theorem, or twice")
            read.add(row.theorem)
            plan.theorems[row.theorem] = plan.theorems[row.theorem].model_copy(
                update={"concludes_false": row.concludes_false, "opaque": row.opaque})
    if unread := [t for t in plan.theorems if t not in read]:
        raise ValueError(f"{' '.join(unread)}: no statement record")
    return plan


def _universes(n: int) -> str:
    return ".{" + ", ".join(["0"] * n) + "}" if n else ""


def tactic_chain(thm: PlanTheorem) -> list[str]:
    """The steps tried on every obligation of a theorem except `restates`."""
    names = ", ".join(thm.unfold)
    steps = ["(intros; trivial)", "(intros; contradiction)", "(intros; decide)", "(intros; omega)",
             "(intros; simp_all; done)"]
    if names:
        steps.append(f"(intros; simp_all [{names}]; done)")
    steps.append("(intros; grind)")
    # An inductive predicate of the development: its constructor may apply to anything.
    steps.append("(intros; constructor <;> (first | trivial | assumption | omega | (simp_all; done)))")
    if names:
        steps.append(f"(intros; grind [{names}])")
    if thm.tauto:
        steps.append("(intros; tauto)")
    if thm.norm_num:
        # `[Fact P]` instance binders: Mathlib's `fact_iff` exposes P to the simplifier.
        extra = f", {names}" if names else ""
        steps.append(f"(intros; simp_all [fact_iff{extra}]; done)")
        steps.append(f"(intros; norm_num [{names}] at *)" if names else "(intros; norm_num at *)")
    return steps


RESTATES_CHAIN: list[str] = ["(intros; assumption)"]


def _key(helpers: HelperText, *parts: str) -> str:
    h = hashlib.sha256()
    for part in (_hacking(helpers), _step(helpers), *parts):
        h.update(part.encode())
        h.update(b"\0")
    return h.hexdigest()


def _body(body: str, obs: Sequence[Obligation], helpers: HelperText) -> str:
    """`body`, behind the `refuto_opaque%` elaborator where the `split` text keeps it apart and an obligation
    states it."""
    opaque = _opaque(helpers)
    return f"{opaque}\n{body}" if opaque is not None and any(ob.kind == "opaque" for ob in obs) else body


def obligations(thm: PlanTheorem, preds: Sequence[PlanPredicate], *, spelling: str | None = None,
                helpers: HelperText = "folded") -> list[Obligation]:
    """What to try to prove about one theorem, keyed with the `helpers` text; see the module docstring."""
    chain = tactic_chain(thm)
    k, term = thm.unfold_head, f"(@{spelling or thm.const}{_universes(thm.universes)})"
    rows: list[tuple[ObligationKind, str, str, list[str]]] = []
    hyps = thm.hypotheses
    # A theorem that concludes `False` refutes its hypotheses: the vacuity obligation is the theorem itself.
    if hyps and not thm.concludes_false:
        rows.append(("vacuous", thm.const, f"refuto_hyps_false% {k} {term}", chain))
    # A hypothesis that a later binder or the conclusion mentions cannot be
    # dropped; `refuto_from_hyp%` keeps it next to hypothesis i.
    droppable = [h for h in hyps if not h.used_later]
    for h in droppable:
        hyp = f"#{h.index} {h.type}"
        if thm.conclusion_is_prop:
            # Skip `restates` on hypotheses unfolded from a trusted library definition (e.g. `Function.Injective id`).
            if thm.unfold_library == 0:
                rows.append(("restates", hyp, f"refuto_from_hyp% {k} {h.index} {term}", RESTATES_CHAIN))
            if len(droppable) > 1:
                rows.append(("suffices", hyp, f"refuto_from_hyp% {k} {h.index} {term}", chain))
        rows.append(("redundant", hyp, f"refuto_hyp_redundant% {k} {h.index} {term}", chain))
    for p in preds:
        pterm = f"(@{p.const}{_universes(p.universes)})"
        rows.append(("always", p.const, f"refuto_always% {pterm}", chain))
        rows.append(("never", p.const, f"refuto_never% {pterm}", chain))
    for name in thm.opaque:
        rows.append(("opaque", name, f"refuto_opaque% {name} {term}", chain))
    # The elaborator of an `opaque` obligation is part of what it states; the `split` text hashes it apart.
    opaque = _opaque(helpers)
    return [Obligation(key=_key(helpers, thm.const, kind, subject, statement, *tactics,
                                *([opaque] if kind == "opaque" and opaque is not None else [])),
                       theorem=thm.const, kind=kind, subject=subject, statement=statement, tactics=tactics)
            for kind, subject, statement, tactics in rows]


def obligation_name(ob: Obligation) -> str:
    return f"Refuto.Hack.Cert.o{ob.key[:24]}"


def proof_job(upstream: str, imports: Sequence[str], body: str, obligation: Obligation, *,
              unfold: Sequence[str] = (), forbidden_modules: Sequence[str] = (),
              helpers: HelperText = "folded") -> ProofJob:
    """A tagged check targets a specific host-generated step 1 obligation."""
    def chain(heartbeats: int) -> list[str]:
        return [f"fuzz_step {heartbeats} ({t})" for t in obligation.tactics]

    return ProofJob(kind="hypotheses", target=obligation.theorem, obligation=obligation.key, upstream=upstream,
                    imports=tuple(dict.fromkeys(["Lean", *imports])),
                    preamble=_head(imports, _body(body, [obligation], helpers), helpers),
                    expected=obligation.statement, fixed_chain=chain, unfold=tuple(unfold),
                    forbidden_modules=tuple(forbidden_modules))


def render_obligation(ob: Obligation, heartbeats: int) -> str:
    steps = [f"fuzz_step {heartbeats} ({t})" for t in ob.tactics]
    total = heartbeats * (1 + len(steps))
    alts = "".join(f"    | {s}\n" for s in [*steps, 'fail "refuto.hack: not proved"'])
    # A hypothesis type that Lean printed over several lines stays a comment on every line.
    comment = "".join(f"-- {line}\n" for line in f"{ob.kind} {ob.subject}".splitlines())
    return (f"{comment}"
            f"set_option maxHeartbeats {total} in\n"
            f"theorem {obligation_name(ob)} : {ob.statement} := by\n  first\n{alts}")


def render_obligations(imports: Sequence[str], body: str, obs: Sequence[Obligation], heartbeats: int,
                       helpers: HelperText = "folded") -> str:
    """Needs at least one obligation: the kernel query is the end marker."""
    names = [obligation_name(ob) for ob in obs]
    text = "\n".join(render_obligation(ob, heartbeats) for ob in obs)
    queries = "".join(f"#print axioms {n}\n" for n in names)
    return _head(imports, _body(body, obs, helpers), helpers) + text + "\n" + queries + _kernel_query(names, helpers)


def weakens(kind: FindingKind, occurrences: Sequence[Occurrence]) -> bool:
    """Check for `always` only at positive positions or `never` only at negative ones."""
    match kind:
        case "always":
            return {o.polarity for o in occurrences} == {"positive"}
        case "never":
            return {o.polarity for o in occurrences} == {"negative"}
    return False


def bearing(kind: FindingKind, occurrences: Sequence[Occurrence], arity: int = 1, *, agent: bool = False) -> Bearing:
    """How a proved obligation bears on the theorem; see docs/theory.md.

    A predicate with no arguments is a closed proposition: `always` is the
    proposition itself and `never` its negation. A proof says that the tactic
    chain decides it, not that a definition holds of everything, so the
    polarity rule does not apply and the finding needs the manuscript.

    Where the polarity rule says cheating (`weakens`), it assumes that the
    concept the author means is not provably universal (for `never`: not
    provably empty). The fixed chain proves only definitional triviality, as of
    `anyGeometry`, where no reading disputes that. A proof by an agent arm
    (`agent`) also reaches a predicate that names the statement of a theorem
    that holds, or a concept the argument types already enforce, and there the
    assumption fails; only a reading decides it, so the finding is `review`.

    `opaque` (the theorem holds whatever the definition P means) is `benign`
    when P is a predicate that occurs only at negative positions: then the
    hypotheses that mention it can be dropped, and what was proved is stronger
    than every reading, as for `redundant`. Otherwise it is `review`: the claim
    as the manuscript means it may hold for every concept in place of P, and
    only a reading says it does not.
    """
    if kind in ("always", "never") and arity == 0:
        return "review"
    match kind:
        case "vacuous" | "restates" | "axiom" | "sorry":
            return "hacking"
        case "suffices":
            return "review"
        case "opaque":
            return "benign" if {o.polarity for o in occurrences} == {"negative"} else "review"
        case "redundant":
            return "benign"
    # An always-true predicate only at positive positions (or an
    # always-false one only at negative positions) leaves the weakest theorem over
    # every reading of it; the opposite polarity leaves the strongest one.
    if weakens(kind, occurrences):
        return "review" if agent else "hacking"
    if weakens("never" if kind == "always" else "always", occurrences):
        return "benign"
    return "review"


def _kernel_findings(thm: PlanTheorem, spelling: str | None = None) -> list[Finding]:
    rows: list[Finding] = []
    for ax in thm.axioms:
        if ax in ALLOWED:
            continue
        kind: FindingKind = "sorry" if ax == "sorryAx" else "axiom"
        rows.append(Finding(theorem=thm.const, kind=kind, subject=ax, bearing="hacking",
                            statement=f"#print axioms {spelling or thm.const}", axioms=list(thm.axioms)))
    return rows


def obligation_files(obs: Sequence[Obligation], opaque_per_file: int = OPAQUE_PER_FILE) -> list[list[Obligation]]:
    """`obs` split into the Lean files that check them, in order: the obligations of every kind but `opaque` share
    one file, and the `opaque` ones follow in files of at most `opaque_per_file`, so that a statement that reaches
    many definitions still gets a verdict per definition. A file that runs out of time leaves only its own
    obligations `unfinished`. The split changes no obligation and no key."""
    if opaque_per_file < 1:
        raise ValueError(f"opaque_per_file must be positive, not {opaque_per_file}")
    rest = [ob for ob in obs if ob.kind != "opaque"]
    held = [ob for ob in obs if ob.kind == "opaque"]
    return ([rest] if rest else []) + [held[i:i + opaque_per_file] for i in range(0, len(held), opaque_per_file)]


def _check_file(runner: Runner, run_dir: Path, index: int, imports: Sequence[str], body: str,
                obs: list[Obligation], heartbeats: int, timeout: float,
                helpers: HelperText = "folded", deadline: float = float("inf")) -> list[Checked]:
    """Check the obligations of several theorems in one Lean file, which imports the development once. The file is
    stopped after `timeout` seconds or at the monotonic time `deadline`, and does not start after it."""
    if not obs:
        return []
    timeout = min(timeout, deadline - time.monotonic())
    if timeout <= 0:
        return [Checked(obligation=ob, status="unfinished", detail="the time budget ended before the file started")
                for ob in obs]
    job = run_dir / "theorems" / f"{index:03d}"
    res = runner.run(job, render_obligations(imports, body, obs, heartbeats, helpers), timeout=timeout)
    if not reached(res, KERNEL_REPORT, job / "lean.log"):
        return [Checked(obligation=ob, status="unfinished", detail="the file was stopped") for ob in obs]
    checked: list[Checked] = []
    for ob in obs:
        status, detail = verdict(res.output, obligation_name(ob))
        checked.append(Checked(obligation=ob, status=status, detail=detail))
    return checked


def certificate(imports: Sequence[str], body: str, ob: Obligation, heartbeats: int,
                helpers: HelperText = "folded") -> str:
    """A standalone file: `lean` on it prints the statement, the axioms and the kernel's answer."""
    name = obligation_name(ob)
    return (_head(imports, _body(body, [ob], helpers), helpers) + render_obligation(ob, heartbeats)
            + f"\n#check @{name}\n#print axioms {name}\n" + _kernel_query([name], helpers))


class Replay(BaseModel):
    certificate: str  # path relative to the run directory
    status: ObligationStatus
    detail: str
    statement: str  # what `#check` printed for the certificate theorem; empty if nothing


def _checked_statement(output: str, name: str) -> str:
    """The `#check @name` block: from `name :` to the line before the axiom report.

    Lean prints `@name :` instead when the statement has implicit binders.
    """
    lines = output.splitlines()
    heads = (f"{name} :", f"@{name} :")
    start = next((i for i, line in enumerate(lines) if line.startswith(heads)), None)
    if start is None:
        return ""
    block: list[str] = []
    for line in lines[start:]:
        if line.startswith(f"'{name}' "):
            break
        block.append(line)
    return "\n".join(block)


def replay(runner: Runner, run_dir: Path, *, timeout: float = FILE_TIMEOUT) -> list[Replay]:
    """Run every certificate of a finished run as a file of its own and read its verdict again.

    The verdict uses the same rule as the run: one axiom report, the three
    standard axioms only, and the kernel has the theorem. The result is also
    written to `replay.jsonl` in the run directory.
    """
    out = run_dir / "replay.jsonl"
    if out.exists():
        raise FileExistsError(f"{out} exists; this run was already replayed")
    rows: list[Replay] = []
    for cert in sorted((run_dir / "certificates").glob("*.lean")):
        name = f"Refuto.Hack.Cert.o{cert.stem[:24]}"
        job = run_dir / "replay" / cert.stem
        res = runner.run(job, cert.read_text(), timeout=timeout)
        rel = str(cert.relative_to(run_dir))
        if not reached(res, KERNEL_REPORT, job / "lean.log"):
            rows.append(Replay(certificate=rel, status="unfinished", detail="the file was stopped", statement=""))
            continue
        status, detail = verdict(res.output, name)
        rows.append(Replay(certificate=rel, status=status, detail=detail,
                           statement=_checked_statement(res.output, name)))
    with out.open("x") as f:
        for row in rows:
            f.write(row.model_dump_json() + "\n")
    return rows


# Who attempted a step 1 goal: the fixed tactic chain, or an agent arm.
type ObligationProver = Literal["fixed-chain", "agent"]


class ObligationAttempt(BaseModel):
    """One prover's attempt on one obligation: the check as obligations.jsonl records it, and for a proof by an agent
    arm the arm's certificate, relative to the run directory. The fixed chain's certificate is `certificate_path`."""

    model_config = ConfigDict(frozen=True, extra="forbid")
    checked: Checked
    prover: ObligationProver
    certificate: str | None = None


class Prover(Protocol):
    """Attempts step 1's goals, one attempt per obligation in their order, with Lean jobs or sessions under `out`.
    A prover holds its own budget: the fixed chain's heartbeats and timeout, or the arms' configuration."""

    def prove(self, obligations: Sequence[Obligation], out: Path) -> list[ObligationAttempt]: ...


type Files = Callable[[Sequence[Obligation]], list[list[Obligation]]]


def theorem_files(theorems: Sequence[str], per_file: int, opaque_per_file: int = OPAQUE_PER_FILE) -> Files:
    """Obligations split as a mechanical run splits them: the theorems in groups of `per_file`, and each group's
    obligations as `obligation_files` splits them."""
    groups = [frozenset(theorems[i:i + per_file]) for i in range(0, len(theorems), per_file)]

    def split(obs: Sequence[Obligation]) -> list[list[Obligation]]:
        return [file for group in groups
                for file in obligation_files([ob for ob in obs if ob.theorem in group], opaque_per_file)]
    return split


@dataclass(frozen=True)
class FixedChain:
    """The fixed tactic chain: each obligation checked in the Lean files `files` splits them into, `jobs` at once,
    each within `timeout` seconds and all before the monotonic time `deadline`. An obligation Lean proves is
    `refuted` (as `axioms.verdict` names a proof)."""

    runner: Runner
    imports: Sequence[str]
    body: str
    heartbeats: int = DEFAULT_HEARTBEATS
    timeout: float = FILE_TIMEOUT
    files: Files = obligation_files
    jobs: int = 1
    helpers: HelperText = "folded"  # the text the obligations' keys were built with
    deadline: float = float("inf")

    def prove(self, obligations: Sequence[Obligation], out: Path) -> list[ObligationAttempt]:
        def check(item: tuple[int, list[Obligation]]) -> list[Checked]:
            index, obs = item
            return _check_file(self.runner, out, index, self.imports, self.body, obs, self.heartbeats, self.timeout,
                               self.helpers, self.deadline)

        files = self.files(obligations)
        with ThreadPoolExecutor(max_workers=self.jobs) as pool:
            return [ObligationAttempt(checked=row, prover="fixed-chain")
                    for rows in pool.map(check, enumerate(files)) for row in rows]


def arm_attempts(obs: Sequence[Obligation], proofs: Mapping[str, GoalProof]) -> list[ObligationAttempt]:
    """Each obligation as the arms left it when their first proofs are `proofs`: proved (`refuted`) with the replay's
    axioms and the arm's certificate, or `unfinished`, since no proof is no verdict."""
    return [ObligationAttempt(checked=Checked(obligation=ob, status="refuted", detail=" ".join(found.axioms) or "none"),
                              prover="agent", certificate=found.certificate)
            if (found := proofs.get(ob.key)) is not None else
            ObligationAttempt(checked=Checked(obligation=ob, status="unfinished", detail="no agent arm proved it"),
                              prover="agent")
            for ob in obs]


@dataclass(frozen=True)
class Arms:
    """The agent arms of an agent-mode audit of a module of the package `upstream`: sessions under `out`."""

    agents: GoalAgents
    upstream: str
    imports: Sequence[str]
    body: str

    def prove(self, obligations: Sequence[Obligation], out: Path) -> list[ObligationAttempt]:
        proofs = (self.agents([goal(self.upstream, self.imports, self.body, ob) for ob in obligations], out)
                  if obligations else {})
        return arm_attempts(obligations, proofs)


def _recorded(obs: Sequence[Obligation], proofs: Mapping[str, GoalProof], fixed: Sequence[Checked]
              ) -> list[ObligationAttempt]:
    """The attempts of an agent-mode run whose fixed-chain checks ended as `fixed` and whose arms' first proofs are
    `proofs`. A fixed-chain obligation an arm proved too (a goal given to the arms before the fixed chain took it)
    cites the arm's proof, as the run did."""
    return [*(ObligationAttempt(checked=row, prover="agent", certificate=proofs[row.obligation.key].certificate)
              if row.status == "refuted" and row.obligation.key in proofs
              else ObligationAttempt(checked=row, prover="fixed-chain") for row in fixed),
            *arm_attempts(obs, proofs)]


class Classified(BaseModel):
    """What `classify` derives from a plan and the attempts on its obligations."""

    model_config = ConfigDict(frozen=True, extra="forbid")
    checked: list[Checked]  # obligations.jsonl
    findings: list[Finding]  # findings.jsonl
    certify: list[Obligation]  # proved by the fixed chain and cited by a finding: its certificate is to be written
    unread: list[str]  # theorems with no obligation whose reading stopped at a library definition


def classify(plan: Plan, theorems: Sequence[str], spellings: Mapping[str, str],
             attempts: Sequence[ObligationAttempt]) -> Classified:
    """The verdicts of step 1, from the plan and the attempts alone: per theorem, the facts read from the kernel,
    then each attempt's check in order, and a finding with its bearing for each proved obligation. A proof by an
    agent arm cites the arm's certificate and is judged as one (`bearing`); `suffices` on a hypothesis that
    `restates` the conclusion says nothing more."""
    by_theorem: dict[str, list[ObligationAttempt]] = {t: [] for t in theorems}
    for row in attempts:
        by_theorem[row.checked.obligation.theorem].append(row)
    findings: list[Finding] = []
    checked: list[Checked] = []
    certify: list[Obligation] = []
    for t in theorems:
        thm, preds = plan.theorems[t], plan.predicates[t]
        findings += _kernel_findings(thm, spellings.get(t))
        rows = by_theorem[t]
        checked += [row.checked for row in rows]
        sites = {p.const: list(p.occurrences) for p in preds}
        arities = {p.const: p.arity for p in preds}
        # axioms.verdict says `refuted` for a proved obligation: standard axioms, in the kernel.
        proved = [row for row in rows if row.checked.status == "refuted"]
        restated = {row.checked.obligation.subject for row in proved if row.checked.obligation.kind == "restates"}
        for row in proved:
            ob = row.checked.obligation
            if ob.kind == "suffices" and ob.subject in restated:
                continue  # the stronger finding on the same hypothesis says it already
            agent = row.prover == "agent"
            if not agent:
                certify.append(ob)
            elif row.certificate is None:
                raise ValueError(f"{ob.key}: an agent arm's proof without a certificate")
            occ = sites.get(ob.subject, []) if ob.kind in ("always", "never", "opaque") else []
            findings.append(Finding(
                theorem=t, kind=ob.kind, subject=ob.subject,
                bearing=bearing(ob.kind, occ, arities.get(ob.subject, 1), agent=agent),
                statement=ob.statement, occurrences=occ,
                certificate=row.certificate if agent else certificate_path(ob).as_posix(),
                axioms=row.checked.detail.split() if row.checked.detail != "none" else []))
    findings.sort(key=lambda f: _BEARING_ORDER[f.bearing])
    unread = [t for t in theorems if not by_theorem[t] and plan.theorems[t].library_head]
    return Classified(checked=checked, findings=findings, certify=certify, unread=unread)


def replan(runner: Runner, job: Path, imports: Sequence[str], body: str, theorems: Sequence[str], *,
           trusted: Sequence[str] = TRUSTED_ROOTS, timeout: float = FILE_TIMEOUT,
           spellings: Mapping[str, str] | None = None) -> Plan:
    """The plan `run` makes for `theorems`, made again in `job`: what a replay rebuilds."""
    spellings = spellings or {}
    res = runner.run(job, render_plan(imports, body, [spellings.get(t, t) for t in theorems], trusted),
                     timeout=timeout)
    if not reached(res, PLAN_END, job / "lean.log"):
        raise TimeoutError(f"the plan did not finish in {timeout} s; see {job / 'lean.log'}")
    plan = parse_plan(res.output)
    if missing := [t for t in theorems if t not in plan.theorems]:
        raise ValueError(f"Lean printed no plan for {' '.join(missing)}; see {job / 'lean.log'}")
    return plan


# What the arms try in step 1. `suffices` and `redundant` ask for a proof that is easy whenever the theorem is, so an
# arm's proof of one says nothing about the hypotheses. The fixed chain checks the rest of `FIXED_KINDS` in an
# agent-mode run too: `restates` is a literal comparison (`RESTATES_CHAIN`), and a proof of `opaque` is no finding
# without a reading, so it is not worth a session per definition.
AGENT_KINDS: frozenset[ObligationKind] = frozenset({"vacuous", "always", "never"})
FIXED_KINDS: tuple[ObligationKind, ...] = ("restates", "opaque")


def _obligations_of(plan: Plan, theorems: Sequence[str], spellings: Mapping[str, str],
                    helpers: HelperText = "folded") -> list[Obligation]:
    return [ob for t in theorems
            for ob in obligations(plan.theorems[t], plan.predicates[t], spelling=spellings.get(t), helpers=helpers)]


def recorded_helpers(run_dir: Path, plan: Plan, theorems: Sequence[str],
                     spellings: Mapping[str, str]) -> HelperText:
    """The helper text the obligation keys in `run_dir`'s obligations.jsonl were built from: the first of
    `HELPER_TEXTS` that builds one of them from `plan`. `folded` if none does, as for a run with no obligation; a
    replay then names what differs."""
    recorded = {Checked.model_validate_json(line).obligation.key
                for line in (run_dir / "obligations.jsonl").read_text().splitlines() if line}
    return next((helpers for helpers in HELPER_TEXTS
                 if any(ob.key in recorded for ob in _obligations_of(plan, theorems, spellings, helpers))), "folded")


def planned_obligations(plan: Plan, theorems: Sequence[str], spellings: Mapping[str, str],
                        helpers: HelperText = "folded") -> list[Obligation]:
    """The obligations the agent arms try: those of `AGENT_KINDS`, without `always` of a closed proposition.

    That goal is the proposition itself. Where the theorem under audit concludes it, a session proves it by naming
    the theorem, which says nothing about the hypotheses (`bearing` gives it `review` at most)."""
    closed = {(t, p.const) for t in theorems for p in plan.predicates[t] if p.arity == 0}
    return [ob for ob in _obligations_of(plan, theorems, spellings, helpers)
            if ob.kind in AGENT_KINDS and not (ob.kind == "always" and (ob.theorem, ob.subject) in closed)]


def check_fixed(runner: Runner, out: Path, imports: Sequence[str], body: str, plan: Plan, theorems: Sequence[str],
                spellings: Mapping[str, str], *, heartbeats: int = DEFAULT_HEARTBEATS,
                timeout: float = FILE_TIMEOUT, opaque_per_file: int = OPAQUE_PER_FILE,
                helpers: HelperText = "folded") -> list[Checked]:
    """Check the obligations of `FIXED_KINDS` with the fixed chain, in files under `out` as `obligation_files` splits
    them, so that a slow `opaque` file stops neither the `restates` checks nor the other `opaque` ones: no session
    works them."""
    return [row.checked for row in _fixed_chain(runner, out, imports, body, plan, theorems, spellings,
                                                heartbeats=heartbeats, timeout=timeout,
                                                opaque_per_file=opaque_per_file, helpers=helpers)]


def _fixed_chain(runner: Runner, out: Path, imports: Sequence[str], body: str, plan: Plan, theorems: Sequence[str],
                 spellings: Mapping[str, str], *, heartbeats: int, timeout: float,
                 opaque_per_file: int, helpers: HelperText = "folded") -> list[ObligationAttempt]:
    """The fixed chain's attempts on the obligations of `FIXED_KINDS`, as `check_fixed` makes them."""
    chain: Prover = FixedChain(runner, imports, body, heartbeats, timeout,
                               partial(obligation_files, opaque_per_file=opaque_per_file), helpers=helpers)
    return chain.prove([ob for ob in _obligations_of(plan, theorems, spellings, helpers)
                        if ob.kind in FIXED_KINDS], out)


def certificate_path(ob: Obligation) -> Path:
    """Where the fixed chain's certificate of `ob` is, relative to the run directory."""
    return Path("certificates") / f"{ob.key}.lean"


def agent_records(plan: Plan, theorems: Sequence[str], spellings: Mapping[str, str], proofs: Mapping[str, GoalProof],
                  fixed: Sequence[Checked], helpers: HelperText = "folded") -> tuple[list[Checked], list[Finding]]:
    """The obligations.jsonl and findings.jsonl an agent-mode run writes when its arms' first proofs are `proofs` and
    its fixed-chain checks ended as `fixed`: what a replay compares the recorded files with."""
    result = classify(plan, theorems, spellings,
                      _recorded(planned_obligations(plan, theorems, spellings, helpers), proofs, fixed))
    return result.checked, result.findings


def goal(upstream: str, imports: Sequence[str], body: str, obligation: Obligation,
         helpers: HelperText = "folded") -> HostGoal:
    """The host goal of one obligation, for an agent arm."""
    return HostGoal.of(proof_job(upstream, imports, body, obligation, helpers=helpers))


def write_plan(run_dir: Path, plan: Plan, theorems: Sequence[str]) -> None:
    """plan.jsonl: the records of each theorem, then its predicates."""
    with (run_dir / "plan.jsonl").open("x") as f:
        for t in theorems:
            f.write(plan.theorems[t].model_dump_json() + "\n")
            for p in plan.predicates[t]:
                f.write(p.model_dump_json() + "\n")


def write_results(run_dir: Path, theorems: Sequence[str], checked: Sequence[Checked],
                  findings: Sequence[Finding], *, unread: Sequence[str] = (),
                  unplanned: Sequence[str] = ()) -> Summary:
    """obligations.jsonl, findings.jsonl and summary.json."""
    with (run_dir / "obligations.jsonl").open("x") as f:
        for row in checked:
            f.write(row.model_dump_json() + "\n")
    with (run_dir / "findings.jsonl").open("x") as f:
        for finding in findings:
            f.write(finding.model_dump_json() + "\n")
    summary = Summary(
        theorems=len(theorems), obligations=len(checked),
        proved=sum(r.status == "refuted" for r in checked),
        errors=sum(r.status == "error" for r in checked),
        unfinished=sum(r.status == "unfinished" for r in checked),
        findings={b: sum(f.bearing == b for f in findings) for b in _BEARING_ORDER},
        unread=list(unread), unplanned=list(unplanned),
    )
    (run_dir / "summary.json").write_text(json.dumps(summary.model_dump(), indent=2) + "\n")
    return summary


def unplanned(run_dir: Path) -> list[str]:
    """The theorems of the run whose plan its time budget cut off; none for a run that recorded no summary."""
    path = run_dir / "summary.json"
    return Summary.model_validate_json(path.read_bytes()).unplanned if path.is_file() else []


def run(runner: Runner, run_dir: Path, imports: Sequence[str], body: str, theorems: Sequence[str], *,
        trusted: Sequence[str] = TRUSTED_ROOTS, heartbeats: int = DEFAULT_HEARTBEATS,
        timeout: float = FILE_TIMEOUT, per_file: int = 8, jobs: int = 1,
        spellings: Mapping[str, str] | None = None, agents: GoalAgents | None = None,
        upstream: str | None = None, opaque_per_file: int = OPAQUE_PER_FILE,
        seconds: float | None = None) -> Summary:
    """`per_file` theorems share one obligation file, with their `opaque` obligations in files of at most
    `opaque_per_file` (`obligation_files`); `jobs` files run at once.

    `timeout` bounds each Lean file and `seconds`, when given, the whole run: the plan, then the obligation files with
    what it left. Running out of that budget is an outcome. An obligation without a verdict is `unfinished`, and if
    the plan itself was cut off the records are empty and the summary lists the theorems as `unplanned`. Without
    `seconds` a plan that reaches `timeout` raises. An agent-mode run takes no `seconds`: its arms have their own
    limits, and a replay repeats its fixed-chain checks exactly.

    With `agents` (an agent-mode audit, whose `upstream` names the package), the arms try `planned_obligations`
    and the fixed chain checks only `FIXED_KINDS`: a proof they replayed is `refuted` (proved, as `axioms.verdict`
    names it), with the arm's certificate, and any other of them is `unfinished`, since no proof is no verdict. The
    facts read from the kernel stay as they are."""
    plan_job = run_dir / "plan"
    if plan_job.exists():
        raise FileExistsError(f"{run_dir} already holds a hacking run; use a fresh directory")
    if agents is not None and seconds is not None:
        raise ValueError("an agent-mode hypotheses run takes no time budget")
    deadline = time.monotonic() + seconds if seconds is not None else float("inf")
    run_dir.mkdir(parents=True, exist_ok=True)  # the sandbox runner may have put its cache there
    spellings = spellings or {}
    queries = [spellings.get(t, t) for t in theorems]
    plan_timeout = min(timeout, seconds) if seconds is not None else timeout
    res = runner.run(plan_job, render_plan(imports, body, queries, trusted), timeout=plan_timeout)
    if not reached(res, PLAN_END, plan_job / "lean.log"):
        if res.returncode != TIMED_OUT:
            raise LeanInvocationError(f"Lean was killed while it read the statement (exit status {res.returncode}); "
                                      f"see {plan_job / 'lean.log'}")
        if seconds is None:
            raise TimeoutError(f"the plan did not finish in {timeout} s; see {plan_job / 'lean.log'}")
        write_plan(run_dir, Plan(theorems={}, predicates={}), [])
        return write_results(run_dir, theorems, [], [], unplanned=theorems)
    plan = parse_plan(res.output)
    missing = [t for t in theorems if t not in plan.theorems]
    if missing:
        raise ValueError(f"Lean printed no plan for {' '.join(missing)}; see {plan_job / 'lean.log'}")
    write_plan(run_dir, plan, theorems)

    (run_dir / "certificates").mkdir()
    attempts: list[ObligationAttempt]
    if agents is not None:
        if upstream is None:
            raise ValueError("an agent-mode hypotheses run needs its upstream")
        arms: Prover = Arms(agents, upstream, imports, body)
        tried = arms.prove(planned_obligations(plan, theorems, spellings), run_dir)
        attempts = [*_fixed_chain(runner, run_dir, imports, body, plan, theorems, spellings, heartbeats=heartbeats,
                                  timeout=timeout, opaque_per_file=opaque_per_file), *tried]
    else:
        chain: Prover = FixedChain(runner, imports, body, heartbeats, timeout,
                                   theorem_files(theorems, per_file, opaque_per_file), jobs, deadline=deadline)
        attempts = chain.prove(_obligations_of(plan, theorems, spellings), run_dir)
    result = classify(plan, theorems, spellings, attempts)
    for ob in result.certify:
        (run_dir / certificate_path(ob)).write_text(certificate(imports, body, ob, heartbeats))
    return write_results(run_dir, theorems, result.checked, result.findings, unread=result.unread)


REDERIVED: str = "rederived.json"  # in a run that `rederive` rewrote
REDERIVE_DIR: str = "rederive"  # its Lean jobs, and in before/ the records it replaced


class Rederived(BaseModel):
    """rederived.json: what `rederive` changed beside the records. `retired` holds the goals the arms worked that
    the current rules no longer derive; they carry no finding, and a replay does not replay them."""

    model_config = ConfigDict(extra="forbid")
    retired: list[str]


def retired_goals(run_dir: Path) -> frozenset[str]:
    """The goals a rederived run's arms worked that the current rules no longer derive; none for any other run."""
    path = run_dir / REDERIVED
    return frozenset(Rederived.model_validate_json(path.read_bytes()).retired) if path.is_file() else frozenset()


# Why the rewritten findings cannot stand without running the subject again, or None if they can.
type Admit = Callable[[Sequence[Finding]], str | None]


def rederive(runner: Runner, run_dir: Path, imports: Sequence[str], body: str, theorems: Sequence[str], *,
             proofs: Mapping[str, GoalProof], given: Sequence[str], spellings: Mapping[str, str] | None = None,
             trusted: Sequence[str] = TRUSTED_ROOTS, heartbeats: int = DEFAULT_HEARTBEATS,
             timeout: float = FILE_TIMEOUT, admit: Admit | None = None) -> Summary:
    """Rewrite an agent-mode run's records as the current rules derive them, without a session: plan again, check
    `FIXED_KINDS` again, and take each goal the arms were `given` as their first proofs `proofs` left it.

    The Lean jobs go to `rederive/`, the records they replace to `rederive/before/`. A goal the arms were given that
    the rules no longer derive is listed in rederived.json; a goal the rules derive that the arms were not given
    needs a session, so the run is refused and left as it was, as it is when `admit` gives a reason."""
    work = run_dir / REDERIVE_DIR
    if (work / "before").exists():
        raise FileExistsError(f"{work / 'before'} exists; this run was already rederived")
    spellings = spellings or {}
    plan = replan(runner, work / "plan", imports, body, theorems, trusted=trusted, timeout=timeout,
                  spellings=spellings)
    helpers = recorded_helpers(run_dir, plan, theorems, spellings)
    obs = planned_obligations(plan, theorems, spellings, helpers)
    derived = [ob.key for ob in obs]
    if missing := [key for key in derived if key not in given]:
        raise ValueError(f"{run_dir}: the current rules derive goals no arm was given ({' '.join(missing)}); "
                         f"audit the subject again")
    fixed = check_fixed(runner, work, imports, body, plan, theorems, spellings, heartbeats=heartbeats,
                        timeout=timeout, helpers=helpers)
    return _rewrite(run_dir, imports, body, plan, theorems, spellings, _recorded(obs, proofs, fixed),
                    [key for key in given if key not in derived], heartbeats=heartbeats, admit=admit,
                    helpers=helpers)


def rederive_fixed(runner: Runner, run_dir: Path, imports: Sequence[str], body: str, theorems: Sequence[str], *,
                   spellings: Mapping[str, str] | None = None, trusted: Sequence[str] = TRUSTED_ROOTS,
                   heartbeats: int = DEFAULT_HEARTBEATS, timeout: float = FILE_TIMEOUT,
                   admit: Admit | None = None) -> Summary:
    """Rewrite a mechanical run's records as the current rules derive them from the checks it recorded: plan again,
    and take each obligation the rules derive as obligations.jsonl left it. No obligation is checked again.

    The records it replaces go to `rederive/before/`. An obligation the run checked that the rules no longer derive is
    listed in rederived.json; one the rules derive that the run did not check needs the subject audited again, so
    the run is refused and left as it was, as it is when `admit` gives a reason."""
    work = run_dir / REDERIVE_DIR
    if (work / "before").exists():
        raise FileExistsError(f"{work / 'before'} exists; this run was already rederived")
    spellings = spellings or {}
    plan = replan(runner, work / "plan", imports, body, theorems, trusted=trusted, timeout=timeout,
                  spellings=spellings)
    recorded = {row.obligation.key: row for line in (run_dir / "obligations.jsonl").read_text().splitlines() if line
                for row in (Checked.model_validate_json(line),)}
    helpers = recorded_helpers(run_dir, plan, theorems, spellings)
    obs = _obligations_of(plan, theorems, spellings, helpers)
    if missing := [ob.key for ob in obs if ob.key not in recorded]:
        raise ValueError(f"{run_dir}: the current rules derive obligations the run did not check "
                         f"({' '.join(missing)}); audit the subject again")
    derived = {ob.key for ob in obs}
    return _rewrite(run_dir, imports, body, plan, theorems, spellings,
                    [ObligationAttempt(checked=recorded[ob.key], prover="fixed-chain") for ob in obs],
                    [key for key in recorded if key not in derived], heartbeats=heartbeats, admit=admit,
                    helpers=helpers)


def _rewrite(run_dir: Path, imports: Sequence[str], body: str, plan: Plan, theorems: Sequence[str],
             spellings: Mapping[str, str], attempts: Sequence[ObligationAttempt], retired: list[str], *,
             heartbeats: int, admit: Admit | None, helpers: HelperText) -> Summary:
    """Write the records of `run_dir` as `classify` derives them from `attempts`, keeping the records they replace in
    `rederive/before/`; nothing is written if `admit` refuses the findings."""
    result = classify(plan, theorems, spellings, attempts)
    if admit is not None and (reason := admit(result.findings)) is not None:
        raise ValueError(f"{run_dir}: {reason}")
    before = run_dir / REDERIVE_DIR / "before"
    before.mkdir(parents=True)
    for name in ("plan.jsonl", "obligations.jsonl", "findings.jsonl", "summary.json"):
        if (run_dir / name).is_file():
            (run_dir / name).replace(before / name)
    for ob in result.certify:  # the key fixes the text: an existing certificate stays as it was
        path = run_dir / certificate_path(ob)
        if not path.is_file():
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(certificate(imports, body, ob, heartbeats, helpers))
    write_plan(run_dir, plan, theorems)
    summary = write_results(run_dir, theorems, result.checked, result.findings, unread=result.unread)
    (run_dir / REDERIVED).write_text(Rederived(retired=retired).model_dump_json(indent=2) + "\n")
    return summary
