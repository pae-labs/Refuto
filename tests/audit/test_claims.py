"""Goal and attempt records, the proofs a run claims, their checks, and the rederivation of mechanical step 1."""
from pathlib import Path
from types import SimpleNamespace

import pytest

from refuto.audit import claims, replay, report
from refuto.checks import hypotheses
from refuto.checks.hypotheses import PlanBinder, PlanPredicate, PlanTheorem
from refuto.kernel.lean import LeanResult


def _theorem(*, concludes_false: bool = False) -> PlanTheorem:
    binder = PlanBinder(index=0, name="h", is_hypothesis=True, used_later=False, type="T")
    return PlanTheorem(const="X.t", universes=1, unfold_head=0, binders=(binder,), conclusion_is_prop=True,
                       axioms=("propext",), unfold=(), tauto=False, norm_num=False, concludes_false=concludes_false)


def _plan(thm: PlanTheorem, *predicates: PlanPredicate) -> str:
    statement = hypotheses.PlanStatement(theorem=thm.const, concludes_false=thm.concludes_false, opaque=thm.opaque)
    return (f"refuto.hack.theorem\t{thm.model_dump_json(exclude={'concludes_false', 'opaque'})}\n"
            + "".join(f"refuto.hack.predicate\t{p.model_dump_json()}\n" for p in predicates)
            + f"refuto.hack.statement\t{statement.model_dump_json()}\nrefuto.hack\tend\n")


class _Lean:
    """A runner whose plan is `plan` and which proves exactly the obligations stated with `proves` in them; it
    records the files it checked."""

    def __init__(self, plan: str, proves: str = "refuto_hyps_false%"):
        self.plan, self.proves = plan, proves
        self.checked: list[str] = []

    def run(self, job: Path, text: str, overlay: Path | None = None, timeout: float = 900) -> LeanResult:
        job.mkdir(parents=True, exist_ok=True)
        if text.endswith("#refuto_hacks_end\n"):
            return LeanResult(self.plan, 0, 1.0)
        self.checked.append(text)
        lines: list[str] = []
        for line in text.splitlines():
            if line.startswith("theorem Refuto.Hack.Cert.o"):
                name, _, statement = line.removeprefix("theorem ").partition(" : ")
                axioms = "propext" if self.proves in statement else "sorryAx"
                lines += [f"'{name}' depends on axioms: [{axioms}]", f"refuto.kernel\t{name}\ttrue"]
        return LeanResult("\n".join(lines) + "\n", 0, 1.0)


def _subject(tmp_path: Path, lean: _Lean) -> tuple[Path, report.AuditRecord]:
    """A mechanical subject in `tmp_path/subjects/0001` whose step 1 proved the vacuity of `X.t`."""
    subject = tmp_path / "subjects" / "0001"
    base = subject / "hypotheses"
    base.mkdir(parents=True)
    binding = report.AuditBinding(upstream="u", solution_module="M", theorem="X.t")
    (base / report.BINDING_FILE).write_text(binding.model_dump_json())
    hypotheses.run(lean, base, ["M"], "\n", ["X.t"])  # type: ignore[arg-type]
    record = report.AuditRecord(binding=binding, tier="full", steps=["hypotheses"],
                                inputs=[report.AuditInput(kind="hypotheses", path="hypotheses")], not_run=[])
    (subject / report.AUDIT_FILE).write_text(record.model_dump_json())
    return subject, record


def test_step_1_records_every_obligation_and_its_fixed_chain_attempt(tmp_path: Path) -> None:
    subject, record = _subject(tmp_path, _Lean(_plan(_theorem())))
    goals, attempts = claims.step_records(subject, record)["hypotheses"]  # type: ignore[misc]
    assert [(goal.kind, goal.target, goal.imports) for goal in goals] == [
        ("vacuous", "X.t", ["M"]), ("restates", "X.t", ["M"]), ("redundant", "X.t", ["M"])]
    vacuous = goals[0].id
    assert [(row.goal, row.prover, row.outcome) for row in attempts] == [
        (vacuous, "fixed-chain", "certified"), (goals[1].id, "fixed-chain", "no-finding"),
        (goals[2].id, "fixed-chain", "no-finding")]
    assert attempts[0].certificate == f"hypotheses/certificates/{vacuous}.lean"
    assert (subject / attempts[0].certificate).is_file()


def test_step_1_records_read_a_predicate_with_occurrences(tmp_path: Path) -> None:
    """plan.jsonl stores a predicate's occurrences as a JSON array, which the strict record reads in JSON mode only."""
    occurrence = hypotheses.Occurrence(site="conclusion", polarity="positive")
    predicate = PlanPredicate(theorem="X.t", const="X.P", universes=0, type="ℕ → Prop", arity=1,
                              occurrences=(occurrence,))
    subject, record = _subject(tmp_path, _Lean(_plan(_theorem(), predicate)))
    records = claims.step_records(subject, record)["hypotheses"]
    assert not isinstance(records, str), records
    goals, _ = records
    assert [use.occurrences for goal in goals if goal.kind == "always" for use in goal.uses] == [[occurrence]]


def test_claims_read_the_written_records_and_reconstruct_archived_ones(tmp_path: Path) -> None:
    subject, record = _subject(tmp_path, _Lean(_plan(_theorem())))
    claims.write_records(subject, record)
    [claim] = claims.subject_claims(subject, "subjects/0001", record)[0]
    assert (claim.kind, claim.direction, claim.prover, claim.source) == ("obligation", "obligations", "fixed-chain",
                                                                         "records")
    # An archived run wrote neither file: its records give the same claim.
    for name in (claims.GOALS, claims.ATTEMPTS):
        (subject / "hypotheses" / name).unlink()
    [again], unread = claims.subject_claims(subject, "subjects/0001", record)
    assert again == claim.model_copy(update={"source": "reconstructed"}) and unread == []
    # A step whose records do not read is reported, not skipped.
    (subject / "hypotheses" / "obligations.jsonl").unlink()
    found, [missing] = claims.subject_claims(subject, "subjects/0001", record)
    assert found == [] and missing.step == "hypotheses" and "obligations.jsonl" in missing.reason


def _build(tmp_path: Path, lean: _Lean) -> replay.ReplayBuild:
    state = SimpleNamespace(subjects=[SimpleNamespace(run="subjects/0001", number=1)])
    worker = SimpleNamespace(subjects=[SimpleNamespace(spelling=None)])
    work = tmp_path / "work"
    work.mkdir(exist_ok=True)
    return replay.ReplayBuild(out=tmp_path, project=SimpleNamespace(label="u"), lean=lean, work=work,  # type: ignore[arg-type]
                              state=state, worker=worker)  # type: ignore[arg-type]


def test_a_step_1_certificate_checks_only_against_its_rebuilt_obligation(tmp_path: Path) -> None:
    lean = _Lean(_plan(_theorem()))
    subject, record = _subject(tmp_path, lean)
    [claim] = claims.subject_claims(subject, "subjects/0001", record)[0]
    checked = replay.check(claim, _build(tmp_path, lean))
    assert (checked.status, checked.checker, checked.axioms, checked.extra_axioms) == (
        "checked", "kernel", ["propext"], [])
    certificate = subject / claim.certificate
    original = certificate.read_text()

    # A proof of another goal in its place.
    plan = hypotheses.parse_plan(lean.plan)
    restates = next(ob for ob in hypotheses.obligations(plan.theorems["X.t"], plan.predicates["X.t"])
                    if ob.kind == "restates")
    certificate.write_text(hypotheses.certificate(["M"], "\n", restates, hypotheses.DEFAULT_HEARTBEATS))
    wrong = replay.check(claim, _build(tmp_path, lean))
    assert wrong.status == "failed" and "not that of the rebuilt vacuous obligation" in str(wrong.reason)

    # A certificate Lean no longer accepts.
    certificate.write_text(original)
    rejected = replay.check(claim, _build(tmp_path, _Lean(lean.plan, proves="nothing")))
    assert rejected.status == "failed" and "does not check" in str(rejected.reason)

    # Rules under which the theorem has no vacuity obligation.
    gone = replay.check(claim, _build(tmp_path, _Lean(_plan(_theorem(concludes_false=True)))))
    assert gone.status == "failed" and "builds no obligation" in str(gone.reason)

    # No certificate at all: the failure names where it should be.
    certificate.unlink()
    missing = replay.check(claim, _build(tmp_path, lean))
    assert missing.status == "failed" and f"subjects/0001/{claim.certificate}" in missing.line()


def test_claim_counts_are_by_direction_and_zero_only_without_claims() -> None:
    assert replay.claim_lines([])[0] == "Claimed proofs: 0 expected, 0 checked, 0 failed, 0 unsupported."
    claim = claims.ProofClaim(kind="separation", subject="s", step="statement/separate/1-r", goal="R/c",
                              target="R/c", edit="e", prover="agent", arm="codex", certificate="c.json",
                              source="reconstructed")
    rows = [replay.ClaimCheck(claim=claim, status="unsupported", checker="none", reason="why"),
            replay.ClaimCheck(claim=claim.model_copy(update={"kind": "proof"}), status="checked",
                              checker="kernel", axioms=["propext", "X.ax"], extra_axioms=["X.ax"])]
    counts = replay.counts(rows)
    assert (counts["separate"].expected, counts["separate"].unsupported) == (1, 1)
    assert (counts["prove"].expected, counts["prove"].checked, counts["obligations"].expected) == (1, 1, 0)
    lines = replay.claim_lines(rows)
    assert lines[:3] == ["Claimed proofs: 2 expected, 1 checked, 0 failed, 1 unsupported.",
                         "  prove: 1 expected, 1 checked, 0 failed, 0 unsupported",
                         "  separate: 1 expected, 0 checked, 0 failed, 1 unsupported"]
    assert "Unsupported: s: statement/separate/1-r: R/c at edit e: why" in lines
    assert "Extra axioms: s: statement/separate/1-r: R/c at edit e: X.ax" in lines
    assert "2 claims were read from records written before goals.jsonl and attempts.jsonl." in lines


def test_rederive_rewrites_a_mechanical_run_from_its_recorded_checks(tmp_path: Path) -> None:
    """A run made when the rules gave `X.t` a vacuity obligation; they now read its conclusion as `False`."""
    lean = _Lean(_plan(_theorem()))
    subject, _ = _subject(tmp_path, lean)
    base = subject / "hypotheses"
    before = (base / "findings.jsonl").read_text()
    [vacuous] = [hypotheses.Finding.model_validate_json(line) for line in before.splitlines()]
    assert vacuous.certificate is not None
    checked = len(lean.checked)
    summary = hypotheses.rederive_fixed(_Lean(_plan(_theorem(concludes_false=True))), base, ["M"], "\n",  # type: ignore[arg-type]
                                        ["X.t"])
    assert summary.obligations == 2 and summary.findings == {"hacking": 0, "review": 0, "benign": 0}
    assert len(hypotheses.retired_goals(base)) == 1
    # The evidence stays: the records it replaced, and the certificate of the retired obligation.
    assert (base / "rederive" / "before" / "findings.jsonl").read_text() == before
    assert (base / vacuous.certificate).is_file() and len(lean.checked) == checked
    with pytest.raises(FileExistsError, match="already rederived"):
        hypotheses.rederive_fixed(lean, base, ["M"], "\n", ["X.t"])  # type: ignore[arg-type]


def test_rederive_refuses_a_goal_the_run_never_tried_or_a_result_that_changes_later_steps(tmp_path: Path) -> None:
    lean = _Lean(_plan(_theorem()))
    subject, _ = _subject(tmp_path, lean)
    base = subject / "hypotheses"
    records = {name: (base / name).read_text() for name in ("obligations.jsonl", "findings.jsonl")}
    predicate = PlanPredicate(theorem="X.t", const="X.P", universes=0, type="ℕ → Prop", arity=1, occurrences=())
    with pytest.raises(ValueError, match="did not check"):
        hypotheses.rederive_fixed(_Lean(_plan(_theorem(), predicate)), base, ["M"], "\n", ["X.t"])  # type: ignore[arg-type]
    with pytest.raises(ValueError, match="later steps"):
        hypotheses.rederive_fixed(lean, base, ["M"], "\n", ["X.t"], admit=replay._ungated)  # type: ignore[arg-type]
    assert {name: (base / name).read_text() for name in records} == records
    assert not (base / "rederive" / "before").exists()
