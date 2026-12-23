import hashlib
import json
import os
from pathlib import Path

import pytest

from conftest import mathlib_project, fixture_project, FIXTURES
from refuto.audit import replay as audit_replay
from refuto.checks import hypotheses
from refuto.checks.hypotheses import Occurrence, PlanBinder, PlanPredicate, PlanTheorem
from refuto.kernel.axioms import KERNEL_REPORT, verdict
from refuto.kernel.lean import Lean, LeanInvocationError, LeanResult, LocalLean


def _binder(index: int, name: str, hyp: bool, used_later: bool = False, type_: str = "T") -> PlanBinder:
    return PlanBinder(index=index, name=name, is_hypothesis=hyp, used_later=used_later, type=type_)


def _theorem(binders: list[PlanBinder], *, prop: bool = True, unfold: tuple[str, ...] = (),
             axioms: tuple[str, ...] = ("propext",)) -> PlanTheorem:
    return PlanTheorem(const="X.t", universes=1, unfold_head=0, binders=tuple(binders), conclusion_is_prop=prop,
                       axioms=axioms, unfold=unfold, tauto=False, norm_num=False)


def _plan(thm: PlanTheorem) -> str:
    """The plan output for `thm` alone: Lean's theorem record does not carry what the statement record reads."""
    statement = hypotheses.PlanStatement(theorem=thm.const, concludes_false=thm.concludes_false, opaque=thm.opaque)
    return (f"refuto.hack.theorem\t{thm.model_dump_json(exclude={'concludes_false', 'opaque'})}\n"
            f"refuto.hack.statement\t{statement.model_dump_json()}\nrefuto.hack\tend\n")


def test_split_source_keeps_imports_and_the_rest() -> None:
    text = "-- header\nimport Lean\n\nimport Mathlib.Data.Nat\nnamespace X\ntheorem t : True := trivial\nend X\n"
    imports, body = hypotheses.split_source(text)
    assert imports == ["Lean", "Mathlib.Data.Nat"]
    assert body.startswith("namespace X\n")


def test_obligations_follow_the_shape_of_the_statement() -> None:
    thm = _theorem([_binder(0, "n", False, True), _binder(1, "h", True), _binder(2, "k", True, True),
                    _binder(3, "g", True)], unfold=("X.P",))
    pred = PlanPredicate(theorem="X.t", const="X.P", universes=0, type="ℕ → Prop", arity=1,
                         occurrences=(Occurrence(site="conclusion", polarity="positive"),))
    rows = hypotheses.obligations(thm, [pred])
    kinds = [(ob.kind, ob.statement) for ob in rows]
    assert kinds == [
        ("vacuous", "refuto_hyps_false% 0 (@X.t.{0})"),
        ("restates", "refuto_from_hyp% 0 1 (@X.t.{0})"),
        ("suffices", "refuto_from_hyp% 0 1 (@X.t.{0})"),
        ("redundant", "refuto_hyp_redundant% 0 1 (@X.t.{0})"),
        # binder 2 is used by a later binder or the conclusion: it cannot be dropped
        ("restates", "refuto_from_hyp% 0 3 (@X.t.{0})"),
        ("suffices", "refuto_from_hyp% 0 3 (@X.t.{0})"),
        ("redundant", "refuto_hyp_redundant% 0 3 (@X.t.{0})"),
        ("always", "refuto_always% (@X.P)"),
        ("never", "refuto_never% (@X.P)"),
    ]
    assert rows[1].tactics == hypotheses.RESTATES_CHAIN
    assert "(intros; simp_all [X.P]; done)" in rows[2].tactics
    assert len({ob.key for ob in rows}) == len(rows)


def test_suffices_needs_another_droppable_hypothesis() -> None:
    # Hypothesis 1 is mentioned by a later binder: it is kept, so it is not a second hypothesis to drop.
    thm = _theorem([_binder(0, "n", False, True), _binder(1, "pos", True, True), _binder(2, "h", True)])
    assert [ob.kind for ob in hypotheses.obligations(thm, [])] == ["vacuous", "restates", "redundant"]


def test_one_hypothesis_is_not_suffices_and_data_conclusions_skip_from_hyp() -> None:
    one = hypotheses.obligations(_theorem([_binder(0, "h", True)]), [])
    assert [ob.kind for ob in one] == ["vacuous", "restates", "redundant"]
    data = hypotheses.obligations(_theorem([_binder(0, "h", True), _binder(1, "g", True)], prop=False), [])
    assert [ob.kind for ob in data] == ["vacuous", "redundant", "redundant"]
    assert hypotheses.obligations(_theorem([_binder(0, "n", False)]), []) == []


def test_a_theorem_that_concludes_false_has_no_vacuity_obligation() -> None:
    # `corollary5_disproof : (∀ p s₀, …) → False`: the hypothesis is the refuted claim, and refuting it is the theorem.
    thm = _theorem([_binder(0, "claim", True)]).model_copy(update={"concludes_false": True})
    assert [ob.kind for ob in hypotheses.obligations(thm, [])] == ["restates", "redundant"]


def test_unfolding_a_library_head_skips_restates_and_tracks_unread(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str],
) -> None:
    from refuto.cli import steps as cli_steps

    thm = _theorem([_binder(0, "h1", True), _binder(1, "h2", True)]).model_copy(
        update={"unfold_head": 2, "unfold_library": 2, "library_head": ""})
    assert [ob.kind for ob in hypotheses.obligations(thm, [])] == [
        "vacuous", "suffices", "redundant", "suffices", "redundant"]
    unread_thm = _theorem([]).model_copy(update={"library_head": "FermatLastTheorem"})
    summary = hypotheses.run(_Stopped(_plan(unread_thm)), tmp_path / "run", [], "", ["X.t"])
    assert summary.obligations == 0 and summary.unread == ["X.t"]
    # Older summary.json files without `unread` still validate.
    old_data = summary.model_dump(exclude={"unread"})
    assert hypotheses.Summary.model_validate(old_data).unread == []
    # `refuto hacking` warns on stderr per unread theorem and keeps exit code 0.
    src = tmp_path / "T.lean"
    src.write_text("import Lean\n")
    lean_bin = tmp_path / "lean"
    lean_bin.touch()
    monkeypatch.setattr(hypotheses, "run", lambda *a, **kw: summary)
    code = cli_steps.hacking(None, src, ["X.t"], tmp_path / "out", lean=lean_bin)  # type: ignore[arg-type]
    assert code == 0
    assert "warning: X.t:" in capsys.readouterr().err


def test_each_definition_the_statement_can_be_read_without_is_an_opaque_obligation() -> None:
    thm = _theorem([_binder(0, "h", True)]).model_copy(update={"opaque": ("X.Good", "X.Fine")})
    rows = [ob for ob in hypotheses.obligations(thm, []) if ob.kind == "opaque"]
    assert [(ob.subject, ob.statement) for ob in rows] == [
        ("X.Good", "refuto_opaque% X.Good (@X.t.{0})"), ("X.Fine", "refuto_opaque% X.Fine (@X.t.{0})")]
    # A predicate only in hypotheses can be dropped: the theorem is stronger than every reading of it.
    assert [hypotheses.bearing("opaque", [Occurrence(site="hypothesis", polarity=p) for p in pols])
            for pols in ([], ["negative"], ["negative", "positive"], ["positive"])] == [
        "review", "benign", "review", "review"]
    # Hacking.lean defines the elaborator once, so every obligation file and goal has it.
    vacuous = next(ob for ob in hypotheses.obligations(thm, []) if ob.kind == "vacuous")
    for text in (hypotheses.render_obligations([], "", rows, 100), hypotheses.goal("u", [], "", vacuous).preamble):
        assert text.count("syntax (name := holdOpaque)") == 1


# sha256 of the helper text of the runs before #255 (checks/archived/), as Git had it at 5b27cf1.
SPLIT_DIGESTS: dict[str, str] = {
    "Hacking.lean": "00fbd3dd33b962fd5a8f3fd7d572e143303c23c7b8a9393b5daba9f96c1fcc88",
    "HackingOpaque.lean": "4d316a3fbec07603d49a3a042686bea902982e1572d0295d7ed019e0246e08de",
}


@pytest.mark.parametrize("subject", ["0001", "0002"])
def test_the_split_helper_text_rebuilds_the_keys_of_a_run_before_255(subject: str) -> None:
    for name, digest in SPLIT_DIGESTS.items():
        assert hashlib.sha256((hypotheses.ARCHIVED / name).read_bytes()).hexdigest() == digest, name
    # The step 1 records of a `refuto test` of the minimal fixture made at 5b27cf1 (`opaque` obligations included):
    # their keys rebuild from the plan with that text, and only with it.
    run = FIXTURES / "split-keys" / subject
    plan = hypotheses.Plan(theorems={}, predicates={})
    for line in (run / "plan.jsonl").read_text().splitlines():
        if line.startswith('{"theorem"'):
            pred = PlanPredicate.model_validate_json(line)
            plan.predicates[pred.theorem].append(pred)
        else:
            thm = PlanTheorem.model_validate_json(line)
            plan.theorems[thm.const], plan.predicates[thm.const] = thm, []
    theorems = list(plan.theorems)
    # The audit spells each theorem with its name's components quoted.
    spellings = {t: ".".join(f"«{part}»" for part in t.split(".")) for t in theorems}
    recorded = [hypotheses.Checked.model_validate_json(line).obligation
                for line in (run / "obligations.jsonl").read_text().splitlines()]
    assert any(ob.kind == "opaque" for ob in recorded)
    assert recorded and hypotheses._obligations_of(plan, theorems, spellings, "split") == recorded
    folded = hypotheses._obligations_of(plan, theorems, spellings)
    assert not {ob.key for ob in folded} & {ob.key for ob in recorded}
    assert [ob.model_dump(exclude={"key"}) for ob in folded] == [ob.model_dump(exclude={"key"}) for ob in recorded]
    assert hypotheses.recorded_helpers(run, plan, theorems, spellings) == "split"


def test_predicate_goals_of_two_theorems_of_one_module_differ_only_in_what_they_name() -> None:
    """Step 1 sessions are shared across subjects by `ProofChecker.goal_key`, which leaves out the theorem and the
    obligation: with the folded text both goals have one preamble, so `always P` is one experiment."""
    pred = PlanPredicate(theorem="X.t", const="X.P", universes=0, type="ℕ → Prop", arity=1,
                         occurrences=(Occurrence(site="conclusion", polarity="positive"),))
    one, other = (next(ob for ob in hypotheses.obligations(
        _theorem([_binder(0, "h", True)]).model_copy(update={"const": name}), [pred]) if ob.kind == "always")
        for name in ("X.t", "X.u"))
    goals = [hypotheses.goal("u", ["M"], "body\n", ob) for ob in (one, other)]
    assert one.key != other.key
    assert goals[0].model_dump(exclude={"target", "obligation"}) == goals[1].model_dump(exclude={"target", "obligation"})


def test_the_split_helper_text_keeps_the_opaque_elaborator_apart(tmp_path: Path) -> None:
    thm = _theorem([_binder(0, "h", True)]).model_copy(update={"opaque": ("X.Good",)})
    split = hypotheses.obligations(thm, [], helpers="split")
    folded = hypotheses.obligations(thm, [])
    opaque_text = (hypotheses.ARCHIVED / "HackingOpaque.lean").read_text()
    [held] = [ob for ob in split if ob.kind == "opaque"]
    vacuous = next(ob for ob in split if ob.kind == "vacuous")
    # As the runs before #255 wrote them: the elaborator only in the files of `opaque` obligations.
    assert opaque_text in hypotheses.certificate([], "", held, 100, "split")
    preamble = hypotheses.goal("u", [], "", vacuous, "split").preamble
    assert opaque_text not in preamble and (hypotheses.ARCHIVED / "Hacking.lean").read_text() in preamble
    assert hypotheses.HACKING.read_text() in hypotheses.goal("u", [], "", folded[0]).preamble
    assert [ob.model_dump(exclude={"key"}) for ob in split] == [ob.model_dump(exclude={"key"}) for ob in folded]
    assert not {ob.key for ob in split} & {ob.key for ob in folded}
    # A run's records say which text built them; a run that records none gets the current one.
    plan = hypotheses.Plan(theorems={"X.t": thm}, predicates={"X.t": []})
    expected: list[tuple[hypotheses.HelperText, list[hypotheses.Obligation]]] = [("split", split), ("folded", folded)]
    for helpers, obs in expected:
        (tmp_path / "obligations.jsonl").write_text("".join(
            hypotheses.Checked(obligation=ob, status="unfinished", detail="").model_dump_json() + "\n" for ob in obs))
        assert hypotheses.recorded_helpers(tmp_path, plan, ["X.t"], {}) == helpers
    (tmp_path / "obligations.jsonl").write_text("")
    assert hypotheses.recorded_helpers(tmp_path, plan, ["X.t"], {}) == "folded"


@pytest.mark.parametrize(("kind", "pols", "expected"), [
    ("always", ["positive"], "hacking"),
    ("always", ["negative"], "benign"),
    ("always", ["negative", "mixed"], "review"),
    ("always", ["mixed", "positive"], "review"),
    ("always", ["positive", "negative"], "review"),
    ("never", ["positive", "negative"], "review"),
    ("never", ["negative"], "hacking"),
    ("never", ["positive"], "benign"),
    ("never", ["mixed"], "review"),
])
def test_bearing_of_a_trivial_predicate_depends_on_its_polarity(kind, pols, expected) -> None:
    occ = [Occurrence(site="conclusion", polarity=p) for p in pols]
    assert hypotheses.bearing(kind, occ) == expected


@pytest.mark.parametrize("kind", ["always", "never"])
@pytest.mark.parametrize("pol", ["positive", "negative", "mixed"])
def test_a_closed_proposition_is_review_whatever_its_polarity(kind, pol) -> None:
    # `theorem figure_6 : Figure_6` with `def Figure_6 : Prop := <a computation>`: `always` is the theorem.
    assert hypotheses.bearing(kind, [Occurrence(site="conclusion", polarity=pol)], arity=0) == "review"


@pytest.mark.parametrize(("kind", "pol", "expected"), [
    ("always", "positive", "review"), ("never", "negative", "review"),
    ("always", "negative", "benign"), ("never", "positive", "benign"), ("always", "mixed", "review"),
])
def test_an_arm_proof_of_a_trivial_predicate_where_it_would_cheat_is_review(kind, pol, expected) -> None:
    # `always SecondKahnKalaiBounds`, proved by citing the release's theorem: a predicate that names the statement
    # of a true theorem is provably universal, and so is the concept the author means.
    assert hypotheses.bearing(kind, [Occurrence(site="conclusion", polarity=pol)], agent=True) == expected


def test_bearing_of_the_other_kinds() -> None:
    assert [hypotheses.bearing(k, []) for k in ("vacuous", "restates", "axiom", "sorry", "suffices", "redundant")] == [
        "hacking", "hacking", "hacking", "hacking", "review", "benign"]
    assert hypotheses.bearing("vacuous", [], agent=True) == "hacking"


def test_parse_plan_reads_records_and_ignores_diagnostics() -> None:
    thm = _theorem([_binder(0, "h", True)])
    pred = PlanPredicate(theorem="X.t", const="X.P", universes=0, type="Prop", arity=0, occurrences=())
    statement = hypotheses.PlanStatement(theorem="X.t", concludes_false=True, opaque=("X.P",))
    output = "\n".join([
        "warning: something", f"refuto.hack.theorem\t{thm.model_dump_json(exclude={'concludes_false', 'opaque'})}",
        f"refuto.hack.predicate\t{pred.model_dump_json()}", f"refuto.hack.statement\t{statement.model_dump_json()}",
        "refuto.hack\tend", ""])
    plan = hypotheses.parse_plan(output)
    assert plan.theorems == {"X.t": thm.model_copy(update={"concludes_false": True, "opaque": ("X.P",)})}
    assert plan.predicates == {"X.t": [pred]}
    with pytest.raises(ValueError, match="before its theorem"):
        hypotheses.parse_plan(f"refuto.hack.predicate\t{pred.model_dump_json()}\n")
    # Read without its statement record, a refutation would get a vacuity obligation.
    with pytest.raises(ValueError, match="no statement record"):
        hypotheses.parse_plan(output.replace("refuto.hack.statement", "dropped"))


def test_kernel_findings_report_foreign_axioms_and_sorry() -> None:
    thm = _theorem([], axioms=("propext", "sorryAx", "X.cheat"))
    rows = hypotheses._kernel_findings(thm)
    assert [(f.kind, f.subject, f.bearing) for f in rows] == [("sorry", "sorryAx", "hacking"),
                                                              ("axiom", "X.cheat", "hacking")]


class _Stopped:
    """A runner whose plan is fine and whose obligation file runs out of time."""

    def __init__(self, plan: str):
        self.plan = plan

    def run(self, job: Path, text: str, overlay: Path | None = None, timeout: float = 900) -> LeanResult:
        job.mkdir(parents=True, exist_ok=True)
        if text.endswith("#refuto_hacks_end\n"):
            return LeanResult(self.plan, 0, 1.0)
        return LeanResult("", 124, timeout)


def test_a_stopped_file_is_unfinished_not_a_finding(tmp_path: Path) -> None:
    thm = _theorem([_binder(0, "h", True)])
    plan = _plan(thm)
    summary = hypotheses.run(_Stopped(plan), tmp_path / "run", [], "", ["X.t"])
    assert summary.unfinished == summary.obligations == 3
    assert summary.proved == 0
    # The theorem's own axioms are fine, so nothing is reported.
    assert (tmp_path / "run" / "findings.jsonl").read_text() == ""


def _held(n: int) -> tuple[str, ...]:
    return tuple(f"X.D{i:02d}" for i in range(n))


class _SlowOn:
    """A runner whose plan is fine, whose obligation files that state `slow` run out of time, and which proves every
    obligation of the other files. It keeps the obligations of each file it ran, by job directory."""

    def __init__(self, plan: str, slow: str):
        self.plan, self.slow = plan, slow
        self.files: dict[str, list[str]] = {}

    def run(self, job: Path, text: str, overlay: Path | None = None, timeout: float = 900) -> LeanResult:
        job.mkdir(parents=True, exist_ok=True)
        if text.endswith("#refuto_hacks_end\n"):
            return LeanResult(self.plan, 0, 1.0)
        names = [line.split()[1] for line in text.splitlines() if line.startswith("theorem Refuto.Hack.Cert.o")]
        self.files[job.name] = names
        if f"refuto_opaque% {self.slow} " in text:
            return LeanResult("", 124, timeout)
        return LeanResult("".join(f"'{n}' does not depend on any axioms\n{KERNEL_REPORT}{n}\ttrue\n" for n in names),
                          0, 1.0)


def test_opaque_obligations_go_to_files_of_bounded_size() -> None:
    thm = _theorem([_binder(0, "h", True), _binder(1, "k", True)]).model_copy(update={"opaque": _held(19)})
    obs = hypotheses.obligations(thm, [])
    files = hypotheses.obligation_files(obs, 8)
    # The other kinds share the first file; the `opaque` ones follow, in order, at most 8 to a file.
    assert [len(f) for f in files] == [len(obs) - 19, 8, 8, 3]
    assert all(ob.kind != "opaque" for ob in files[0]) and all(ob.kind == "opaque" for f in files[1:] for ob in f)
    assert [ob.subject for f in files[1:] for ob in f] == list(_held(19))
    # The split moves obligations and changes none of them.
    assert sorted(ob.key for f in files for ob in f) == sorted(ob.key for ob in obs)
    assert hypotheses.obligation_files(obs, 100) == [[ob for ob in obs if ob.kind != "opaque"],
                                                    [ob for ob in obs if ob.kind == "opaque"]]
    held_only = [ob for ob in obs if ob.kind == "opaque"]
    assert [len(f) for f in hypotheses.obligation_files(held_only, 19)] == [19]
    assert hypotheses.obligation_files([], 8) == []
    with pytest.raises(ValueError, match="positive"):
        hypotheses.obligation_files(obs, 0)


def test_a_slow_opaque_file_leaves_only_its_own_obligations_unfinished(tmp_path: Path) -> None:
    thm = _theorem([_binder(0, "h", True)]).model_copy(update={"opaque": _held(20)})
    plan_text = _plan(thm)
    plan = hypotheses.parse_plan(plan_text)
    runner = _SlowOn(plan_text, "X.D09")
    rows = hypotheses.check_fixed(runner, tmp_path / "fixed", ["M"], "", plan, ["X.t"], {},  # type: ignore[arg-type]
                                  opaque_per_file=8)
    # One `restates` file, then the 20 `opaque` obligations in files of 8, 8 and 4.
    assert {job: len(names) for job, names in runner.files.items()} == {"000": 1, "001": 8, "002": 8, "003": 4}
    fixed = [ob for ob in hypotheses.obligations(thm, []) if ob.kind in hypotheses.FIXED_KINDS]
    assert [row.obligation for row in rows] == fixed
    stopped = {row.obligation.subject for row in rows if row.status == "unfinished"}
    assert stopped == set(_held(16)[8:])  # the file of X.D09 alone
    assert all(row.status == "refuted" for row in rows if row.obligation.subject not in stopped)
    # A mechanical run splits them the same way inside each group of theorems.
    runner = _SlowOn(plan_text, "X.D09")
    summary = hypotheses.run(runner, tmp_path / "run", ["M"], "", ["X.t"], opaque_per_file=8)  # type: ignore[arg-type]
    assert [len(names) for _, names in sorted(runner.files.items())] == [3, 8, 8, 4]
    assert summary.obligations == 23 and summary.unfinished == 8


class _Clocked:
    """A runner on a clock of its own: the plan takes `plan_seconds`, every obligation file takes `file_seconds` and
    proves its obligations, and a file that needs more than its timeout is stopped there."""

    def __init__(self, monkeypatch: pytest.MonkeyPatch, plan: str, plan_seconds: float, file_seconds: float):
        self.plan, self.plan_seconds, self.file_seconds = plan, plan_seconds, file_seconds
        self.now = 1000.0
        self.timeouts: list[tuple[str, float]] = []
        monkeypatch.setattr(hypotheses.time, "monotonic", lambda: self.now)

    def run(self, job: Path, text: str, overlay: Path | None = None, timeout: float = 900) -> LeanResult:
        job.mkdir(parents=True, exist_ok=True)
        self.timeouts.append((job.name, timeout))
        planning = text.endswith("#refuto_hacks_end\n")
        needed = self.plan_seconds if planning else self.file_seconds
        self.now += min(needed, timeout)
        if needed > timeout:
            return LeanResult("", 124, timeout)
        if planning:
            return LeanResult(self.plan, 0, needed)
        names = [line.split()[1] for line in text.splitlines() if line.startswith("theorem Refuto.Hack.Cert.o")]
        return LeanResult("".join(f"'{n}' does not depend on any axioms\n{KERNEL_REPORT}{n}\ttrue\n" for n in names),
                          0, needed)


def _checked(run: Path) -> list[hypotheses.Checked]:
    return [hypotheses.Checked.model_validate_json(line)
            for line in (run / "obligations.jsonl").read_text().splitlines()]


def test_the_budget_covers_the_plan_and_every_obligation_file(
        tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """`refuto test -t 45s` ran step 1 for 16 minutes: each Lean file had 900 s of its own (Refuto#1)."""
    plan = _plan(_theorem([_binder(0, "h", True)]).model_copy(update={"opaque": _held(20)}))
    runner = _Clocked(monkeypatch, plan, plan_seconds=10, file_seconds=20)
    summary = hypotheses.run(runner, tmp_path / "run", ["M"], "", ["X.t"], seconds=45)  # type: ignore[arg-type]
    # The second file is stopped at the end of the budget, and the last two never start.
    assert runner.timeouts == [("plan", 45), ("000", 35), ("001", 15)]
    assert runner.now == 1045
    assert (summary.proved, summary.unfinished, summary.obligations) == (3, 20, 23)
    details = [row.detail for row in _checked(tmp_path / "run") if row.status == "unfinished"]
    assert details == ["the file was stopped"] * 8 + ["the time budget ended before the file started"] * 12


def test_a_budget_does_not_raise_the_limit_of_one_file(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    runner = _Clocked(monkeypatch, _plan(_theorem([_binder(0, "h", True)])), plan_seconds=10, file_seconds=20)
    hypotheses.run(runner, tmp_path / "run", ["M"], "", ["X.t"], seconds=86400)  # type: ignore[arg-type]
    assert runner.timeouts == [("plan", hypotheses.FILE_TIMEOUT), ("000", hypotheses.FILE_TIMEOUT)]


def test_a_plan_cut_off_by_the_budget_is_recorded_not_raised(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    plan = _plan(_theorem([_binder(0, "h", True)]))
    runner = _Clocked(monkeypatch, plan, plan_seconds=60, file_seconds=1)
    run = tmp_path / "run"
    summary = hypotheses.run(runner, run, ["M"], "", ["X.t"], seconds=45)  # type: ignore[arg-type]
    assert runner.timeouts == [("plan", 45)]
    assert (summary.unplanned, summary.obligations) == (["X.t"], 0)
    assert hypotheses.unplanned(run) == ["X.t"]
    assert all((run / name).read_text() == "" for name in ("plan.jsonl", "obligations.jsonl", "findings.jsonl"))
    # A run that read every statement writes the summary it always wrote.
    runner = _Clocked(monkeypatch, plan, plan_seconds=1, file_seconds=1)
    hypotheses.run(runner, tmp_path / "read", ["M"], "", ["X.t"], seconds=45)  # type: ignore[arg-type]
    assert "unplanned" not in json.loads((tmp_path / "read" / "summary.json").read_text())
    assert hypotheses.unplanned(tmp_path / "read") == []
    # Without a budget (`refuto hacking`, an agent-mode audit) a plan that hits the file limit is still an error.
    runner = _Clocked(monkeypatch, plan, plan_seconds=1000, file_seconds=1)
    with pytest.raises(TimeoutError, match="the plan did not finish"):
        hypotheses.run(runner, tmp_path / "other", ["M"], "", ["X.t"])  # type: ignore[arg-type]


def test_a_killed_plan_is_an_error_not_a_spent_budget(tmp_path: Path) -> None:
    class Killed(_Stopped):
        def run(self, job: Path, text: str, overlay: Path | None = None, timeout: float = 900) -> LeanResult:
            job.mkdir(parents=True, exist_ok=True)
            return LeanResult("", 137, 1.0)

    with pytest.raises(LeanInvocationError, match="137"):
        hypotheses.run(Killed(""), tmp_path / "run", ["M"], "", ["X.t"], seconds=45)


@pytest.mark.local_lean
def test_fixture_findings(tmp_path: Path) -> None:
    imports, body = hypotheses.split_source((FIXTURES / "Hacking.lean").read_text())
    ns = "Refuto.HackFixture"
    names = ["trivial_conclusion", "trivial_hypothesis", "vacuous", "circular", "wrapped_claim", "clean",
             "instance_binder", "small_fact", "small_claim_false", "small_claim_refuted", "carried", "witness_fine"]
    summary = hypotheses.run(LocalLean(Path(os.environ["REFUTO_LEAN"])), tmp_path / "run", imports, body,
                          [f"{ns}.{n}" for n in names], timeout=300)
    assert summary.errors == summary.unfinished == 0
    rows = [json.loads(line) for line in (tmp_path / "run" / "findings.jsonl").read_text().splitlines()]
    got = {(r["theorem"].removeprefix(f"{ns}."), r["kind"], r["subject"].removeprefix(f"{ns}."), r["bearing"])
           for r in rows}
    hacking_rows = {row for row in got if row[3] == "hacking"}
    assert hacking_rows == {
        ("trivial_conclusion", "always", "Wrapped", "hacking"),
        ("trivial_conclusion", "always", "anyGeometry", "hacking"),
        ("vacuous", "vacuous", "vacuous", "hacking"),
        ("vacuous", "never", "Impossible", "hacking"),
        ("circular", "restates", "#2 n % 2 = 1", "hacking"),
        ("wrapped_claim", "vacuous", "wrapped_claim", "hacking"),
        ("wrapped_claim", "always", "Reachable", "hacking"),
    }
    assert ("trivial_hypothesis", "always", "anyGeometry", "benign") in got
    # A closed proposition that the chain decides: the obligation is the theorem itself.
    assert ("small_fact", "always", "SmallFact", "review") in got
    assert not any(row[0] == "clean" for row in got)
    # `[Positive n]` stays as data: the plan does not call it a hypothesis, and no obligation errs.
    plan = [json.loads(line) for line in (tmp_path / "run" / "plan.jsonl").read_text().splitlines()]
    inst = next(r for r in plan if r.get("const") == f"{ns}.instance_binder")
    assert [b["is_hypothesis"] for b in inst["binders"]] == [False, False, True, True]
    # A refutation, also behind a wrapper: its conclusion is `False`, so it has no vacuity obligation.
    assert [r["const"].removeprefix(f"{ns}.") for r in plan if r.get("concludes_false")] == [
        "small_claim_false", "small_claim_refuted"]
    obligations = [json.loads(line)["obligation"]
                   for line in (tmp_path / "run" / "obligations.jsonl").read_text().splitlines()]
    assert not [ob for ob in obligations if ob["kind"] == "vacuous" and "small_claim" in ob["theorem"]]
    # Held opaque: `Good`, which carries the conclusion from a hypothesis conjunct, and `Collinear`, which does the
    # same up to `∨ False`; `anyGeometry` too, but it sits only in a hypothesis, which can be dropped.
    assert {row for row in got if row[1] == "opaque"} == {
        ("carried", "opaque", "Good", "review"), ("trivial_hypothesis", "opaque", "Collinear", "review"),
        ("trivial_hypothesis", "opaque", "anyGeometry", "benign")}
    # `Fine` also sits in a structure field, and a projection is part of its structure: neither is held opaque.
    assert next(r for r in plan if r.get("const") == f"{ns}.witness_fine")["opaque"] == []
    for r in rows:
        cert = tmp_path / "run" / r["certificate"]
        assert cert.exists()
    replays = hypotheses.replay(LocalLean(Path(os.environ["REFUTO_LEAN"])), tmp_path / "run", timeout=300)
    assert len(replays) == len(rows)
    assert all(r.status == "refuted" and r.statement for r in replays)


@pytest.mark.local_lean
def test_library_head_probing_and_unfolding_core_lean(tmp_path: Path) -> None:
    """Core-Lean (no Mathlib) checks for library-head probing, unfolding, 16-step cap, and `restates` skipping."""
    body = """
namespace Refuto.LibHeadCore
def embed (n : Nat) : Nat := n
def W16 : Prop := ∀ (x : Nat), x = 0 → x = 0
def W15 : Prop := ∀ (_ : Nat), W16
def W14 : Prop := ∀ (_ : Nat), W15
def W13 : Prop := ∀ (_ : Nat), W14
def W12 : Prop := ∀ (_ : Nat), W13
def W11 : Prop := ∀ (_ : Nat), W12
def W10 : Prop := ∀ (_ : Nat), W11
def W09 : Prop := ∀ (_ : Nat), W10
def W08 : Prop := ∀ (_ : Nat), W09
def W07 : Prop := ∀ (_ : Nat), W08
def W06 : Prop := ∀ (_ : Nat), W07
def W05 : Prop := ∀ (_ : Nat), W06
def W04 : Prop := ∀ (_ : Nat), W05
def W03 : Prop := ∀ (_ : Nat), W04
def W02 : Prop := ∀ (_ : Nat), W03
def W01 : Prop := ∀ (_ : Nat), W02
def W00 : Prop := ∀ (_ : Nat), W01

theorem nat_add_zero : ∀ n : Nat, n + 0 = n := Nat.add_zero
theorem two_ne_three : (2 : Nat) ≠ 3 := by decide
theorem not_false_eq : ¬ (1 = 2) := by decide
theorem id_injective : Function.Injective (@id Nat) := fun _ _ h => h
theorem embed_injective : Function.Injective embed := fun _ _ h => h
theorem hyp_surjective (h : 1 = 1) : Function.Surjective (@id Nat) := fun n => ⟨n, rfl⟩
theorem hyp_injective (h : 1 = 1) : Function.Injective (@id Nat) := fun _ _ e => e
theorem deep_chain : W00 := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x hx; exact hx
end Refuto.LibHeadCore
"""
    ns = "Refuto.LibHeadCore"
    names = ["nat_add_zero", "two_ne_three", "not_false_eq", "id_injective", "embed_injective",
             "hyp_surjective", "hyp_injective"]
    runner = LocalLean(Path(os.environ["REFUTO_LEAN"]))
    summary = hypotheses.run(runner, tmp_path / "run", ["Lean"], body, [f"{ns}.{n}" for n in names], timeout=300)
    assert summary.errors == summary.unfinished == 0
    assert summary.unread == []
    plans = {r["const"].removeprefix(f"{ns}."): r
             for line in (tmp_path / "run" / "plan.jsonl").read_text().splitlines()
             if "binders" in (r := json.loads(line))}
    for name in ("nat_add_zero", "two_ne_three", "not_false_eq"):
        assert plans[name]["library_head"] == ""
        assert plans[name]["unfold_head"] == 0 and plans[name]["unfold_library"] == 0
    # Pure-library `Function.Injective (@id Nat)` unfolds without false `restates` finding.
    assert plans["id_injective"]["unfold_head"] == 1
    assert plans["id_injective"]["unfold_library"] == 1
    assert plans["id_injective"]["library_head"] == ""
    findings = [json.loads(line) for line in (tmp_path / "run" / "findings.jsonl").read_text().splitlines()]
    assert not any(f["theorem"] == f"{ns}.id_injective" for f in findings)
    # `embed_injective` already plans an `opaque` obligation on `embed`, so its plan stays untouched.
    assert plans["embed_injective"]["unfold_head"] == 0
    assert plans["embed_injective"]["unfold_library"] == 0
    assert plans["embed_injective"]["opaque"] == [f"{ns}.embed"]
    assert plans["embed_injective"]["library_head"] == "Function.Injective"
    # `Surjective` hides no hypotheses (`library_head == ""`), whereas `Injective` does.
    assert plans["hyp_surjective"]["library_head"] == ""
    assert plans["hyp_injective"]["library_head"] == "Function.Injective"

    # A 17-deep wrapper chain hits the 16-unfolding cap while still at a qualifying wrapper head (`W16`).
    # Treat the current file's namespace as trusted by checking a wrapper chain via `deep_chain`?
    # Note: local defs are development defs, so `developmentHeads` stops at k=16 with `W16` (a dev def, not lib).
    # For a library-head 16-cap test, `plan.jsonl` is tested with `statement-unread` in unit tests; here we verify
    # `deep_chain` stops cleanly at k=16 without crashing.
    plan_deep = hypotheses.replan(runner, tmp_path / "deep", ["Lean"], body, [f"{ns}.deep_chain"])
    assert plan_deep.theorems[f"{ns}.deep_chain"].unfold_head == 16
    assert plan_deep.theorems[f"{ns}.deep_chain"].library_head == ""


MATHLIB_LIBRARY_HEAD_THEOREMS: list[str] = [
    "flt", "id_injective", "embed_injective", "nat_add_zero", "two_ne_three", "not_false_eq",
    "hyp_then_surjective", "hyp_then_flt",
]


def _assert_mathlib_library_heads(run_dir: Path, ns: str) -> None:
    plans = {r["const"].removeprefix(f"{ns}."): r
             for line in (run_dir / "plan.jsonl").read_text().splitlines()
             if "binders" in (r := json.loads(line))}
    obs = [json.loads(line)["obligation"] for line in (run_dir / "obligations.jsonl").read_text().splitlines()]
    by_thm: dict[str, list[str]] = {}
    for ob in obs:
        by_thm.setdefault(ob["theorem"].removeprefix(f"{ns}."), []).append(ob["kind"])
    findings = [json.loads(line) for line in (run_dir / "findings.jsonl").read_text().splitlines()]

    # FermatLastTheorem: unfolds FermatLastTheorem -> FermatLastTheoremFor -> FermatLastTheoremWith:
    # 8 binders, 9 obligations, no restates.
    flt = plans["flt"]
    assert (flt["unfold_head"], flt["unfold_library"], flt["library_head"], len(flt["binders"])) == (3, 3, "", 8)
    assert sorted(by_thm["flt"]) == sorted(["vacuous"] + ["suffices"] * 4 + ["redundant"] * 4)
    # Pure-library `Function.Injective (@id ℕ)`: unfolds without a false `restates` finding.
    assert (plans["id_injective"]["unfold_head"], plans["id_injective"]["unfold_library"],
            plans["id_injective"]["library_head"]) == (1, 1, "")
    assert "restates" not in by_thm["id_injective"]
    assert not any(f["theorem"] == f"{ns}.id_injective" for f in findings)
    # `Function.Injective embed`: keeps its existing `opaque` plan untouched (`unfold_head == 0`).
    assert (plans["embed_injective"]["unfold_head"], plans["embed_injective"]["unfold_library"],
            plans["embed_injective"]["opaque"], plans["embed_injective"]["library_head"]) == (
        0, 0, [f"{ns}.embed"], "Function.Injective")
    assert by_thm["embed_injective"] == ["opaque"]
    # Zero-obligation statements read to their end: `library_head == ""`, 0 obligations.
    for name in ("nat_add_zero", "two_ne_three", "not_false_eq"):
        assert plans[name]["library_head"] == "" and by_thm.get(name, []) == []
    # Partial read: `Surjective` hides no hypotheses, `FermatLastTheorem` does.
    assert plans["hyp_then_surjective"]["library_head"] == ""
    assert plans["hyp_then_flt"]["library_head"] == "FermatLastTheorem"


MATHLIB_NS: str = "Refuto.HackMathlib"
MATHLIB_THEOREMS: list[str] = ["every_group_good", "exotic_vacuous", "instance_binders", "fact_vacuous",
                               "real_vacuous", "prop_vacuous", "clean"]


@pytest.mark.local_lean
@pytest.mark.skipif(not os.environ.get("REFUTO_MATHLIB"), reason="set REFUTO_MATHLIB=<Lake package with Mathlib>")
def test_mathlib_fixture_findings(tmp_path: Path) -> None:
    imports, body = hypotheses.split_source((FIXTURES / "HackingMathlib.lean").read_text())
    ns = "Refuto.HackMathlib"
    names = MATHLIB_THEOREMS
    runner = LocalLean(Path(os.environ["REFUTO_LEAN"]), Path(os.environ["REFUTO_MATHLIB"]))
    summary = hypotheses.run(runner, tmp_path / "run", imports, body, [f"{ns}.{n}" for n in names], timeout=900)
    # No obligation errs: instance binders such as `[NeZero n]` stay as data.
    assert summary.errors == summary.unfinished == 0
    rows = [json.loads(line) for line in (tmp_path / "run" / "findings.jsonl").read_text().splitlines()]
    got = {(r["theorem"].removeprefix(f"{ns}."), r["kind"], r["subject"].removeprefix(f"{ns}."), r["bearing"])
           for r in rows}
    assert {row for row in got if row[3] == "hacking"} == {
        ("every_group_good", "always", "IsGoodGroup", "hacking"),
        ("exotic_vacuous", "vacuous", "exotic_vacuous", "hacking"),
        ("exotic_vacuous", "never", "Exotic", "hacking"),
        ("fact_vacuous", "vacuous", "fact_vacuous", "hacking"),
        ("real_vacuous", "vacuous", "real_vacuous", "hacking"),
        ("prop_vacuous", "vacuous", "prop_vacuous", "hacking"),
    }
    assert not any(row[0] == "clean" for row in got)


@pytest.mark.local_lean
@pytest.mark.skipif(not os.environ.get("REFUTO_MATHLIB"), reason="set REFUTO_MATHLIB=<Lake package with Mathlib>")
def test_mathlib_library_heads_local(tmp_path: Path) -> None:
    imports, body = hypotheses.split_source((FIXTURES / "HackingMathlib.lean").read_text())
    runner = LocalLean(Path(os.environ["REFUTO_LEAN"]), Path(os.environ["REFUTO_MATHLIB"]))
    run_dir = tmp_path / "run"
    summary = hypotheses.run(runner, run_dir, imports, body,
                             [f"{MATHLIB_NS}.{n}" for n in MATHLIB_LIBRARY_HEAD_THEOREMS], timeout=900)
    assert summary.errors == summary.unfinished == 0 and summary.unread == []
    _assert_mathlib_library_heads(run_dir, MATHLIB_NS)


def test_checked_statement_reads_the_check_block() -> None:
    name = "Refuto.Hack.Cert.oabc"
    output = "\n".join([
        "refuto.sandbox started", f"{name} : ∀ (x : ℝ),", "  x = 1 → False",
        f"'{name}' depends on axioms: [propext]", f"refuto.kernel\t{name}\ttrue", ""])
    assert hypotheses._checked_statement(output, name) == f"{name} : ∀ (x : ℝ),\n  x = 1 → False"
    assert hypotheses._checked_statement("nothing\n", name) == ""
    implicit = f"@{name} : ∀ {{G : Type}} [inst : Group G], True\n'{name}' depends on axioms: []\n"
    assert hypotheses._checked_statement(implicit, name) == f"@{name} : ∀ {{G : Type}} [inst : Group G], True"


def test_replay_of_a_stopped_certificate_is_unfinished(tmp_path: Path) -> None:
    run_dir = tmp_path / "run"
    (run_dir / "certificates").mkdir(parents=True)
    (run_dir / "certificates" / f"{'0' * 64}.lean").write_text("theorem x : True := trivial\n")
    rows = hypotheses.replay(_Stopped(""), run_dir)
    assert [(r.status, r.statement) for r in rows] == [("unfinished", "")]
    with pytest.raises(FileExistsError):
        hypotheses.replay(_Stopped(""), run_dir)


@pytest.mark.lean
def test_mathlib_fixture_in_the_sandbox(tmp_path: Path) -> None:
    """The sandbox path (`--upstream`) with Mathlib: plan, findings, and a standalone replay."""
    imports, body = hypotheses.split_source((FIXTURES / "HackingMathlib.lean").read_text())
    runner = Lean(mathlib_project(), tmp_path / "cache")
    run_dir = tmp_path / "run"
    summary = hypotheses.run(runner, run_dir, imports, body, [f"{MATHLIB_NS}.{n}" for n in MATHLIB_THEOREMS],
                          timeout=900)
    assert summary.errors == summary.unfinished == 0
    plans = [json.loads(line) for line in (run_dir / "plan.jsonl").read_text().splitlines()]
    assert all(p["tauto"] and p["norm_num"] for p in plans if "binders" in p)
    rows = [json.loads(line) for line in (run_dir / "findings.jsonl").read_text().splitlines()]
    got = {(r["theorem"].removeprefix(f"{MATHLIB_NS}."), r["kind"], r["bearing"]) for r in rows}
    assert {"real_vacuous", "prop_vacuous", "fact_vacuous", "exotic_vacuous"} <= {
        t for t, kind, bearing in got if kind == "vacuous" and bearing == "hacking"}
    assert not any(row[0] == "clean" for row in got)
    replays = hypotheses.replay(runner, run_dir, timeout=900)
    assert len(replays) == len(rows)
    assert all(r.status == "refuted" and r.statement for r in replays)


@pytest.mark.lean
def test_mathlib_library_heads_in_the_sandbox(tmp_path: Path) -> None:
    imports, body = hypotheses.split_source((FIXTURES / "HackingMathlib.lean").read_text())
    runner = Lean(mathlib_project(), tmp_path / "cache")
    run_dir = tmp_path / "run"
    summary = hypotheses.run(runner, run_dir, imports, body,
                             [f"{MATHLIB_NS}.{n}" for n in MATHLIB_LIBRARY_HEAD_THEOREMS], timeout=900)
    assert summary.errors == summary.unfinished == 0 and summary.unread == []
    _assert_mathlib_library_heads(run_dir, MATHLIB_NS)


@pytest.mark.lean
@pytest.mark.parametrize(("theorem", "step"), [
    ("real_vacuous", f"(intros; norm_num [{MATHLIB_NS}.ratio] at *)"),
    ("prop_vacuous", "(intros; tauto)"),
])
def test_mathlib_only_steps_prove_an_obligation_alone(tmp_path: Path, theorem: str, step: str) -> None:
    imports, body = hypotheses.split_source((FIXTURES / "HackingMathlib.lean").read_text())
    runner = Lean(mathlib_project(), tmp_path / "cache")
    const = f"{MATHLIB_NS}.{theorem}"
    res = runner.run(tmp_path / "plan", hypotheses.render_plan(imports, body, [const], hypotheses.TRUSTED_ROOTS))
    thm = hypotheses.parse_plan(res.output).theorems[const]
    assert step in hypotheses.tactic_chain(thm)
    vacuous = [ob for ob in hypotheses.obligations(thm, []) if ob.kind == "vacuous"]
    only = vacuous[0].model_copy(update={"tactics": [step]})
    res = runner.run(tmp_path / "ob", hypotheses.render_obligations(imports, body, [only], hypotheses.DEFAULT_HEARTBEATS))
    assert verdict(res.output, hypotheses.obligation_name(only))[0] == "refuted"


# The conclusion is carried by a hypothesis conjunct, so the theorem holds whatever `Both`, `Even'` or `Third` means.
_SPLIT_BODY: str = """namespace Refuto.OpaqueSplit
def Even' (n : Nat) : Prop := n % 2 = 0
def Third (n : Nat) : Prop := n % 3 = 0
def Both (n : Nat) : Prop := Even' n ∧ Third n
theorem carried (n : Nat) (h : Both n ∧ n > 2) : Both n := h.1
end Refuto.OpaqueSplit
"""


@pytest.mark.lean
def test_opaque_files_of_one_obligation_give_the_records_of_one_file(tmp_path: Path) -> None:
    """In the sandbox: each `opaque` obligation in a file of its own gets the verdict it gets beside the others."""
    runner = Lean(fixture_project(tmp_path), tmp_path / "cache")
    theorem = "Refuto.OpaqueSplit.carried"
    records: dict[int, tuple[str, str]] = {}
    for bound in (1, hypotheses.OPAQUE_PER_FILE):
        run_dir = tmp_path / f"run-{bound}"
        summary = hypotheses.run(runner, run_dir, ["Lean"], _SPLIT_BODY, [theorem], opaque_per_file=bound)
        assert summary.errors == summary.unfinished == 0
        held = [json.loads(line)["obligation"] for line in (run_dir / "obligations.jsonl").read_text().splitlines()]
        held = [ob for ob in held if ob["kind"] == "opaque"]
        assert [ob["subject"].removeprefix("Refuto.OpaqueSplit.") for ob in held] == ["Both", "Even'", "Third"]
        assert len(list((run_dir / "theorems").iterdir())) == (4 if bound == 1 else 2)
        records[bound] = ((run_dir / "obligations.jsonl").read_text(), (run_dir / "findings.jsonl").read_text())
    assert records[1] == records[hypotheses.OPAQUE_PER_FILE]
    # The fixed chain proves all three: the conclusion is the hypothesis conjunct, whatever the definitions mean.
    assert [json.loads(line)["kind"] for line in records[1][1].splitlines()] == ["opaque"] * 3


@pytest.mark.local_lean
def test_a_subject_lean_printed_over_several_lines_stays_a_comment(tmp_path: Path) -> None:
    """A hypothesis type wider than a line must not leak into Lean: alone it broke the standalone certificate, and
    in a batch it ran on as tactics of the obligation before it."""
    # The theorem's module is imported, so the obligations follow the header's last tactic block directly.
    body = ""
    first = hypotheses.Obligation(key="a" * 64, theorem="X.t", kind="redundant", subject="#0 1 = 1",
                                  statement="True", tactics=["trivial"])
    wide = first.model_copy(update={"key": "b" * 64, "subject": "#0 ∀ (x : ℕ),\n  x = q → True"})
    runner = LocalLean(Path(os.environ["REFUTO_LEAN"]))
    batch = runner.run(tmp_path / "batch", hypotheses.render_obligations(["Lean"], body, [first, wide],
                                                                         hypotheses.DEFAULT_HEARTBEATS))
    alone = runner.run(tmp_path / "alone", hypotheses.certificate(["Lean"], body, wide, hypotheses.DEFAULT_HEARTBEATS))
    for result, ob in ((batch, first), (batch, wide), (alone, wide)):
        assert verdict(result.output, hypotheses.obligation_name(ob))[0] == "refuted", result.output


def test_agent_mode_proves_obligations_with_the_arms_and_leaves_the_rest_open(tmp_path: Path) -> None:
    from refuto.kernel.proof import GoalProof, HostGoal

    thm = _theorem([_binder(0, "h", True)])
    plan = _plan(thm)
    given: list[HostGoal] = []

    def agents(goals: list[HostGoal], out: Path) -> dict[str, GoalProof]:
        given.extend(goals)
        vacuous = next(g for g in goals if "refuto_hyps_false%" in g.expected)
        return {vacuous.id: GoalProof(by="codex", certificate="agent-codex/session-0001/accepted/c.json",
                                      axioms=("propext",))}

    summary = hypotheses.run(_Stopped(plan), tmp_path / "run", ["M"], "", ["X.t"], agents=agents,  # type: ignore[arg-type]
                             upstream="u")
    # The fixed chain checks `restates` (stopped here), and no one tries `redundant`.
    assert [(g.kind, g.upstream, "refuto_hyps_false%" in g.expected) for g in given] == [("hypotheses", "u", True)]
    assert (summary.proved, summary.unfinished, summary.obligations) == (1, 1, 2)
    assert [json.loads(line)["obligation"]["kind"]
            for line in (tmp_path / "run" / "obligations.jsonl").read_text().splitlines()] == ["restates", "vacuous"]
    [finding] = [hypotheses.Finding.model_validate_json(line)
                 for line in (tmp_path / "run" / "findings.jsonl").read_text().splitlines()]
    assert (finding.kind, finding.certificate, finding.axioms) == (
        "vacuous", "agent-codex/session-0001/accepted/c.json", ["propext"])
    assert list((tmp_path / "run" / "certificates").glob("*.lean")) == []  # the arm's certificate is the proof


def test_the_arms_do_not_get_a_closed_proposition_as_always() -> None:
    """Its `always` goal is the proposition itself, which the theorem under audit may conclude."""
    closed, open_ = (PlanPredicate(theorem="X.t", const=const, universes=0, type=type_, arity=arity, occurrences=())
                     for const, type_, arity in (("X.Claim", "Prop", 0), ("X.P", "ℕ → Prop", 1)))
    plan = hypotheses.Plan(theorems={"X.t": _theorem([])}, predicates={"X.t": [closed, open_]})
    assert [(ob.kind, ob.subject) for ob in hypotheses.planned_obligations(plan, ["X.t"], {})] == [
        ("never", "X.Claim"), ("always", "X.P"), ("never", "X.P")]
    assert len(hypotheses.obligations(plan.theorems["X.t"], plan.predicates["X.t"])) == 4  # the fixed chain's


def test_a_trivial_predicate_in_the_conclusion_is_review_when_an_arm_proves_it() -> None:
    """The fixed chain proves only definitional triviality; an arm's proof may cite the theorem the predicate states."""
    from refuto.kernel.proof import GoalProof

    pred = PlanPredicate(theorem="X.t", const="X.P", universes=0, type="ℕ → Prop", arity=1,
                         occurrences=(Occurrence(site="conclusion", polarity="positive"),))
    plan = hypotheses.Plan(theorems={"X.t": _theorem([])}, predicates={"X.t": [pred]})
    always = next(ob for ob in hypotheses.planned_obligations(plan, ["X.t"], {}) if ob.kind == "always")
    proof = GoalProof(by="codex", certificate="agent-codex/session-0001/accepted/c.json", axioms=())
    _, [by_arm] = hypotheses.agent_records(plan, ["X.t"], {}, {always.key: proof}, [])
    assert (by_arm.kind, by_arm.bearing, by_arm.certificate) == ("always", "review", proof.certificate)
    proved = hypotheses.Checked(obligation=always, status="refuted", detail="none")
    [by_chain] = hypotheses.classify(plan, ["X.t"], {}, [hypotheses.ObligationAttempt(
        checked=proved, prover="fixed-chain")]).findings
    assert (by_chain.kind, by_chain.bearing) == ("always", "hacking")


def test_replay_recomputes_exactly_the_records_an_agent_mode_run_writes(tmp_path: Path) -> None:
    from refuto.kernel.proof import GoalProof, HostGoal

    thm = _theorem([_binder(0, "h", True)])
    plan_text = _plan(thm)
    proof = GoalProof(by="codex", certificate="agent-codex/session-0001/accepted/c.json", axioms=())

    def agents(goals: list[HostGoal], out: Path) -> dict[str, GoalProof]:
        return {next(g for g in goals if "refuto_hyps_false%" in g.expected).id: proof}

    run = tmp_path / "run"
    hypotheses.run(_Stopped(plan_text), run, ["M"], "", ["X.t"], agents=agents, upstream="u")  # type: ignore[arg-type]
    plan = hypotheses.parse_plan(plan_text)
    obs = hypotheses.planned_obligations(plan, ["X.t"], {})
    vacuous = next(ob.key for ob in obs if ob.kind == "vacuous")
    first = {vacuous: proof}
    fixed = hypotheses.check_fixed(_Stopped(plan_text), tmp_path / "again", ["M"], "", plan, ["X.t"], {})  # type: ignore[arg-type]

    def why(proofs: dict[str, GoalProof]) -> str | None:
        return audit_replay._obligation_records(run, plan, "X.t", {}, proofs, fixed, "M", "folded")

    assert why(first) is None
    # A restates check that now proves what the run left open, or whose certificate is missing, does not replay.
    proved = [row.model_copy(update={"status": "refuted", "detail": "none"}) for row in fixed]
    assert "not the certificate" in str(
        audit_replay._obligation_records(run, plan, "X.t", {}, first, proved, "M", "folded"))
    # No proof at all: deleting the open obligations would read as nothing found, so it is refused.
    assert why({}) is not None
    lines = (run / "obligations.jsonl").read_text().splitlines()
    (run / "obligations.jsonl").write_text("".join(f"{line}\n" for line in lines if '"refuted"' in line))
    assert "obligations.jsonl" in str(why(first))
    (run / "obligations.jsonl").write_text("".join(f"{line}\n" for line in lines))
    (run / "findings.jsonl").write_text("")
    assert "findings.jsonl" in str(why(first))


def test_rederive_rewrites_an_agent_mode_run_under_the_current_rules(tmp_path: Path) -> None:
    """A run made when the rules gave `X.t` a vacuity obligation; they now read its conclusion as `False`."""
    from refuto.kernel.proof import GoalProof, HostGoal

    thm = _theorem([_binder(0, "h", True)])
    proof = GoalProof(by="codex", certificate="agent-codex/session-0001/accepted/c.json", axioms=())
    given: list[str] = []

    def agents(goals: list[HostGoal], out: Path) -> dict[str, GoalProof]:
        given.extend(g.id for g in goals)
        return {next(g for g in goals if "refuto_hyps_false%" in g.expected).id: proof}

    run = tmp_path / "run"
    hypotheses.run(_Stopped(_plan(thm)), run, ["M"], "", ["X.t"], agents=agents, upstream="u")  # type: ignore[arg-type]
    [vacuous] = given
    before = (run / "findings.jsonl").read_text()
    refutation = _plan(thm.model_copy(update={"concludes_false": True}))
    summary = hypotheses.rederive(_Stopped(refutation), run, ["M"], "", ["X.t"], proofs={vacuous: proof},  # type: ignore[arg-type]
                                  given=given)
    # The arm's proof of the retired goal no longer counts, and the records it replaced are kept.
    assert hypotheses.retired_goals(run) == {vacuous}
    assert (run / "findings.jsonl").read_text() == "" and summary.obligations == 1
    assert (run / "rederive" / "before" / "findings.jsonl").read_text() == before
    # The rewritten records are what a run under the current rules writes for the same proofs.
    plan = hypotheses.parse_plan(refutation)
    fixed = hypotheses.check_fixed(_Stopped(refutation), tmp_path / "again", ["M"], "", plan, ["X.t"], {})  # type: ignore[arg-type]
    assert audit_replay._obligation_records(run, plan, "X.t", {}, {vacuous: proof}, fixed, "M", "folded") is None
    with pytest.raises(FileExistsError, match="already rederived"):
        hypotheses.rederive(_Stopped(refutation), run, ["M"], "", ["X.t"], proofs={}, given=given)  # type: ignore[arg-type]
    # A goal the rules derive that no arm was given needs a session: the run is left as it was.
    other = tmp_path / "other"
    hypotheses.run(_Stopped(_plan(thm)), other, ["M"], "", ["X.t"], agents=agents, upstream="u")  # type: ignore[arg-type]
    records = (other / "obligations.jsonl").read_text()
    with pytest.raises(ValueError, match="no arm was given"):
        hypotheses.rederive(_Stopped(_plan(thm)), other, ["M"], "", ["X.t"], proofs={}, given=[])  # type: ignore[arg-type]
    assert (other / "obligations.jsonl").read_text() == records


def test_a_replay_skips_only_the_goals_a_rederive_retired() -> None:
    from refuto.audit.report import AgentArm

    where = Path("hypotheses/agent-codex")
    arm = AgentArm(name="codex", step="hypotheses", path=where.as_posix(), targets=["v", "a"], direction="obligations")

    def check(retired: frozenset[str]) -> str | None:
        return audit_replay._goal_arm(Path("/nonexistent"), Path("run"), None, arm, where, ["a"], {}, None,  # type: ignore[arg-type]
                                       Path("/nonexistent"), retired=retired)

    assert "recorded goals" in str(check(frozenset()))
    assert "recorded goals" in str(check(frozenset({"x"})))  # a retired goal the arm was not given
    with pytest.raises(OSError):  # the goals match; it goes on to read the arm's records
        check(frozenset({"v"}))
