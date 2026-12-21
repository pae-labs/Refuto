import json
from datetime import UTC, datetime
from pathlib import Path

from refuto.audit import campaign, coverage
from refuto.release import bindings
from refuto.search import loop
from refuto.search.seen import SeenRecord


def _reference(theorem: str) -> bindings.Reference:
    return bindings.Reference(upstream="u", solution_module="S", theorem=theorem, oracle=Path("R.lean"),
                              manuscript_locator="p. 1", claims=("c",))


def _seen(target: str, assignment: list[tuple[str, str]], number: int) -> str:
    return SeenRecord(key=f"k{number}", target=target, assignment=assignment, status="not-refuted",
                      detail="closed with sorry", round=0, seconds=1.0).model_dump_json()


def _run(directory: Path, name: str, signatures: list[tuple[str, bool]], seen: list[str], cut: str = "") -> None:
    search = directory / name / "search"
    search.mkdir(parents=True)
    (search / "signatures.tsv").write_text("".join(
        f"{target}\tX.{target}\t{'[]' if signed else '-'}\n" for target, signed in signatures))
    (search / "seen.jsonl").write_text("".join(f"{line}\n" for line in seen) + cut)


def test_coverage_tells_searches_from_single_checks(tmp_path: Path) -> None:
    references = [_reference(name) for name in ("A", "B", "C", "D", "E")]
    (tmp_path / "references.json").write_text(bindings.References(references=references).model_dump_json())
    states = ["certified", "stalled", "running", "error", "queued"]
    events = [campaign.Event(reference=r, run=Path("/elsewhere") / f"{n:04d}", time=datetime.now(UTC), state="queued")
              for n, r in enumerate(references, 1)]
    events += [e.model_copy(update={"state": s}) for e, s in zip(events, states) if s != "queued"]
    # The dispatcher may be in the middle of its next line.
    (tmp_path / "progress.jsonl").write_text("".join(e.model_dump_json() + "\n" for e in events) + '{"refer')
    # A: one claim with objects and one closed claim.
    _run(tmp_path, "0001", [("R/open", True), ("R/closed", True)],
         [_seen("R/open", [("n", "3:ℕ"), ("h", "⊢")], 1), _seen("R/closed", [], 2)])
    # B: a closed claim, a claim whose only binder is a hypothesis, and one without a signature.
    _run(tmp_path, "0002", [("R/closed", True), ("R/hyp", True), ("R/broken", False)],
         [_seen("R/closed", [], 3), _seen("R/hyp", [("h", "⊢")], 4)])
    # C: still running; its reading target has not been checked, and the ledger's last line is cut off.
    _run(tmp_path, "0003", [("R/closed", True), ("R/closed.reading", True)], [_seen("R/closed", [], 5)],
         cut='{"key": "k6", "tar')
    # D failed before its signature pass; E has not started.
    report = coverage.report(tmp_path)
    assert report.bindings == 5
    assert report.states == {"certified": 1, "error": 1, "queued": 1, "running": 1, "stalled": 1}
    assert report.coverage == {"search": 1, "single-checks": 1, "incomplete": 3}
    assert report.coverage_by_state["stalled"] == {"search": 0, "single-checks": 1, "incomplete": 0}
    assert report.targets == {"search": 1, "single-check": 4, "no-signature": 1, "unchecked": 1}
    third = report.records[2]
    assert [(t.target, t.reading, t.coverage) for t in third.targets] == [
        ("R/closed", False, "single-check"), ("R/closed.reading", True, "unchecked")]
    assert json.loads(report.model_dump_json())["records"][0]["targets"][0]["with_objects"] == 1
    # Without bounds.json only a single check is complete: the search's random draws exhausted nothing.
    first = report.records[0]
    assert [(t.target, t.complete, t.ended) for t in first.targets] == [("R/open", False, None),
                                                                        ("R/closed", True, None)]


def test_a_target_record_carries_the_bound_the_search_wrote(tmp_path: Path) -> None:
    _run(tmp_path, "run", [("R/open", True)], [_seen("R/open", [("n", f"{i}:ℕ")], i) for i in range(3)])
    bound = loop.TargetBound(target="R/open", ended="exhausted", candidates=3, checked_through=2, complete=True,
                             decided="tactic-chain")
    (tmp_path / "run" / "search" / loop.BOUNDS).write_text(loop.Bounds(targets=[bound]).model_dump_json())
    [record] = coverage.target_records(tmp_path / "run" / "search")
    assert (record.coverage, record.complete, record.ended, record.checked_through, record.decided) == (
        "search", True, "exhausted", 2, "tactic-chain")
