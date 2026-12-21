import asyncio
from io import StringIO
from pathlib import Path
from typing import TextIO

import pytest

from refuto.audit import campaign
from refuto.release import bindings, published
from refuto.search.loop import Summary


def test_campaign_runs_the_archived_reference_after_original_is_edited(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    reference = bindings.Reference(upstream="example", solution_module="Solution.A",
                                   theorem="Main", oracle=Path("Reading.lean"))
    declaration = published.Declaration(upstream="example", solution_module="Solution.A", theorem="Main",
                                       challenge_modules=("Challenge.A",), comparator_configs=("a.json",))
    inventory = published.Inventory(release_commits={"example": "pin"}, declarations=[declaration])
    original = tmp_path / reference.oracle
    original_bytes = (b"-- fuzz-upstream: example\nimport Challenge.A\nnamespace Reading\n"
                      b"theorem agrees : True := sorry\nend Reading\n")
    original.write_bytes(original_bytes)
    path = tmp_path / "references.json"
    path.write_text(bindings.References(references=[reference]).model_dump_json())
    monkeypatch.setattr(published, "inventory", lambda: inventory)
    monkeypatch.setattr(campaign, "available_cpus", lambda _: [0])
    monkeypatch.setattr(campaign.os, "sched_setaffinity", lambda *_: None)

    async def run_one(log: TextIO, selected: bindings.Reference, run: Path, cpu: int, seconds: int,
                      readings: bool, *, refuto: Path) -> bool:
        assert refuto == tmp_path / "env" / "bin" / "refuto"
        original.write_bytes(original_bytes.replace(b"True", b"False"))
        assert selected.oracle.read_bytes() == original_bytes
        return True

    monkeypatch.setattr(campaign, "run_one", run_one)
    monkeypatch.setattr(campaign, "refuto_script", lambda name: tmp_path / "env" / "bin" / name)
    out = tmp_path / "run"
    assert asyncio.run(campaign.run(path, out, seconds=1, workers=None, subset=True)) == 0
    [saved] = bindings.References.model_validate_json((out / "references.json").read_text()).references
    assert saved.oracle == out / "oracles" / "0001" / "Reading.lean"


def test_campaign_does_not_report_hit_without_the_standalone_certificate(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    reference = bindings.Reference(upstream="example", solution_module="Solution.A",
                                   theorem="Main", oracle=Path("Reading.lean"))
    run = tmp_path / "case"
    search = run / "search"
    search.mkdir(parents=True)
    summary = Summary(target_set="Reading", iterations=1, checked=1, rounds=1, errors=0, unfinished=0,
                      seconds=0.1, targets=1, with_signature=1, found=1, stalled=0)
    (search / "summary.json").write_text(summary.model_dump_json())
    (search / "findings.tsv").write_text("Reading/agrees\tkey\t0.1\t1\tfirst\t[]\n")
    (search / "recheck.tsv").write_text("key\trefuted\tno axioms\n")

    class Worker:
        async def wait(self) -> int:
            return 0

    async def create_subprocess(*args: object, **kwargs: object) -> Worker:
        return Worker()

    monkeypatch.setattr(campaign.asyncio, "create_subprocess_exec", create_subprocess)
    log = StringIO()
    assert not asyncio.run(campaign.run_one(log, reference, run, cpu=0, seconds=1, refuto=Path("refuto")))
    assert [campaign.Event.model_validate_json(line).state for line in log.getvalue().splitlines()] == [
        "running", "error",
    ]


def test_campaign_workers_run_the_console_script_of_the_running_environment(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    bin_dir = tmp_path / "env" / "bin"
    bin_dir.mkdir(parents=True)
    (bin_dir / "refuto").write_text("#!/bin/sh\n")
    monkeypatch.setattr(campaign.sys, "executable", str(bin_dir / "python"))
    script = campaign.refuto_script()
    assert script == bin_dir / "refuto"
    (bin_dir / "custom-cli").touch()
    assert campaign.refuto_script("custom-cli") == bin_dir / "custom-cli"

    reference = bindings.Reference(upstream="example", solution_module="Solution.A", theorem="Main",
                                   oracle=Path("Reading.lean"), claims=("agrees",))
    calls: list[tuple[tuple[object, ...], dict[str, object]]] = []

    class Worker:
        async def wait(self) -> int:
            return 1

    async def create_subprocess(*args: object, **kwargs: object) -> Worker:
        calls.append((args, kwargs))
        return Worker()

    monkeypatch.setattr(campaign.asyncio, "create_subprocess_exec", create_subprocess)
    run = tmp_path / "case"
    asyncio.run(campaign.run_one(StringIO(), reference, run, cpu=3, seconds=60, readings=True, refuto=script))
    [(args, kwargs)] = calls
    assert args == ("taskset", "--cpu-list", "3", str(script), "research", "Reading.lean",
                    "--solution", "Solution.A", "--theorem", "Main", "--run-dir", str(run), "-t", "60s",
                    "--claim=agrees", "--readings")
    env = kwargs["env"]
    assert isinstance(env, dict) and env["REFUTO_STAGE0_RUNTIME"] == "bwrap"


def test_campaign_refuses_to_start_without_the_console_script(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setattr(campaign.sys, "executable", str(tmp_path / "bin" / "python"))

    def unreachable() -> published.Inventory:
        raise AssertionError("the campaign read the inventory before it checked for the console script")

    monkeypatch.setattr(published, "inventory", unreachable)
    out = tmp_path / "run"
    with pytest.raises(campaign.ConsoleScriptMissing, match="uv sync"):
        asyncio.run(campaign.run(tmp_path / "references.json", out, seconds=1, workers=None, subset=True))
    assert not out.exists()


def test_scheduler_runs_every_case_after_a_failure(tmp_path: Path) -> None:
    def queued(log: TextIO, case: int, destination: Path) -> None:
        print("queued", case, destination.name, file=log)

    started: list[tuple[int, str, int]] = []

    async def one(log: TextIO, case: int, destination: Path, cpu: int) -> bool:
        started.append((case, destination.name, cpu))
        await asyncio.sleep(0)
        return case != 1

    status = asyncio.run(campaign._schedule([1, 2, 3], tmp_path, [7, 9], one, queued=queued))
    assert status == 1
    assert started == [(1, "0001", 7), (2, "0002", 9), (3, "0003", 7)]
    assert (tmp_path / "progress.jsonl").read_text().splitlines() == [
        "queued 1 0001", "queued 2 0002", "queued 3 0003"]


def _summary(**counts: int) -> Summary:
    base = {"iterations": 3, "checked": 3, "rounds": 1, "errors": 0, "unfinished": 0, "targets": 2,
            "with_signature": 2, "found": 0, "stalled": 0, "exhausted": 0}
    return Summary(target_set="T", seconds=1.0, **(base | counts))


def test_the_end_state_says_whether_the_search_was_exhausted() -> None:
    assert campaign.end_state(_summary(exhausted=2)) == "exhausted"
    assert campaign.end_state(_summary(exhausted=1)) == "budget"  # one target was cut off
    assert campaign.end_state(_summary(stalled=2)) == "stalled"  # a run older than the bounds
    assert campaign.end_state(_summary(exhausted=2, found=1)) == "certified"
    assert campaign.end_state(_summary(exhausted=2, errors=1)) == "partial"
