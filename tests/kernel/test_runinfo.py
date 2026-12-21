import json

import pytest

from refuto.kernel import runinfo


def info(**parameters):
    given = {"cmd": "fuzz", "target_set": "proofnet", "seed": 0, "label": None, "run_dir": None,
             "targets": None, "heartbeats": 50000, **parameters}
    return runinfo.RunInfo(argv=["fuzz", "proofnet"], parameters=given, config="cfg", refuto_commit="abc",
                           dirty=False, started="2026-01-01T00:00:00Z")


def test_run_info_is_written_and_read_back(tmp_path):
    runinfo.write(tmp_path / "run", info(seed=3))
    assert runinfo.load(tmp_path / "run") == info(seed=3)
    on_disk = json.loads((tmp_path / "run" / "run-info.json").read_text())
    assert list(on_disk) == ["argv", "parameters", "config", "refuto_commit", "dirty", "started"]
    assert on_disk["parameters"]["seed"] == 3 and on_disk["refuto_commit"] == "abc"


def test_configuration_leaves_out_what_differs_between_runs():
    a, b = info(seed=0, label="s0", run_dir="/runs/a"), info(seed=1, label="s1", run_dir="/runs/b")
    assert a.configuration() == b.configuration()
    assert a.configuration() != info(heartbeats=200000).configuration()


def test_a_file_without_the_parsed_command_line_is_rejected(tmp_path):
    # The shape before the parameters were recorded; the archived results have it.
    (tmp_path / "run-info.json").write_text(json.dumps({"argv": [], "refuto_commit": "abc", "dirty": False,
                                                        "started": "2026-01-01T00:00:00Z"}))
    with pytest.raises(ValueError) as rejected:
        runinfo.load(tmp_path)
    assert "parameters" in str(rejected.value) and "config" in str(rejected.value)
