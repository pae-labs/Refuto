from pathlib import Path

import pytest
from pydantic import ValidationError

from refuto.search.seen import Seen, SeenRecord, candidate_key


def test_key_depends_on_every_part():
    base = candidate_key("cfg", "A.claim", [("n", "3:ℕ")])
    assert base == candidate_key("cfg", "A.claim", [("n", "3:ℕ")])
    assert base != candidate_key("cfg2", "A.claim", [("n", "3:ℕ")])
    assert base != candidate_key("cfg", "A.other", [("n", "3:ℕ")])
    assert base != candidate_key("cfg", "A.claim", [("n", "4:ℕ")])
    assert candidate_key("c", "A", [("a", "1"), ("b", "2")]) != candidate_key("c", "A", [("b", "2"), ("a", "1")])


def test_table_is_written_as_it_grows_and_refuses_duplicates(tmp_path: Path) -> None:
    path = tmp_path / "seen.jsonl"
    record = SeenRecord(key="k1", target="Claims/small", assignment=[("n", "3:ℕ")], status="not-refuted",
                        detail="closed with sorry", round=0, seconds=1.5)
    s = Seen(path)
    s.add(record)
    assert SeenRecord.model_validate_json(path.read_text(encoding="utf-8")) == record  # flushed at once
    with pytest.raises(KeyError):
        s.add(record.model_copy(update={"status": "refuted"}))
    assert "k1" in s and len(s) == 1
    s.close()


def test_a_table_never_opens_the_file_of_an_earlier_one(tmp_path: Path) -> None:
    path = tmp_path / "seen.jsonl"
    Seen(path).close()
    with pytest.raises(FileExistsError):
        Seen(path)


# A line as the loop wrote it before the records had a model.
LINE = ('{"key": "k1", "target": "Claims/small", "assignment": [["n", "3:ℕ"], ["hn", "⊢"]], '
        '"status": "refuted", "detail": "propext", "round": 2, "seconds": 12.5}')


def test_the_table_keeps_its_shape_on_disk(tmp_path: Path) -> None:
    record = SeenRecord.model_validate_json(LINE)
    assert record.assignment == [("n", "3:ℕ"), ("hn", "⊢")] and record.seconds == 12.5
    path = tmp_path / "seen.jsonl"
    s = Seen(path)
    s.add(record)
    s.close()
    assert path.read_bytes() == (LINE + "\n").encode("utf-8")


def test_a_record_says_whether_decide_proved_the_statement_there(tmp_path: Path) -> None:
    held = LINE.replace('"status": "refuted", "detail": "propext"', '"status": "not-refuted", "detail": "closed with sorry"')
    held = held.removesuffix("}") + ', "held": true}'
    record = SeenRecord.model_validate_json(held)
    assert record.held is True and SeenRecord.model_validate_json(LINE).held is None
    path = tmp_path / "seen.jsonl"
    s = Seen(path)
    s.add(record)
    s.close()
    assert path.read_bytes() == (held + "\n").encode("utf-8")


@pytest.mark.parametrize("line", [
    LINE.replace('"refuted"', '"maybe"'),           # not a verdict
    LINE.replace(', "round": 2', ""),               # a field is missing
    LINE.replace('"round": 2', '"round": 2, "x": 1'),  # a field nobody defined
])
def test_a_line_that_is_not_a_record_is_rejected(line: str) -> None:
    with pytest.raises(ValidationError):
        SeenRecord.model_validate_json(line)
