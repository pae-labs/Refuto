"""Files of a job directory that untrusted code could write to."""
import os
from pathlib import Path

import pytest

from refuto.kernel.job_files import NotARegularFile, read_job_file, write_job_file


def test_a_read_is_bounded_and_takes_only_regular_files(tmp_path: Path) -> None:
    path = tmp_path / "proof.json"
    assert read_job_file(path, 4) is None
    path.write_bytes(b"1234")
    assert read_job_file(path, 4) == b"1234"
    path.write_bytes(b"123456789")
    assert read_job_file(path, 4) == b"12345"  # one byte over the limit tells that it is too large
    link, pipe, directory = tmp_path / "link", tmp_path / "pipe", tmp_path / "directory"
    link.symlink_to(path)
    os.mkfifo(pipe)
    directory.mkdir()
    for other in (link, pipe, directory):
        with pytest.raises(NotARegularFile, match="not a regular file"):
            read_job_file(other, 4)


def test_a_write_replaces_a_link_and_not_what_it_names(tmp_path: Path) -> None:
    outside = tmp_path / "outside"
    outside.write_text("untouched")
    for name, target in (("lean.log", outside), ("dangling.log", tmp_path / "missing")):
        path = tmp_path / name
        path.symlink_to(target)
        write_job_file(path, "log")
        assert path.read_text() == "log" and not path.is_symlink()
    assert outside.read_text() == "untouched" and not (tmp_path / "missing").exists()
