from __future__ import annotations

import subprocess
import threading
from pathlib import Path

import pytest

from refuto.kernel import lean as lean_module
from refuto.kernel.lean import Lean, LeanInvocationError
from refuto.kernel.project import Project


def test_unbounded_lean_invocation_can_be_cancelled(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> None:
    cancel = threading.Event()
    killed: list[tuple[int, int]] = []
    popen_options: dict[str, object] = {}

    class Child:
        pid = 12345
        returncode = 137

        def __init__(self) -> None:
            self.calls = 0

        def __enter__(self) -> "Child":
            return self

        def __exit__(self, *args: object) -> None:
            pass

        def communicate(self, timeout: float | None = None) -> tuple[str, str]:
            self.calls += 1
            if self.calls == 1:
                cancel.set()
                raise subprocess.TimeoutExpired("lean", timeout)
            return "", ""

    def popen(command: list[str], **kwargs: object) -> Child:
        popen_options.update(kwargs)
        return Child()

    monkeypatch.setattr(lean_module.subprocess, "Popen", popen)
    monkeypatch.setattr(lean_module.os, "killpg", lambda pid, sig: killed.append((pid, sig)))
    project = Project(tmp_path / "project", "label", "test", tmp_path / "toolchain")
    runner = Lean.__new__(Lean)
    runner.up = project
    runner.cache = tmp_path
    runner.cancel = cancel
    job = tmp_path / "job"
    job.mkdir()

    with pytest.raises(LeanInvocationError, match="cancelled"):
        runner._timed(job, [], "lake env printenv LEAN_PATH", "lean.log")

    assert popen_options["start_new_session"] is True
    assert killed == [(12345, lean_module.signal.SIGKILL)]
