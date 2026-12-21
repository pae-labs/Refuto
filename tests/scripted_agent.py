"""A scripted stand-in for a vendor agent CLI, for tests only: no model, no network, no credentials.

`adapters.run_adapter` starts a vendor CLI inside the isolation sandbox and lets it talk to the session's MCP proof
service. `ScriptedAdapter` has the same signature and talks to the same service over its Unix socket: it opens the
MCP session, lists the tools, then submits each of its tactic scripts in order, one call at a time, until the
service accepts one, closes the session, or the host asks it to stop. The prompt it was given, then everything it
sends and receives, goes to the session's `transcript.jsonl`. The proof service, the ledger, the accepted certificate and its fresh replay are the
production ones.

It is not an adapter name a config can select (`isolation.AdapterName`). A test installs it with `install`, which
replaces `run_adapter` in the session module and the login and CLI checks the run makes first, for that test only.
"""
from __future__ import annotations

import http.client
import json
import socket
import time
from collections.abc import Callable, Sequence
from dataclasses import dataclass
from pathlib import Path

import pytest
from pydantic import JsonValue

from refuto.search.agent import binaries, session
from refuto.search.agent import stage as agent_stage
from refuto.search.agent.adapters import PROOF_TOOLS, TOOLS, AdapterResult, AgentConfig, Audit
from refuto.search.agent.binaries import StoredCli

TRANSCRIPT: str = "transcript.jsonl"
SCRIPTED_VERSION: str = "scripted"
# The service's answers that end a session's search: a certificate, or a closed session.
_SETTLED: frozenset[str] = frozenset({"refuted", "proved", "certified", "check-limit", "time-limit"})
AT_CAPACITY: str = "Selected model is at capacity. Please try a different model."


class _UnixConnection(http.client.HTTPConnection):
    """HTTP over the proof service's Unix socket, as the sandbox's bridge speaks it."""

    def __init__(self, path: Path, timeout: float) -> None:
        super().__init__("localhost", timeout=timeout)
        self._path = path

    def connect(self) -> None:
        sock = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        sock.settimeout(self.timeout)
        sock.connect(str(self._path))
        self.sock = sock


@dataclass(frozen=True)
class ScriptedAdapter:
    """`adapters.run_adapter`, scripted: submit `tactics` in order (module docstring)."""

    tactics: tuple[str, ...]
    cli_sha256: str | None = None  # the CLI digest each session reports; None: none, so no session is reusable
    # Whether the vendor is at capacity for a session on the target or goal of this id: the session then reports
    # Codex's capacity error and ends without a call (#384)
    at_capacity: Callable[[str], bool] | None = None

    def __call__(self, config: AgentConfig, route: str, proof_socket: Path, prompt: str, output: Path,
                 deadline: float, finished: Callable[[], bool], tools: frozenset[str] = TOOLS) -> AdapterResult:
        transcript = output / TRANSCRIPT
        calls = 0
        target = session.read_target(output)
        target_id = target.goal.id if isinstance(target, session.GoalTarget) else target.targets.targets[0].id
        if self.at_capacity is not None and self.at_capacity(target_id):
            transcript.write_text(json.dumps({"type": "turn.failed", "error": {"message": AT_CAPACITY}}) + "\n")
            return AdapterResult(version=SCRIPTED_VERSION, cli_sha256=self.cli_sha256, exit_status=1,
                                 transcript=TRANSCRIPT, expired=False, stopped=False,
                                 audit=Audit(terminal=True, failed=True, capacity=AT_CAPACITY))

        def call(method: str, params: dict[str, JsonValue]) -> dict[str, JsonValue]:
            nonlocal calls
            calls += 1
            body = json.dumps({"jsonrpc": "2.0", "id": calls, "method": method, "params": params})
            connection = _UnixConnection(proof_socket, max(1.0, deadline - time.monotonic()))
            try:
                connection.request("POST", route, body=body, headers={"Content-Type": "application/json"})
                reply = connection.getresponse()
                raw = reply.read()
            finally:
                connection.close()
            if reply.status != 200:
                raise RuntimeError(f"the proof service answered {method} with HTTP {reply.status}")
            answer = json.loads(raw)
            with transcript.open("a", encoding="utf-8") as log:
                log.write(json.dumps({"request": json.loads(body), "response": answer}) + "\n")
            if not isinstance(answer, dict) or not isinstance(answer.get("result"), dict):
                raise RuntimeError(f"the proof service answered {method} without a result: {answer}")
            result: dict[str, JsonValue] = answer["result"]
            return result

        transcript.write_text(json.dumps({"prompt": prompt}) + "\n", encoding="utf-8")
        call("initialize", {"protocolVersion": "2025-06-18", "capabilities": {}})
        listed = call("tools/list", {})
        names = {tool["name"] for tool in listed["tools"]} if isinstance(listed["tools"], list) else set()
        [submit] = sorted(names & ({"submit_refutation"} if tools == TOOLS else set(PROOF_TOOLS)))
        submitted = False
        for tactics in self.tactics:
            if finished() or time.monotonic() >= deadline:
                break
            result = call("tools/call", {"name": submit, "arguments": {"patch": {"tactics": tactics}}})
            submitted = True
            content = result["structuredContent"]
            if isinstance(content, dict) and content.get("status") in _SETTLED:
                break
        return AdapterResult(version=SCRIPTED_VERSION, cli_sha256=self.cli_sha256, exit_status=0, transcript=TRANSCRIPT,
                             expired=False, stopped=False,
                             audit=Audit(terminal=True, submitted=submitted, responded=True, turns=calls))


def install(monkeypatch: pytest.MonkeyPatch, tactics: Sequence[str], *, cli_sha256: str | None = None,
            at_capacity: Callable[[str], bool] | None = None) -> None:
    """Run every agent session of this test with `ScriptedAdapter(tactics, cli_sha256, at_capacity)` instead of a
    vendor CLI: no login is awaited and no CLI is stored or checked. With `cli_sha256`, the sessions record a key,
    and the stored CLI has that digest, so an earlier run's session can be reused. With `at_capacity`, a session
    that ends at capacity is tried again without a pause."""

    def no_cli(adapter: str, work: Path | None = None) -> StoredCli:
        # Nothing runs it: the preflight only asks that it exist, and a reused session that its digest match.
        return StoredCli(executable=Path("/nonexistent") / SCRIPTED_VERSION, companion=None,
                         version=SCRIPTED_VERSION, sha256=cli_sha256 or "")

    def no_login(config: AgentConfig) -> None:
        return None

    monkeypatch.setattr(session, "run_adapter", ScriptedAdapter(tuple(tactics), cli_sha256, at_capacity))
    if at_capacity is not None:
        monkeypatch.setattr(agent_stage, "INFRA_BACKOFF", (0.0, 0.0))
    monkeypatch.setattr(agent_stage, "wait_for_login", no_login)
    monkeypatch.setattr(agent_stage, "stored_cli", no_cli)
    monkeypatch.setattr(binaries, "stored_cli", no_cli)
