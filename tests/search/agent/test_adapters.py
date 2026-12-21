import json
from pathlib import Path
from typing import Any

import pytest


@pytest.mark.parametrize("event", ["command_execution", "file_change", "web_search", "dynamic_tool_call"])
def test_codex_rejects_an_out_of_scope_tool(tmp_path: Path, event: str) -> None:
    from refuto.search.agent.adapters import audit_events

    transcript = tmp_path / "transcript.jsonl"
    transcript.write_text(json.dumps({"type": "item.completed", "item": {"id": "i", "type": event}}) + "\n")
    assert audit_events("codex", transcript).violation


def test_vendor_usage_does_not_treat_missing_fields_as_zero(tmp_path: Path) -> None:
    from refuto.search.agent.adapters import audit_events

    transcript = tmp_path / "transcript.jsonl"
    rows: list[dict[str, Any]] = [
        {"type": "item.completed", "item": {"id": "i", "type": "mcp_tool_call", "server": "refuto",
                                                "tool": "submit_refutation", "status": "completed"}},
        {"type": "turn.completed", "usage": {"input_tokens": 18, "cached_input_tokens": 5, "output_tokens": 7}},
    ]
    transcript.write_text("".join(json.dumps(row) + "\n" for row in rows))
    result = audit_events("codex", transcript)
    assert result.terminal and not result.violation
    assert result.usage is not None and result.usage.input_tokens == 18
    assert result.usage.cost_usd is None

    rows = [
        {"type": "system", "subtype": "init", "tools": ["mcp__refuto__list_objects", "mcp__refuto__submit_refutation"],
         "mcp_servers": [{"name": "refuto", "status": "connected"}]},
        {"type": "assistant", "message": {"id": "m1", "content": [{"type": "text", "text": "a"}]}},
        {"type": "assistant", "message": {"id": "m1", "content": [{"type": "text", "text": "b"}]}},
        {"type": "assistant", "message": {"id": "m2", "content": []}},
        {"type": "result", "subtype": "success", "is_error": False, "usage": {"output_tokens": 0}},
    ]
    transcript.write_text("".join(json.dumps(row) + "\n" for row in rows))
    result = audit_events("claude-code", transcript)
    assert result.terminal and not result.violation and result.turns == 2
    assert result.usage is not None and result.usage.output_tokens == 0
    assert result.usage.input_tokens is None


def test_codex_failed_call_is_a_failure_only_when_the_session_goes_on(tmp_path: Path) -> None:
    from refuto.search.agent.adapters import audit_events

    def call(status: str) -> dict[str, Any]:
        return {"type": "item.completed", "item": {"id": "c", "type": "mcp_tool_call", "server": "refuto",
                                                   "tool": "submit_refutation", "status": status}}

    transcript = tmp_path / "transcript.jsonl"
    last = [{"type": "turn.started"}, call("completed"), call("failed")]
    transcript.write_text("".join(json.dumps(row) + "\n" for row in last))
    result = audit_events("codex", transcript)
    assert result.cut and not result.failed
    went_on = [*last, {"type": "item.completed", "item": {"id": "m", "type": "agent_message", "text": "retry"}}]
    transcript.write_text("".join(json.dumps(row) + "\n" for row in went_on))
    result = audit_events("codex", transcript)
    assert result.failed and not result.cut


def test_claude_extra_tool_invalidates_session_even_without_a_call(tmp_path: Path) -> None:
    from refuto.search.agent.adapters import audit_events

    transcript = tmp_path / "transcript.jsonl"
    transcript.write_text(json.dumps({"type": "system", "subtype": "init", "tools": ["Bash"],
                                      "mcp_servers": [{"name": "refuto", "status": "connected"}]}) + "\n")
    assert audit_events("claude-code", transcript).violation


def test_codex_reconnect_recovers_when_the_turn_completes(tmp_path: Path) -> None:
    from refuto.search.agent.adapters import audit_events

    transcript = tmp_path / "transcript.jsonl"
    transcript.write_text(
        '{"type":"turn.started"}\n'
        '{"type":"error","message":"Reconnecting... 2/5 (exceeded retry limit, last status: 429 Too Many Requests)"}\n'
        '{"type":"item.completed","item":{"id":"m1","type":"agent_message","text":"done"}}\n'
        '{"type":"turn.completed","usage":{"input_tokens":18,"cached_input_tokens":5,"output_tokens":7}}\n'
    )
    result = audit_events("codex", transcript)
    assert result.terminal and not result.failed


def test_codex_reconnect_without_a_completed_turn_fails(tmp_path: Path) -> None:
    from refuto.search.agent.adapters import audit_events

    transcript = tmp_path / "transcript.jsonl"
    transcript.write_text(
        '{"type":"turn.started"}\n'
        '{"type":"error","message":"Reconnecting... 2/5 (exceeded retry limit, last status: 429 Too Many Requests)"}\n'
    )
    result = audit_events("codex", transcript)
    assert result.failed and not result.terminal


def test_codex_tool_host_failure_is_not_a_successful_turn(tmp_path: Path) -> None:
    from refuto.search.agent.adapters import audit_events

    transcript = tmp_path / "transcript.jsonl"
    transcript.write_text(
        '{"type":"item.completed","item":{"type":"error","message":"Code Mode is unavailable"}}\n'
        '{"type":"turn.completed","usage":{"input_tokens":18}}\n'
    )
    assert audit_events("codex", transcript).failed


@pytest.mark.parametrize(
    ("adapter", "requested", "expected"),
    [
        ("codex", None, "gpt-6.2-sol"),
        ("claude-code", None, "claude-opus-5-5"),
        ("omp", None, "kimi-code/k3"),
        ("codex", "gpt-6.1-sol", "gpt-6.1-sol"),
        ("claude-code", "haiku", "haiku"),
        ("omp", "kimi-code/k3-256k", "kimi-code/k3-256k"),
    ],
)
def test_adapter_passes_and_records_the_effective_model(
    adapter: str, requested: str | None, expected: str,
) -> None:
    from refuto.search.agent.adapters import AgentConfig, _invocation

    payload = {"adapter": adapter}
    if requested is not None:
        payload["model"] = requested
    config = AgentConfig.model_validate_json(json.dumps(payload))
    argv = _invocation(config, "http://127.0.0.1/tools")
    assert argv[argv.index("--model") + 1] == expected
    assert config.model_dump()["model"] == expected


def test_a_transcript_without_a_model_event_has_no_response(tmp_path: Path) -> None:
    from refuto.search.agent.adapters import audit_events

    transcript = tmp_path / "transcript.jsonl"
    started = '{"type":"thread.started"}\n{"type":"turn.started"}\n'
    transcript.write_text(started)
    assert not audit_events("codex", transcript).responded
    transcript.write_text(started + '{"type":"item.completed","item":{"type":"reasoning"}}\n')
    assert audit_events("codex", transcript).responded


def test_a_session_waits_until_the_login_outlasts_it(monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]) -> None:
    from refuto.search.agent import adapters

    config = adapters.AgentConfig(adapter="claude-code", max_seconds_per_target=300)
    now = 1_000_000.0
    monkeypatch.setattr(adapters.time, "time", lambda: now)
    logins = [now - 1, now + 300, now + 9000]
    monkeypatch.setattr(adapters, "login_expiry", lambda _: logins[0])
    slept: list[float] = []

    def renew(seconds: float) -> None:
        slept.append(seconds)
        logins.pop(0)

    adapters.wait_for_login(config, sleep=renew)
    assert len(slept) == 2 and logins == [now + 9000]
    assert capsys.readouterr().err.count("claude auth login") == 1
    monkeypatch.setattr(adapters, "login_expiry", lambda _: now)
    with pytest.raises(RuntimeError, match="not renewed"):
        adapters.wait_for_login(config, sleep=lambda _: None)
    monkeypatch.setattr(adapters, "login_expiry", lambda _: None)  # Codex does not state an expiry
    adapters.wait_for_login(config, sleep=renew)


def test_the_claude_login_states_when_it_expires(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    from refuto.search.agent.adapters import login_expiry

    monkeypatch.setenv("CLAUDE_CONFIG_DIR", str(tmp_path))
    (tmp_path / ".credentials.json").write_text(json.dumps({"claudeAiOauth": {"expiresAt": 5000}}))
    assert login_expiry("claude-code") == 5.0 and login_expiry("codex") is None and login_expiry("omp") is None


def test_omp_audit_sums_usage_and_rejects_out_of_scope_tools(tmp_path: Path) -> None:
    from refuto.search.agent.adapters import audit_events

    transcript = tmp_path / "transcript.jsonl"
    rows: list[dict[str, Any]] = [
        {"type": "turn_start"},
        {"type": "tool_execution_start", "toolName": "mcp__refuto_submit_refutation"},
        {"type": "tool_execution_end", "toolName": "mcp__refuto_submit_refutation", "isError": False},
        {"type": "turn_end", "message": {
            "role": "assistant", "stopReason": "toolUse",
            "content": [{"type": "toolCall", "name": "mcp__refuto_submit_refutation"}],
            "usage": {"input": 100, "output": 20, "cacheRead": 50, "cacheWrite": 10, "cost": {"total": 0.01}},
        }},
        {"type": "turn_end", "message": {
            "role": "assistant", "stopReason": "stop",
            "content": [{"type": "text", "text": "done"}],
            "usage": {"input": 30, "output": 5, "cacheRead": 120, "cacheWrite": 0, "cost": {"total": 0.005}},
        }},
        {"type": "agent_end"},
    ]
    transcript.write_text("".join(json.dumps(row) + "\n" for row in rows))
    result = audit_events("omp", transcript)
    assert result.terminal and not result.failed and not result.violation
    assert result.submitted and result.responded and result.turns == 2
    assert result.usage is not None
    assert result.usage.input_tokens == 130 and result.usage.output_tokens == 25
    assert result.usage.cached_input_tokens == 170 and result.usage.cache_creation_input_tokens == 10
    assert result.usage.cost_usd == pytest.approx(0.015)

    bad = tmp_path / "bad.jsonl"
    bad.write_text(json.dumps({"type": "tool_execution_start", "toolName": "report_issue"}) + "\n")
    assert audit_events("omp", bad).violation


def test_omp_isolation_locks_host_to_kimi_and_credentials_from_env(monkeypatch: pytest.MonkeyPatch) -> None:
    from refuto.search.agent import adapters, isolation

    assert isolation.HOSTS["omp"] == frozenset({"api.kimi.com"})
    monkeypatch.setenv("KIMI_API_KEY", "test-kimi-token")
    assert adapters._credentials("omp") == b"test-kimi-token"


def test_reasoning_effort_and_check_seconds_configure_invocations() -> None:
    from pydantic import ValidationError
    from refuto.search.agent.adapters import CHECK_RUNS, TOOL_TIMEOUT_MARGIN, AgentConfig, _invocation

    codex_default = _invocation(AgentConfig(adapter="codex"), "http://127.0.0.1/tools")
    assert all("model_reasoning_effort" not in arg for arg in codex_default)
    # The default 30 s check needs more than Codex's own 60 s: the worker and the verifier may each take 30 s.
    assert f"mcp_servers.refuto.tool_timeout_sec={2 * 30 + TOOL_TIMEOUT_MARGIN}" in codex_default
    codex_20 = _invocation(AgentConfig(adapter="codex", check_seconds=20), "http://127.0.0.1/tools")
    assert all("tool_timeout_sec" not in arg for arg in codex_20)
    codex_high = _invocation(AgentConfig(adapter="codex", reasoning_effort="xhigh"), "http://127.0.0.1/tools")
    assert 'model_reasoning_effort="xhigh"' in codex_high
    codex_60 = _invocation(AgentConfig(adapter="codex", check_seconds=60), "http://127.0.0.1/tools")
    assert f"mcp_servers.refuto.tool_timeout_sec={CHECK_RUNS * 60 + TOOL_TIMEOUT_MARGIN}" in codex_60
    codex_120 = _invocation(AgentConfig(adapter="codex", check_seconds=120), "http://127.0.0.1/tools")
    assert f"mcp_servers.refuto.tool_timeout_sec={CHECK_RUNS * 120 + TOOL_TIMEOUT_MARGIN}" in codex_120

    claude_default = _invocation(AgentConfig(adapter="claude-code"), "http://127.0.0.1/tools")
    assert "--effort" not in claude_default
    claude_default_mcp = json.loads(claude_default[claude_default.index("--mcp-config") + 1])
    assert claude_default_mcp["mcpServers"]["refuto"]["timeout"] == (2 * 30 + TOOL_TIMEOUT_MARGIN) * 1000
    claude_high = _invocation(AgentConfig(adapter="claude-code", reasoning_effort="high"), "http://127.0.0.1/tools")
    assert claude_high[claude_high.index("--effort") + 1] == "high"
    claude_120 = _invocation(AgentConfig(adapter="claude-code", check_seconds=120), "http://127.0.0.1/tools")
    claude_120_mcp = json.loads(claude_120[claude_120.index("--mcp-config") + 1])
    assert claude_120_mcp["mcpServers"]["refuto"]["timeout"] == (CHECK_RUNS * 120 + TOOL_TIMEOUT_MARGIN) * 1000

    assert AgentConfig(adapter="codex").check_seconds == 30
    assert AgentConfig(adapter="codex", check_seconds=120).check_seconds == 120
    with pytest.raises(ValidationError):
        AgentConfig(adapter="codex", check_seconds=0)
    with pytest.raises(ValidationError):
        AgentConfig.model_validate({"adapter": "codex", "reasoning_effort": "turbo"})


def test_run_adapter_forwards_tool_timeout_to_isolated_session(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    from collections.abc import Iterator
    from contextlib import contextmanager
    from refuto.search.agent import adapters
    from refuto.search.agent.binaries import StoredCli
    from refuto.search.agent.isolation import AdapterName, IsolatedSession

    recorded: list[tuple[AdapterName, int | None, list[str]]] = []

    monkeypatch.setattr(adapters, "stored_cli", lambda adapter: StoredCli(
        executable=tmp_path / adapter, companion=None, version="test", sha256="0" * 64,
    ))
    monkeypatch.setattr(adapters, "_credentials", lambda _adapter: b"token")

    @contextmanager
    def fake_isolated(
        _cli: Path, _auth: bytes, route: str, profile: AdapterName, _proof_socket: Path,
        _companion: Path | None = None, *, tool_timeout_sec: int | None = None,
    ) -> Iterator[IsolatedSession]:
        recorded.append((profile, tool_timeout_sec, []))
        yield IsolatedSession(command=("/bin/true",), env={}, endpoint=f"http://127.0.0.1:19042{route}")

    def fake_run(
        _box: IsolatedSession, args: list[str], _prompt: str, transcript: Path,
        _deadline: float, _finished: object,
    ) -> tuple[int, bool, bool]:
        recorded[-1][2].extend(args)
        transcript.write_text('{"type":"agent_end"}\n', encoding="utf-8")
        return 0, False, False

    monkeypatch.setattr(adapters, "isolated_session", fake_isolated)
    monkeypatch.setattr(adapters, "_run", fake_run)

    profiles: tuple[AdapterName, ...] = ("codex", "claude-code", "omp")
    for idx, adapter in enumerate(profiles):
        out = tmp_path / f"out-{idx}"
        out.mkdir()
        config = adapters.AgentConfig(adapter=adapter, check_seconds=120)
        adapters.run_adapter(config, "/mcp", tmp_path / "proof.sock", "goal", out, 100.0, lambda: False)

    expected = adapters.CHECK_RUNS * 120 + adapters.TOOL_TIMEOUT_MARGIN
    assert [(profile, timeout) for profile, timeout, _ in recorded] == [
        ("codex", expected),
        ("claude-code", expected),
        ("omp", expected),
    ]
    assert f"mcp_servers.refuto.tool_timeout_sec={expected}" in recorded[0][2]


CODEX_AT_CAPACITY: str = (
    '{"type":"turn.started"}\n'
    '{"type":"error","message":"Reconnecting... 5/5 (Selected model is at capacity. Please try a different model.)"}\n'
    '{"type":"turn.failed","error":{"message":"Selected model is at capacity. Please try a different model."}}\n')


def test_codex_at_capacity_records_the_vendors_message(tmp_path: Path) -> None:
    """#384: Codex's capacity error is kept, so the session ends as an infrastructure failure, not as `failed`."""
    from refuto.search.agent.adapters import audit_events

    transcript = tmp_path / "transcript.jsonl"
    transcript.write_text(CODEX_AT_CAPACITY)
    result = audit_events("codex", transcript)
    assert result.failed and result.capacity == "Selected model is at capacity. Please try a different model."
    transcript.write_text(CODEX_AT_CAPACITY.replace("turn.failed", "turn.completed"))
    assert audit_events("codex", transcript).capacity is None  # the turn recovered


def test_claude_overloaded_result_records_the_vendors_message(tmp_path: Path) -> None:
    from refuto.search.agent.adapters import audit_events

    transcript = tmp_path / "transcript.jsonl"
    error = 'API Error: 529 {\\"type\\":\\"error\\",\\"error\\":{\\"type\\":\\"overloaded_error\\"}}'
    transcript.write_text(f'{{"type":"result","is_error":true,"result":"{error}"}}\n')
    assert "overloaded_error" in (audit_events("claude-code", transcript).capacity or "")
    transcript.write_text('{"type":"result","is_error":false,"result":"Overloaded is a fine word"}\n')
    assert audit_events("claude-code", transcript).capacity is None
