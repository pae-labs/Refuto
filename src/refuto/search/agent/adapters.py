"""Run supported vendor CLIs with subscription auth and audit their tool events."""
from __future__ import annotations

import json
import os
import signal
import subprocess
import sys
import time
from collections.abc import Callable, Iterator
from contextlib import suppress
from pathlib import Path
from typing import Literal

from pydantic import BaseModel, ConfigDict, Field, JsonValue

from ..seen import ProposalUsage
from .binaries import stored_cli
from .isolation import VENDOR_TOOL_TIMEOUT, AdapterName, IsolatedSession, isolated_session

TOOLS: frozenset[str] = frozenset({"list_objects", "submit_refutation"})  # a refute session's tools
PROOF_TOOLS: frozenset[str] = frozenset({"submit_proof"})  # a prove or hypotheses session's tools
SUBMIT_TOOLS: frozenset[str] = frozenset({"submit_refutation", "submit_proof"})


def _claude(tools: frozenset[str]) -> frozenset[str]:
    return frozenset(f"mcp__refuto__{tool}" for tool in tools)


def _omp(tools: frozenset[str]) -> frozenset[str]:
    return frozenset(f"mcp__refuto_{tool}" for tool in tools)


CLAUDE_TOOLS: frozenset[str] = _claude(TOOLS)
DEFAULT_MODELS: dict[AdapterName, str] = {
    "codex": "gpt-6.2-sol",
    "claude-code": "claude-opus-5-5",
    "omp": "kimi-code/k3",
}
LOGIN_MARGIN: int = 120  # seconds a login must outlast a session by
LOGIN_POLL: int = 30
LOGIN_WAIT: int = 12 * 3600
TOOL_TIMEOUT_MARGIN: int = 15  # seconds added for MCP HTTP and bridge framing
# Lean runs in one submission, each up to `check_seconds`: the patch worker, then the verifier that replays its proof
CHECK_RUNS: int = 2
# What a vendor's error event says when the model could not serve the session: it is at capacity (Codex) or
# overloaded (the Anthropic API behind Claude Code). An infrastructure failure, not the agent's.
CAPACITY_MARKERS: tuple[str, ...] = ("at capacity", "overloaded_error", "Overloaded")
_CAPACITY_DETAIL: int = 500  # characters of the vendor's message kept
_CODEX_FLAGS: tuple[str, ...] = (
    "shell_tool", "unified_exec", "apps", "browser_use", "browser_use_external", "view_image", "image_generation",
    "plugins", "remote_plugin", "hooks", "skill_search", "skill_mcp_dependency_install", "standalone_web_search",
    "code_mode_prewarm", "multi_agent", "multi_agent_v2", "request_permissions_tool", "sleep_tool", "tool_suggest",
)


class _Record(BaseModel):
    model_config = ConfigDict(strict=True, frozen=True, extra="forbid")


type ReasoningEffort = Literal["low", "medium", "high", "xhigh"]


class AgentConfig(_Record):
    adapter: AdapterName
    model: str = Field(min_length=1, default_factory=lambda data: DEFAULT_MODELS[data["adapter"]])
    max_checks_per_target: int = Field(default=20, gt=0)
    max_seconds_per_target: int = Field(default=300, gt=0)
    check_seconds: int = Field(default=30, gt=0)
    reasoning_effort: ReasoningEffort | None = None


class Usage(ProposalUsage):
    cached_input_tokens: int | None = Field(default=None, ge=0)
    cache_creation_input_tokens: int | None = Field(default=None, ge=0)


class Audit(_Record):
    terminal: bool = False
    failed: bool = False
    submitted: bool = False
    violation: str | None = None
    usage: Usage | None = None
    responded: bool = True  # the transcript holds a model event; records from before this field do not say
    turns: int | None = None  # model replies in the transcript; None for Codex, whose events do not separate them
    # The transcript ends on a failed Refuto tool call: when the host ended the session, the call it cut off
    cut: bool = False
    # The vendor's last error event saying the model is at capacity or overloaded (`CAPACITY_MARKERS`); None if none
    capacity: str | None = Field(default=None, exclude_if=lambda value: value is None)


class AdapterResult(_Record):
    version: str
    cli_sha256: str | None = None  # of the executable; None in records from before Refuto kept its own copy
    exit_status: int
    transcript: str
    expired: bool
    stopped: bool
    audit: Audit


def _rows(path: Path) -> Iterator[dict[str, JsonValue]]:
    with path.open(encoding="utf-8", errors="replace") as f:
        for line in f:
            if line.strip():
                row = json.loads(line)
                if not isinstance(row, dict):
                    raise ValueError("transcript row is not an object")
                yield row


def _usage(row: JsonValue, *, cost: JsonValue = None, claude: bool = False) -> Usage | None:
    if not isinstance(row, dict) and cost is None:
        return None
    data = row if isinstance(row, dict) else {}

    def count(key: str) -> int | None:
        n = data.get(key)
        return n if type(n) is int else None

    return Usage(input_tokens=count("input_tokens"), output_tokens=count("output_tokens"),
                 cached_input_tokens=count("cache_read_input_tokens" if claude else "cached_input_tokens"),
                 cache_creation_input_tokens=count("cache_creation_input_tokens"),
                 cost_usd=float(cost) if isinstance(cost, (int, float)) and not isinstance(cost, bool) else None)


def _message(row: dict[str, JsonValue]) -> str | None:
    """The text of a vendor error event: its `message`, its `error` text or the `error` object's `message`, or a
    Claude Code result's `result`."""
    for key in ("message", "error", "result"):
        value = row.get(key)
        if isinstance(value, dict):
            value = value.get("message")
        if isinstance(value, str):
            return value
    return None


def _capacity(row: dict[str, JsonValue]) -> str | None:
    """The message of an error event that says the model is at capacity or overloaded; None for any other row."""
    text = _message(row)
    if text is not None and any(marker in text for marker in CAPACITY_MARKERS):
        return text[:_CAPACITY_DETAIL]
    return None


def _codex_audit(rows: Iterator[dict[str, JsonValue]], tools: frozenset[str] = TOOLS) -> Audit:
    terminal = failed = submitted = responded = reconnecting = cut = False
    usage = None
    capacity: str | None = None
    for row in rows:
        kind = row.get("type")
        if kind == "turn.completed":
            # A completed turn recovered from the reconnects and the capacity errors before it.
            terminal, usage, reconnecting, capacity = True, _usage(row.get("usage")), False, None
            failed, cut = failed or cut, False
        elif kind == "turn.failed":
            terminal = failed = True
            capacity = _capacity(row) or capacity
        elif kind == "error":
            reconnecting = True
            capacity = _capacity(row) or capacity
        elif kind in ("item.started", "item.updated", "item.completed"):
            item = row.get("item")
            if not isinstance(item, dict):
                return Audit(violation="Codex item event has no item")
            item_kind = item.get("type")
            if item_kind == "error":
                failed = True
                continue
            responded = True
            # A failed call the session went on after is a failure; only the last event can be a cut-off call.
            failed, cut = failed or cut, False
            if item_kind in ("agent_message", "reasoning", "todo_list"):
                continue
            tool = item.get("tool")
            if item_kind != "mcp_tool_call" or item.get("server") != "refuto" or not isinstance(tool, str) or tool not in tools:
                return Audit(violation=f"Codex used a tool outside the session: {item_kind}")
            cut = item.get("status") == "failed"
            submitted = submitted or tool in SUBMIT_TOOLS
    return Audit(terminal=terminal, failed=failed or reconnecting, submitted=submitted, usage=usage, responded=responded,
                 cut=cut, capacity=capacity)


def _claude_audit(rows: Iterator[dict[str, JsonValue]], tools: frozenset[str] = TOOLS) -> Audit:
    allowed = _claude(tools)
    initialized = False
    terminal = failed = submitted = False
    usage = None
    capacity: str | None = None
    replies: set[str] = set()
    for row in rows:
        if row.get("type") == "system" and row.get("subtype") == "init":
            names, servers = row.get("tools"), row.get("mcp_servers")
            if (not isinstance(names, list) or len(names) != len(allowed)
                    or {n for n in names if isinstance(n, str)} != allowed
                    or not isinstance(servers, list) or len(servers) != 1
                    or not isinstance(server := servers[0], dict) or server.get("name") != "refuto"
                    or server.get("status") != "connected"):
                return Audit(violation="Claude Code did not report exactly the session tools and connected server")
            initialized = True
        elif row.get("type") == "assistant":
            message = row.get("message")
            if isinstance(message, dict) and isinstance(reply := message.get("id"), str):
                replies.add(reply)
            if isinstance(message, dict) and isinstance(content := message.get("content"), list):
                for part in content:
                    if isinstance(part, dict) and part.get("type") in ("tool_use", "server_tool_use"):
                        name = part.get("name")
                        if isinstance(name, str) and name in allowed:
                            submitted = submitted or name in _claude(SUBMIT_TOOLS)
                            continue
                        return Audit(violation="Claude Code used a tool outside the session")
        elif row.get("type") == "result":
            terminal = True
            failed = row.get("is_error") is not False
            usage = _usage(row.get("usage"), cost=row.get("total_cost_usd"), claude=True)
            if failed:
                capacity = _capacity(row) or capacity
    return Audit(terminal=terminal, failed=failed, submitted=submitted, usage=usage, turns=len(replies),
                 responded=bool(replies), capacity=capacity,
                 violation=None if initialized else "Claude Code did not report tool initialization")


def _omp_audit(rows: Iterator[dict[str, JsonValue]], tools: frozenset[str] = TOOLS) -> Audit:
    allowed = _omp(tools)
    submit_allowed = _omp(SUBMIT_TOOLS)
    terminal = failed = submitted = responded = False
    turns = 0
    in_tok: int | None = None
    out_tok: int | None = None
    cached_tok: int | None = None
    cache_create_tok: int | None = None
    cost_usd: float | None = None
    capacity: str | None = None

    def add_int(acc: int | None, val: JsonValue) -> int | None:
        if type(val) is int:
            return (acc or 0) + val
        return acc

    for row in rows:
        kind = row.get("type")
        if kind == "agent_end":
            terminal = True
        elif kind == "error":
            failed = True
            capacity = _capacity(row) or capacity
        elif kind in ("tool_execution_start", "tool_execution_end"):
            name = row.get("toolName")
            if not isinstance(name, str) or name not in allowed:
                return Audit(violation=f"omp used a tool outside the session: {name}")
            submitted = submitted or name in submit_allowed
        elif kind in ("message_start", "message_end"):
            message = row.get("message")
            if isinstance(message, dict) and message.get("role") == "assistant":
                responded = True
        elif kind == "turn_end":
            message = row.get("message")
            if not isinstance(message, dict) or message.get("role") != "assistant":
                continue
            turns += 1
            responded = True
            if message.get("stopReason") in ("error", "aborted"):
                failed = True
            if isinstance(content := message.get("content"), list):
                for part in content:
                    if isinstance(part, dict) and part.get("type") == "toolCall":
                        name = part.get("name")
                        if not isinstance(name, str) or name not in allowed:
                            return Audit(violation=f"omp used a tool outside the session: {name}")
                        submitted = submitted or name in submit_allowed
            if isinstance(u := message.get("usage"), dict):
                in_tok = add_int(in_tok, u.get("input"))
                out_tok = add_int(out_tok, u.get("output"))
                cached_tok = add_int(cached_tok, u.get("cacheRead"))
                cache_create_tok = add_int(cache_create_tok, u.get("cacheWrite"))
                if isinstance(c := u.get("cost"), dict):
                    total = c.get("total")
                    if isinstance(total, (int, float)) and not isinstance(total, bool):
                        cost_usd = (cost_usd or 0.0) + float(total)

    has_usage = any(v is not None for v in (in_tok, out_tok, cached_tok, cache_create_tok, cost_usd))
    usage = Usage(input_tokens=in_tok, output_tokens=out_tok, cached_input_tokens=cached_tok,
                  cache_creation_input_tokens=cache_create_tok, cost_usd=cost_usd) if has_usage else None
    return Audit(terminal=terminal, failed=failed, submitted=submitted, usage=usage, turns=turns, responded=responded,
                 capacity=capacity)


def audit_events(profile: AdapterName, path: Path, tools: frozenset[str] = TOOLS) -> Audit:
    auditor = _codex_audit if profile == "codex" else (_claude_audit if profile == "claude-code" else _omp_audit)
    try:
        return auditor(_rows(path), tools)
    except ValueError:
        return Audit(violation="vendor transcript is not complete JSON events")


def tool_timeout_sec(config: AgentConfig) -> int:
    """Per-tool MCP HTTP and local bridge timeout in seconds: the worker and the verifier run of one submission,
    each up to `check_seconds`, plus a transport margin. A call the vendor gives up on while the check still runs
    fails the session (#204: 7 of 232 Codex sessions at `check_seconds + 15`)."""
    return CHECK_RUNS * config.check_seconds + TOOL_TIMEOUT_MARGIN


def _invocation(config: AgentConfig, endpoint: str, tools: frozenset[str] = TOOLS) -> list[str]:
    timeout_sec = tool_timeout_sec(config)
    exceeds_default = timeout_sec > VENDOR_TOOL_TIMEOUT[config.adapter]
    if config.adapter == "codex":
        flags = [value for feature in _CODEX_FLAGS for value in ("--disable", feature)]
        effort = (["-c", f"model_reasoning_effort={json.dumps(config.reasoning_effort)}"]
                  if config.reasoning_effort is not None else [])
        timeout = ["-c", f"mcp_servers.refuto.tool_timeout_sec={timeout_sec}"] if exceeds_default else []
        return ["exec", "--json", "--ephemeral", "--ignore-user-config", "--ignore-rules", "--skip-git-repo-check",
                "--sandbox", "read-only", "--model", config.model, *effort, "-c", 'approval_policy="never"',
                "-c", 'cli_auth_credentials_store="file"', "-c", 'web_search="disabled"',
                "-c", "agents.enabled=false", "-c", f"mcp_servers.refuto.url={json.dumps(endpoint)}",
                "-c", 'mcp_servers.refuto.default_tools_approval_mode="approve"', *timeout, *flags, "-"]
    if config.adapter == "omp":
        effort = ["--thinking", config.reasoning_effort] if config.reasoning_effort is not None else []
        return ["--model", config.model, *effort, "--mode", "json", "-p", "--no-session", "--no-extensions",
                "--no-skills", "--no-rules", "--no-context-files", "--no-lsp", "--no-title", "--offline",
                "--auto-approve", "--tools", "", "--only-mcp", "refuto"]
    server: dict[str, str | int] = {"type": "http", "url": endpoint}
    if exceeds_default:
        server["timeout"] = timeout_sec * 1000
    mcp = json.dumps({"mcpServers": {"refuto": server}})
    effort = ["--effort", config.reasoning_effort] if config.reasoning_effort is not None else []
    return ["--print", "--verbose", "--output-format", "stream-json", "--no-session-persistence", "--restricted",
            "--tools", "", "--strict-mcp-config", "--setting-sources", "", "--disable-slash-commands", "--no-chrome",
            "--permission-mode", "dontAsk", "--permission-prompts", "none", "--model", config.model, *effort,
            "--mcp-config", mcp, "--allowedTools", ",".join(sorted(_claude(tools)))]


def _credentials(profile: AdapterName) -> bytes:
    if profile == "omp":
        if token := os.environ.get("KIMI_API_KEY", "").strip():
            return token.encode("utf-8")
        cli = stored_cli("omp")
        try:
            token = subprocess.check_output([cli.executable, "token", "kimi-code"], text=True, timeout=30).strip()
        except (OSError, subprocess.SubprocessError) as error:
            raise RuntimeError(f"omp: failed to read kimi-code login; run `omp login` first ({error})") from None
        if not token:
            raise RuntimeError("omp: no kimi-code login; run `omp login` or set KIMI_API_KEY")
        return token.encode("utf-8")
    codex = profile == "codex"
    home = Path(os.environ.get("CODEX_HOME" if codex else "CLAUDE_CONFIG_DIR",
                               str(Path.home() / (".codex" if codex else ".claude"))))
    path = home / ("auth.json" if codex else ".credentials.json")
    login = "codex login" if codex else "claude auth login"
    if not path.is_file():
        raise RuntimeError(f"{profile}: no local subscription credential file; run `{login}` first")
    try:
        data = json.loads(path.read_bytes())
    except ValueError:
        raise RuntimeError(f"{profile}: invalid subscription credential file; run `{login}` again") from None
    if not isinstance(data, dict):
        raise RuntimeError(f"{profile}: invalid subscription credential file; run `{login}` again")
    account = data.get("tokens" if codex else "claudeAiOauth")
    if not isinstance(account, dict) or (codex and data.get("auth_mode") != "chatgpt"):
        raise RuntimeError(f"{profile}: {login} must use the first-party subscription account, not an API key")
    fields = (("access_token", "account_id", "id_token", "refresh_token") if codex else
              ("accessToken", "expiresAt", "rateLimitTier", "refreshToken", "refreshTokenExpiresAt", "scopes",
               "subscriptionType", "subscriptionTypeSource"))
    filtered = {key: account[key] for key in fields if key in account}
    if codex:
        return json.dumps({"auth_mode": "chatgpt", "last_refresh": data.get("last_refresh"), "tokens": filtered}).encode()
    return json.dumps({"claudeAiOauth": filtered}).encode()


def login_expiry(adapter: AdapterName) -> float | None:
    """When the local login expires, as a Unix time. None for Codex and omp, which do not need a login wait."""
    if adapter != "claude-code":
        return None
    expires = json.loads(_credentials(adapter))["claudeAiOauth"].get("expiresAt")
    return expires / 1000 if isinstance(expires, (int, float)) else None


def wait_for_login(config: AgentConfig, *, sleep: Callable[[float], None] = time.sleep) -> None:
    """Return once the login outlasts one session, so that no session has to renew it.

    An isolated session works on a copy of the login and cannot renew the original. Waiting keeps the finished
    sessions of a long audit; after `LOGIN_WAIT` seconds it gives up."""
    waited = 0
    while (expires := login_expiry(config.adapter)) is not None and \
            expires - time.time() < config.max_seconds_per_target + LOGIN_MARGIN:
        if waited >= LOGIN_WAIT:
            raise RuntimeError(f"{config.adapter}: the login expired and was not renewed within {LOGIN_WAIT} seconds")
        if waited == 0:
            print(f"{config.adapter}: the login is about to expire; run `claude auth login`. The audit continues when "
                  "it is renewed.", file=sys.stderr, flush=True)
        sleep(LOGIN_POLL)
        waited += LOGIN_POLL


def _run(box: IsolatedSession, args: list[str], prompt: str, transcript: Path, deadline: float,
         finished: Callable[[], bool]) -> tuple[int, bool, bool]:
    with transcript.open("xb") as log, transcript.with_name("stderr.txt").open("xb") as err:
        # A file avoids blocking if the vendor never reads stdin.
        with transcript.with_name("prompt.txt").open("x+b") as stdin:
            stdin.write(prompt.encode())
            stdin.seek(0)
            proc = subprocess.Popen([*box.command, *args], env=box.env, stdin=stdin, stdout=log, stderr=err,
                                    start_new_session=True)
            expired = stopped = False
            stop_at: float | None = None
            try:
                while proc.poll() is None:
                    now = time.monotonic()
                    if now >= deadline:
                        expired = True
                        break
                    if stop_at is None and finished():
                        stop_at = min(now + 0.8, deadline)
                    if stop_at is not None and now >= stop_at:
                        stopped = True
                        break
                    try:
                        proc.wait(timeout=min(0.08, (stop_at or deadline) - now))
                    except subprocess.TimeoutExpired:
                        pass
            finally:
                if proc.poll() is None:
                    with suppress(ProcessLookupError):
                        os.killpg(proc.pid, signal.SIGKILL)
                status = proc.wait()
    return status, expired, stopped


def run_adapter(config: AgentConfig, route: str, proof_socket: Path, prompt: str, output: Path, deadline: float,
                finished: Callable[[], bool], tools: frozenset[str] = TOOLS) -> AdapterResult:
    cli = stored_cli(config.adapter)
    path = output / "transcript.jsonl"
    with isolated_session(cli.executable, _credentials(config.adapter), route, config.adapter, proof_socket,
                          cli.companion, tool_timeout_sec=tool_timeout_sec(config)) as box:
        status, expired, stopped = _run(box, _invocation(config, box.endpoint, tools), prompt, path, deadline,
                                        finished)
    return AdapterResult(version=cli.version, cli_sha256=cli.sha256, exit_status=status, transcript=path.name,
                         expired=expired, stopped=stopped, audit=audit_events(config.adapter, path, tools))
