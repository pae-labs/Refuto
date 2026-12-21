"""Mount only a vendor executable and its login into a fresh Linux namespace."""
from __future__ import annotations

import ipaddress
import json
import shutil
import socket
import socketserver
import ssl
import subprocess
import sys
import threading
from collections.abc import Iterator
from contextlib import contextmanager, suppress
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path
from select import select
from tempfile import TemporaryDirectory
from typing import Literal

AdapterName = Literal["codex", "claude-code", "omp"]
HOSTS: dict[AdapterName, frozenset[str]] = {
    "codex": frozenset({"chatgpt.com", "auth.openai.com"}),
    "claude-code": frozenset({"api.anthropic.com", "platform.claude.com", "claude.ai"}),
    "omp": frozenset({"api.kimi.com"}),
}
AUTH_PATH: dict[AdapterName, str] = {"codex": ".codex/auth.json", "claude-code": ".claude/.credentials.json"}
PROXY_PORT: int = 19041
MCP_PORT: int = 19042
IDLE_TIMEOUT: int = 120
VENDOR_TOOL_TIMEOUT: dict[AdapterName, int] = {"codex": 60, "claude-code": 60, "omp": 600}
SOCKET: str = "/gateway.sock"
PROOF_SOCKET: str = "/proof.sock"


@dataclass(frozen=True)
class IsolatedSession:
    command: tuple[str, ...]
    env: dict[str, str]
    endpoint: str


def _relay(one: socket.socket, two: socket.socket, timeout: float = IDLE_TIMEOUT) -> None:
    peers = {one: two, two: one}
    try:
        while peers:
            ready, _, _ = select(list(peers), [], [], timeout)
            if not ready:
                return
            for source in ready:
                destination = peers[source]
                if data := source.recv(65536):
                    destination.sendall(data)
                else:
                    del peers[source]
                    with suppress(OSError):
                        destination.shutdown(socket.SHUT_WR)
    except (ConnectionError, TimeoutError):
        return


def _connect_headers(client: socket.socket, allowed: frozenset[str]) -> str | None:
    data = bytearray()
    while not data.endswith(b"\r\n\r\n") and len(data) < 8192:
        chunk = client.recv(1)
        if not chunk:
            return None
        data += chunk
    first = data.split(b"\r\n", 1)[0].split(b" ")
    if len(first) != 3 or first[0] != b"CONNECT" or not data.endswith(b"\r\n\r\n"):
        return None
    hostname, sep, port = first[1].decode("ascii", errors="replace").rpartition(":")
    return hostname if sep and port == "443" and hostname in allowed else None


def _tls_prefix(client: socket.socket, hostname: str) -> bytes | None:
    """Let OpenSSL parse the ClientHello. Relay it only to the matching vendor."""
    incoming, outgoing = ssl.MemoryBIO(), ssl.MemoryBIO()
    context = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
    matched = False
    parsed = False

    def server_name(_sock: ssl.SSLSocket | ssl.SSLObject, name: str | None, _ctx: object) -> None:
        nonlocal matched, parsed
        parsed = True
        matched = name == hostname

    context.set_servername_callback(server_name)
    probe = context.wrap_bio(incoming, outgoing, server_side=True)
    prefix = bytearray()
    while len(prefix) < 65536:
        chunk = client.recv(min(4096, 65536 - len(prefix)))
        if not chunk:
            return None
        prefix.extend(chunk)
        incoming.write(chunk)
        try:
            probe.do_handshake()
        except ssl.SSLWantReadError:
            if not parsed:
                continue
        except ssl.SSLError:
            pass  # No certificate is configured: this connection is only a parser.
        return bytes(prefix) if matched else None
    return None


def _vendor_socket(host: str, timeout: float = IDLE_TIMEOUT) -> socket.socket:
    for family, kind, protocol, _, addr in socket.getaddrinfo(host, 443, type=socket.SOCK_STREAM):
        if not ipaddress.ip_address(str(addr[0])).is_global:
            continue
        conn = socket.socket(family, kind, protocol)
        conn.settimeout(5)
        try:
            conn.connect(addr)
        except OSError:
            conn.close()
            continue
        conn.settimeout(timeout)
        return conn
    raise ConnectionError(f"no public vendor address is reachable for {host}")


class _Gateway(socketserver.ThreadingUnixStreamServer):
    daemon_threads = True

    def __init__(self, path: Path, profile: AdapterName, idle_timeout: float = IDLE_TIMEOUT) -> None:
        self.allow = HOSTS[profile]
        self.idle_timeout = idle_timeout
        super().__init__(str(path), _GatewayHandler)


class _GatewayHandler(socketserver.BaseRequestHandler):
    server: _Gateway
    request: socket.socket

    def handle(self) -> None:
        timeout = self.server.idle_timeout
        self.request.settimeout(5)
        try:
            host = _connect_headers(self.request, self.server.allow)
            if host is None:
                self.request.sendall(b"HTTP/1.1 403 Forbidden\r\nContent-Length: 0\r\n\r\n")
                return
            try:
                conn = _vendor_socket(host, timeout)
            except OSError:
                self.request.sendall(b"HTTP/1.1 502 Bad Gateway\r\nContent-Length: 0\r\n\r\n")
                return
            with conn:
                self.request.sendall(b"HTTP/1.1 200 Connection Established\r\n\r\n")
                prefix = _tls_prefix(self.request, host)
                if prefix is not None:
                    self.request.settimeout(timeout)
                    conn.sendall(prefix)
                    _relay(self.request, conn, timeout)
        except (ConnectionError, TimeoutError):
            return


class _Bridge(socketserver.ThreadingTCPServer):
    daemon_threads = True

    def __init__(self, port: int, target: str, idle_timeout: float = IDLE_TIMEOUT) -> None:
        self.target = target
        self.idle_timeout = idle_timeout
        super().__init__(("127.0.0.1", port), _BridgeHandler)


class _BridgeHandler(socketserver.BaseRequestHandler):
    server: _Bridge
    request: socket.socket

    def handle(self) -> None:
        timeout = self.server.idle_timeout
        with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as gateway:
            gateway.connect(self.server.target)
            gateway.settimeout(timeout)
            self.request.settimeout(timeout)
            _relay(gateway, self.request, timeout)


def _inside(argv: list[str]) -> int:
    idle_timeout = IDLE_TIMEOUT
    if len(argv) >= 2 and argv[0] == "--idle-timeout":
        idle_timeout = int(argv[1])
        argv = argv[2:]
    with (_Bridge(MCP_PORT, PROOF_SOCKET, idle_timeout) as mcp,
          _Bridge(PROXY_PORT, SOCKET, idle_timeout) as proxy):
        for bridge in (mcp, proxy):
            threading.Thread(target=bridge.serve_forever, daemon=True).start()
        return subprocess.call(argv)


@lru_cache(maxsize=1)
def _runtime() -> tuple[str, ...]:
    python = Path("/usr/bin/python3")
    stdlib = subprocess.check_output([python, "-IS", "-c", "import sysconfig; print(sysconfig.get_path('stdlib'))"],
                                     env={}, text=True, timeout=5).strip()
    paths = (stdlib, "/usr/lib/x86_64-linux-gnu", "/usr/lib64")
    return ("--ro-bind", str(python.resolve()), str(python),
            *(item for path in paths for item in ("--ro-bind", path, path)))


@contextmanager
def isolated_session(cli: Path, auth: bytes, route: str, profile: AdapterName,
                     proof_socket: Path, companion: Path | None = None,
                     *, tool_timeout_sec: int | None = None) -> Iterator[IsolatedSession]:
    if not route.startswith("/") or not proof_socket.is_socket():
        raise ValueError("the proof endpoint must use a private Unix socket")
    if tool_timeout_sec is not None and tool_timeout_sec <= 0:
        raise ValueError("tool_timeout_sec must be positive")
    bwrap = shutil.which("bwrap")
    if bwrap is None:
        raise RuntimeError("agent search requires Linux bubblewrap")
    idle_timeout = max(IDLE_TIMEOUT, tool_timeout_sec or 0)
    override_ms = (tool_timeout_sec * 1000
                   if tool_timeout_sec is not None and tool_timeout_sec > VENDOR_TOOL_TIMEOUT[profile] else None)
    with TemporaryDirectory(prefix="refuto-agent-", dir="/tmp") as tmp:
        root = Path(tmp)
        home = root / "home"
        endpoint = f"http://127.0.0.1:{MCP_PORT}{route}"
        if profile in AUTH_PATH:
            secret = home / AUTH_PATH[profile]
            secret.parent.mkdir(parents=True, mode=0o700)
            secret.touch(mode=0o600)
            secret.write_bytes(auth)
        else:
            agent_dir = home / ".omp" / "agent"
            agent_dir.mkdir(parents=True, mode=0o700)
            mcp = agent_dir / "mcp.json"
            mcp.touch(mode=0o600)
            server: dict[str, str | int] = {"type": "http", "url": endpoint}
            if override_ms is not None:
                server["timeout"] = override_ms
            mcp.write_text(json.dumps({"mcpServers": {"refuto": server}}), encoding="utf-8")
        with _Gateway(root / "gateway.sock", profile, idle_timeout) as gateway:
            loop = threading.Thread(target=gateway.serve_forever, kwargs={"poll_interval": 0.02})
            loop.start()
            try:
                helper = ("--ro-bind", str(companion.resolve()), "/codex-code-mode-host") if companion is not None else ()
                bridge_args = ("--idle-timeout", str(idle_timeout)) if idle_timeout > IDLE_TIMEOUT else ()
                bound = (bwrap, "--unshare-all", "--die-with-parent", "--new-session", "--cap-drop", "ALL",
                         *_runtime(), "--symlink", "usr/bin", "/bin", "--symlink", "usr/lib", "/lib",
                         "--symlink", "usr/lib64", "/lib64", "--proc", "/proc", "--dev", "/dev", "--tmpfs", "/tmp",
                         "--dir", "/work", "--chdir", "/work", "--bind", str(home), "/home/refuto",
                         "--ro-bind", str(root / "gateway.sock"), SOCKET,
                         "--ro-bind", str(proof_socket), PROOF_SOCKET,
                         "--ro-bind", "/etc/ssl/certs/ca-certificates.crt", "/etc/ssl/certs/ca-certificates.crt",
                         "--ro-bind", str(Path(__file__).resolve()), "/bridge.py",
                         "--ro-bind", str(cli.resolve()), "/agent", *helper,
                         "--", "/usr/bin/python3", "-I", "/bridge.py", *bridge_args, "/agent")
                proxy = f"http://127.0.0.1:{PROXY_PORT}"
                env = {"HOME": "/home/refuto", "PATH": "/usr/bin:/bin", "LANG": "C.UTF-8", "TERM": "dumb",
                       "CODEX_HOME": "/home/refuto/.codex", "CLAUDE_CONFIG_DIR": "/home/refuto/.claude",
                       "HTTPS_PROXY": proxy, "HTTP_PROXY": proxy, "NO_PROXY": "127.0.0.1,localhost",
                       "CLAUDE_CODE_DISABLE_NONESSENTIAL_TRAFFIC": "1", "ENABLE_CLAUDEAI_MCP_SERVERS": "false",
                       "CLAUDE_CODE_DISABLE_ARTIFACT": "1", "DISABLE_AUTOUPDATER": "1"}
                if profile == "claude-code" and override_ms is not None:
                    env["MCP_TOOL_TIMEOUT"] = str(override_ms)
                if profile == "omp":
                    env["PI_CODING_AGENT_DIR"] = "/home/refuto/.omp/agent"
                    env["KIMI_API_KEY"] = auth.decode("utf-8")
                    env["SSL_CERT_FILE"] = "/etc/ssl/certs/ca-certificates.crt"
                    if override_ms is not None:
                        env["OMP_MCP_TIMEOUT_MS"] = str(override_ms)
                yield IsolatedSession(bound, env, endpoint)
            finally:
                gateway.shutdown()
                loop.join()


if __name__ == "__main__":
    raise SystemExit(_inside(sys.argv[1:]))
