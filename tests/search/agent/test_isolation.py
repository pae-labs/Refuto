from http.server import BaseHTTPRequestHandler
from pathlib import Path
from socketserver import UnixStreamServer
import http.client
import json
import shutil
import socket
import subprocess
import threading
import time

import pytest


class Endpoint(BaseHTTPRequestHandler):
    def log_message(self, format: str, *args: object) -> None:
        pass

    def do_GET(self) -> None:
        self.send_response(200)
        self.end_headers()
        self.wfile.write(b"target-only")


@pytest.mark.skipif(shutil.which("bwrap") is None, reason="requires bubblewrap")
def test_only_session_files_and_routes_are_visible(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    from refuto.search.agent.isolation import isolated_session

    auth = b'{"auth_mode":"chatgpt","tokens":{}}'
    withheld = tmp_path / "withheld.lean"
    withheld.write_text("other target")
    monkeypatch.setenv("OPENAI_API_KEY", "not-for-this-process")
    proof_socket = tmp_path / "proof.sock"
    with UnixStreamServer(str(proof_socket), Endpoint) as server:
        loop = threading.Thread(target=server.serve_forever)
        loop.start()
        try:
            with isolated_session(Path("/usr/bin/python3"), auth, "/target", "codex", proof_socket) as box:
                result = subprocess.run([*box.command, "-c", """
import http.client, os, pathlib, sys, urllib.request
assert pathlib.Path(os.environ['CODEX_HOME'], 'auth.json').is_file()
assert not pathlib.Path(sys.argv[1]).exists()
assert 'OPENAI_API_KEY' not in os.environ
assert urllib.request.urlopen(sys.argv[2], timeout=3).read() == b'target-only'
from urllib.parse import urlsplit
proxy = urlsplit(os.environ['HTTPS_PROXY'])
client = http.client.HTTPConnection(proxy.hostname, proxy.port, timeout=3)
client.request('CONNECT', 'example.org:443')
assert client.getresponse().status == 403
""", str(withheld), box.endpoint], env=box.env, text=True, capture_output=True, timeout=10)
            assert result.returncode == 0, result.stderr
        finally:
            server.shutdown()
            loop.join()


def test_bridge_idle_timeout_bounds_and_extends_slow_tool_calls(tmp_path: Path) -> None:
    from refuto.search.agent.isolation import _Bridge

    class SlowEndpoint(BaseHTTPRequestHandler):
        def log_message(self, format: str, *args: object) -> None:
            pass

        def do_POST(self) -> None:
            length = int(self.headers.get("Content-Length", "0"))
            if length:
                self.rfile.read(length)
            time.sleep(0.15)
            self.send_response(200)
            self.send_header("Content-Length", "2")
            self.end_headers()
            self.wfile.write(b"ok")

    proof_socket = tmp_path / "slow.sock"
    with UnixStreamServer(str(proof_socket), SlowEndpoint) as upstream:
        up_thread = threading.Thread(target=upstream.serve_forever, daemon=True)
        up_thread.start()
        try:
            with _Bridge(0, str(proof_socket), idle_timeout=0.05) as short_bridge:
                short_thread = threading.Thread(target=short_bridge.serve_forever, daemon=True)
                short_thread.start()
                try:
                    conn = http.client.HTTPConnection("127.0.0.1", short_bridge.server_address[1], timeout=1.0)
                    conn.request("POST", "/target", body=b"{}")
                    with pytest.raises((http.client.RemoteDisconnected, ConnectionError, socket.timeout)):
                        conn.getresponse()
                    conn.close()
                finally:
                    short_bridge.shutdown()
                    short_thread.join()

            with _Bridge(0, str(proof_socket), idle_timeout=0.5) as wide_bridge:
                wide_thread = threading.Thread(target=wide_bridge.serve_forever, daemon=True)
                wide_thread.start()
                try:
                    conn = http.client.HTTPConnection("127.0.0.1", wide_bridge.server_address[1], timeout=1.0)
                    conn.request("POST", "/target", body=b"{}")
                    response = conn.getresponse()
                    assert response.status == 200 and response.read() == b"ok"
                    conn.close()
                finally:
                    wide_bridge.shutdown()
                    wide_thread.join()
        finally:
            upstream.shutdown()
            up_thread.join()


@pytest.mark.skipif(shutil.which("bwrap") is None, reason="requires bubblewrap")
def test_isolated_session_forwards_vendor_and_bridge_timeouts(tmp_path: Path) -> None:
    from refuto.search.agent.isolation import isolated_session

    proof_socket = tmp_path / "proof.sock"
    with UnixStreamServer(str(proof_socket), Endpoint) as server:
        loop = threading.Thread(target=server.serve_forever)
        loop.start()
        try:
            claude_auth = b'{"claudeAiOauth":{}}'
            with isolated_session(
                Path("/usr/bin/python3"), claude_auth, "/target", "claude-code", proof_socket, tool_timeout_sec=45,
            ) as default_claude:
                assert "MCP_TOOL_TIMEOUT" not in default_claude.env
                assert "--idle-timeout" not in default_claude.command

            with isolated_session(
                Path("/usr/bin/python3"), claude_auth, "/target", "claude-code", proof_socket, tool_timeout_sec=135,
            ) as wide_claude:
                assert wide_claude.env["MCP_TOOL_TIMEOUT"] == "135000"
                idx = wide_claude.command.index("--idle-timeout")
                assert wide_claude.command[idx + 1] == "135"
                check = subprocess.run(
                    [*wide_claude.command, "-c",
                     "import sys, urllib.request; assert urllib.request.urlopen(sys.argv[1], timeout=3).read() == b'target-only'",
                     wide_claude.endpoint],
                    env=wide_claude.env, text=True, capture_output=True, timeout=10,
                )
                assert check.returncode == 0, check.stderr

            with isolated_session(
                Path("/usr/bin/python3"), b"kimi-token", "/target", "omp", proof_socket, tool_timeout_sec=135,
            ) as mid_omp:
                assert "OMP_MCP_TIMEOUT_MS" not in mid_omp.env
                assert "--idle-timeout" in mid_omp.command
                mcp_read = subprocess.run(
                    [*mid_omp.command, "-c",
                     "import pathlib; print(pathlib.Path('/home/refuto/.omp/agent/mcp.json').read_text())"],
                    env=mid_omp.env, text=True, capture_output=True, timeout=10,
                )
                assert mcp_read.returncode == 0, mcp_read.stderr
                assert "timeout" not in json.loads(mcp_read.stdout)["mcpServers"]["refuto"]

            with isolated_session(
                Path("/usr/bin/python3"), b"kimi-token", "/target", "omp", proof_socket, tool_timeout_sec=615,
            ) as wide_omp:
                assert wide_omp.env["OMP_MCP_TIMEOUT_MS"] == "615000"
                idx = wide_omp.command.index("--idle-timeout")
                assert wide_omp.command[idx + 1] == "615"
                mcp_read = subprocess.run(
                    [*wide_omp.command, "-c",
                     "import pathlib; print(pathlib.Path('/home/refuto/.omp/agent/mcp.json').read_text())"],
                    env=wide_omp.env, text=True, capture_output=True, timeout=10,
                )
                assert mcp_read.returncode == 0, mcp_read.stderr
                assert json.loads(mcp_read.stdout)["mcpServers"]["refuto"]["timeout"] == 615000
        finally:
            server.shutdown()
            loop.join()
