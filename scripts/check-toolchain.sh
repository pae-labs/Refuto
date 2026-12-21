#!/usr/bin/env bash
# Run the checkout's diagnostics without installing Refuto into the user's environment.
set -euo pipefail

if [[ $(uname -s) != Linux ]]; then
    echo '[FAIL] Refuto requires a Linux host with bubblewrap.' >&2
    exit 1
fi
if ! command -v uv >/dev/null; then
    echo '[FAIL] Install uv from https://docs.astral.sh/uv/ and put it on PATH.' >&2
    exit 1
fi
printf '[OK] %s\n' "$(uv --version)"
root=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
unset VIRTUAL_ENV PYTHONPATH
if ! python=$(cd "$root" && uv python find --no-python-downloads); then
    echo "[FAIL] Run uv python install $(<"$root/.python-version") and retry." >&2
    exit 1
fi
exec uv run --quiet --project "$root" --isolated --locked --no-dev --no-python-downloads \
    --python "$python" -- python -I "$root/scripts/check_toolchain.py" "$@"
