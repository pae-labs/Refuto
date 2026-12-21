#!/usr/bin/env bash
# Run one command in the Stage 0 sandbox. The refuto package ships the sandbox
# as src/refuto/kernel/stage0-sandbox.sh and runs it with bash; this wrapper
# keeps the old path for the shell scripts of this checkout. Usage, runtimes
# and environment variables: see that file.
exec bash "$(dirname "${BASH_SOURCE[0]}")/../src/refuto/kernel/stage0-sandbox.sh" "$@"
