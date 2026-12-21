#!/usr/bin/env bash
# Build the base image used by the Docker runtime. Jobs mount their own toolchain.
set -euo pipefail
if [[ $# != 1 || $1 != build ]]; then
    echo "Usage: scripts/stage0-container.sh build" >&2
    exit 2
fi
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
exec docker build -t "${REFUTO_STAGE0_IMAGE:-refuto-stage0:base}" - <"$here/stage0.Dockerfile"
