# Refuto sandbox base image. Jobs mount their Lean toolchain read-only.
FROM ubuntu:24.04
RUN apt-get update \
 && DEBIAN_FRONTEND=noninteractive apt-get install -y --no-install-recommends \
      ca-certificates curl git patch xz-utils zstd unzip python3 \
 && rm -rf /var/lib/apt/lists/*
