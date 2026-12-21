#!/usr/bin/env bash
# Refuto Stage 0: run one command in the isolated environment.
#
# Usage:
#   stage0-sandbox.sh <none|host> <working dir> [<ro|rw>:<host path>:<path inside>]... -- <command>...
#
# The first argument is the network: `none` for every check, `host` only for
# preparing an upstream. The command sees the listed directories and nothing
# else of the host's data: no home directory and no credentials. The Stage 0
# work directory's `home/` must be among the mounts, at /work/home; it holds
# the Lean toolchains.
#
# REFUTO_STAGE0_RUNTIME chooses how the isolation is made:
#   docker  (default) a container from the image built by `stage0-container.sh
#           build` (REFUTO_STAGE0_IMAGE, default refuto-stage0:base).
#   bwrap   a bubblewrap sandbox with fresh namespaces. The base tools (git,
#           curl, python3, ...) are the host's /usr, mounted read-only; no
#           image is involved, so starting it costs milliseconds. Use it where
#           Docker's storage is slow or Docker is not available.
# Lean is the same in both: the toolchain elan installed under home/.
# REFUTO_STAGE0_NO_HOST_TLS=1 keeps host TLS directories out of the bwrap view.
set -euo pipefail

usage() { sed -n '2,/^set /p' "${BASH_SOURCE[0]}" | sed -e '/^set /d' -e 's/^# \{0,1\}//' >&2; exit 2; }
[ $# -ge 4 ] || usage
net=$1
cwd=$2
shift 2
case $net in none | host) ;; *) usage ;; esac
mounts=()
while [ $# -gt 0 ] && [ "$1" != -- ]; do
  [[ $1 =~ ^(ro|rw):/[^:]*:/[^:]*$ ]] || { echo "stage0-sandbox: bad mount $1" >&2; exit 2; }
  mounts+=("$1")
  shift
done
[ $# -ge 2 ] || usage
shift

runtime=${REFUTO_STAGE0_RUNTIME:-docker}
path_inside=/work/home/.elan/bin:/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin
# Unpacking the Mathlib cache opens many files at once; the default soft limit
# of 1024 is exhausted on a many-core machine.
nofile=524288

case $runtime in
  docker)
    args=(--rm --ulimit "nofile=$nofile:$nofile" --user "$(id -u):$(id -g)"
      -e HOME=/work/home -e "PATH=$path_inside" -w "$cwd")
    [ "$net" = none ] && args+=(--network none)
    for m in "${mounts[@]}"; do
      IFS=: read -r mode host inside <<<"$m"
      if [ "$mode" = ro ]; then args+=(-v "$host:$inside:ro"); else args+=(-v "$host:$inside"); fi
    done
    exec docker run "${args[@]}" "${REFUTO_STAGE0_IMAGE:-refuto-stage0:base}" "$@"
    ;;
  bwrap)
    # Everything is unshared, including the network unless preparing. Only
    # /usr and a few files of /etc come from the host, all read-only.
    args=(--unshare-all --die-with-parent --new-session
      --ro-bind /usr /usr --symlink usr/bin /bin --symlink usr/sbin /sbin
      --symlink usr/lib /lib --symlink usr/lib64 /lib64
      --ro-bind /etc/alternatives /etc/alternatives
      --ro-bind /etc/ld.so.cache /etc/ld.so.cache
      --proc /proc --dev /dev --tmpfs /tmp
      --setenv HOME /work/home --setenv PATH "$path_inside" --chdir "$cwd")
    if [ "${REFUTO_STAGE0_NO_HOST_TLS:-0}" != 1 ]; then
      args+=(--ro-bind /etc/ssl /etc/ssl)
      for extra in /etc/ca-certificates /etc/ca-certificates.conf; do
        [ -e "$extra" ] && args+=(--ro-bind "$extra" "$extra")
      done
    fi
    if [ "$net" = host ]; then
      args+=(--share-net)
      for extra in /etc/resolv.conf /etc/hosts /etc/nsswitch.conf; do
        [ -e "$extra" ] && args+=(--ro-bind "$(realpath "$extra")" "$extra")
      done
    fi
    for m in "${mounts[@]}"; do
      IFS=: read -r mode host inside <<<"$m"
      if [ "$mode" = ro ]; then args+=(--ro-bind "$host" "$inside"); else args+=(--bind "$host" "$inside"); fi
    done
    hard=$(ulimit -Hn)
    if [ "$hard" = unlimited ] || [ "$hard" -ge "$nofile" ]; then ulimit -n "$nofile"; else ulimit -n "$hard"; fi
    exec bwrap "${args[@]}" "$@"
    ;;
  *)
    echo "stage0-sandbox: unknown REFUTO_STAGE0_RUNTIME '$runtime' (docker or bwrap)" >&2
    exit 2
    ;;
esac
