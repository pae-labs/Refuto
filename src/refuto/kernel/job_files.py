"""Files the host exchanges with a sandboxed command through a directory the command can write.

Code that runs in the sandbox (a certificate, an edited module) can leave anything at any name in its job directory:
a symbolic link to a host file, a FIFO, a device, or a file without end. The host reads and writes such a directory
only with the two functions here, which act on a regular file of the directory itself or fail."""
from __future__ import annotations

import errno
import os
import stat
from pathlib import Path


class NotARegularFile(ValueError):
    """The command left something other than a regular file where the host reads its answer."""


def read_job_file(path: Path, limit: int) -> bytes | None:
    """The first `limit + 1` bytes of the regular file `path`, or None if there is nothing there.

    More than `limit` bytes tell the caller that the file is too large. A symbolic link is not followed, and opening
    a FIFO does not wait for a writer."""
    try:
        fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    except FileNotFoundError:
        return None
    except OSError as exc:
        if exc.errno in (errno.ELOOP, errno.ENXIO):  # a symbolic link; a socket or a device without a driver
            raise NotARegularFile(f"{path.name} is not a regular file") from exc
        raise
    if not stat.S_ISREG(os.fstat(fd).st_mode):
        os.close(fd)
        raise NotARegularFile(f"{path.name} is not a regular file")
    with os.fdopen(fd, "rb") as file:
        return file.read(limit + 1)


def write_job_file(path: Path, data: str | bytes) -> None:
    """Write `data` to a new file at `path`. Whatever was there is removed first, so a link left there is neither
    followed nor kept; a directory there is an error."""
    path.unlink(missing_ok=True)
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o666)
    with os.fdopen(fd, "wb") as file:
        file.write(data.encode() if isinstance(data, str) else data)
