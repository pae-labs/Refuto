"""Proof views share one content-addressed store: concurrent views must not race on it."""
from __future__ import annotations

import hashlib
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

from refuto.kernel.proof_view import _check_snapshot, _place

FILES: int = 200
VIEWS: int = 16


def _view(base: Path, n: int) -> None:
    sources = sorted((base / "src").iterdir())
    entries = {Path(f.name): hashlib.sha256(f.read_bytes()).digest() for f in sources}
    stage = base / f"view-{n}"
    stage.mkdir()
    for f in sources:
        _place(f, stage / f.name, entries[Path(f.name)], 0o444, base / "store")
    _check_snapshot(stage, entries)


def test_concurrent_views_share_objects(tmp_path: Path) -> None:
    (tmp_path / "src").mkdir()
    (tmp_path / "store").mkdir()
    for i in range(FILES):
        (tmp_path / "src" / f"f{i}").write_bytes(hashlib.sha256(str(i).encode()).digest() * 4096)
    with ProcessPoolExecutor(VIEWS) as pool:
        for done in [pool.submit(_view, tmp_path, n) for n in range(VIEWS)]:
            done.result()
    objects = list((tmp_path / "store").iterdir())
    assert len(objects) == FILES
    assert all(obj.stat().st_nlink == VIEWS + 1 for obj in objects)
