"""`refuto cache`: the store of modules `--compile-stale` compiled (docs/pipeline-en.md, "Compiling stale modules")."""
from __future__ import annotations

from typing import Annotated

import typer

app: typer.Typer = typer.Typer(help="Manage Refuto's store of compiled modules.", no_args_is_help=True)


def _size(n: int) -> str:
    scaled = float(n)
    for unit in ("B", "KB", "MB", "GB"):
        if scaled < 1000 or unit == "GB":
            return f"{scaled:.0f} {unit}" if unit == "B" else f"{scaled:.1f} {unit}"
        scaled /= 1000
    raise AssertionError("unreachable")


@app.command("prune")
def prune(
    dry_run: Annotated[bool, typer.Option("--dry-run", help="List what would be deleted, and delete nothing.")] = False,
    json_output: Annotated[bool, typer.Option("--json", help="Print the report as JSON.")] = False,
) -> None:
    """Delete the compiled modules, views and Lake file copies of `<work>/build/` that no recorded run references.

    A run references the store while its `supplement/` exists: it keeps its own links to the compiled files, so
    pruning never changes what a run replays. A later test compiles a pruned module again. Run it while no test is
    compiling."""
    from ..kernel.supplemental_build import Store, store_root

    report = Store(store_root()).prune(dry_run=dry_run)
    if json_output:
        print(report.model_dump_json(indent=2))
        return
    verb = "would delete" if dry_run else "deleted"
    print(f"store: {report.store} ({_size(report.bytes_before)})")
    print(f"{verb} {len(report.removed)} compiled modules, {len(report.removed_views)} views and "
          f"{report.removed_lake_copies} copies of Lake files, "
          f"{_size(report.bytes_freed)}; kept {len(report.kept)} modules for {len(report.runs)} runs")
