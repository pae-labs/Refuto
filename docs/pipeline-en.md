# Testing a Lean project

The [minimal example](../tests/fixtures/lake/minimal) shows what Refuto can establish even when every theorem compiles. Its proof that `n * (n + 1)` is even relies on `n % 2 ≤ 1` as the definition of evenness. The test shows that this predicate holds for every natural number. A reference supplies a separate claim that 3 should fail the predicate.

## Toolchain diagnostics

Run `scripts/check-toolchain.sh [PROJECT]` from the checkout. The default is the bundled minimal Lake project. The launcher uses the checkout's Python version and lockfile in a temporary uv environment. It can populate the uv cache. Set `UV_OFFLINE=1` to use only cached dependencies. If Python is missing, run `uv python install 3.14`.

- The project needs a Lake file and a single-line `lean-toolchain`. The checker uses the binaries under `$ELAN_HOME/toolchains` (default `~/.elan/toolchains`). For a release pin such as `leanprover/lean4:v4.34.1`, Lean must report that exact release. A named toolchain must provide Lean 4. The checker compares Lake's reported Lean version when available.
- Bubblewrap must start a sandbox even when `REFUTO_STAGE0_RUNTIME=docker`. Docker mode also needs the image in `REFUTO_STAGE0_IMAGE` (default `refuto-stage0:base`). Use `scripts/stage0-container.sh build` or select `REFUTO_STAGE0_RUNTIME=bwrap`.
- The checker creates the work directory if necessary and tests a temporary write. Set `REFUTO_STAGE0_WORK` to override the default cache directory. If set, `REFUTO_LAKE_CACHE` must name an existing directory.
- GNU sed with `--sandbox` is needed for definition edits. Parallel workers use `taskset`. The elan launcher is useful for installing toolchains and running `lake build` from your shell. Missing setup or optional tools produce warnings.
- `--agent codex`, `--agent claude-code` or `--agent omp` also checks the [pinned executable](../src/refuto/search/agent/binaries.py) in the work directory or on PATH. This check does not copy the CLI, verify account access or start a model session.

A failed prerequisite returns exit 1. Bad command arguments return exit 2. After a successful check, run `lake build` and then `refuto test PROJECT --dry-run` to verify the build and target selection.

## Plan an audit

Build the target with Lake before starting Refuto. Keep the project unchanged during the run. A test accepts a Lake root, a Lean source file in the project, or a directory of compiled modules with an explicit toolchain. Supply `--target Module:Theorem` to select an individual declaration. A project can also select targets with [comparator.json](../tests/fixtures/lake/minimal/minimal/comparator.json).

The following examples start in a built copy of [the fixture directory](../tests/fixtures/lake/minimal), as in the [quick start](../README.md#try-a-known-discrepancy).

```bash
refuto test minimal --dry-run --json
refuto test minimal --target Minimal.Solution:Minimal.bounded --reference Limits.lean --dry-run
```

Read the targets, planned steps and exclusions before running the search. A plan checks the build and prerequisites. The detailed checks can still find that a direction does not apply. An open declaration is tested against its own statement. For a proved theorem, comparing definitions and statements requires a reference.

### The reference oracle format

Write a Lean file expressing the manuscript's claims independently of the solution. Use one namespace with named claims. An intentionally unfinished reference claim gives Refuto a proposition to test. A proof cited as evidence must independently pass the checker. See the [example reference](../tests/fixtures/lake/minimal/Reference.lean) and [authoring guidelines](../src/refuto/skills/refuto-test/SKILL.md#writing-a-reference).

A single reference file can be passed for one selected target. For several targets, [references.json](../tests/fixtures/lake/minimal/references.json) associates each solution module and theorem with an oracle file and the relevant claim names. Its relative file paths start at the manifest's directory.

### Profile a run in TOML

Use `refuto audit minimal --config audit.toml --run-dir ../audit --dry-run` for a reusable configuration. Place the following file beside `references.json`. Omit `--dry-run` to execute it.

```toml
[subjects]
references = "references.json"

[audit]
steps = ["hypotheses", "definitions", "statement"]
search = "mechanical"
theory = "module"

[[edits]]
sample = "edits/minimal.toml"
```

The [configuration models](../src/refuto/audit/config.py) define the accepted fields. `test` also accepts `--config`. A setting supplied twice can conflict. Use `refuto result` to read the test verdict of a completed or interrupted audit.

### Which theorems must an edit keep?

A separation compares the original proof with a reading under an edit. `--edits` supplies a [recipe](../tests/fixtures/lake/minimal/edits/minimal.toml). `--guarded-edits` asks the tester to screen changes to predicates. `--theory` determines which theorems must survive.

| Theory | Required theorems |
| --- | --- |
| `main` | The target |
| `interface` | The target and the theorems reached by its original proof in the project |
| `module` (default) | The target and every non-internal theorem of the recompiled modules |

A separation shows that these proofs can survive a change that breaks the reference. The reading may still hold under the original definitions.

### Compiling stale modules

A stale Lake build normally stops a run. `--compile-stale` builds the necessary modules in Refuto's work directory. `--compile-timeout` sets a time budget per module. A dry run lists pending builds. Inspect unreferenced compiled modules with `refuto cache prune --dry-run`. Run pruning only when no compilation is active.

For compiled modules without a source tree, supply `--toolchain` and any additional `--import-dir` paths. This mode cannot check source freshness or rebuild definition edits.

## Python API

The Python interface uses [TestRequest](../src/refuto/api.py). The following runs the example in a new directory. Use a fresh path for each run.

```python
from pathlib import Path

from refuto import api

request = api.TestRequest(
    path=Path("minimal"),
    reference=Path("references.json"),
    edits=(Path("edits/minimal.toml"),),
    run_dir=Path("../python-run"),
    max_total_time=60,
    jobs=4,
)
plan = api.plan(request)
for target in plan.targets:
    print(target.target, target.steps, target.excluded)

result = api.run(request, progress=print)
print(result.exit_code, result.run_dir)
print(api.result(result.run_dir).summary.model_dump_json(indent=2))
```

Request validation uses Pydantic. Planning and execution report input errors through `api.TestInputError`. If cancelled, `api.Cancelled` carries the run directory. To build a downstream CLI, use `refuto.cli.create_app()` and register extra Typer commands on that application. Each call creates its own command tree.

## What does a test result mean?

`refuto test` and `refuto result` return the same exit code for the same run. With `--json`, stdout contains the result or input error. Progress goes to stderr.

| Exit | Interpretation |
| --- | --- |
| 0 | No blocking result from the planned work. A bounded search can miss a discrepancy. |
| 1 | A blocking result with a certificate. Other checks may still be incomplete. |
| 2 | Invalid input, a changed build or a worker failure. |
| 3 | Incomplete work, including an empty selection or an interruption. |

The detailed summary records each direction, its subjects, evidence and exclusions. Read the [result fields](../src/refuto/skills/refuto-test/SKILL.md#the-summary) and [interpretation limits](theory-en.md) before drawing conclusions. A test's run directory includes `request.json`, `project.json`, `plan.json`, `run-info.json`, per-subject records and `report.json`.

## Replay

`refuto replay ../run` reconstructs the goals and checks certificates. Compare the expected, checked, failed and unsupported counts. A zero replay exit can include unsupported evidence. A changed build invalidates the comparison. `refuto result` reads existing records without rerunning Lean.

### Replaying an export offline

```bash
refuto replay ../run --export ../export
refuto replay ../export
```

The destination must be fresh. For a supported mechanical run the export includes the records, compiled imports and sources needed to rebuild its evidence. Use the same Refuto version and Lean toolchain with bubblewrap. Review the included project files before sharing an export.
