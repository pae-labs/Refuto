# Refuto

Refuto tests whether a Lean 4 formalization captures its intended mathematical claim. For example, a proof that assumes both `n < 3` and `n ≥ 3` can typecheck even though no natural number meets its hypotheses. Refuto can produce a Lean proof of that contradiction.

You can start with a built Lake project. Supply a reference in Lean to compare the project's definitions and theorem statements against a reading of the manuscript.

| Check | What it looks for |
| --- | --- |
| Hypotheses | Contradictory assumptions and predicates that always or never hold |
| Definitions | An instance where a definition disagrees with a reference claim |
| Statement | Whether the proof establishes the reference reading, and whether an edit preserves the proof while breaking that reading |

Lean checks the evidence. A finding about the manuscript still depends on the accuracy of the reference. A search can also exhaust its budget without finding a discrepancy.

## Install

Use Linux, Python 3.14 or newer, [uv](https://docs.astral.sh/uv/), Git, Bash, bubblewrap and [elan](https://github.com/leanprover/elan). Install the Lean toolchain named in your project's `lean-toolchain` file. The included example uses Lean 4.34.1 and requires no Mathlib checkout.

Check the example's prerequisites from the repository root before installing Refuto.

```bash
export REFUTO_STAGE0_RUNTIME=bwrap
scripts/check-toolchain.sh
```

To check another Lake project, pass its root. Add `--agent` only if you plan to use an agent.

```bash
scripts/check-toolchain.sh /path/to/project
scripts/check-toolchain.sh /path/to/project --agent codex
```

The script uses an isolated uv environment and may download locked Python dependencies. It reads the project's `lean-toolchain`, runs Lean and Lake inside each required sandbox, and checks the work directory. It does not build the project or install toolchains. Exit 0 means the required checks passed. Warnings identify optional or setup tools. See [toolchain diagnostics](docs/pipeline-en.md#toolchain-diagnostics) for details.

Install Refuto in the checkout with

```bash
uv sync --locked
source .venv/bin/activate
refuto --help
```

The host must allow bubblewrap to create user namespaces. The default runtime uses Docker for project jobs. To use that default, build the base image with `scripts/stage0-container.sh build` and leave `REFUTO_STAGE0_RUNTIME` unset. Proof checking always uses bubblewrap.

## Try a known discrepancy

Copy the [example project](tests/fixtures/lake/minimal) to a temporary directory. Its definition of evenness accepts every natural number, including 3.

```bash
example=$(mktemp -d)
cp -r tests/fixtures/lake/minimal "$example/fixture"
cd "$example/fixture"
(cd minimal && lake build)
refuto test minimal --reference references.json --edits edits/minimal.toml --dry-run
refuto test minimal --reference references.json --edits edits/minimal.toml \
  --run-dir ../run --jobs 4 -t 60s
```

**Exit 1 is expected for this example.** Look for a counterexample to `Reference/three_not_even`. To inspect the saved summary and recheck the evidence, run

```bash
refuto result ../run --json
refuto replay ../run
```

`result` returns the same exit code as the test. Replay has its own status. Check the counts for failed and unsupported certificates separately.

## Test your project

First run `lake build` in the project. Then run `refuto test /path/to/project --dry-run` to inspect the targets and exclusions. Use `--target Module:theorem` to narrow the selection. Choose a fresh run directory outside the project. Mechanical search is the default and requires no model account.

- [Project inputs, Python API, results and replay](docs/pipeline-en.md)
- [Worked command examples and reference authoring](src/refuto/skills/refuto-test/SKILL.md)
- [Development and testing](CONTRIBUTING.md)

Released under the [MIT license](LICENSE).
