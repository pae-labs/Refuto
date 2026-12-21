# Refuto

Refuto tests whether a Lean 4 formalization captures its intended mathematical claim. A proof that assumes both `n < 2` and `5 < n` can pass Lean's checks even though no natural number meets both conditions. Refuto can produce a Lean proof of that contradiction.

Start with a built Lake project to check a theorem's assumptions or look for a counterexample to an open conjecture. To compare a proved theorem with a manuscript, write the claims you expect the project to satisfy in a separate Lean file called a reference.

| Check | What it looks for |
| --- | --- |
| Hypotheses | Contradictory assumptions and predicates that always or never hold |
| Definitions | An instance where a definition disagrees with a reference claim |
| Statement | A proof or refutation of an open statement. For a proved theorem, whether the reference holds and whether an edit can break it while preserving the required theorems |

Lean checks proofs. People still need to check that the test asks the right question. A search can also exhaust its budget without finding a discrepancy. [What a finding establishes](docs/theory.md) explains the reasoning with the example below. The [Refuto paper](https://arxiv.org/abs/2612.29792v1) gives the formal arguments.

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

The script uses an isolated uv environment and may download locked Python dependencies. It reads the project's `lean-toolchain`, runs Lean and Lake inside each required sandbox, and checks the work directory. It does not build the project or install toolchains. Exit 0 means the required checks passed. Warnings identify optional or setup tools. See [toolchain diagnostics](docs/pipeline.md#toolchain-diagnostics) for details.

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

`test`, `audit` and `result` share the same [project exit codes](docs/pipeline.md#what-does-a-test-result-mean). A completed audit with a blocking finding exits 1. Replay has its own status. Check the counts for failed and unsupported certificates separately.

Look for `Reference/main_contract` in the JSON summary. It has both a proof and a separation. The original definition admits index 1, but the theorem only requires index 0. An edit that rejects 1 keeps the theorem and breaks the reference. [Walk through the two results](docs/theory.md#why-a-proved-reading-can-also-have-a-separation).

## Test your project

Run `lake build` in the project. Give the module before the colon and the full Lean name after it. For example, to test `Foo.main` in module `Foo.Basic`, run

```bash
refuto test /path/to/project --target Foo.Basic:Foo.main --dry-run
refuto test /path/to/project --target Foo.Basic:Foo.main --run-dir /path/to/new-run
```

Choose a fresh run directory outside the project. Omit `--target` to test the entries of a project's [comparator.json](tests/fixtures/lake/minimal/minimal/comparator.json). Without a reference, a proved theorem gets only the hypotheses check. Mechanical search is the default and requires no model account.

- [Project inputs, Python API, results and replay](docs/pipeline.md)
- [Worked command examples and reference authoring](src/refuto/skills/refuto-test/SKILL.md)
- [Development and testing](CONTRIBUTING.md)

Released under the [MIT license](LICENSE).
