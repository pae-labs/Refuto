# Refuto

[![CI](https://github.com/pae-labs/Refuto/actions/workflows/ci.yml/badge.svg)](https://github.com/pae-labs/Refuto/actions/workflows/ci.yml)
[![Release](https://github.com/pae-labs/Refuto/actions/workflows/release.yml/badge.svg)](https://github.com/pae-labs/Refuto/actions/workflows/release.yml)
[![arXiv](https://img.shields.io/badge/arXiv-2612.29792-b31b1b.svg)](https://arxiv.org/abs/2612.29792)

Refuto tests whether a Lean 4 formalization captures its intended mathematical claim. A proof that assumes both `n < 2` and `5 < n` can pass Lean's checks even though no natural number meets both conditions. Refuto can produce a Lean proof of that contradiction.

Start with a built Lake project to check a theorem's assumptions or look for a counterexample to an open conjecture. To compare a proved theorem with a manuscript, write the claims you expect the project to satisfy in a separate Lean file called a reference.

| Check | What it looks for |
| --- | --- |
| Hypotheses | Contradictory assumptions and predicates that always or never hold |
| Definitions | An instance where a definition disagrees with a reference claim |
| Statement | A proof or refutation of an open statement. For a proved theorem, whether the reference holds and whether an edit can break it while preserving the required theorems |

Lean checks proofs. People still need to check that the test asks the right question. A search can also exhaust its budget without finding a discrepancy. [What a finding establishes](https://github.com/pae-labs/Refuto/blob/main/docs/theory.md) explains the reasoning with the example below. The [Refuto paper](https://arxiv.org/abs/2612.29792v1) gives the formal arguments.

## Install

Refuto runs on Linux with Python 3.14 or newer. Install Git, Bash, GNU sed, bubblewrap and [elan](https://github.com/leanprover/elan) for Lean and Lake. The host must allow bubblewrap to create user namespaces. The example uses Lean 4.34.1 and needs no Mathlib checkout or model account.

### From PyPI

Install the command in an isolated environment with [uv](https://docs.astral.sh/uv/).

```bash
uv tool install --python 3.14 refuto
refuto --help
```

If your shell cannot find `refuto`, run `uv tool update-shell` and open a new terminal. To use the Python API or install with pip, activate a virtual environment instead.

```bash
python3.14 -m venv .venv
source .venv/bin/activate
python -m pip install refuto
```

### From source

To work on Refuto, clone the repository or unpack the source distribution and run the last two commands from its root.

```bash
git clone https://github.com/pae-labs/Refuto.git
cd Refuto
uv sync --locked
source .venv/bin/activate
```

## Try a known discrepancy

The installed command includes a [small Lake project](https://github.com/pae-labs/Refuto/tree/main/src/refuto/examples/minimal). Its definition of evenness accepts every natural number, including 3. Copy it into a new directory and install its pinned toolchain. These commands work from any directory.

```bash
export REFUTO_STAGE0_RUNTIME=bwrap
example=$(mktemp -d)
refuto example "$example/fixture"
cd "$example/fixture"
elan toolchain install "$(cat minimal/lean-toolchain)"
refuto check-toolchain minimal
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

`test`, `audit` and `result` share the same [project exit codes](https://github.com/pae-labs/Refuto/blob/main/docs/pipeline.md#what-does-a-test-result-mean). A completed audit with a blocking finding exits 1. Replay has its own status. Check the counts for failed and unsupported certificates separately.

Look for `Reference/main_contract` in the JSON summary. It has both a proof and a separation. The original definition admits index 1, but the theorem only requires index 0. An edit that rejects 1 keeps the theorem and breaks the reference. [Walk through the two results](https://github.com/pae-labs/Refuto/blob/main/docs/theory.md#why-a-proved-reading-can-also-have-a-separation).

## Test your project

Install the Lean toolchain in your project's `lean-toolchain` file. Check the project root and build the project before testing.

```bash
export REFUTO_STAGE0_RUNTIME=bwrap
refuto check-toolchain /path/to/project
(cd /path/to/project && lake build)
```

To check an optional agent CLI, add `--agent codex`, `--agent claude-code` or `--agent omp` to `refuto check-toolchain`. Without the environment variable, project jobs use Docker and require the [base image](https://github.com/pae-labs/Refuto/blob/main/scripts/stage0-container.sh). Proof checking always uses bubblewrap. See [toolchain diagnostics](https://github.com/pae-labs/Refuto/blob/main/docs/pipeline.md#toolchain-diagnostics).

Give the module before the colon and the full Lean name after it. For example, to test `Foo.main` in module `Foo.Basic`, run

```bash
refuto test /path/to/project --target Foo.Basic:Foo.main --dry-run
refuto test /path/to/project --target Foo.Basic:Foo.main --run-dir /path/to/new-run
```

Choose a fresh run directory outside the project. Omit `--target` to test the entries of a project's [comparator.json](https://github.com/pae-labs/Refuto/blob/main/src/refuto/examples/minimal/minimal/comparator.json). Without a reference, a proved theorem gets only the hypotheses check. Mechanical search is the default and requires no model account.

- [Project inputs, Python API, results and replay](https://github.com/pae-labs/Refuto/blob/main/docs/pipeline.md)
- [Worked command examples and reference authoring](https://github.com/pae-labs/Refuto/blob/main/src/refuto/skills/refuto-test/SKILL.md)
- [Development and testing](https://github.com/pae-labs/Refuto/blob/main/CONTRIBUTING.md)

## Related work

- [Corrigenda](https://github.com/pae-labs/Corrigenda) is a Defects4J-style benchmark of 220 real Lean 4 misformalizations that were fixed in [`formal-conjectures`](https://github.com/google-deepmind/formal-conjectures). Each item pairs the faulty `before` repository with the fixed `after` commit and a blind error label, so it can serve as a source of known misformalizations for checking tools like Refuto.
- [Errata](https://github.com/pae-labs/Errata) is a Defects4J-style benchmark of planted misformalizations: 100 edits to research definitions and 10 unedited false-alarm controls across 10 proved Lean 4 developments. Each edit carries a label (instance-falsifying, theorem-equivalent, or non-equivalent-range-preserving), and the instance-falsifying edits come with frozen Lean 4 witness files, so it can serve as a source of known planted defects for checking tools like Refuto.

## Citation

If you find this work useful, please cite us as:

```bibtex
@misc{he2026refutotestingformalizedmathematics,
      title={Refuto: Testing Formalized Mathematics by Interpretation},
      author={Yifeng He and Xiaoyun Gong and Yinzhe Zhao and Jicheng Wang and Wenbo Chen and Hao Chen},
      year={2026},
      eprint={2612.29792},
      archivePrefix={arXiv},
      primaryClass={cs.PL},
      url={https://arxiv.org/abs/2612.29792},
}
```

## License

Released under the [MIT license](https://github.com/pae-labs/Refuto/blob/main/LICENSE).
