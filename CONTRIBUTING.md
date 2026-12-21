# Contributing to Refuto

Run the checks from the repository root with Python 3.14 and uv.

```bash
uv sync --locked
uv run ruff check src tests
uv run mypy
uv run python -m pytest -q tests -rs
```

The default suite covers the Python components and builds and installs the wheel in an isolated environment. It reports skipped integration tests. For a full test of the installed command, install the example's Lean toolchain with elan and make sure bubblewrap works on the host.

```bash
export REFUTO_STAGE0_RUNTIME=bwrap
export REFUTO_FUZZ_LEAN=1
uv run python -m pytest -q tests/install
```

`ELAN_HOME` defaults to `~/.elan`. Set `REFUTO_MATHLIB` to the absolute path of a built Lake project providing Mathlib to enable the additional Mathlib cases. The `local_lean` tests run a local executable directly and only run when `REFUTO_LEAN` names it. Compatibility tests can use `REFUTO_OLD_ELAN` for additional toolchains.

The [CI workflow](https://github.com/pae-labs/Refuto/blob/main/.github/workflows/ci.yml) builds a source distribution and a wheel. Both the Python and Lean jobs test this wheel. The Lean job checks that `audit` and `result` agree on a blocking finding, copies the bundled example with `refuto example`, checks its toolchain and runs all three steps and certificate replay.

## Publishing a release

The [release workflow](https://github.com/pae-labs/Refuto/blob/main/.github/workflows/release.yml) accepts a tag matching `v` followed by the version in `pyproject.toml`. It runs the same CI workflow on the tagged commit. The `pypi` environment publishes the tested files through trusted publishing only after both jobs pass. The publishing job has no build step.

To check local release files, run `uv build` into an empty `dist/` directory and set `REFUTO_TEST_DIST=dist` for the installation tests above. With that variable set, the tests require the files in that directory. Without it they build a fresh distribution.

Include a small, self-contained regression case with each fix. For changes to certificates, exercise both the original check and replay. For changes to search, check how the candidate keys, recorded configuration, stopping rules and coverage bounds change. Preserve an explicit distinction between an exhausted search and a runner failure.

The project CLI uses Typer. Keep the Python API independent of the command line. Use typed functions and Pydantic records for serialized data. Prefer small callable interfaces or protocols for search extensions. Use semantic commit messages and PR titles.
