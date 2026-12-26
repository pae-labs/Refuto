# Testing a Lean project

Refuto plans checks against a particular Lean build, searches for proofs and counterexamples, and records the evidence for replay. Keep the project unchanged throughout a run and its replay. The [quick start](../README.md#try-a-known-discrepancy) runs a complete example. [What a finding establishes](theory.md) explains the mathematics behind each result.

## How a test runs

| Stage | What Refuto does | Where to look |
| --- | --- | --- |
| Plan | Resolve targets, check the toolchain and build, and identify checks the inputs allow. | `--dry-run --json` shows the plan without starting the search. A test saves `request.json`, `project.json` and `plan.json`. |
| Classify | Ask Lean for the types of the reference claims. Match statements and individual conjuncts to their readings. Send the other claims to the definitions check. | `shapes.json` records how Refuto classified the claims. A planned step can turn out to have no applicable claims. |
| Search | Construct goals for each target. Try to prove obligations, refute claims, prove readings or test edits as applicable. | `subjects/` holds the attempts and certificates for each target. `run-info.json` records run settings. |
| Report | Combine the records for each theorem and its reference claims. Derive the summary and exit code. | `report.json` holds the detailed report. `refuto result OUT --json` reads existing records, including partial runs. |
| Replay | Reconstruct the claimed goals and check the saved proofs in fresh Lean processes. | `refuto replay OUT` reports checked, failed and unsupported certificates by direction. |

For example, the [binding manifest](../src/refuto/examples/minimal/references.json) assigns `three_not_even` to `Minimal.bounded`. The plan allows both reference checks. Once Lean reads the claim, Refuto sees a property of `IsEven` and runs the definitions check. The reference gives no alternative statement for `bounded` itself, so the statement check is `not-applicable`.

### Who chooses the question and who checks the answer?

Refuto sets the goal before asking a prover to work on it. For `three_not_even`, the prover has to show that the project's rule accepts 3. Proving that 3 is odd under some other definition would leave the goal unanswered. This is the division of work in [Figure 4 of the paper](https://arxiv.org/pdf/2612.29792v1#page=13).

Mechanical search is the default. It tries small examples, samples inputs by type and runs built-in Lean proof procedures called tactics. An optional agent can propose tactics for a fixed goal and use Lean's diagnostics to revise them. Refuto checks submissions in isolation. A fresh Lean process reconstructs the goal and checks the proof, including which axioms it depends on. An agent's explanation cannot change the verdict.

The statement proof search works with Lean core. If the project's search path contains a compiled `Mathlib.Tactic.Tauto` or `Aesop` module, Refuto also tries the corresponding `tauto` or `aesop` tactic. The run records this choice in `plan.json` so replay reconstructs the same proof. Imports that the project or reference requests explicitly still need to be available.

This relies on the project build, Refuto's rules for constructing goals, Lean's kernel and the axiom check. Recording hashes lets Refuto detect changes to the compiled files. It does not independently establish that the build was correct. [The other audit premises](theory.md#what-lean-checks) concern the meaning of the claim and the evidence a reviewer brings.

## Toolchain diagnostics

Run `refuto check-toolchain [PROJECT]` after [installing Refuto](../README.md#install). With no project argument it checks the toolchain pinned by the bundled example. Use `refuto example DIR` to copy the project, references and edit recipe into a new directory. The command refuses an existing destination.

To check prerequisites before installation from a source tree, run `scripts/check-toolchain.sh [PROJECT]`. This launcher runs the same check with the project's Python version and lockfile in a temporary uv environment. It can populate the uv cache. Set `UV_OFFLINE=1` to use only cached dependencies. If Python is missing, run `uv python install 3.14`.

- The project needs a Lake file and a single-line `lean-toolchain`. The checker uses the binaries under `$ELAN_HOME/toolchains` (default `~/.elan/toolchains`). For a release pin such as `leanprover/lean4:v4.34.1`, Lean must report that exact release. A named toolchain must provide Lean 4. The checker compares Lake's reported Lean version when available.
- Bubblewrap must start a sandbox even when `REFUTO_STAGE0_RUNTIME=docker`. Docker mode also needs the image in `REFUTO_STAGE0_IMAGE` (default `refuto-stage0:base`). Run `scripts/stage0-container.sh build` from the source tree or select `REFUTO_STAGE0_RUNTIME=bwrap` for a standalone installation.
- The checker creates the work directory if necessary and tests a temporary write. Set `REFUTO_STAGE0_WORK` to override the default cache directory. If set, `REFUTO_LAKE_CACHE` must name an existing directory.
- GNU sed with `--sandbox` is needed for definition edits. Parallel workers use `taskset`. The elan launcher is useful for installing toolchains and running `lake build` from your shell. Missing setup or optional tools produce warnings.
- `--agent codex`, `--agent claude-code` or `--agent omp` also checks the [pinned executable](../src/refuto/search/agent/binaries.py) in the work directory or on PATH. This check does not copy the CLI, verify account access or start a model session.

A failed prerequisite returns exit 1. Bad command arguments return exit 2. After a successful check, run `lake build` in the project and [select a theorem](#plan-an-audit).

## Plan an audit

A test accepts a Lake root, a Lean source file in the project, or a directory of compiled modules with an explicit toolchain. For a project without a target list, supply `--target Module:Theorem`. Use the theorem's full Lean name, including its namespace. Repeat the flag to select more theorems. With no explicit targets, the default configuration reads [comparator.json](../src/refuto/examples/minimal/minimal/comparator.json) in the project root.

The following examples start in a built copy of [the fixture directory](../src/refuto/examples/minimal), as in the [quick start](../README.md#try-a-known-discrepancy).

```bash
refuto test minimal --target Minimal.Solution:Minimal.main --dry-run --json
refuto test minimal --target Minimal.Solution:Minimal.bounded --reference Limits.lean --dry-run
refuto test minimal --reference references.json --edits edits/minimal.toml --dry-run --json
```

Inspect each target's `steps` and `excluded`. Under the standard policy, a proof may depend on three axioms, `propext`, `Classical.choice` and `Quot.sound`. A placeholder (`sorry`) in the proof leaves the statement open. If the statement itself contains an unfinished term, Refuto reports `unfinished-statement` and skips it.

| Target and inputs | What the full test can check |
| --- | --- |
| Proved theorem without a reference | Hypotheses only |
| Proved theorem with a reference | Hypotheses, applicable definition claims and statement comparisons. Separation also needs edits. |
| Open conjecture with a complete statement | Hypotheses and a search for a refutation of the conjecture itself. Agent mode can also seek a proof. |
| Target whose proof relies on a custom axiom, with a reference | Refuto records the extra assumptions. The statement proof goal is conditional, as explained [below](#read-the-evidence-for-one-claim). |

To run the plan, remove `--dry-run` and give a fresh `--run-dir` outside the project. The time limit `-t` applies to each search. The mechanical hypotheses check of a target counts as one search: reading the statement and trying every obligation share the limit, and each Lean file in it is also stopped after 15 minutes. Obligations without a verdict when the time runs out leave the check incomplete. In agent mode, `[[agents]]` limits the sessions, and only the 15-minute file limit applies to the rest of this check. For claims with parameters, mechanical search generates inputs from their Lean types where possible. A closed claim such as `three_not_even` needs just one comparison. `--jobs` controls parallel Lean processes and `--workers` controls concurrent targets.

### The reference oracle format

Keep the reference independent of the implementation. Both approaches in [Section 4.1 of the paper](https://arxiv.org/pdf/2612.29792v1#page=13) keep definition bodies and proofs out of sight.

- In a **signature-guided** transcription, use the names and types of the project's declarations as you write the claims.
- In a **target-blind** transcription, write down the manuscript's claim first. Decide which objects it covers, whether it says “all” or “some,” and which boundary cases it includes. Only then look up the project's names and types to connect the two.

The second approach helps catch restrictions that a type alone can hide. For example, if the manuscript covers all integers but the project accepts only natural numbers, record the missing negative cases. The [authoring guide](../src/refuto/skills/refuto-test/SKILL.md#writing-a-reference) gives the steps.

An oracle is the Lean file containing those claims. In the example, the [challenge module](../src/refuto/examples/minimal/minimal/Minimal/Challenge.lean) declares the theorem signatures. The [solution module](../src/refuto/examples/minimal/minimal/Minimal/Solution.lean) supplies proofs under the same names. Import the challenge in the reference. Refuto loads the solution when trying to prove the reading from the theorem.

```lean
-- fuzz-upstream: minimal
import Minimal.Challenge

namespace Refuto.Fuzz.Oracle.Reference

theorem three_not_even : ¬ Minimal.IsEven 3 := sorry

theorem main_contract : (type_of% @Minimal.main) ↔
    ((∀ n : Nat, Minimal.IsEven (n * (n + 1))) ∧ Minimal.Admissible 0 ∧ Minimal.Admissible 1) := sorry

end Refuto.Fuzz.Oracle.Reference
```

Use the Lake package name in the header, one module per import line and a single namespace. Start each claim with `theorem NAME` at the beginning of a line and close it with `:= sorry`. These placeholders supply goals. Every certificate must pass the checker independently. See the [complete reference](../src/refuto/examples/minimal/Reference.lean) for the other readings used by the example.

A single reference file can be passed for one selected target. For several targets, [references.json](../src/refuto/examples/minimal/references.json) associates each solution module and theorem with an oracle file and the relevant claim names. Its relative file paths start at the manifest's directory.

### Reuse a configuration with TOML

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
selection = "hand"
```

The [configuration models](../src/refuto/audit/config.py) define the accepted fields. `test` also accepts `--config`. Specify each setting in one place. For example, supplying `--reference` when the configuration already sets `subjects.references` is an input error.

A project audit prints the path to `report.json` and returns the [test verdict](#what-does-a-test-result-mean). CI can use that exit code directly. For example, running the configuration above on the example project exits 1 because the checks found discrepancies. A successful `--dry-run` exits 0. Use `refuto result ../audit --json` to inspect a completed or interrupted audit.

### Which theorems must an edit keep?

Use `--edits` to run the hand-written changes in a [single recipe](../src/refuto/examples/minimal/edits/minimal.toml). The Python `TestRequest.edits` field works the same way. Use `--guarded-edits` to have Refuto propose changes to a predicate at individual inputs.

In a TOML configuration, `selection = "hand"` reads only the recipe. Choose `"generated"` for the companion catalog or `"all"` for both. These last two choices require `generated/<recipe-name>.toml` beside the recipe. If you omit `selection`, Refuto includes the catalog when present and accepts a standalone recipe containing hand-written edits when absent.

`--theory` determines which theorems must survive.

| Theory | Required theorems |
| --- | --- |
| `main` | The target |
| `interface` | The target and the theorems reached by its original proof in the project |
| `module` (default) | The target and every non-internal theorem of the recompiled modules |

The unedited `identity` run checks that the same process reproduces the original theorems. For every separation, inspect the edit, the retained theory and [the control for that particular reading](theory.md#what-an-edit-preserves). A reading can hold under the original definitions and fail under the edit.

### Measure the search on planted edits

A `[planted]` table audits one recipe instead of the project's theorems. Each edit is planted in the definitions, and the audit records whether the search refutes a claim of the reference under it.

```toml
[planted]
sample = "sample.toml"       # the edit recipe
reference = "Reference.lean" # the claims to search
selection = "hand"
# control = "control.toml"   # extra edits that are not in the recipe
```

Paths are relative to the configuration. The recipe's `[solution]` must name a proved theorem of the built project. The definitions step requires the reference to import a module of `[mutation].chain`. The default `selection = "all"` requires `generated/<recipe-name>.toml` beside the recipe; `"hand"` reads only the recipe. `"guarded"` reads `generated/guarded/<recipe-name>.toml`, and `"folded"` reads both generated files.

To steer the search of a guarded edit toward the value it changes, select guarded edits and set `guided`. It affects only the mechanical definitions search, and has no effect on the edits of `"hand"`, `"generated"` or `"all"`.

```toml
[planted]
sample = "sample.toml"
reference = "Reference.lean"
selection = "guarded" # or "folded"
guided = true
```

The unedited `identity` run must search the reference and find nothing. The audit exits 2, and its other rows should not be read, in any of these cases:

- the identity run refutes a claim
- the identity run is incomplete or broken, for example because every agent session failed
- the original proof does not compile in the identity run
- the project build changed

Otherwise a finished audit exits 0, whether or not edits were detected. This includes edits whose search got no verdict, so look for `search-incomplete` rows before counting an edit as undetected. `refuto result` gives the same exit code for the run. If an error stops the audit before it writes `report.json`, the audit fails with that error and `refuto result` refuses the directory with exit 2.

The rows are in `definitions/<recipe-name>/planted.tsv` and `statement/separate/<recipe-name>/separation.json`. `--max-total-time` (default 15m) and `--iterations` apply to each edit in each step, so an audit of both steps can take about twice as long as one step. `refuto replay` compiles each edit again from the saved recipe and rechecks the recorded refutations ([Replay](#replay)).

### Compiling stale modules

A stale Lake build normally stops a run. `--compile-stale` builds the necessary modules in Refuto's work directory. `--compile-timeout` sets a time budget per module. A dry run lists pending builds. Inspect unreferenced compiled modules with `refuto cache prune --dry-run`. Run pruning only when no compilation is active.

For compiled modules without a source tree, supply `--toolchain` and any additional `--import-dir` paths. Select targets explicitly. A proved theorem gets only the hypotheses check in this mode. Refuto cannot check source freshness and rejects reference files and edits.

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

`refuto test`, `refuto audit` and `refuto result` use the same exit codes for project runs. [Planted audits](#measure-the-search-on-planted-edits) have their own meaning for these codes, which `audit` and `result` share. With `test --json` or `result --json`, stdout contains the result or input error. Progress goes to stderr. When several conditions apply, the first matching row wins. The summary lists all applicable conditions in `reasons`.

| Exit | Interpretation |
| --- | --- |
| 2 | Invalid input, a changed build or a worker failure. |
| 1 | A blocking result with a certificate. Other checks may still be incomplete. |
| 3 | Incomplete work, including an empty selection or an interruption. |
| 0 | No blocking result from the planned work. A bounded search can miss a discrepancy. |

### Read the evidence for one claim

For automation, use the versioned JSON summary from `refuto result OUT --json` and check its `schema_version`. The detailed files in the run directory, including `report.json`, are useful for inspecting individual proofs and search bounds. Their layout can change between releases.

In `refuto result ../run --json`, look in `rows` for `subject` equal to `Reference/main_contract`. The `prove` row has verdict `proved` and no edit. The `separate` row names the edit `admissible-reject-1` and has verdict `separation`. Follow each row's `certificate` to the proof. [The two goals use different definitions](theory.md#why-a-proved-reading-can-also-have-a-separation).

Use `blocking` to decide whether a row contributes to exit 1. Check `observation` rows marked `review` against the manuscript. For `excluded` and `unchecked` rows, read `reason` and `hint` to see which work the plan omitted or could not finish. The [summary reference](../src/refuto/skills/refuto-test/SKILL.md#the-summary) lists the row kinds and verdicts.

For the evidence behind a `proved` row from a statement comparison, find the theorem in `report.json` under `bindings`, then open the `proved` list of its `statement` step. First check the binding's `foreign_axioms`. If it lists extra axioms, Refuto asks whether the project statement **implies** the reference, without citing the project's proof. Success means “if the project statement holds, so does the reference.” You still need a proof of the project statement to draw that conclusion.

For a target proved under the standard policy, `proved` establishes the reference at the original definitions. A true `uses_theorem` means the proof refers to the target. A false value means it proves the reference independently. A missing or null value leaves that question open. Even a proof that cites the theorem can use other facts, as the [index 1 example](theory.md#why-a-proved-reading-can-also-have-a-separation) shows.

### How much did the search cover?

A `bounded` row can accompany exit 0. For the search bounds, open `report.json` and follow `bindings` → `claims` → `searches`. Each search names its target and records the candidate count and stopping reason. Where available, `checked_through` gives the largest size through which every generated candidate was checked. `complete` refers to that generator's catalog.

The `decided` field describes the evidence for candidates within that bound. With `decide`, Lean established the claim for each unrefuted candidate. With `tactic-chain`, the tactics may simply have failed to refute some candidates. Neither result covers objects outside the catalog.

## Replay

`refuto replay ../run` reconstructs the goals and checks certificates. Compare the expected, checked, failed and unsupported counts. A zero replay exit can include unsupported evidence. A changed build invalidates the comparison. `refuto result` reads existing records without rerunning Lean.

### What the replay of a search certificate shows

A certificate of the mechanical search is a Lean file, `findings/<key>.lean`, and replay treats it as untrusted code. For each one it does the following:

1. It rebuilds the claim from the saved reference and requires the certificate to have exactly the rendered imports, reference and closing report.
2. It runs the certificate once in the sandbox, in a fresh temporary directory outside the run, and takes only the proof term it leaves.
3. It checks that term in a second Lean process, which runs none of the certificate's code. The kernel must accept it as a proof of the negated claim, from the three standard axioms only. Lean's exit status, its report and a verdict file with a random number of this check must agree.
4. It renders the candidate again from the assignment in `findings.tsv` (or `separation.json`) and requires the certificate's theorem to be that text.

A failed check gives the first Lean error as the reason. A timeout is reported as a timeout. If the sandbox itself fails, replay stops with an error, because that says nothing about the certificate.

So a confirmed certificate proves the claim false. Step 4 adds that the claim is false at the recorded objects. `assignments.tsv`, beside `recheck.tsv`, says how far step 4 went, and replay prints how many certificates were not fully compared:

| Value | What was compared |
| --- | --- |
| `rebuilt` | The whole theorem equals the candidate of the recorded assignment. Only the time limits are read from the certificate. |
| `object-not-rebuilt` | The same, except for an object that a bounded lookup in the catalog did not find. The certificate does pass one term for that binder. That the term is the recorded object is not checked. |
| `other-version` | Another version of Refuto, or other search settings, made the candidate, and its text differs from what this version renders. The refutation is checked. The recorded assignment is not. |

A certificate that differs from its recorded assignment in any other way is rejected.

No refutation at an edit is accepted from the build output the run left. Replay applies each edit to a fresh copy of the sources and compiles it again, from the saved recipe for a planted audit. `refuto replay RUN TARGET_SET --overlay DIR` is the exception: it uses the directory you give.

Replay trusts its inputs that state the claims: the saved references, plan and recipe in the run directory, the project's sources and build, and the Lean toolchain. A reference can run Lean code when it is read. Review these files before you replay a run from someone else.

### Replaying an export offline

```bash
refuto replay ../run --export ../export
refuto replay ../export
```

The destination must be fresh. For a supported mechanical run the export includes the records, compiled imports and sources needed to rebuild its evidence. Use the same Refuto version and Lean toolchain with bubblewrap. Review the included project files before sharing an export.
