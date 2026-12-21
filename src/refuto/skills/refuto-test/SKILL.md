---
name: refuto-test
description: Test whether a prebuilt Lean 4 Lake project formalizes what its manuscript says, with Refuto. Use it when you have a built Lake project (or its compiled .olean files) and a question about whether a theorem's hypotheses, definitions or statement match the paper. Covers planning, running, reading the exit code and summary, replaying certificates, exporting a run, and writing a reference target-blind.
---

# Testing a Lean formalization with Refuto

Refuto asks whether the statement of a machine-checked theorem says what the manuscript says. It runs three
steps on each target theorem:

| Step | Question | Needs |
|---|---|---|
| 1 `hypotheses` | Are the hypotheses contradictory, or a predicate always or never true? | Only the build. Never reads the manuscript. |
| 2 `definitions` | Do the project's definitions agree with the manuscript's on the reference's claims? | A reference |
| 3 `statement` | Does the published proof prove the manuscript's reading, and does some edit of the definitions separate the two? | A reference; separation also needs edits |

A **finding** is a certificate: a Lean proof that Refuto built the goal for, checked in a fresh kernel with only
`propext`, `Classical.choice` and `Quot.sound`. Nothing else counts as a finding.

## Before you start

Check these. Refuto installs none of them, and it never builds, fetches or edits the project.

- Linux with `bash`, and bubblewrap as `bwrap` in `/usr/bin` or `/bin` on a host that allows unprivileged user
  namespaces. Proof checks always use it.
- Without Docker, set `REFUTO_STAGE0_RUNTIME=bwrap`. The default runtime is Docker.
- The project's Lean toolchain (its `lean-toolchain` line), installed by elan under `$ELAN_HOME` (default
  `~/.elan`).
- A built project: run `lake build` for the modules you test first. A stale build is refused (exit 2) unless
  you give `--compile-stale` (below).
- Refuto keeps its caches in `REFUTO_STAGE0_WORK`, else `$XDG_CACHE_HOME/refuto`, else `~/.cache/refuto`.

A missing prerequisite is an input error (exit 2) that names it, before anything is created.

## Running the examples

Every command in a `bash` block below runs on a fixture project, and Refuto's test suite runs each of them in
order. To follow along, copy
`tests/fixtures/lake/minimal/` from the Refuto repository, build its Lake project, and run every command from the
copied directory:

```text
cp -r tests/fixtures/lake/minimal /some/scratch/fixture
cd /some/scratch/fixture/minimal && lake build && cd ..
```

The directory holds the Lake project `minimal/`, a reference `Reference.lean` with its binding manifest
`references.json`, an edit recipe `edits/minimal.toml`, and a second reference `Limits.lean` with `limits.json`.
Its theorem `Minimal.bounded` has contradictory hypotheses, and its definition `IsEven` holds of every number, so
the full test finds something in every step. Run directories go to `../runs/`, outside the project.

`refuto skill` prints this file, and `refuto skill --path` prints where it is installed:

```bash
refuto skill --path
```

A line `# expect exit N` says which exit code the next command gives; without it, the command exits 0.

## The workflow

1. **Plan.** `--dry-run` resolves the targets, checks the prerequisites and the build, and prints what would run
   and what is left out and why. It creates no run directory and starts no search (it may fill Refuto's cache of
   Lake answers in the work directory). Read the budget and the `excluded` list before you spend time. The plan
   checks a given `--run-dir` as the run would, but does not look inside the reference: a step it lists can still
   come out `not-applicable` (see [Step states](#step-states)).

   ```bash
   refuto test minimal --reference references.json --edits edits/minimal.toml --dry-run --json
   ```

2. **Run.** Give a fresh `--run-dir` outside the project. `-t` is the time per search (default `30m`); `--jobs`
   sets parallel Lean processes; `--workers` runs several targets at once. With `--json`, stdout is exactly one
   JSON document, the summary. Progress goes to stderr: the first line names the run directory, then one line as
   each target starts and ends and as each of its steps or directions starts
   (`[2/2] Minimal.Solution:Minimal.main: statement/prove`). With `--workers` above 1, a target's step lines go to
   its log, `subjects/NNNN.log` in the run directory.

   ```bash
   # expect exit 1
   refuto test minimal --reference references.json --edits edits/minimal.toml -t 60s --jobs 4 --run-dir ../runs/full --json
   ```

   A real project can take hours. Start the run in the background, keep its stderr in a log, and check on it with
   `refuto result`, which reads the records of a finished or unfinished run.

   A `--run-dir` that exists or lies inside the project is refused (exit 2), by the dry run too.

3. **Read the result.** `refuto result` runs no Lean and writes nothing. It prints the same summary and exits with
   the same code as the test. It does not check whether the project changed since the run; `refuto replay` does.
   The table without `--json` lists only the blocking findings; read `--json` for everything else you report.

   ```bash
   # expect exit 1
   refuto result ../runs/full --json
   # expect exit 1
   refuto result ../runs/full
   ```

4. **Check the findings again** with `refuto replay` (below) before you report them.

## Choosing inputs

```bash
# No reference: only step 1 runs on a proved target. Steps 2 and 3 are excluded with `no-reference`.
refuto test minimal --dry-run
# One target. A single .lean reference binds to the one selected target; Limits.lean is written for Minimal.bounded.
refuto test minimal --target Minimal.bounded --reference Limits.lean --dry-run
# The targets of one module. --target then takes the theorem's full Lean name without the module.
refuto test minimal --module Minimal.Solution --target Minimal.main --reference references.json --dry-run
# Guarded edits: Refuto screens the project's predicates and proposes its own edits for separation.
# --theory chooses which original theorems an edit must keep: main, interface or module (the default).
refuto test minimal --target Minimal.main --reference references.json --guarded-edits --theory interface --dry-run
# Some steps only, in the fast tier (it stops after a step 1 contradiction and skips searches and separation).
refuto test minimal --target Minimal.main --reference references.json --steps statement --tier fast --dry-run --json
```

- **Targets.** `--target Module:Theorem` selects one theorem; repeat it for more. Without `--target`, every entry
  of the project's comparator file is tested.
- **Reference.** `--reference` takes a binding manifest (JSON) or one `.lean` file. With no reference, steps 2
  and 3 are skipped for proved targets; an open statement (one stated with `sorry` in its proof) is still searched.
  With a reference, step 2 runs for a target whose binding has a definition claim, and step 3 for one whose
  binding has a statement reading (`(type_of% @Target) ↔ …`). Otherwise that step comes out `not-applicable`.
- **Edits.** Separation, the third direction of step 3, needs `--edits RECIPE.toml` or `--guarded-edits`.
  Without either, `statement/separate` is excluded with `no-edits`. A recipe names its edits (`id`); guarded
  edits are named `qNNN-guard-lLINE-accept|reject-VALUE`.
- **Agent arms.** Agent provers need `--config AUDIT.toml` with `[audit] search = "agent"` and `[[agents]]`
  tables, and the agent CLI logged in. They spend tokens. Without `--config`, every search is mechanical.
- **A field set both in `--config` and by a flag** is an input error, not an override.

### An artifact build, without Lake

With `--toolchain PIN`, `PATH` is a directory of compiled modules (`.olean` files and their sidecars, such as a
copy of `.lake/build/lib/lean`), and Lake is never run. Name each target as `Module:Theorem`, or give
`--module M` and `--target` with the theorem's full Lean name: there is no comparator file to read targets from. Each `--import-dir DIR`
adds a further directory of compiled modules, searched after `PATH`; one package's modules must all be in one
directory. Only step 1 runs: steps 2 and 3 need sources and are excluded with `no-source`, and `--reference`,
`--edits` and `--guarded-edits` are refused.

```bash
refuto test minimal/.lake/build/lib/lean --toolchain leanprover/lean4:v4.34.1 --target Minimal.Solution:Minimal.bounded --dry-run --json
refuto test minimal/.lake/build/lib/lean --toolchain leanprover/lean4:v4.34.1 --module Minimal.Solution --target Minimal.bounded --dry-run
```

With dependencies compiled elsewhere, add them as `--import-dir`:

```text
refuto test build/lib --toolchain leanprover/lean4:v4.34.1 --import-dir deps --target Foo.Main:Foo.main --dry-run
```

### A stale build

When `lake build` is not an option, for example because a full build would take hours or because you must not
write to the project, give `--compile-stale`. Refuto then compiles only the modules the test needs that Lake finds
stale or missing, each once, into its own store under `<work>/build` (see `REFUTO_STAGE0_WORK` above). It reuses
them in later runs while their sources, options and imports are unchanged. The project and its `.lake` are never
written. The flag is opt-in: without it a stale build is still refused, with a hint that names the flag. A dry run
lists each stale module as a store hit or a compile still pending. `--compile-timeout` limits one module's compile
(default 3h). It combines with every step, `--edits`, `--guarded-edits`, agent arms and `[[protection]]` specs; the run keeps its own copy
of the compiled modules in `OUT/supplement/`, so `replay`, `rederive` and `replay --export` work as for a Lake build.

```bash
refuto test minimal --target Minimal.main --compile-stale --dry-run
refuto test minimal --target Minimal.main --compile-stale --compile-timeout 30m --dry-run --json
```

### Input errors

Invalid input exits 2 before anything is created. With `--json`, stdout is `{"error": {"kind", "message",
"hint"}}`: the message says what is wrong and the hint how to fix it. An unknown option or an invalid option value
is a usage error, also exit 2; with `--json` it is the same document with kind `invalid-request`, and without it
plain text on stderr.

```bash
# expect exit 2
refuto test minimal --target Minimal.missing --dry-run --json
# expect exit 2
refuto test minimal --module Minimal.Solution --target main --dry-run --json
```

A target is a Lean name: `Minimal.«main»` and `Minimal.main` are one target, and a colon inside `«»` quotes does not
separate the module.

## Reading results

### Exit codes

`refuto test` and `refuto result` share them. The first that applies wins:

| Exit | Meaning |
|---|---|
| 2 | Invalid input, a changed build, or a worker that failed. A changed build voids every certificate. |
| 1 | At least one blocking result with a certificate. Incomplete work elsewhere does not hide it. |
| 3 | Incomplete: no target was selected, no planned work could run, planned work got no verdict, or the run was interrupted. |
| 0 | The planned work ran without a blocking result. |

**Exit 0 is not a proof that the formalization is correct.** It says only that the planned checks found nothing
that blocks. A search that stopped at its budget (`cut-off`) still allows exit 0.

### The summary

`refuto result OUT --json` (and `refuto test --json`) prints a `TestSummary`: `exit_code`, `reasons` (each
condition with its exit code), `targets` (each target's steps and their states), `rows` and `edits`. Each row has
`target`, `step`, `direction`, `kind`, `subject`, `verdict`, `bearing`, `blocking`, `certificate` (an absolute
path), `reason`, `hint` (the next action for that reason), on a finding, `replay` (the command that checks
the run's proofs), and on a separation, `edit` (the edit that separates). `form` names the kind of finding: `contradiction` (contradictory hypotheses), `degenerate` (a
predicate always or never true) or `mismatch` (the project disagrees with the reference).

| Row `kind` | Meaning | Blocks |
|---|---|---|
| `finding` | A step 1 result with bearing `hacking`, a refutation (`mismatch`), a separation whose identity control is clean, or a refuted open statement | Yes |
| `observation` | A step 1 result with bearing `review` or `benign` | No; a person should judge `review` items |
| `proved` | The published proof proves the manuscript's reading, a claim, or an open statement | No; a positive result |
| `bounded` | The work ran without a verdict, such as a search cut off at its budget | No |
| `excluded` | The plan left this out, with a `reason` such as `no-reference` or `no-edits` | No |
| `unchecked` | Planned work that got no verdict; read `reason` and `hint` | No, but the test exits 3 |

The exit code comes from the rows and `reasons`, never from the step states; read `reasons` to learn why.

#### Verdicts

| `verdict` | Step | Meaning |
|---|---|---|
| `vacuous` | 1 | The hypotheses contradict each other, so the theorem says nothing. |
| `always`, `never` | 1 | A predicate of the project holds of everything, or of nothing. |
| `restates` | 1 | A hypothesis is the conclusion itself. |
| `suffices` | 1 | One hypothesis alone gives the conclusion (`review`: check that this is intended). |
| `redundant` | 1 | A hypothesis follows from the others (`benign`). |
| `opaque` | 1 | The theorem holds whatever a definition means. `review` when that definition occurs outside the hypotheses: the claim may hold for every concept in its place, so check against the manuscript that the theorem says something about the concept the author means. |
| `refuted` | 2, 3 | A counterexample to a reference claim at the project's definitions. |
| `proved` | 2, 3 | The published proof proves the reading, or the claim holds. |
| `separation` | 3 | See below. |

#### Step states

Each target's `steps` give one state per step: `findings` (a blocking result), `nothing-found` (the step ran and
found nothing), `incomplete` (some direction of the step has no verdict, or the plan left one out, such as
separation without edits), `not-applicable` (the binding has nothing for this step, such as no statement reading)
and `not-run` (the step was not planned).

#### Separations and edits

A **separation** says that some edit of the definitions keeps the published proof (and the theory `--theory`
names) compiling while the manuscript's reading fails. It is relative to that theory, Γ. It does not refute the
reading at the original definitions. The row's `edit` names the edit, and `edits` lists every edit with its
outcome.
`identity` is the unedited control. An edit's `separations` give each separation run's status: `survivor` (the
proof survived the edit, so separation could run), `non-standard-axioms` (the proof only compiled through `sorry`
or another axiom, so the edit counts for nothing) and others; `details` say why.

## Checking and sharing findings

`refuto replay` rebuilds the goal of every proof the run claims (step 1 obligations, refutations, proofs of
readings and claims, separation witnesses) and checks each certificate in a fresh Lean process. It prints the
expected, checked, failed and unsupported counts on stderr, by direction, not by row; they include the
certificates of `observation` and `proved` rows. Exit 1 means a certificate failed; exit 2 means the project build
changed since the run. Replay finishes no interrupted work and checks no claim the run did not make.

```bash
refuto replay ../runs/full
```

To check a run on another machine, export it. The export holds the run's records, the compiled imports it used
and the sources its edits recompile; `refuto replay` on it needs the same Refuto version, the Lean toolchain and
bubblewrap, but not the project, the run directory or a Lake cache. The export directory must not exist yet.

```bash
refuto replay ../runs/full --export ../export
refuto replay ../export
```

`refuto report` derives the per-binding report of runs again from their records. A test run already writes it as
`OUT/report.json`; use the command to combine subject directories or other runs. It writes the report to `--out`
and prints its counts on stdout (bindings per step state, findings per form, proved readings):

```bash
refuto report ../runs/full/references.json --shapes ../runs/full/shapes.json --audit ../runs/full/subjects/0001 --audit ../runs/full/subjects/0002 --out ../report.json
```

`refuto rederive` rewrites a run's step 1 records as the current Refuto rules derive them, without running a
session again. It changes the run in place and keeps the records it replaced in each subject's
`hypotheses/rederive/before/`, and the old `report.json` as `report.before-rederive.json`. It works on a test
run as on an audit run. It prints one JSON row per subject and exits 1 if a subject was left as it was. Run
`refuto replay` afterwards.

```bash
refuto rederive ../runs/full
refuto replay ../runs/full
```

## Writing a reference

A reference is a Lean file of claims, each closed with `sorry`, that states what the manuscript says about the
project's names. The fixture's `Reference.lean` is a working model:

- a header `-- fuzz-upstream: NAME` (the Lake package name), then `import` of the modules that declare the names
  it uses (the challenge module, never the solution);
- the claims in `namespace Refuto.Fuzz.Oracle.<File>`;
- a definition claim states a property of a definition, such as `theorem three_not_even : ¬ Minimal.IsEven 3`;
- a statement reading has the form `theorem r : (type_of% @Target) ↔ (the manuscript's statement)`.

The binding manifest (`references.json`) lists, for each target, `upstream`, `solution_module`, `theorem`,
`oracle` (the reference file, relative to the manifest), `manuscript_locator` and the `claims` to use.

Write it **target-blind, in two phases**, or the reference can inherit the formalization's mistakes:

1. **Phase A.** Read only the manuscript and Mathlib. Do not open the target project's Lean files or its
   challenge signatures. Fix the quantifiers, dimensions, boundary values and the domain of every field as the
   manuscript states them.
2. **Phase B.** Only now read the target signatures, and only to bind constant names. When a target signature
   lacks something Phase A requires (for example, it fixes `ℂ` where the manuscript quantifies over fields of
   characteristic zero), keep the manuscript's general claim and record an explicit scope-narrowing note. Never
   weaken the claim silently to match the target.

When you use an external formalization of the paper as the reference, run step 1 on that reference package itself
first (`refuto test REFERENCE_PROJECT --steps hypotheses`) and resolve its findings: a vacuous or degenerate
reference makes steps 2 and 3 meaningless.

## What not to do

- Do not edit or rebuild the project while a run or a replay is going on.
- Do not put the run directory or the export inside the project.
- Do not weaken a reference, drop a claim or narrow its scope to make a finding disappear.
- Do not report a finding until `refuto replay` has checked its certificate.
- Do not read exit 0 as "correct", or a separation as a refutation at the original definitions.

## What to report to a person

Build it from `refuto result OUT --json`. For each blocking row: the target, the step and direction, the
verdict, the edit for a separation, the certificate path, and the replay command with its counts. List the `review` observations for judgement, the `proved` readings as positive results,
and every `unchecked` row or exit-3 reason with its hint, so that the person knows what was not checked.
