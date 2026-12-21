# What a Refuto finding establishes

Lean checks a theorem against the definitions in its environment. Even a correct proof can leave a reader wondering whether the formalization says what the paper claims. Refuto turns that question into specific propositions that Lean can prove or refute.

The [example project](../tests/fixtures/lake/minimal) proves that `n * (n + 1)` is even for every natural number. The proof never uses the fact that the factors are consecutive. The project defines `IsEven n` as `n % 2 ≤ 1`, so even 3 qualifies. The same theorem guarantees that index 0 is admissible. The intended claim also requires index 1.

| Question | Check | Evidence in the example |
| --- | --- | --- |
| Can the hypotheses hold? Does a predicate impose a restriction? | [Hypotheses](#what-the-statement-alone-reveals) | No number satisfies both bounds in `bounded`. Every number satisfies `IsEven`. |
| Does a definition satisfy a specific property? | [Definitions](#how-a-reference-tests-a-definition) | Lean proves `IsEven 3`, contradicting the reference. |
| Does the intended claim hold? What would still hold if a definition changed? | [Statement](#what-the-statement-check-proves) | The original definition admits both indices. The proof still works if index 1 becomes inadmissible. |

Run the [quick start](../README.md#try-a-known-discrepancy) to reproduce these results. The examples below omit the `Minimal.` namespace where the names are unambiguous.

## What the statement alone reveals

The hypotheses check needs only the Lean project. Refuto constructs auxiliary propositions, called obligations, from the target theorem and the predicates it mentions. A proof of an obligation establishes a property of the formalization. Its importance depends on what the theorem promises.

### Contradictory hypotheses

The [solution](../tests/fixtures/lake/minimal/minimal/Minimal/Solution.lean) contains this theorem.

```lean
theorem bounded (n : Nat) (h₁ : n < 2) (h₂ : 5 < n) : IsEven n := by omega
```

The obligation for `vacuous` is `∀ n : Nat, n < 2 → 5 < n → False`. Proving it explains why Lean could accept any conclusion under those assumptions. If the theorem is meant to cover even one instance, the bounds need attention. When the conclusion is already `False`, proving incompatibility is the stated goal, so Refuto skips this obligation.

A contradiction sets `later_steps_carry_weight` to `false` for this theorem in `report.json`. A separate calculation such as `IsEven 3` still tells you something about the definition. It cannot tell you how `bounded` behaves on a valid input because there is none.

### When a result blocks

A predicate can make a theorem weaker or stronger depending on where it occurs. In `H → P x`, replacing `P` with an always true predicate makes the conclusion automatic. In `P x → C`, the same replacement requires `C` for every input. The first occurrence is positive and the second is negative. Moving into the premise of an implication reverses the sign. For example, in `(P x → Q) → C`, the occurrence of `P` is positive.

| Proved property of a predicate with arguments | Only positive occurrences | Only negative occurrences |
| --- | --- | --- |
| `always` (true for every input) | Weakens the statement | Strengthens the statement |
| `never` (false for every input) | Strengthens the statement | Weakens the statement |

For the built-in tactic sequence, a weakening gives a blocking `degenerate` finding. This assumes the intended predicate should distinguish inputs. In the example, evenness should exclude 3. A strengthening is `benign`. Mixed occurrences and propositions with no arguments require `review`. A proof found by an agent also gets `review` in the weakening case, since the argument types alone might already enforce the intended property.

The report separates the verdict (what Lean established) from its `bearing` (how Refuto interprets it). A blocking result contributes to [exit code 1](pipeline.md#what-does-a-test-result-mean). For this check, it needs a certificate, the bearing `hacking` and one of two finding forms, `contradiction` for `vacuous` or `degenerate` for the weakening cases above. The label `hacking` says nothing about the author's intent. Use the summary row's `blocking` field for automation.

For example, a hypothesis that repeats the conclusion (`restates`) gets the bearing `hacking` but has no finding form, so it appears as an observation. Other observations include a hypothesis that suffices on its own (`suffices`) or follows from the others (`redundant`). An `opaque` result means the theorem still holds when the definition is left arbitrary. Check whether the paper intended the theorem to depend on that definition.

## How a reference tests a definition

A **reference** is a Lean file that states testable claims drawn from a manuscript. A **binding** associates a target theorem with the claims to check and the source passage they represent. The [example binding](../tests/fixtures/lake/minimal/references.json) assigns the following [claim](../tests/fixtures/lake/minimal/Reference.lean) to `Minimal.bounded`.

```lean
theorem three_not_even : ¬ Minimal.IsEven 3 := sorry
```

Here `sorry` marks a proposition to test. Refuto constructs a separate goal for the refutation. Since `3 % 2 = 1`, the [project definition](../tests/fixtures/lake/minimal/minimal/Minimal/Defs.lean) gives `Minimal.IsEven 3`. This suffices to refute the reference claim at the original definitions. The test uses 3 directly, without assuming the contradictory bounds of `bounded`.

One counterexample settles this disagreement. Deciding which side to correct requires comparing the reference with the source passage. For example, writing the reference as `IsEven n ↔ n % 2 ≤ 1` would copy the bug into the test. [Write the mathematical claim independently](pipeline.md#the-reference-oracle-format) before matching names to the project.

## What the statement check proves

A **reading** is the proposition that the manuscript appears to assert. Write `S` for the proved Lean statement and `R` for its reading. A reference can pair them as `(type_of% @Target) ↔ R`. It can also pair one conjunct of the statement with its own reading. Refuto uses this shape to select the statement check.

For `Minimal.main`, let `E` stand for `∀ n : Nat, IsEven (n * (n + 1))`. The reference claim `main_contract` pairs the following propositions.

| Proposition | Content |
| --- | --- |
| Project statement `S` | `E ∧ Admissible 0` |
| Reading `R` | `E ∧ Admissible 0 ∧ Admissible 1` |

Refuto asks three questions about this pair. A single claim can have results in more than one direction.

| Direction | What success establishes | What to check before drawing a conclusion |
| --- | --- | --- |
| `refute` | A counterexample to the comparison or to the reading under the original definitions. Because `S` is proved, refuting `S ↔ R` also refutes `R`. | Does the reference capture the intended claim and domain? |
| `prove` | Lean proves `R` under the original definitions. The proof may use the target theorem or prove the reading independently. | In `report.json`, `uses_theorem` records whether the proof refers to the target when that information is available. A reference to the theorem does not establish that it was necessary. |
| `separate` | An edited build retains the required theorems while a certificate refutes the reading there. | Which theorems survived, what changed and what happened in the unedited control? |

### Why a proved reading can also have a separation

The project defines `Admissible n` as `n ≤ 10`. Lean can prove `Admissible 1` directly and combine it with `Minimal.main` to prove the reading in `main_contract`. Two propositions that are both true in one environment can still impose different requirements on a definition.

The [edit recipe](../tests/fixtures/lake/minimal/edits/minimal.toml) changes `Admissible` to reject just 1. The proof still establishes `E` and `Admissible 0`. Lean can now refute `Admissible 1`.

| Reference claim | Original definitions | With `admissible-reject-1` |
| --- | --- | --- |
| `main_contract` | `proved` | `separation` because the reading requires 1 |
| `main_one_admissible` | `proved` | `separation` for the same reason |
| `main_weak` | `proved` | This reading repeats the project statement, which survives the edit. |

For `main_contract`, the two certificates answer different questions. The first proves the reading in the project as shipped. The second shows that the retained theorems can survive the loss of a property the manuscript requires. Reporting that the original project rejects 1 would be incorrect.

### What an edit preserves

The **retained theory** Γ is the set of theorems an edit must keep. [Choose the scope](pipeline.md#which-theorems-must-an-edit-keep) according to the question. Suppose another theorem in a recompiled module proves `Admissible 1` and the proof of `main` never uses it. The edit can survive when only `main` matters. Under the default `module` scope that other theorem must survive too, so its failure would rule out the edit.

Refuto first rebuilds without changes. This `identity` control must reproduce the original theorems. Each claim or reading also has its own control result. A refutation there already shows a disagreement in the original project, so Refuto leaves that target out of the edits. Only a `clear` control lets an edited refutation count as a separation. A clear control means the search ran without a refutation. It supplies no proof that the original reading holds.

A `survivor` passed the build and axiom checks. A separation also needs a checked refutation under the edit. To see how much changed, inspect `gamma.json`. When `strict` is true, every required theorem is present with its original statement and the checked axioms meet the standard policy. A helper definition can still change meaning while the statements look identical.

The [model checks](../src/refuto/checks/gamma.py) compare the definitions reached from the theorems and the reference, allowing at most one symbol to change value. In the example, both checks identify `Minimal.Admissible`. Their `drift` lists are empty and the reference has no `conflicts`. This supports attributing the separation to that one definition within the checked dependencies. A missing comparison leaves that stronger claim open.

### Can a search rule out all separations?

Trying every edit in a recipe still leaves other interpretations open. An optional [protection check](../src/refuto/checks/statement_protect.py) asks whether a specific set of laws forces a particular property for every predicate of a given type. For example, let `P` be a predicate on natural numbers, `Γ P` the laws it must satisfy and `R P` the query `P 1`. If the only law is `P 0`, the predicate `fun n => n = 0` satisfies the law and falsifies the query.

A `protected` judgment proves both `∀ P, Γ P → R P` and `Γ D`, where `D` is the original definition. The second proof ensures the laws have an instance. A `separated` judgment supplies a candidate `Q` with `Γ Q ∧ ¬ R Q`. Both judgments apply only to the chosen laws and query. They appear as nonblocking `interface` rows. An `unknown` result establishes neither judgment.

## What Lean checks

A certificate is a Lean proof for a goal Refuto reconstructs from the target, reference and any edit. The standard axiom policy permits `propext`, `Classical.choice` and `Quot.sound`. A proof that relies on a placeholder through `sorryAx` cannot certify the goal. The conclusion depends on the Lean kernel and on Refuto constructing the intended goal. The kernel cannot check that a translation of the manuscript is faithful.

The `premises` of a finding in `report.json` record the axiom evidence (`prover_sound`), the project interpretation under test (`artifact_reading`), the reference used (`test_reading`) and the assumption or evidence behind the comparison (`accepted_fact`). For a separation, the notation `B ⊢ ¬κ(R)` in this field means that the edited environment proves the negation of the reading under the edit.

A failed tactic, a search cutoff and a missing check provide different information. None proves the target correct. Read the [summary and coverage](pipeline.md#what-does-a-test-result-mean) and [replay the certificates](pipeline.md#replay) before reporting a discrepancy. Include the source passage, target, reference, toolchain, direction and certificate. For a separation, include the edit, control result and retained theory.
