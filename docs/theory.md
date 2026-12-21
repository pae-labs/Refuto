# What a Refuto finding establishes

The [example project](../tests/fixtures/lake/minimal) proves that the product of two consecutive natural numbers is even. The same argument also proves that 3 is “even” by the project's definition.

The reason is in [one line of Lean](../tests/fixtures/lake/minimal/minimal/Minimal/Defs.lean). The project calls a number even if the remainder after division by 2 is **at most 1**. Every natural number passes that test. The usual definition requires the remainder to be **exactly 0**.

Refuto can get Lean to prove that the project's rule accepts 3. A reader checks whether the author meant ordinary evenness. If so, 3 is a counterexample to the claim that the definition captures what the author meant.

| Question | What to look for |
| --- | --- |
| Could the theorem hold for a trivial reason? | [Step 1](#what-the-statement-alone-reveals) checks whether the assumptions can hold and whether a condition accepts everything or nothing. |
| Does a definition give the wrong answer on a particular input? | [Step 2](#how-a-reference-tests-a-definition) compares it with a property taken from the manuscript. |
| What does the theorem actually guarantee? | [Step 3](#what-the-statement-check-proves) tests an open statement directly or asks what a proved statement requires of its definitions. |

The [quick start](../README.md#try-a-known-discrepancy) reproduces the example. Section and proposition numbers below refer to [*Refuto: Testing Formalized Mathematics by Interpretation*, arXiv:2612.29792v1](https://arxiv.org/abs/2612.29792v1). Sections 2 and 3 of the paper explain the reasoning. [How a test runs](pipeline.md#how-a-test-runs) covers the implementation in Section 4.

## What connects a Lean proof to a claim on paper?

A **reading** is the informal meaning someone assigns to the Lean text. Here the reader takes `IsEven` to mean ordinary evenness. A **reference** is a separate Lean file that records testable consequences of that reading. The file can contain a mistake of its own. In a report, a **binding** connects a theorem with its reference claims and the passage they came from.

The paper calls an independent piece of evidence an **accepted fact**. It might be a calculation, a published theorem or a fact about the intended inputs. In this example, dividing 3 by 2 leaves remainder 1. That calculation gives us a reason to expect a particular answer without looking at the project's code.

### What Lean checks

A **certificate** is a Lean proof of a specific claim. Refuto sets the goal before asking a prover to solve it. Lean's kernel, the part of Lean that verifies proofs, checks the proof against that goal. A reviewer still has to ask whether the test and the project refer to the same mathematics.

Proposition 2 lists four premises. The `premises` fields in `report.json` help a reviewer locate the evidence for each one.

| Premise | Question for the reviewer | Report field |
| --- | --- | --- |
| P1. Soundness | Can we rely on the proof checker and its assumptions? Which facts did the proof take for granted (its axioms)? | `prover_sound` |
| P2. Project reading | Does the project's `IsEven` mean ordinary evenness on every intended input? | `artifact_reading` |
| P3. Test reading | Did the test use the right definition, the number 3 and the intended domain? Did it ask for the right property? | `test_reading` |
| P4. Accepted fact | What independent reason do we have to say that 3 is odd? | `accepted_fact` |

When the checked result conflicts with the accepted fact, at least one premise fails. If P1, P3 and P4 hold, the project's reading fails. A mistranscribed reference could instead break P3. A check that introduces no second transcription, such as the contradiction test below, has no separate P3 to verify.

A reading is faithful only if the formal and intended meanings agree across all the relevant statements and instances. One disagreement can refute it. Any finite list of matching examples on the natural numbers leaves room for a rule that differs at the next untested number (Proposition 3).

## What the statement alone reveals

Step 1 asks Lean to prove consequences of the theorem's wording. These extra questions are called **proof obligations**. Refuto can ask them without reading a manuscript. A reviewer still needs to decide whether the answers conflict with the intended claim.

### Contradictory hypotheses

The [example theorem](../tests/fixtures/lake/minimal/minimal/Minimal/Solution.lean) says that any natural number less than 2 and greater than 5 is even.

```lean
theorem bounded (n : Nat) (h₁ : n < 2) (h₂ : 5 < n) : IsEven n := by omega
```

No number meets both conditions. The proof of that fact would let Lean accept any conclusion about such a number. Refuto reports `vacuous`. To call this a defect, check that the intended assumptions admit at least one case. A theorem whose purpose is to show that two conditions are incompatible can be perfectly useful. Refuto skips this check when the stated conclusion is already `False`.

A contradiction sets `later_steps_carry_weight` to `false` for this theorem in `report.json`. The calculation at 3 still tests the definition of evenness. It tells us nothing about a valid input to `bounded`, because there is none.

### When a result blocks

A **predicate** is a rule that says whether an input qualifies. Suppose it accepts everything. Compare these promises.

- “Every product of consecutive numbers qualifies.” This becomes automatic.
- “Every number that qualifies has property C.” This now requires C for every number, including ones that the intended rule would have excluded.

The paper calls this distinction **polarity** (Definition 10 and Corollary 3). A conclusion starts positive. An assumption starts negative. Negating a condition or moving to the “if” side of an implication reverses the sign. When Refuto cannot assign one sign safely, for example inside “if and only if,” it marks the position as mixed.

| What Lean proves | Only positive occurrences | Only negative occurrences |
| --- | --- | --- |
| `always` accepts every input | Weakens the promise | Strengthens the promise |
| `never` rejects every input | Strengthens the promise | Weakens the promise |

When the promise weakens, Refuto's built-in proof procedures can flag a `degenerate` predicate automatically. Check which input the intended rule would treat differently. For `always`, name one that should fail. For `never`, name one that should pass. A condition might already follow from the input type. For example, “nonnegative” holds for every natural number.

The report's `bearing` field describes how Refuto treats the result. A strengthening is `benign`. Mixed positions, both signs, and propositions with no arguments call for `review`. An agent's proof in the weakening case also goes to review. The label `hacking` makes no claim about intent. A blocking Step 1 result needs that label, a certificate and a finding form of `contradiction` or `degenerate`. Use [`blocking`](pipeline.md#what-does-a-test-result-mean) for automation.

A hypothesis can simply repeat the conclusion (`restates`), suffice on its own (`suffices`) or follow from the others (`redundant`). An `opaque` result means the theorem still holds however the definition is chosen. These are observations. Even `restates`, which has the label `hacking`, has no blocking finding form.

## How a reference tests a definition

Step 2 checks a property of the original definition. The [example reference](../tests/fixtures/lake/minimal/Reference.lean) says “3 is not even.” Lean writes “not” as `¬`.

```lean
theorem three_not_even : ¬ Minimal.IsEven 3 := sorry
```

The placeholder `sorry` tells Refuto which proposition to test. A proof that depends on that placeholder cannot serve as evidence. Refuto asks for a separate proof that the claim leads to a contradiction. Since `3 % 2 = 1` and `1 ≤ 1`, the project's definition accepts 3. This is a direct discrepancy at the original definition.

The [manifest](../tests/fixtures/lake/minimal/references.json) binds this test to `Minimal.bounded`. That association selects claims to check. It does not require 3 to satisfy the theorem's bounds.

In agent mode, Refuto can also try to prove a definition claim that it could not refute. A proof covers exactly the property and domain written in the reference. A proof about all natural numbers covers infinitely many inputs, but a reference that copied the project's `≤ 1` mistake would still pass. [Write the reference independently](pipeline.md#the-reference-oracle-format) to reduce that risk.

## What the statement check proves

Step 3 asks different questions depending on whether Refuto can rely on a proof of the target. An **open** statement has no proof that Refuto accepts under the [axiom policy](pipeline.md#plan-an-audit). The word “open” here describes the Lean declaration. The mathematical problem could already be settled.

### When the statement is open

Suppose a conjecture claims a property for every positive integer, but the Lean statement allows zero. A counterexample at zero refutes the Lean statement. It leaves the conjecture about positive integers untouched. If the counterexample meets every intended assumption, it may be a genuine disproof.

Refuto looks for a refutation of the statement itself, even without a reference. In agent mode it can also seek a proof without using the target as a premise. A checked refutation blocks the test. A proof goes to review. Either result can settle the formal question. The paper calls this a **settlement** when it conflicts with the accepted status of the public problem (Definition 9). A problem's recorded open status alone cannot rule out a new discovery.

There is a separate case when a proof relies on extra axioms and the user supplies a reference. Refuto can prove that **if** the project statement holds, **then** the reference follows. That leaves the “if” to be established. Check [`foreign_axioms`](pipeline.md#read-the-evidence-for-one-claim) before describing a `proved` result.

### When the statement is proved

The [example solution](../tests/fixtures/lake/minimal/minimal/Minimal/Solution.lean) makes two promises. It says that products of consecutive numbers are even and that index 0 is allowed. The reference claim `main_contract` adds a requirement about index 1.

| Claim | Product is even | Index 0 allowed | Index 1 allowed |
| --- | --- | --- | --- |
| Project theorem `Minimal.main` | Required | Required | Unspecified |
| Reference `main_contract` | Required | Required | Required |

Call the proved statement `S` and the reference proposition `R`. The reference file pairs them as `(type_of% @Minimal.main) ↔ R`. The arrow means “if and only if.” A reference can also compare a single clause of a statement joined by “and.”

Why doesn't proving equivalence settle the question? One direction, “if R then S,” is free because we already have a proof of S. In the other direction, “if S then R,” we can supply that same proof of S. So proving the equivalence amounts to proving R under the current definitions (Proposition 5). It tells us nothing about whether the theorem required index 1.

### Why a proved reading can also have a separation

The project defines `Admissible n` as `n ≤ 10`. Index 1 qualifies because 1 is at most 10. Lean can combine this calculation with the theorem to prove the reference. In the report, a “proved reading” means a proof of this formal transcription.

Now change the rule to reject just 1. The [edit recipe](../tests/fixtures/lake/minimal/edits/minimal.toml) calls this change `admissible-reject-1`. The theorem still holds because it requires only index 0. The reference fails. That combination is a **separation**.

| Reference claim | Original rule | Rule that rejects 1 |
| --- | --- | --- |
| `main_contract` | `proved` | `separation` because the reference requires 1 |
| `main_one_admissible` | `proved` | `separation` for the same reason |
| `main_weak` | `proved` | The claim repeats the theorem, so it survives too. |

Read each result with the definition it used. A `refuted` result concerns the original project. A `proved` result rules out a refutation of that same goal under the same assumptions, even if the proof never cites the target. A `separation` concerns a replacement. Finding no certificate settles none of these questions.

### What an edit preserves

Imagine giving someone a list of rules for writing a replacement. If they can obey every rule and still reject index 1, those rules cannot guarantee that 1 is allowed. This is the paper's **test by interpretation**. Any consequence of the rules has to hold for every replacement that obeys them. One replacement that breaks the proposed consequence is enough to rule it out (Propositions 1 and 6).

The **retained theory** specifies what can vary and which requirements must still hold. A **model** gives each variable part a concrete meaning that satisfies all the requirements. Here the original rule and the rule that rejects 1 are two possible meanings for `Admissible`. The paper adapts Padoa's method by comparing two such models to see what the requirements leave open.

<details>
<summary>How to read the notation in Figure 2 and the report</summary>

The paper uses “interpretation” for a translation of symbols that preserves all the stated rules. Any proof from those rules still works after translation. A model is the special case where the translated rules can all be proved in Lean with the base library.

| Notation | In this example |
| --- | --- |
| Artifact theory `T_A` | Keep the project's actual definitions. For `bounded`, try to choose a number that meets both assumptions. |
| Theory `T = (Σ, Γ)` for the replacement | Allow the rule named `Admissible` to vary. The symbols to fill in are Σ and the requirements to keep are Γ. |
| Original interpretation `ι` and alternative model `κ` | Use the rule “at most 10” or the replacement that also excludes 1. |
| Reference `R` and its original instance `R₀` | Ask for the extra guarantee about 1, first as a requirement on any rule and then with the project's rule filled in. |
| `B ⊢ ¬κ(R)` in `accepted_fact` | Lean and its base library can prove that the reference fails with the replacement. |
| `T ⊬ R` | The retained requirements alone cannot prove the reference. This conclusion needs a valid model and a consistent base. |

</details>

The [scope](pipeline.md#which-theorems-must-an-edit-keep) matters. Suppose another theorem in the same module explicitly guarantees that index 1 is allowed. If we keep only `main`, the replacement works. If we keep both theorems, it fails. Adding requirements can rule out replacements. It cannot create new ones for the same symbols (Proposition 7).

There are three distinct conclusions to check before reporting a separation.

| Conclusion | Evidence needed |
| --- | --- |
| The reference fails after the edit. | A checked refutation in the edited build. For Refuto to count it as a separation, the unedited `identity` run must reproduce the original theorems and the control for this particular claim or reading must be `clear`. |
| The retained requirements cannot force this property. | Check that the replacement really satisfies those same requirements. A successful build alone can hide changes to helper definitions. See the [model checks](#how-to-check-that-only-one-definition-changed) below. |
| The theorem falls short of its intended meaning across these replacements. | Check that the reference expresses what the theorem is supposed to promise under **every** allowed interpretation (Proposition 9). If it tests an extra property of a definition, a separation may simply identify a freedom the design allows. |

A `clear` control means the search tried the original definitions and found no refutation. Proving the reference there gives stronger evidence. If the control already refutes it, report the original disagreement. If the control is incomplete, the edited result cannot count as a separation.

If users rely on index 1, a maintainer can add a theorem or law that guarantees it. Otherwise, the maintainer can document that the rule may change there.

### How to check that only one definition changed

A `survivor` passed the build and axiom checks. Even if every theorem keeps its name and statement, Lean may have chosen a different implementation for a helper when it rebuilt the project. The paper's argument for interpreting an edit as a model requires the other definitions used by those statements to keep their meanings (Proposition 8).

For the example, inspect `gamma.json` for `admissible-reject-1`. The `strict` flag confirms that every retained statement is present and unchanged and the checked axioms meet the standard policy. The [model checks](../src/refuto/checks/gamma.py) follow the definitions used by the theorems and by the reference. Both identify `Minimal.Admissible`, with empty `drift` lists and no `conflicts`. Those comparisons support attributing the change to one definition within those dependencies. If the comparisons are missing, report only what the edited build and certificate establish.

### Can a search rule out all separations?

A search can miss a replacement. A proof of **protection** shows that every replacement obeying the rules must keep a particular guarantee. The integer example in Section 2 of the paper shows how.

Imagine a calculator that multiplies by a factor you enter. The only rule says that when the factor is positive, two different integers must give different answers. Does this also hold for negative factors? A calculator that silently replaces every negative factor with zero obeys the rule. Enter −1 and it sends both 0 and 1 to 0.

Now require the factor used for `−p` to be the negative of the factor used for `p`. For example, the outputs at −1 must be the negatives of the outputs at 1. Negating two different answers keeps them different. The same argument works for every negative factor, so the two rules together protect cancellation at every nonzero factor. Ordinary multiplication satisfies both rules, so at least one calculator meets them.

The paper gives standalone Lean proofs of protection. In this repository, the [optional interface check](../src/refuto/checks/statement_protect.py) takes a specified set of laws and a particular question. A `protected` certificate proves that every replacement obeying the laws meets the requirement and that the original definition obeys the laws. A `separated` certificate supplies a replacement that obeys the laws and fails the requirement. These are nonblocking `interface` rows. An `unknown` result proves neither.

<details>
<summary>How the paper can sometimes reduce a search to one candidate</summary>

Section 3.5, Theorem 1 covers rules where accepting an object also requires accepting every smaller object under a specified ordering. For example, accepting a graph might require accepting every graph obtained by deleting vertices and their incident edges. The other requirements must stay true when the set of accepted objects grows.

To reject a particular graph, a rule must also reject every graph that contains it in this sense. Try the most permissive rule left over. Accept every graph that does not contain the chosen graph. If this rule meets the other requirements, it separates. If you can prove that even this rule fails them, every more restrictive candidate fails too. A failed proof attempt leaves the question open.

The paper also shows why a simple edit generator can miss a separation. If it sees only the same summary for two graphs, it must give them the same answer. It cannot reject one while keeping a requirement that forces it to accept the other (Corollary 6). These results concern the stated mathematical conditions. The default search makes no general completeness guarantee.

</details>

## How to report a result

The paper distinguishes four ways a certificate can conflict with an independent fact (Definition 9). The command line uses the `form` values `contradiction`, `degenerate` and `mismatch` for findings on a binding. An open statement has its own result. Use the [summary fields](pipeline.md#what-does-a-test-result-mean) for automation.

| Paper term | What the certificate shows | What a reader still needs to check |
| --- | --- | --- |
| Contradiction | No input meets all the assumptions. | Should at least one case exist? |
| Degeneracy | A concept collapses, for example by accepting every input. | Which intended example rules that out? |
| Discrepancy | The formalization gives a particular answer, such as accepting 3. | What answer should the same object have in the intended domain? |
| Settlement | A proof or refutation resolves an open Lean statement. | Does the witness expose a translation error or genuine mathematics? |

Keep the source passage, theorem, reference, toolchain, direction and certificate together. For a separation, include the edit, control, retained requirements and model evidence. Read [how much the search covered](pipeline.md#how-much-did-the-search-cover) and [replay the proofs](pipeline.md#replay) before reporting a discrepancy. A timeout, an excluded check and a failed proof attempt all leave questions open.
