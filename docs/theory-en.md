# What a Refuto finding establishes

## The three checks

**Hypotheses.** A Lean proof of a contradiction among the hypotheses establishes that the theorem has no applicable instance. A predicate that always holds can make a promised condition ineffective. Some such predicates are intentional, so the report distinguishes observations from blocking findings.

**Definitions.** Consider the claim that 3 is odd. If the project's definition of evenness accepts 3, Lean can refute a reference claim stating that 3 fails that definition. The evidence identifies an exact disagreement. Deciding which side matches the intended mathematics requires checking the reference against the manuscript.

**Statement.** A proof can use less of a definition than the manuscript's argument needs. Refuto can edit the definition, recompile the selected theory and check whether the reading still follows. If the required proofs survive while the reading fails, the edit witnesses a separation relative to that theory. The [theory setting](pipeline-en.md#which-theorems-must-an-edit-keep) determines the scope of that conclusion.

## Evidence and uncertainty

Lean checks certificates against a reconstructed goal. The standard axiom policy admits `propext`, `Classical.choice` and `Quot.sound`. An unfinished proof of the goal cannot supply evidence for itself. Refuto trusts the Lean kernel and the translation from the intended check to its formal goal.

Record the source passage, reference, target, toolchain, check direction and evidence when reporting a discrepancy. Include the exact edit and the retained theory for a separation. Check which certificates replayed, and label unsupported ones explicitly.

A search explores bounded candidates. A timeout, a rejected candidate and a proved claim carry different information. Even a completed search over a finite catalog leaves open the possibility that an untested interpretation reveals a discrepancy.
