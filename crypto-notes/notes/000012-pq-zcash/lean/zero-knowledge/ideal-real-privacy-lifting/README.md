# Lean for ledger privacy with a simulator that searches for collisions

These files check the counting and information bounds of [the page on privacy with real recursive proofs](../../../notes/zero-knowledge/ideal-real-privacy-lifting.md). Its simulator tabulates entries that it can prove honestly, makes tries for each payment that it has to prove, and looks for a digest that occurs in both lists. The files call such a match a *meeting*. Hashes are arbitrary functions and distributions are finite. All names are in the namespace `SearchSampler`.

| On the page | Theorems | Stated in |
|---|---|---|
| Lemma 1: two lists meet | `meeting_lemma`, `light`, `rep` | `Statements.lean` |
| Theorem 3 for lists of three words (the page's site (F)): cases (a) and (b), and the stop | `passAny`, `passFixed`, `stopBound` | `FailingEntryStatements.lean` |
| The search misses, stops or has a passing match for every upload | `ends` | `MissOrStopJoin.lean` |
| Cases (a) and (b) when entries always pass | `searchAny`, `searchSame` | `Statements.lean` |
| The parts of the Remark on a hash with one random layer | `searchComposed`, `randG`, `asked` | `ComposedSearchStatements.lean` |
| The Remark's bound | `joined` | `ComposedSearchToys.lean` |
| A match for a nonzero word meets the text of the rule Keep | `keepMet` | `FailingEntryStatements.lean` |
| At one anchor, matches let Gather stamp any list | `reopen`, `wanted` | `Statements.lean` |
| The same when the names of the lists match | `heads` | `ComposedSearchStatements.lean` |
| Theorem 1 from the middle run of (B3) on, for one side and bit | `lift3` | `FailingEntryStatements.lean` |
| The same for both sides, given a common last game | `lift3_both`, `two_sides` | `BothSides.lean` |
| One swap of real uploads for the sampler's | `lift` | `Statements.lean` |
| Theorem 3 at the sizes of Appendix C, for one instance: uniform 256-bit words whose digest is the last word, and an independent coin in each entry that makes it fail with probability $1/2$ in case (a) and $2^{-100}$ in case (b) | `full_passAny`, `full_passFixed`, `full_stop` | `FullSize.lean` |
| The Remark's bound at $N=2^{147}$, $N'=2^{121}$ and $\rho=2^{30}$, for uniform 256-bit words, $f$ the identity, and any program that names the words from at most $2^{119}$ answers of $g$; at $NN'=2^{265}$ the bound is above 1 | `full_joined`, `joined_void` | `FullSize.lean` |
| The term for hiding at $\delta_W=2^{-233}$ and $R=2^{30}$, for two sides that release differently biased bits | `full_lift3` | `BothSides.lean` |

The bounds on the search assume that the uploads, tries and table are independent, and that the entry and the anchor decide whether an entry passes. In `joined` the distribution of the table's words does not depend on the random layer $g$, and the Remark says when the ledger's table meets this. The swaps use the chain rule and Pinsker's inequality. They take hiding on fresh randomness as a hypothesis, and `lift3` takes the later PRF hops as one inequality. `lift3_both` also takes the cost of the first two steps of the proof, and the fact that the last games of the two sides agree. The privacy game, the hops themselves and the rest of the ledger are treated on the page.

`reopen`, `wanted` and `heads` say that a derivation exists once the matches are given, and `reopen_named` names the openings and the dropped list of the step that uses a match. These are statements of existence. On 256-bit words, a hash that behaves randomly has a match for every word, since the other two words of a try are free. So there they show the shape of the derivation, and it is the bounds on the search that measure the work of finding one. Two examples take natural numbers as words, so that the hashes can be injective. Under injective hashes an opened list need not be stamped, which refutes `wanted` without its matches (`mutant_no_meeting`). Under hashes with a single planted collision, that one match gives the derivation (`toy_wanted`).

The theorems named `toy_…` give small instances that meet the hypotheses. In `toy_lift3_both` a run of one release may start halted, flagged or with a failing sampler, and the bound fails without the terms that cover these cases. Those named `mutant_…` show that a statement becomes false when one term or hypothesis is dropped or altered. For example, `mutant_one_release` shows that the loss for hiding grows with the number of releases. A definition named `…Dial` makes the altered part a parameter, and `dial_…` checks that its original setting gives the statement back. `pin_play` fixes the meaning of the game on a one-step play: a flag wins it, a halt loses it even at an accepted output, and without either the output decides. `Axioms.lean` prints the axioms under each theorem.
