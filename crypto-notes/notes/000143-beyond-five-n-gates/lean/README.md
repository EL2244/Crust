# Sumset extractors need 5.23n gates, in Lean

The paper's theorems are proved end to end and with its constants, in Lean 4.34.1 with Mathlib. From n = 2^524900 on, a circuit with 5.23n two-input gates agrees with a sumset extractor for entropy n/10^9 and error δ on at most a fraction 1/2 + δ + 2^(−√n) of the inputs. The plain cut gives rectangles up to 4.56n gates with the majority rule, and up to 5.16n with the best rule.

The rules on the cubic tree and the transfer lemma are imported, with their proofs, from the project `cubic-bisection-tree-bound`. Theorem 1.1 assumes nothing. Its corollary for a language in P has one hypothesis, `ChattopadhyayLiao`: the published theorem that P contains a sumset extractor, as the paper's introduction quotes it. That extractors exist at all, a result of Mrazović, is proved, so the theorem is not empty. `Sanity` tests the definitions: the probabilities are plain counts, the usual definition of an extractor (any two sources of min-entropy k) implies the one here, parity has a small circuit, no linear function is an extractor, an extractor has no decomposition, and some language has the property that Chattopadhyay and Liao achieve in polynomial time.

## What to read
`Definitions` and `Statements` in `FiveNGates/` come to 160 lines. They depend on Mathlib and on the shared library's definitions of circuits (in two forms, which `hasCirc_iff_inSize` shows to agree), of P and of finite probability. Theorem 8.1 refers to local rules, which are defined in `Bisection/Definitions` and tested in that project. `FromTheBestRule` also uses `StarsAndPairs` from `Bisection/Statements`.

The theorems are split into two groups that can be checked separately. The group `from-rules` covers all the work of this paper but leaves out the long computation that analyzes the best rule, and so it shows that 4.56n can do without that computation. The group `main` adds the result of that computation, which Lean's kernel performs itself. It takes about 70 minutes of processor time to build, and checking it takes 40 more.

| Paper | Lean | File |
|-|-|-|
| **Theorem 1.1** | `extractors_need_many_gates` | Main |
| **5.23n for a language in P,** even on average | `extractor_languages_are_hard`, `hard_language_in_P` | Main, HardLanguage |
| **Theorem 5.2** | `small_circuits_decompose`, from `full_cut` | Main, FullCut |
| **Theorem 8.1; 4.56n; 5.16n** | `plain_cut`; `by_hand`; `by_computer` | FromRules, PlainCut, Main |
| The figure 4.5624 of Section 1, from Example 7.3 | `by_hand_limit` | MajorityLimit |
| The bounds of the plain cut for an extractor language | `Reaches.isHard` | HardLanguage |
| 5.16n and 5.23n, from Propositions 7.4 and 9.5 | `from_the_best_rule` | FromRules |
| A decomposition cannot predict an extractor | `decompositions_do_not_predict` | FromRules, Decompositions |
| (not in the paper) | `extractors_exist` | RandomExtractors |
| Two halves with too few wires: Step 3 of Theorem 8.1, with Lemma 8.2 folded in | `Computes.hasRectangleDecomposition` | Conversation |
| Lemmas 6.2 and 6.3 | `exists_drawing`, `bottleneck_or_snipping` | Drawing/OfCircuit, Kernel/Bottleneck |
| The kernel, and (6.1) | `Snipping.cubic`, `Snipping.card_edge` | Kernel/Contraction |
| Lemma 7.2 | `hasRandomCuts_of_rule` | RandomCuts |
| The count behind Lemma 9.1, which Lemma 9.2 turns into a decomposition | `isTerse_of_few_fresh` | Gates/Fresh |
| Lemma 9.2 | `Code.card_views_le`, `hasSumsetDecomposition_of_goodRegions` | Gates/Codes, Gates/ReadOnce |
| The bound on the total saving that Lemma 9.3 gives | `IsModified.saving_le` | Gates/OneCoded |
| Lemma 9.4 and Table 1 | `pr_saving_lt`, `Shape.one_le_prod_balance` | Gates/Saving, Gates/Weights |
| Lemma 9.6 | `hasMovedRegions` | Moves |
| Adding up | `IsModified.expects_hiddenBits`, `hasGoodRegions_of_random` | Gates/AddingUp, Gates/Luck |

For the idea, read `Conversation`, `Kernel` and `PlainCut`, which follow Section 2. For 5.23n, go on to `FullCut`.

## Where Lean and the paper differ
**Statements.** Theorem 8.1 also says that the decomposition consists of rectangles, which the paper remarks after it; it says that they cover the inputs evenly, and not that they are disjoint. The further variables of Proposition 9.5 are Gaussian, where the paper's are uniform. The remark on Li's extractor in Section 1 and the limits in Section 4 rest on cited results and a prediction, and are not formalized. The lemmas are stated in the form that the proofs below need, with constants of their own.

**Proofs.**
- All decompositions come from one construction: two views of the input, such that changes that keep them can be combined. A superposition principle for circuits gives this, so the parties' shares on the wires are never defined.
- No gates are appended. Unread inputs, and the few that crowd together, stay in the kernel as leaves with a loop.
- There are no linear parts. An argument of an AND gate is *fresh* if the earlier ones do not determine it, and F counts these.
- The forest of AND gates is not split into small trees. The case of few wires uses the random cut instead.
- In the full cut, both parties always hold the inner gates and their inputs.
- The plain cut uses Finner's inequality instead of Chebyshev's, as the full cut does. Finner's inequality is proved in `Background/`, along with the form of Kraft's that is needed here.

To check these proofs, run `python3 check.py beyond-five-n-gates` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
