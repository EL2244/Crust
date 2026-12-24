# Two-source extractors in Lean

This project proves that a polynomial-time two-source extractor has negligible error at min-entropy *n*<sup>*o*(1)</sup>, and that it has a non-malleable version. It builds every component, chooses the parameters and proves the running time on a Turing machine. It uses Lean 4.34.1 and Mathlib. Nothing is assumed. The only axioms are `propext`, `Classical.choice` and `Quot.sound`.

## What to read

[Definitions](TwoSource/Definitions.lean) and [Statements](TwoSource/Statements.lean) say what is proved, in about 125 lines. Besides Mathlib, they use the shared library's finite probability (`Shared.Probability.Definitions`, and the `Definitions` of its folders `Entropy` and `Extractors`), its polynomial time (`TuringMachine`, `Encoding` and `PolyTime` in `Shared.Complexity.Definitions`) and its `Negligible` (`Shared.Cryptography.Definitions.Levels`), which is Mathlib's `SuperpolynomialDecay`. The construction is not part of the statements, and need not be trusted.

| Paper | Statement | Proved in |
|:-|:-|:-|
| Theorem 1.1: the extractor | `Extractor` | `Main` |
| The title: negligible error at every power of *n* | `NegligibleError` | `Main` |
| Theorem 1.2: the non-malleable extractor | `NonMalleableExtractor` | `Main` |
| Theorem 7.1: sources of different lengths | `UnbalancedExtractor` | `Main` |
| Theorems 7.6 and 12.2: a fixed second input | `ExtractorForMostStrings`, `NonMalleableForMostStrings` | `MostStrings` |
| Remark 12.4: the output has to shrink | `OutputMustShrink` | `OutputLength` |

The theorem that proves `NegligibleError` is `negligible_error`, and so on. [Sanity](TwoSource/Sanity.lean) tests the definitions. The inner product is an extractor above half the length, but not a non-malleable one. A bit computed from the first source alone is not an extractor, nor is a string computed from the second alone, nor any bit once the min-entropy is below about log *n*. The file restates Theorems 1.1 and 1.2 at min-entropy *n*<sup>δ</sup>, and shows that Theorems 7.6 and 12.2 have parameters at which few strings are excluded. It also restates Theorem 1.1 in elementary terms (`extractor_in_elementary_terms`): one machine reads *k*, *x* and *y* as a plain string and halts within *n*<sup>*d*</sup> steps, and its output is balanced on every large rectangle, by a count of strings.

## Following the proof

Start with [BiasedChoice](TwoSource/BiasedChoice.lean), which is the idea of the paper in three lemmas: a biased vote can choose a seed for its own source, if it is *fair* enough and *simple* (`Condenser/Definition`). `Reduction` and `NonMalleable` deduce the two extractors from any such vote, `Condenser` builds one, and `Extractors` puts them together. A file with a folder of the same name holds the conclusion of a section, and the folder holds the details. The running time is proved in the files called `Time`, and for the trees in `Condenser/Evaluation`.

| Paper | Lean | File |
|:-|:-|:-|
| In place of Theorem 6.2: the seeded extractor | `isStrongExtractor_seededExt` | `Seeded` |
| Lemmas 7.3 and 7.4 | `Approximated.correlation_le`, `reduction` | `Approximation`, `Reduction` |
| Proposition 7.5: the condenser | `isSimpleCondenser_condenser` | `Condenser` |
| Theorem 8.2: trees of NOR gates | `Admissible.fair`, `Admissible.simple` | `NorCircuits` |
| Lemma 9.1: the hash function | `pr_hash_eq_le` | `Seeded` |
| Theorem 9.3 and Appendix A | `Valid.isCorrelationBreaker`, `isCorrelationBreaker_advCB` | `CorrelationBreaker`, `GoodSeeds` |
| Lemma 9.5: most seeds are good | `mostSeedsGood_hCB` | `GoodSeeds` |
| Lemma 10.1: the code | `folded_distance`, `folded_list_recovery` | `FoldedCodes` |
| Lemmas 11.4 and 11.5 | `few_badLabels`, `admissible` | `Condenser/BadLabels`, `Condenser/Admissible` |
| Lemma 12.3 | `exists_partition` | `NonMalleable/Partition` |

## Differences from the paper

The statements in the first table are as in the paper, or slightly stronger: they allow τ = 0, and in Theorem 12.2 the same function works for all *k* and τ. The steps differ as follows.

- **The seeded extractor.** The paper cites the extractor of Guruswami, Umans and Vadhan (Theorem 6.2). It is not proved here, and nothing here uses it. No use of it in the paper needs both its short seed and its long output, so Trevisan's extractor, with the weak designs of Raz, Reingold and Vadhan, is used instead. This extractor and Lemma 6.3 are both proved in `Shared.Probability.Extractors`.
- **The parameters.** Each component has one size parameter `s`, and most of its lengths are powers of `s` with room to spare. For this reason Proposition 7.5, Lemma 9.1, Theorem 9.3 and Lemma 9.5 are proved with polynomials that differ from the printed ones. Proposition 7.5 also has a large constant in its threshold, where the paper has 1. Choosing `s` to be a power of λ makes up for this. The choices that the paper itself makes in Section 11.1, and the sizes in Remark 11.6, are not checked. The formal proof of Theorem 1.1 has *C* ≈ 2·10<sup>19</sup> and 1/*c* ≈ 10<sup>9</sup>. Lemmas 11.4 and 11.5 are proved for any components with the properties listed in `Condenser/Guarantees`, and `Condenser/Components` supplies such components.
- **The votes.** The paper fixes the fan-in *W* and searches for the probability *p* of a vote. Here *p* is a power of two and *W* is chosen to suit it, so a voter only compares two strings.
- **Smaller changes.** The hash is a single evaluation in a large binary field. The means for independent inputs of Section 8 are defined by their recursion. In Appendix A, a transcript is any variable such that the two sides are independent given it, and the error is allowed to triple in each round.

To check these proofs, run `python3 check.py two-source-extractors-negligible-error` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
