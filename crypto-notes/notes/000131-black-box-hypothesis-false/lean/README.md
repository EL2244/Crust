# The black-box hypothesis is false, in Lean

If one-way functions exist and E requires exponential-size circuits, then some semantic language of circuits is in P and has no efficient black-box algorithm. This and all the other results of the paper are proved here, with running times on Turing machines. The project uses Lean 4.34.1 and Mathlib.

## What to read

[Definitions.lean](BlackBoxHypothesis/Definitions.lean) and [Statements.lean](BlackBoxHypothesis/Statements.lean) are about 220 lines together. Beyond Mathlib, they rest on the shared library's definitions of finite probability, the coding of data as strings, Turing machines, oracle algorithms, circuits, complexity classes and one-way functions. Nothing else has to be trusted. [Main.lean](BlackBoxHypothesis/Main.lean) assembles the proofs, and the paper's argument runs through `Tests`, `RunningTests`, `Family`, `Property`, `Easy` and `Hard`, in that order.

`Examples` tests the definitions.

- There is a black-box algorithm for "is the output 1 on the all-zero input?", and there is one for any test in BPP of the answers to a chain of *n* queries, each made from the answers before it. Given advice, a black-box algorithm can run any family of polynomial-size circuits with oracle gates. Every language that has one without advice is in BPP.
- For a semantic language, an upper bound on the size serves as well as the size, and the length of the description, which is the |*C*| of Barak et al., serves no better. That length is polynomial in the size (`exists_codeLength_le`, in `Sizes`), so polynomial time means the same for an algorithm that reads the circuit and one that is told its size.
- The value on the all-zero input is decidable in few queries. Satisfiability is not, and has sensitivity 2<sup>*n*</sup> at the zero function.
- Some language is as hard as the assumption on E asks. The assumption separates E from P/poly, and gives P = BPP through the explicit discrepancy sets.
- The constant functions form an `ExtractableFamily` that does not hide its key. There are circuits of the kind that `SatisfiabilityIsThenHard` bounds from below.

| Paper | Statement | Proof |
|-|-|-|
| Theorem 1.1, and the title | `MainTheorem`, `HypothesisIsFalse` | `Main` |
| Theorem 1.2, and the remark after it | `NonuniformTheorem`, `NPIsThenHard` | `Main`, `ExponentialHardness` |
| Corollary 1.3, and the remark after it | `FalseIfExponentiallyHard`, `SatisfiabilityIsThenHard` | `ExponentialHardness` |
| The hypothesis fails if NP ⊆ BPP | `FalseIfSatisfiabilityIsEasy` | `Satisfiability` |
| Definition 3.1, and that such sets exist | `DiscrepancySets`, `DiscrepancySetsExist` | `Discrepancy` |
| Theorem 3.2 (Impagliazzo and Wigderson) | `ExplicitDiscrepancySets` | `ImpagliazzoWigderson` |
| Definition 3.3, Lemma 3.4, and the remark after it | `nearlyZero`, `RisingThresholds`, `TestsCanBeRun` | `Tests`, `RunningTests` |
| Section 4 | `ExtractableFamily`, `exists_family` | `Family`, `Companion` |
| Definition 5.1, Lemma 5.2 | `Matches`, `property`, `Matches.extracted`, `Matches.unique` | `Property` |
| Lemma 5.3 | `mem_P`, `mem_PPoly` | `Easy` |
| Section 5.2 | `not_hasBlackBoxAlgorithm`, `not_hasBlackBoxAlgorithmWithAdvice` | `Hard` |
| Proposition 6.1 | `OnlyTimeIsSaved`; for Π itself, `decidableInFewQueries` and `sensitivity_le` | `FewQueries`, `QueryAlgorithms` |

## What is assumed

The only assumptions are the hypotheses of the statements. Even the theorem of Impagliazzo and Wigderson is proved. As in the paper, the unobfuscatable functions of Section 4 come from the companion paper, `no-approximate-vbb-obfuscation`, whose theorem `singleQueryFamily` is imported with its proof in `Companion.lean`.

## Where Lean and paper differ

- A gate may be any function of two bits, and the constants are free, where the paper has NOT, AND and OR. This changes sizes by a constant factor. The factor is absorbed by the constants *c* in the assumptions, and a black-box algorithm may be given any upper bound on the size (`hasBlackBoxAlgorithm_iff`). The translation between the two kinds of gates is not formalized.
- A one-way function is length-regular: it is defined at every input length, and the length of its output depends only on that of its input.
- The argument is carried out for any family with the properties of Section 4. It does not use the printed values of *N*, λ and δ: the imported theorem gives some polynomial lengths, and δ = 1/(*c*(*n* + 1)) for some constant *c*. The family has a member for every *n*, as in the companion paper's Lean, and not only for powers of two.
- The threshold θ may be any positive real, and the tests are numbered from 0.
- Lemma 5.3 and Proposition 6.1 share one algorithm, which reads one circuit for candidate keys and checks them against an oracle. So Proposition 6.1 finds the key with the derandomized extractor.
- In Corollary 1.3, the language in E marks the position of the wanted bit by a one among zeros, and uses some fixed preimage, not necessarily the least.
- The paper cites Theorem 3.2. The proof here uses a multilinear extension, the hard-core lemma, and one hybrid argument.

The results of other authors that the paper only mentions for comparison, the informal remarks of Section 2, and the discussion in Section 7 are not formalized.

To check these proofs, run `python3 check.py black-box-hypothesis-false` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
