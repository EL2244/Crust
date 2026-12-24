# The Lean proof

This proves that AES with independent round keys is almost *t*-wise independent after the numbers of rounds that the paper gives, and the paper's theorems for other ciphers of the same design, with their constants. It uses Lean 4.34.1 and Mathlib. Nothing is assumed: the only axioms are `propext`, `Classical.choice` and `Quot.sound`.

## What to read

About 360 lines, in `AESIndependence`:

- [Definitions/Independence.lean](AESIndependence/Definitions/Independence.lean): closeness to *t*-wise independence, and the bias.
- [Definitions/AES.lean](AESIndependence/Definitions/AES.lean): AES as in FIPS 197, with the round keys as arguments.
- [Definitions/AESLike.lean](AESIndependence/Definitions/AESLike.lean): ciphers of the same design, and the conditions on them. The statements about AES do not use this file.
- [Statements.lean](AESIndependence/Statements.lean).

Beyond Mathlib, they use only the shared definitions of a finite probability distribution (`Shared.Probability.Definitions`) and of an algorithm with an oracle (`Shared.Cryptography.Definitions.Queries`).

| In the paper | Statement | Proved in |
|-|-|-|
| Theorem 1.1 | `AESIsAlmostIndependent` | `Main` |
| Table 1: 1,401, 3,587, 26,627 and 6,016 *t* + 3 rounds | `AESRoundCounts` | `Main` |
| The bias is halved once in 47 rounds | `AESHalvesBias` | `Main` |
| Adaptive queries to AES and its inverse | `AESResistsAdaptiveQueries` | `Main` |
| The range of *t* and the linear growth are the best possible | `AESRangeIsLargest`, `AESNeedsLinearlyManyRounds` | `Main` |
| The same two limits for statistical distance | `AESLimitsInStatisticalDistance` | `Main` |
| Theorem 7.5 | `GeneralSBoxes` | `Theorems/AnySBox` |
| Theorem 7.6(a), (b), (c) | `InversionAllInputs`, `InversionFewInputs`, `InversionFourBytes` | `Theorems/Inversion`, `FewInputs` |
| Proposition 7.7 | `ThreeInputs` | `Theorems/AnySBox` |
| Proposition 7.8, with (a) as two lower bounds on *r* + 1 | `LowerBounds` | `Theorems/Limits` |
| Section 7.1, on the range of *t* | `RangeIsLargest` | `Theorems/Limits` |
| Section 7.1, on the conditions | `MDSHasInvertibleBlocks`, `GapIffGeneration` | `Theorems/AnySBox` |
| Proposition 11.5(c) | `GapOfInversion` | `Theorems/AnySBox` |

The definitions are tested. The kernel runs the definition of AES on the example of the standard (`AES/TestVector`). There are ciphers with any number of columns and any word size of four bits or more that meet the hypotheses (`Examples`, `Sanity`), and inversion satisfies (Generation) (`generation_of_inversion`). The conditions fail for unmixed columns, for words that stay in their columns and for linear S-boxes, and a cipher whose words stay in their columns or whose rounds are linear is never close to pairwise independent. An attacker with *t* queries distinguishes AES from a random permutation when there are too few rounds or *t* is too large (`Sanity`).

## How it is proved

Each round key is a projection (`Rounds/Mixes`). The proof climbs from a word to a column and on to the state, and every stage says that some keys do the work of some group, up to a factor. Start with `Rounds/Halving`, where no bias survives four keys, and `Theorems/Inversion`, where the numbers are put together.

| Folder | Paper | What it shows |
|-|-|-|
| `Angles` | 8.1 | How angles between subgroups are found and combined. |
| `Blocks`, `Toy` | 3, 8.2 | The angle of the toy's steps, and what such steps generate. |
| `Rounds` | 9 | From the angles to the number of rounds, and from the bias to probabilities. |
| `Columns` | 9.2 | The rook's tour, and the angle between the two divisions into columns. |
| `Word` | 10, 11.4, 11.5 | Inversion between two keys. |
| `AnySBox` | 11 | The angle between the words before and after the matrix. |
| `InversionColumn` | 12 | The matrix turns scalings into additions. |
| `AES` | 7.2 | AES meets the hypotheses. |

## Where Lean and the paper differ

- The bound for one inversion, Lemma 10.1(c), is proved by the paper's argument, but over the reals, with sums of operators in place of characters (`Word/ManyInputs`), and the Jacobi sum is bounded through Gauss sums (`Word/GaussSums`).
- Several other lemmas take a more elementary route, as their files explain. So the Lean checks the theorems, and not every printed lemma or intermediate constant. For example, it bounds the cosine of the AES matrix by 0.39 where the paper has 0.38, and makes up for that in Proposition 9.4.
- The statements of Theorem 7.6(a) and (b) name their absolute constants, 2<sup>30</sup> and 2<sup>21</sup>. In (a) the paper's proof gives 2<sup>26</sup>, because its count for columns of two words, with the constant 86, starts at 24 bits where Lean's starts at 28.
- The spectral gap of an S-box is defined as that of the random walk, which is the paper's second description of it. Proposition 7.7 allows a different S-box at each position, and Proposition 7.8 any abelian group of keys. The limits for statistical distance that follow it are stated for AES.
- Remark 7.9 and Proposition 11.5(a) are left out. Part (b) of that proposition is a lemma (`HasGap.affine`), and so is the upper bound in Example 3.1 (`cosLE_toy`).
- The lower bounds and the step from relative error to adaptive queries are imported from the Lean files of `t-wise-independence-linear-rounds`. Those files in turn use the angles proved here.

To check these proofs, run `python3 check.py aes-like-t-wise-independence` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
