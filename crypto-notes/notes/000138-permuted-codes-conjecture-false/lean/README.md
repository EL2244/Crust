# The general permuted codes conjecture is false: the Lean proofs

Every theorem and corollary of the paper is proved here, with the running times of the tests on Turing machines. **Nothing is
assumed.** The codes, in particular, are constructed. For its curves the paper points to Garcia and Stichtenoth, for a generator matrix in polynomial time to Shum et al., and for the dual distance to the Riemann–Roch theorem. What the paper concludes from them (Proposition 7.1) is proved from the definition of a function field. The proofs use Lean 4.34.1 and Mathlib.

## What to read
Four files in `PermutedCodes/`, about 450 lines:
- `Definitions`: the disguise, advantages, explicit codes, puzzles, and the conjectures.
- `AGCodes`: places, divisors, Riemann–Roch spaces, AG codes and binary images. The conjectures and `ConjectureIsFalse` do
  not use them.
- `Algorithm`: the test of Theorem 1.3, with its unknowns and equations. With too few rows it pads with zeros, where the paper outputs 0.
- `Statements`: the results. Start with `Counterexample` and `ConjectureIsFalse`.

They use Mathlib's finite fields, polynomials, function fields and valuations, and the shared library's finite distributions,
linear codes, multiplicities and polynomial time. `Main` imports all the proofs. `Sanity` tests the definitions:
- The noise is the channel of Christ et al., a puzzle shows independent uniform positions, and the distributions do not
  change under a further shuffle or relabeling.
- The conjecture holds at noise rate 1, and a puzzle hides its code whenever a sample shows fewer symbols than the dual distance. The second form of the puzzle gives the two distributions of Boyle et al. as they describe them.
- The fields exist, and explicit codes have polynomial length.
- Reed–Solomon codes are AG codes, AG codes have their designed distance, and binary images have the expected dimension.

| Paper | Statement or lemma | Proof |
|-|-|-|
| **Theorem 1.3** | `Counterexample` | `ListTest` (the idea), `Counterexample` (the constants) |
| Its test has some N¹⁹ unknowns (at least that many, and O(N²⁰)) and O(N¹⁶) equations | `SizeOfTheSystem` | `Algorithm/Size` |
| Conjecture 1.2 fails over F₆₄, over F₂, and at every noise rate below 1 | `ConjectureIsFalse` | `Main` |
| Fewer entries than the dual distance are uniform | `FewEntriesAreUniform` | `FewEntries` |
| Lemmas 6.2, 6.3 | `eq_zero_of_vanishes_everywhere`, `few_common_zeros`, `few_common_zeros_forms` | `Interpolation/CommonZeros` |
| Lemma 6.4 | `Curve.vanishes_along` | `Interpolation/Curve` |
| Proposition 7.1 | `TowerCodes` | `Tower/`, on the textbook theory in `FunctionField/` |
| Theorem 8.1(a), (b) | `AllAGCodes`, `AllBinaryImages` | `AllCodes`, `Binary/TupleTest`, `Binary/Images` |
| Corollaries 8.2, 8.3 | `BinaryCounterexample`, `NoisyMcElieceKeys` | `Binary/Counterexample`, `Binary/Images` |
| Theorem 9.1, Remark 9.5 | `EveryNoiseRate`, `HeavyNoiseAllCodes`, `heavy_noise_square_fields` | `HeavyNoise` |
| Lemma 9.2 | `card_flatExponents_mul_le`, `vanishes_on_flat` | `HeavyNoise/Flats` |
| Proposition 9.3 | `pr_accepts_unif_le`, `accepts_of_admissible`, `le_pr_admissible` | `HeavyNoise/OneBlock` |
| Lemma 9.4 | `pr_repeatedTest_unif_le`, `IsNoisyWord.le_pr_repeatedTest` | `HeavyNoise/ManyBlocks` |
| Corollary 10.2 | `PuzzleDistinguisher`, `PuzzlesConjectureIsFalse` | `Puzzles` |
| Theorem 11.1 | `ReedSolomonInBits` | `ReedSolomon` |

## Where the Lean differs from the paper
- The conjectures are stated only in special cases (a fixed field, explicit codes), which makes their refutation stronger. As
  the paper explains, a fixed field falls under the puzzles conjecture of Christ et al. only if "polynomially growing" allows a
  constant. The conjecture of Boyle et al. needs no such reading.
- Each statement has its own "there are codes, a test and constants", while the paper reuses those of an earlier theorem.
- The genus of the tower is bounded by counting functions, the dual distance comes from the argument of Feng and Rao, and the
  generator matrix from a linear condition on a high power of a function, not from the algorithm of Shum et al.
- The constants inside the proofs sometimes differ, as do small details of the tests. Lemma 6.4 is stated at the evaluation places, and Proposition 9.3(c) and Lemma 9.4 are stated for identically distributed rows; that is how they are used. Lemma 9.4(b) takes
  N ≥ N₀, and asks of every position what the paper asks of the last.
- Running times are bounded in the length of the whole input, so in Theorem 11.1 the time is polynomial in N^(log N) and Q.
- Theorems 1.3 and 9.1 and Corollary 8.2 also say that their codes are AG codes or binary images of them, and Theorem 1.3 names
  its test. The paper says so in the text and the proofs.

## What is left out
- The example of four pairs of points, and the numerical estimates in Section 4. Like the paper, the Lean names no exponent for
  the running time.
- Two side remarks: on residue codes (after Definition 6.1), and on puzzles without repetition.
- Results that the paper quotes as background, such as the uniformity of a small multiple of log N samples.
- That the published proposals of Section 4 (AG codes over large fields and raw Reed–Solomon codes at their proposed noise
  rates, and the random public keys over F₁₆) fall under Remark 9.5, Theorem 11.1 and Corollary 8.3.
  The theorems on all AG codes hold over every finite field that they name, but long codes are constructed here only for
  q = 64, 256, 1024, ….

To check these proofs, run `python3 check.py permuted-codes-conjecture-false` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
