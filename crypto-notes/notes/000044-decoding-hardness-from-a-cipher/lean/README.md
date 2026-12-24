# From a block cipher to the hardness of decoding, in Lean

The paper's main theorems are proved end to end: if the key of the cipher is hard to find from known plaintexts, then random codes are hard to decode, LPN is hard at every noise rate *N*<sup>−φ</sup> with 0 < φ < 1, and Alekhnovich's scheme is secure. The attacks that limit the assumption, and a lower bound for one class of attacks on known plaintexts, are proved too. Attackers and reductions are Boolean circuits whose gates are counted. The security of the cipher is the only hypothesis, and the only axioms are `propext`, `Classical.choice` and `Quot.sound`.

## What to read

[Definitions](CipherToDecoding/Definitions.lean) and [Statements](CipherToDecoding/Statements.lean) say what is proved, in about 360 lines. The project uses Lean 4.34.1 and Mathlib, and takes finite probability, circuits, LPN, decoding, encryption and polynomial time from the definitions of the shared library.

| Paper | Statement |
|:-|:-|
| **Theorem 1.1** | `SimpleCipherMakesDecodingHard` |
| Theorem 7.4: other numbers of rounds | `KeyRecoveryMakesDecodingHard` |
| Theorem 7.5: two amounts of data | `TwoAmountsOfDataMakeDecodingHard` |
| Theorem 7.6: fixed matrices | `AlmostAllFixedMatricesServe` |
| Section 7.1: only the last matrix has to be random | `OneRandomMatrixIsEnough` |
| Section 1: noisy codewords, and Alekhnovich's scheme | `CodewordsAreHardToDecode`, `DecodingGivesEncryption` |
| Equation (2.2): the cipher is a noisy code | `CipherIsNoisyCode` |
| Corollary 16.3: the best attack | `KnownPairsCanBeDistinguished`, `KeyCanBeRecovered` |
| Proposition 16.4: chosen ciphertexts | `ChosenCiphertextsDistinguish` |
| Corollary 17.3: the lower bound | `FixedBitCannotBeInterpolated` |

The theorem that proves `KeyCanBeRecovered` is `key_can_be_recovered`, and so on. Seven more statements test the definitions. They say, for instance, that the cipher is an efficient permutation, that a few pairs determine its key, that Alekhnovich's scheme decrypts with a bias, and that the best attack belongs to the class of Corollary 17.3. [Sanity](CipherToDecoding/Sanity.lean) also has a test vector, a cipher for every number of rounds, exponents between the theorems and the attack, and decoding and encryption without errors, which are not secure.

## Following the proof

Start at [Main](CipherToDecoding/Main.lean), which chooses the exponents, and [Reduction](CipherToDecoding/Reduction.lean), which builds the random code in four lines. [Reduction/Steps](CipherToDecoding/Reduction/Steps.lean) says what each line delivers. The argument is made once, for any distribution of the matrices in which the last one is random ([Cipher/Ensemble](CipherToDecoding/Cipher/Ensemble.lean)), and the paper's theorems are the uniform case.

| Step | Paper | Lean | Files |
|:-|:-|:-|:-|
| Chains give noisy equations | Lemmas 8.1 to 8.3 | `chi_chain`, `Cipher.exists_noisy_relation`, `exists_eq_win_dotProduct` | Cipher |
| A distinguisher reveals the key | Lemma 9.1, Proposition 9.2, Lemma 9.3 | `Search.pr_ambiguous_le`, `Search.Distinguisher.exists_list`, `Family.pseudorandomOnDense` | Search |
| Leakage and compression | Lemma 10.1, Corollary 10.2 | `Hidden.of_two_samples`, `Hidden.compress` | Scale |
| Branching programs | Lemma 10.3 | `programSize_of_depth`, `programSize_mem_span`, `exists_description` | Programs |
| **The reduction** | Proposition 10.4 | `Setting.lowNoiseDecodingHard` | Reduction |
| Masks | Lemma 10.6 | `Secure.exists_masks` | Reduction/Masks |
| The cycle of masks | Proposition 11.1, Corollary 11.2 | `Setting.planted` | Cycle |
| Encryption under the bits of the key | Lemma 12.1 | `Lock.exists_reader`, `Lock.pr_not_readable`, `Lock.close_honest` | Lock |
| Hiding the key in the solution | Proposition 13.1, Corollary 13.3 | `Setting.fewChecks` | Garbling |
| Reaching every noise rate | Section 14 | `FewChecks.lowNoiseDecodingHard` | Rates |
| The two seeds | Lemmas 9.4 and 15.1, Lemma 15.2 | `Family.seed_of_few_pairs`, `Family.seed_of_marked_bits` | Seeds |

FixedMatrices has the argument for Theorem 7.6, Encryption has Alekhnovich's scheme, and Attacks and LowerBound have Sections 16 and 17. The paper's other numbers are in the comments.

## Differences from the paper

**Statements.** The test of Corollary 16.3(a) always accepts known pairs, and the attack of part (b) finds the key at all large block lengths. Lemma 8.2 and `CipherIsNoisyCode` bound the number of features that are used, but do not divide them into segments. The paper only cites Alekhnovich's scheme. We define it as Cryptosystem 1 of the cited paper, for one bit and with errors of fixed weight. It is proved secure and to decrypt with a bias. Polynomial running time and negligible error are proved for a repeated variant with independent noise.

**Proofs.** The plan is the paper's, but the intermediate results are proved in the form and with the constants that the statements above need. So their printed constants are not all checked. The larger changes are these, and the files explain the rest.

- Proposition 9.2 redraws only the test pair and estimates its statistics afterwards. Its size and its number of pairs are bounded only by a polynomial in the resources of the distinguisher.
- Programs are algebraic branching programs that read both the secret and the public text.
- Lemma 12.1 has a simpler proof that needs a longer block. So Proposition 10.4 assumes (Pairs) at polynomial block lengths of every degree, where the paper assumes it for lengths from *n* to O(*n*) and uses only two of them.
- Conditioning and compression remove every error of constant probability, so Corollary 13.3 needs no repetition. It is stated at a scale, and errors of fixed weight appear only at the end of Section 14.
- The input wires of the garbling are padded with fresh copies of the cycle, in place of masks.
- Lemma 15.1 uses one row of keys, not a tree. Lemma 15.2 is proved for α′ = β, the case that Theorem 7.4 uses.
- Theorem 17.2 is not stated as printed. Its two halves are proved for random lists of texts, with constants that suffice for Corollary 17.3.

**Not formalized** are the heuristic estimates of Section 5, the comparisons of Section 6, and two remarks: that the cipher has depth O(log² *n*), and that part (b) of Definition 7.3 gives encryption on its own (here it comes from part (a)). `OneRandomMatrixIsEnough` proves that only the last matrix has to be random for Theorems 7.4 and 7.5. Like the paper, we always keep the S-boxes of Definition 7.1, and Theorem 7.6 draws all the matrices at random.

To check these proofs, run `python3 check.py decoding-hardness-from-a-cipher` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
