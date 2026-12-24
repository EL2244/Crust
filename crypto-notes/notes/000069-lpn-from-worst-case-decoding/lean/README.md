# LPN from decoding a worst-case code, in Lean

This project proves the paper's two theorems, the reduction behind the first with its running time, and the consequence for
Alekhnovich's scheme. No result from the literature is assumed. One corollary, public-key encryption for a < 1/2, also uses the
main theorem of [another note](../../000053-pke-from-lpn-beyond-alekhnovich/README.md), as the paper does. Its proof is imported from that note's project.

To trust it, read [Definitions](WorstCaseCodes/Definitions.lean) and [Statements](WorstCaseCodes/Statements.lean), about 220 lines.
They use Mathlib, and the shared library's distributions, circuits, Turing machines, linear codes, echelon form, LPN and encryption.

## What is proved

| Paper | Statement | Theorem |
|-|-|-|
| Assumption 1.1 | `DecodingHard` | |
| Theorem 1.2 | `LPNFromDecoding` | `lpn_from_decoding` |
| Breaking LPN at such a rate gives one decoder for all good codes | `BreakingLPNDecodes` | `breaking_lpn_decodes` |
| Alekhnovich's scheme is secure, and Footnote 1 | `AlekhnovichSecure`, `NoisierLPNHard` | `alekhnovich_secure`, `noisier_lpn_hard` |
| Breaking it, at a rate of k^(−0.51) or more, corrects n^0.24 random errors in every good self-orthogonal code | `BreakingAlekhnovichDecodes` | `breaking_alekhnovich_decodes` |
| With k^(1/2 − ε) errors, as Alekhnovich has it, n^a errors for a < 1/4 − ε/2 | `BreakingAlekhnovichAtWeightDecodes` | `breaking_alekhnovich_at_weight_decodes` |
| Public-key encryption for a < 1/4 | `PublicKeysBelowQuarter` | `public_keys_below_quarter` |
| The same for a < 1/2, such as n^0.49 errors | `PublicKeysBelowHalf`, `PublicKeysOrDecoder` | `public_keys_below_half`, `public_keys_or_decoder` |
| Theorem 1.3 | `DecodingFromLPN` | `decoding_from_lpn` |
| The corollary of the two theorems | `LPNIffDecoding` | `lpn_iff_decoding` |
| Theorem 3.1 | `DecoderFromSolver` | `decoder_from_solver` |

In Theorem 3.1 the decoder is one algorithm, made of polynomial-time Turing machines, that tosses fair coins and calls any
randomized solver as an oracle. The statement is a little stronger than the printed one: the parameters are real, w need only exceed
a constant, the code may be given by any n × n generator matrix, one algorithm serves for every δ, and it is told neither w nor
the solver's noise rate. In the other statements, attackers and decoders are circuits. The decoder that a break gives
(`DecodingEasy`) is a family of circuits of size n^c at infinitely many even lengths n, with one exponent c for every relative
distance and every constant probability of failure.

`Sanity/` tests the definitions. Good self-dual codes exist. A circuit of unbounded size does decode them all, and without the
distance none does. With too few errors, small circuits decode, break LPN and break Alekhnovich's scheme. The choice of basis
does not matter. The hypotheses of Theorem 3.1 can be met together. In Alekhnovich's scheme the bit 1 decrypts to a fair coin
under any nonzero key, and with k^(1/2 − ε) errors the bit 0 decrypts correctly with probability 1 − o(1). The statements also
cover √k errors, independent or of a fixed weight; at the rate 1/√k the bit 0 decrypts to a coin with a small constant bias.
Amplification by repetition is proved only for the shared library's variant of the scheme, which is the one that
`public_keys_below_quarter` uses.

## The proof

Start with [Decoder](WorstCaseCodes/Decoder.lean), which is the algorithm, and [Reduction](WorstCaseCodes/Reduction.lean).

| Paper | File | Name |
|-|-|-|
| Definitions 3.2, 3.5 and 3.7 | Reduction/Notions | `IsDetector`, `IsPartialDetector`, `Valid`, `Good` |
| Lemma 3.4 | Reduction/Majority | `isDetector_majority` |
| Lemma 3.8 | Reduction/GoodPairs | `pr_not_good_le` |
| Lemma 3.9 | Reduction/Martingale | `exists_steady_step`, `ex_sq_T₁_sub_le`, `ex_sq_T_sub_le` |
| Lemma 3.10, Steps 1 to 3 | Reduction/Failure | `Good.succeeds_or_steady` |
| Lemma 3.10, Steps 4 and 5 | Reduction/PartialDetector | `Steady.isPartialDetector` |
| Section 3.5, the failures run out | Reduction/Practice | `practice_pays`, `decode_fails_le` |
| The running time | Cost | `exists_algorithm` |
| From Theorem 3.1 to Theorem 1.2 | Hardness | `lpn_from_decoding_of` |
| Lemma 4.1 | Converse/SymmetricCodes | `symmetricCode_selfDual`, `symmetricCode_injective`, `card_selfDualCodes_le_symmetric` |
| Lemma 4.2 | Converse/Shuffle | `exists_sparse_solver` |
| Lemma 4.3 | Converse/Gram | `gram_add_noise_given`, `gram_add_noise` |

Finner's inequality, the upper bound on the number of self-dual codes and Alekhnovich's security proof are also proved here. The argument differs from the paper's in the following ways, and some constants change as a result.

- The decoder does not work out which equation, position and layers a failure points at, or when to stop practicing. It tries all
  choices, recognizes a partial detector by sampling, and outputs the lightest word that it finds.
- The r + 1 inequalities of Definition 3.3 are replaced by one, with multiplicative weights.
- Lemma 4.2 starts from a decoder for all self-orthogonal codes of distance n/10, not for a random self-dual code, and covers the
  errors that the proof of Theorem 1.3 uses. It guesses the last bit of the syndrome, and succeeds with probability 1/6.
- Lemma 4.3 changes the basis and uses LPN with many secrets, in place of the hybrid over rows. So V has 10k + 1 rows, and N is
  R + Rᵀ for noise R of rate τ.

Remarks 3.11 and 3.12, the survey of known decoders and the open problem are not formalized.

To check these proofs, run `python3 check.py lpn-from-worst-case-decoding` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
