# Public-key encryption from planted XOR, in Lean

Theorem 1.1 is proved end to end: if it is hard to find a few summands among *M* strings of *M*<sup>δ</sup> bits, then the paper's scheme is secure against chosen-plaintext attacks. Attackers are circuits of polynomial size. The scheme never errs, and runs in polynomial time on a Turing machine with fair coins. The other results of the introduction are proved too: a scheme that resists chosen ciphertexts, the versions for uniform adversaries, the hardness of MinRank, and that the assumption of Christ and Gunn suffices. The hardness of planted XOR is the only hypothesis. No published theorem is assumed.

## What to read

To trust the results, read [`Definitions.lean`](PlantedXor/Definitions.lean) and [`Statements.lean`](PlantedXor/Statements.lean), about five pages. Probability, circuits, Turing machines and the security of encryption are those of the shared library, in the `Definitions` files that these two import. Everything else, such as rank, Kronecker products, real powers and limits, is Mathlib's. The project uses Lean 4.34.1. The paper's λ is called `n`.

| Paper | Statement | Proof |
|-|-|-|
| **Theorem 1.1** | `GivesEncryption` | `Main` |
| Introduction: the assumption of Christ and Gunn suffices | `ChristGunnSuffices` | `Main` |
| Section 3: a shift has low degree, and the example with 100 bits | `ShiftHasLowDegree`, `ShiftOnHundredBits` | `Lookup` |
| Lemma 11.2(b): a lookup has low degree | `LookupHasLowDegree` | `Lookup` |
| Lemma 9.3(c), Corollary 9.4, Lemma 9.5 | `SearchToDecision`, `SufficientConditions`, `ResistsLinearTests` | `Variants/` |
| Theorems 10.1 to 10.3: noisy sums, the scheme, MinRank | `ConcreteSecurity`, `NeverErrs`, `RunsInPolynomialTime` | `Scheme` |
| The remark on the noise of MinRank | `NoiseIsNearlyUniform` | `Scheme/NoiseLaw` |
| Corollaries 10.4 and 10.5 | `PolynomialSecurity`, `UniformSecurity`, `ChosenPlaintextSecurity` | `Levels`, `Scheme` |
| Corollary 10.6 | `ChosenCiphertextSecurity` | `ChosenCiphertexts` |

[`Sanity.lean`](PlantedXor/Sanity.lean) tests the definitions. For example, the problem is provably hard with very many summands and easy with one, so both forms of the assumption hold for α = δ and fail for α = 0. The hypothesis of Theorem 1.1 fails whenever the number of summands is constant. A public key together with a ciphertext is statistically far from uniform for at least one of the two messages, secrets of weight zero break the scheme, MinRank without noise is easy, and a malleable scheme loses the chosen-ciphertext game.

To see why the results are true, start from [`Main.lean`](PlantedXor/Main.lean), which has a map, and [`NoisyRows.lean`](PlantedXor/NoisyRows.lean), which puts the four main steps together. The paper's idea is in [`Lookup/Shifts`](PlantedXor/Lookup/Shifts.lean) and [`Lookup/ByShifts`](PlantedXor/Lookup/ByShifts.lean).

| Paper | Lean | Where |
|-|-|-|
| Theorem 1.1 for log *M* summands, in the library's words, which allow a negligible error in decryption | `encryption_exists_of_log_summands` | `Main` |
| Lemma 9.3(a), (b), (d) | `DecisionHard.larger`; `decisionHard_of_zeroSum`, `DecisionHard.zeroSum`; `DecisionHard.independent` | `Variants` |
| Remark 10.7(a), (c): small weight and subexponential security, for circuits, from the decision problem | `security_at_level` | `Levels` |
| Section 11.1, Lemma 16.2 | `Hybrid`, `Hybrid.exists_reductions` | `Hybrids` |
| Section 11.2, Lemma 11.1 | `Masking`, `Masking.pad`, `Decomposable` | `Masking` |
| Lemma 11.2(a) | `selfCorrects_lagrange`, `lookupWith_shift` | `Lookup` |
| Lemmas 12.1 to 12.3 | `Factorization.larger`, `exact_shortening`, `factorization` | `Factoring` |
| Lemmas 13.1 to 13.3 | `halving`, `iterated_shortening`, `decomposable_with_identity` | `Shortening` |
| Lemmas 14.1 to 14.3, Proposition 14.4 | `random_subspace`, `tall_pad`, `blockDiagonal_eq_layOut`, `decomposition` | `IdentityFactor` |
| Lemmas 15.1 to 15.3 and 16.1 | `top_up`; `keyDependent_hybrid`, `exists_decoder`; `garbling`; `uniform_matrices` | `FreshNoise` |

## Where Lean and the paper differ

- **Constants are only shown to exist.** The formulas of Section 10.1 are not checked. The proof measures all sizes as constant powers of one number, so the lemmas of Sections 12 to 16 appear with other constants. The key of a decomposition has λ<sup>γ polylog(1/γ)</sup> bits, where Section 4 has λ<sup>*O*(γ log(1/γ))</sup>.
- **Costs are polynomial, with no stated exponent.** Every algorithm and reduction is proved to have polynomial time or size. But Theorems 10.1 to 10.3 lose λ<sup>*C*</sup> for some *C* that depends on δ, where the paper loses λ<sup>5</sup> in size and λ<sup>3</sup> in advantage, and the scheme's time *O*(λ<sup>3.1</sup>) is not checked. In Corollary 10.4(a), *j* is some constant times *k* + 1.
- **Corollary 10.6 has another proof.** The paper cites a theorem of Kitagawa, Matsuda and Tanaka. Lean builds a scheme that never errs, from a form of Theorem 10.1 with longer rows (`noisyRows_alike`) and one more use of planted XOR. So the corollary is checked, but the paper's argument for it is not.
- **Some smaller steps take other routes too,** which leaves their printed proofs unchecked. The main ones are Steps 3 and 5 of Lemma 15.1 and the bound in Lemma 9.5. A weaker form of Lemma 11.1 is part of the definition of `Masking`.
- The paper ignores the error in drawing a secret from fair coins. Lean accounts for it. It also allows δ to be irrational, except in the last part of `SufficientConditions`.
- For uniform adversaries the secrets have weight at least a small power of λ, so Remark 10.7(a) is not checked for them. Quantum attackers (Remark 10.7(b)) are not modelled, although `Hybrid.exists_reductions` shows that the reduction runs an arbitrary test once, as a black box. The estimates of attacks in Section 6 are not theorems.

To check these proofs, run `python3 check.py pke-from-planted-xor` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
