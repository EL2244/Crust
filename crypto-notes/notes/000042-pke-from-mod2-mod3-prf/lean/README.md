# The Lean proof

If the mod-2/mod-3 function is an exponentially secure weak pseudorandom function, then public-key encryption exists. In Lean 4.34.1 with Mathlib:

    def darkMatter (m n : ℕ) (k : Matrix (Fin m) (Fin n) F2) (x : Str n) : F3 := hammingNorm (k *ᵥ x)

    def MainTheorem : Prop :=
      ∀ (m : ℕ → ℕ) (C : ℕ) (ε : ℝ), 0 < ε →
        (∀ᶠ n : ℕ in atTop, m n ≤ C * n) →
        (∀ᶠ n : ℕ in atTop, WeakPRF (darkMatter (m n) n) ⌊(2 : ℝ) ^ (ε * n)⌋₊ ⌊(2 : ℝ) ^ (ε * n)⌋₊ (1 / 2)) →
        ∃ β > 1, PKE β

The proof goes all the way to the scheme, with its running time on Turing machines and its security against chosen ciphertexts. It assumes no result from the literature. What the paper quotes from our other papers is imported from their Lean proofs.

**To know what is proved,** read `Mod2Mod3/Definitions.lean` and `Mod2Mod3/Statements.lean`, which come to about 210 lines. The library `shared` supplies finite probability, entropy, circuits, weak pseudorandom functions and encryption. `PKE β` and learning from examples are taken from `BlockCiphers/Standard/Encryption.lean` and `Learning.lean` in the project `block-ciphers`. Proposition 10.12 also needs `Description` and `hintInstance`, which are in `ThreeXors/Paper/StatementsInFull.lean`, of `pke-from-three-xors`.

| In the paper | Statement | Proved in |
|-|-|-|
| Theorem 1.2 | `MainTheorem` | `Main` |
| β > 1 gives security against every polynomial size | `BeyondPolynomial` | `Sanity` |
| The designers' parameters (Corollary 7.3) | `FromTheConjecture` | `Main` |
| Hardness of prediction is enough (Theorem 7.2) | `FromUnpredictability` | `Main` |
| The entropies 0.697 and 0.685 (Table 1) | `GapForASquare` | `Entropy/Square` |
| Circular security (Proposition 10.12) | `HintProblemIsHard` | `CircularSecurity` |
| Short keys (Theorems 3.1 and 12.2) | `FromShallowWeakPRF`, `FromShortKeys` | `ShortKeys` |
| Block ciphers and secret-key encryption (Corollary 12.3) | `FromBlockCipher`, `FromSecretKeyEncryption` | `ShortKeys` |

## Following the proof

Start at `Main.lean`. The idea of the paper is in `Labels/OneCorner.lean`.

| Folder | What it shows | Theorems |
|-|-|-|
| `Prediction` | A weak pseudorandom function is unpredictable, and one random key defeats all predictors. | `hardToPredict_of_weakPRF`, `exists_hard_key` |
| `Cubes` | The answers of the chosen-input attack give away the function. | `rows_cancel`, `uncertainty_principle` (8.1), `reconstruction` (8.2) |
| `Entropy` | An answer changes the entropy of our bit. | `entropy_gap` (9.1), `tally_of_square` and `uncertainty_of_square` (Table 1) |
| `Polarization` | A code turns any gap into all or nothing. | `polarization` (9.2) |
| `Labels` | So examples let us encrypt the answers under themselves. | `one_corner_is_enough`, `mildly_hard_instances` (9.4) |
| `Hints` | Amplification makes the hint problem hard. | `HardInstances.amplify` (10.5), `hintIsHard_of_sparse` |
| `Scheme` | Low depth gives sums of products, and the two ingredients give encryption. | `general_construction` (11.6), `long_keys` (11.10) |
| `ShortKeys` | For a short key, circular security is automatic. | `sums_are_hard` (12.8), `hints_of_short_keys` (12.9) |

The first five folders are the paper's own argument, in the terms of Mathlib and `shared`. The last three call on our other papers, whose proofs write probabilities and circuits with the library `common` (namespace `Pke`). None of that library has to be trusted. `Sanity` and `Hints/Search` test the definitions.

## Where Lean and the paper differ

- As in the paper, no value is given for *s*₀, so "all β < *s*/*s*₀" tells a reader only that some β > 1 will do. Corollary 7.3 is stated in that form. In Proposition 10.12 an unspecified constant stands in place of 50.
- Theorem 12.2 assumes a little less: hardness on the set of all pairs of a key and a distribution, whose probabilities need not be rational.
- The lemmas of the second table and the imported Facts use constants different from those in the paper: costs and errors are powers of a single bound *T*, or are given by exponents. Fact 12.4 arrives already combined with the general construction, in the form of `LearningDnf.encryption_of_generators` from [note 000073](../../000073-pke-from-dnf-learning-hardness/lean/README.md).
- Fact 11.5 is derived in `Scheme/Pads` from the lemmas of Three XORs, with a slightly weaker bound on the scale.
- The polarization lemma is proved only for the sources that occur, with a potential function in place of Mrs. Gerber's lemma, and it states that the checks and the hash have small circuits, not that they are linear. The reconstruction reads the rows directly from the answers. Each file says where it takes another route.
- The lower bound on the size of the keys, which is a remark in Three XORs, and the survey of known attacks are not formalized.

To check these proofs, run `python3 check.py pke-from-mod2-mod3-prf` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
