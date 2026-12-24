# The Lean proof

If Goldreich's function with n^(1+ε) outputs, for ε = 1/(log n)^ξ, is quasi-polynomially hard to invert, then there is polynomial-time public-key encryption of one bit secure against chosen-ciphertext attacks of quasi-polynomial size. The same holds for sparse LPN at constant noise.

    def StretchSuffices (ε : ℕ → ℝ) : Prop := ∀ m, HasStretch ε m → ∀ k, 0 < k →
      (∃ P : Str k → F2, HardToInvert P m QuasiPolynomially) ∨
        (∃ η < 1 / 2, 0 ≤ η ∧ HardToFindKey k η m QuasiPolynomially) →
      CCAEncryptionExists QuasiPolynomially

    def Headline : Prop := ∃ ξ > (0 : ℝ), StretchSuffices fun n => 1 / logb 2 n ^ ξ

The proof is complete, down to the sizes of all circuits, and assumes nothing from the literature. It uses Lean 4.34.1 and Mathlib, and has about 9,000 lines of its own. It imports the scheme and its lemmas from the project `pke-from-three-xors`, and the referee lemma from `block-ciphers`.

**To know what is proved,** read [Definitions.lean](NearLinearGoldreich/Definitions.lean) and [Statements.lean](NearLinearGoldreich/Statements.lean), about 100 lines. They take `HardToInvert` and `AtPowersOfTwo` from `ThreeXors/Paper/Definitions.lean`. The shared library defines probability, circuits, Turing machines, Goldreich's function and encryption; start at `LocalFunctions` and `Encryption` in `Shared/Cryptography/Definitions`.

[Sanity.lean](NearLinearGoldreich/Sanity.lean) tests the definitions. A sufficiently large circuit inverts the function. If the predicate is affine, Gaussian elimination inverts it in polynomial size, so in that case the hypothesis fails. A blind guess does not find the key of sparse LPN, and polynomial size finds it from noiseless samples of single bits. The conclusion includes the usual security against polynomial size. For large g, (Split) fails against large enough circuits at every large scale. In `pke-from-three-xors`, `guessing_fails` shows that a blind guess does not invert the function for a balanced predicate, and `conclusion_gives_one_way_function` that the conclusion implies one-way functions.

**To see why,** start at [Main.lean](NearLinearGoldreich/Main.lean), which puts five steps together. The main idea is in `Rounds/OneTimePad` and `Rounds/AllRounds`, and the identity is in `Shorten`.

| Paper | Lean | File |
|:-|:-|:-|
| Theorems 1.1 and 6.3 | `headline`, `main_theorem` | `Main` |
| There are n^(1+o(1)) outputs | `less_than_polynomial_stretch` | `Main` |
| Assumptions 6.1 and 6.2 | `LocalFunctionAssumption`, `SparseLpnAssumption` | `Definitions` |
| Definitions 6.4, 6.6, 6.7 | `ParitiesHard`, `Parities`, `IsWide`, `Split`, `Shallow`, `Hint` | `Conditions` |
| Proposition 6.5; Lemmas 7.1, 7.2 | `parities_of_assumption`; `list_of_keys`, `most_noise_will_do` | `Parities` |
| Lemmas 8.1 and 8.2, the coins | `exists_walk` | `Walk` |
| Equation (2.3); Lemmas 9.4, 9.5; Proposition 6.11 | `replace_lookup`; `exists_round`, `all_rounds`; `split_of_parities` | `Rounds` |
| Propositions 6.9 and 6.10 | `shallow_of_parities`, `hint_of_parities` | `Shallow`, `Hint` |
| Theorem 6.8; the same for all levels at once; Corollary 12.6 | `schemes_at_two_scales`; `general_construction`; `one_scale` | `Scheme` |
| Proposition 9.1, the identity | `shorten` | `Shorten` |
| Its tools, Lemmas 13.1 to 13.4 | `few_factors`, `hasDigest`, `three_steps`, `removesCoefficients` | `Identity/` |
| Lemmas 13.5 and 13.6 | `Frame.exists_extension`, `many_factors` | `Identity/` |
| Proposition 9.2 | `many_players` | `Players` |

A file's lemmas are in the folder of the same name.

## Where Lean and the paper differ

**Lean proves a little more.** The noise rate may be any real number, and in Theorem 1.1 the parities may have any fixed length.

**A scheme has size t** if each algorithm has at most t gates and t coins, and keys and ciphertexts have at most t bits. The paper instead bounds the total length of each algorithm's input, and the two measures differ by a factor of about 2.

**The constant ξ is only shown to exist,** as in the paper's theorem. The paper's value is below 2^(−2^42000). The constants of the scheme in Lean are smaller, so that figure is not the one checked. The proof of `main_theorem` sets ξ = 1/(2g), with g chosen so that the scheme's tree fits, and `exponent_large` shows that the tree fits only if g ≥ 2^(2^18000). For a statement with no unnamed constant, `explicit_case` takes ε = 1/(log log n)^j.

**The intermediate results have other constants.** They use the working definitions of `pke-from-three-xors`, and Propositions 6.5 and 6.10 take ξ = 1/r for an integer r. Proposition 9.1 merges the exponents 15, 17, 25 and 28 into one exponent c, which the proof sets to 40. Its digest has d − ⌊d/B²⌋ bits, and its circuit is bounded for each fixed row. Lemma 7.1 has other counts of samples and trials, Lemma 8.2 spends h⁸ gates on a coin in place of h³, and Lemma 11.1 needs a smaller advantage. Lemma 13.1 is for two to five factors and carries coefficients in place of its last sentence. Lemma 13.5 includes the change of variables by which Lemma 13.6 uses it. Lemmas 13.1, 13.5 and 13.6 take the earlier tools as hypotheses, which `hasReferee` and `eventually_large` supply. The tree of Section 12 has slightly different numbers. Corollary 12.6 (`one_scale`) goes on to the compression scheme, with a smaller saving, and bounds the generator's seed and branching programs only by a polynomial in μ and 2^N; its algorithm is chosen after the level, given as a function of the scale.

**A few proofs take a shorter route,** as the opening comments of their files explain.

To check these proofs, run `python3 check.py pke-from-near-linear-goldreich` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
