# Public-key encryption from LPN beyond Alekhnovich's barrier, in Lean

LPN at the noise rate *k*<sup>−δ</sup>, for every δ > 0, gives perfectly correct public-key encryption (Theorem 1.2). The algorithms are polynomial-time Turing machines, and the attackers are all polynomial-size circuits. The same assumption makes one fixed scheme secure and MinRank hard (Theorem 7.1).

Nothing is assumed but LPN. Theorem 1.2 is proved from the definitions, fast matrix multiplication included. As in the paper, Theorem 7.1 also uses a theorem of *Encryption from plain MinRank*, whose proof is imported from the project `pke-from-plain-minrank`.

**To trust it,** read [Definitions](BeyondAlekhnovich/Definitions.lean) and [Statements](BeyondAlekhnovich/Statements.lean), about 170 lines in all. They use Mathlib's matrices and rank, and the shared library's definitions of probability, circuits, polynomial time, LPN and encryption. [Sanity](BeyondAlekhnovich/Sanity.lean) tests the definitions: LPN is equivalent to its search form and fails for δ ≥ 1, the instances are far from uniform (those of MinRank for *x* < 2), and uniform noise hides the secret but spoils decryption.

**To follow the proof,** read it from the top down: `Main`, `UniformNoise/Hides`, `MatrixPads`, `SecretList/List`, `Kronecker`, `Shortening/Shorten`, `Rewriting/Rule`. `Conventions/Rules` explains the language in which these steps are stated.

## From the paper to the Lean

| Paper | Lean | File |
|-|-|-|
| Definition 1.1, Construction 2.1, condition (2.2), the noise (2.3) | `LPN`, `scheme`, `HidesSecret`, `uniformBorder` | Definitions |
| **Theorem 1.2** | `encryption_from_lpn`, `secure_at_some_size` | Main |
| Section 2.2: correct, secure, efficient | `always_correct`, `uniform_scheme_correct`, `secure_if_noise_hides`, `uniform_scheme_efficient` | Scheme/ |
| Section 2.2: the noise (2.3) is a uniform border in uniform bases | `isBorderNoise_iff`, `hidden_border_close` | Sanity |
| Section 2.3: one arm gives away the key | `one_arm_fails` | Scheme/OneArm |
| **Theorem 7.1**, and a search form of (b): the planted secret is hard to find, and for *x* < 2 so is any solution | `square_scheme_secure`, `minrank_from_lpn`; `search_minrank_from_lpn`, `SearchMinRankFromLPN.any_solution` | MinRank/Main, Sanity |
| Section 7: the conclusion of (b) is false for *x* + *y* < 1 | `minrank_easy_below` | MinRank/Main |
| Lemmas 9.1, 9.2 and 9.4 | `CanLookUniform.mask`, `.subst`, `.to_coset`, `.encrypt`; `Assumption.lpn`; `Thin.add`, `.kron` | Conventions/ |
| Propositions 10.1(a) and 16.1: matrix pads | `product_pads`, `matrix_pads` | UniformNoise/BorderPads, MatrixPads |
| Proposition 10.1(b): pads with uniform noise | `uniform_pads` | UniformNoise/Pads |
| Lemma 10.2: circular security | `circular_security` | Garbling/Circular |
| Lemma 10.3: garbling | `garbling` | Garbling/Garble |
| Proposition 10.4: one secret for any number of matrices | `border_noise_hides` | UniformNoise/Hides |
| Lemmas 11.1 and 11.2: the rewriting rule | `rewriting`; `classes_le`, `closer_of_classOf_eq`, `packing` | Rewriting/ |
| Lemmas 12.1 and 12.2: absorbing | `uniform_product_pad`, `absorb_uniform` | UniformNoise/Products |
| Lemma 12.3: the uniform factor | `uniform_factor` | UniformFactor/Lemma |
| Lemmas 13.3 to 13.6, Proposition 13.2: shortening | `short_seed`, `polynomial_family`, `lowered_monomial`, `split`, `shortening` | Shortening/ |
| Proposition 14.1, Lemma 14.2 | `kronecker`, `one_round` | Kronecker |
| Proposition 15.1, Lemma 15.2 | `secret_list`, `matrix_product` | SecretList/ |
| Lemma 17.2; Theorem 17.1 and its hypothesis | `squaring`; `imported`, `primitives_from_lpn` | MinRank/ |

## Where the two differ

- **Sampling.** The Lean proof never samples the objects of the recursion: everything it builds is advice to a circuit. For that reason it does not use the paper's claims that they can be sampled efficiently, and it does not prove them.
- **Forms.** Lemma 9.1 is stated for the maps that the proof uses, which have constant degree and are linear in the part that is replaced, and Lemma 9.2 keeps the rate of the assumption. Most lemmas of Sections 11 to 17 say that a random element of some algebraic form can look uniform. In Lemmas 11.1 and 13.6 and Proposition 14.1 the Lean does not record that the secret factors are uniform or that the parts are independent. Where a later step needs a fresh uniform part, it rerandomizes.
- **Uniform noise.** The main proof reaches Proposition 10.1(b) in a different order from the paper, and does not use Lemmas 12.1 and 12.2 as the paper states them. It first absorbs with `absorb`, leaving the left factor arbitrary. It then randomizes the family, with rectangular matrices in place of invertible ones, and raises the ranks of its two arms. Where the paper has nearly uniform factors, the Lean says that the noise is statistically close to a product of uniform factors. In Lemma 12.2 these are independent of *L* and *F*, and nothing is said about the list.
- **Constants.** The exponents in the lemmas are only shown to exist, so there is no estimate of the size of the key (Remark 16.2). In Lemmas 10.2 and 10.3 the key of the circuit has *n*<sup>σ</sup> bits for some constant σ, and each bit of the message costs *n*<sup>2</sup> gates. Lemma 11.2(a) has *n*<sup>*h*+3</sup> classes, and Lemma 15.2 loses a fixed power of *n*. Lemmas 11.1, 12.1, 12.2, 13.4 and 13.6 need a few more digits, for instance *a* − θ ≥ 4 instead of *a* − θ ≥ 1. The security parameter need not be a power of two. The same holds for *N* in Theorem 7.1(a), since the Lean form of the imported theorem covers all *N*.
- **Not formalized** are the account of Alekhnovich's own scheme (Section 2.1), the count showing that the attack of Section 2.3 fails against two arms, and the remark on chosen ciphertexts at the end of Section 10, which applies a published transformation. The remark in Section 7 that *x* > 2 needs no assumption is `hard_with_many_matrices` in `pke-from-plain-minrank`.

To check these proofs, run `python3 check.py pke-from-lpn-beyond-alekhnovich` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
