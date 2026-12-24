# The testable codes in Lean

This project proves the theorems of the paper from end to end: the locally testable codes, with the size of their constant and the running time of the construction, the small-set expanders, and Majority is Stablest. It uses Lean 4.34.1 and Mathlib, and nothing is assumed. The group and its Tanner code are imported from the Lean of note 000203 on Tanner codes, and the theorem of Mossel, O'Donnell and Oleszkiewicz, which the paper cites, is proved here.

## What to read

`Definitions.lean` and `Statements.lean`, in the folder `TestableCodes`, say what is proved, in about 250 lines. They take linear algebra, Hamming distance, eigenvalues and the Gaussian measure from Mathlib. From the shared library they take linear codes, finite probability, the characters of the cube, the normal distribution function and polynomial time on Turing machines. Nothing else has to be trusted for the results in this table. `Main.lean` proves them, under the names `logarithmic_redundancy` and so on.

| Paper | Statement |
|:-|:-|
| Theorem 1.1: testable codes with logarithmic redundancy | `LogarithmicRedundancy` |
| The constant C is triply exponential in O(d³) | `TriplyExponentialConstant` |
| For fixed d, the code and its test are computed in time polynomial in log N | `ExplicitConstruction` |
| Theorem 1.2: small-set expanders with many large eigenvalues | `SmallSetExpanders` |
| Theorem 7.1: a random hash counts errors | `ManyOddBuckets` |
| Theorem 7.2: testing with one parity check | `SingleParityCheck` |
| Its constant C is triply exponential in O(d³ + κ) | `SingleCheckConstant` |
| The question of Gopalan, Vadhan and Zhou, with strong soundness | `StrongSoundness` |
| Theorem 8.1: Majority is Stablest on the space of checks | `MajorityIsStablestOnChecks` |

Three files put the definitions to the test. `Sanity.lean` proves the remarks of the introduction: for d ≥ 2 the redundancy is within the factor C of the least possible for any binary code (`HasTestableCodes.near_optimal`), a code whose checks are all heavy has no local test (`not_isLocalTest`), and no nonadaptive test gets by with far fewer queries (`IsLocalTest.exists_many_queries`). It also has small objects that fail the definitions: a repetition code, a single fixed hash, and two graphs that each have only one of the properties in Theorem 1.2. `Walk/Examples.lean` shows that majority meets the hypothesis of Theorem 8.1, that dictators violate its conclusion, and that the conclusion fails for a simpler noise. `Stablest/Sheppard.lean` derives Sheppard's formula from our Gaussian noise stability.

## Following the proof

Start with `Main.lean` and `Test.lean`; in them, `pr_many_oddBuckets` links the two halves of the argument. The key step is that the lists have no twist, and it is in `Light/NoTwist.lean`, which follows Section 2.4. A name in the second column stands for a folder and, where there is one, the file next to it that assembles its steps.

| Paper | Files | Numbered statements |
|:-|:-|:-|
| Section 3 | `TannerCode` | Restated from the note on Tanner codes |
| Section 4 | `Construction` | Lemma 4.1 is `card_le_dim_twoSided`, (4.1) is `Torus.smul_eq_self`, and (4.4) is `dim_checks_le`. The constants exist by `exists_admissible`. Definition 4.4 is in `Words.lean` |
| Section 5 | `Heavy` | Lemmas 5.1 to 5.4 are `pr_many_odd`, `lt_weight_iff_lt_pairingRank`, `few_zeros_sliding` and `few_light_windows` |
| Section 6 | `Light` | Proposition 6.1 is `weight_le_of_light`, Lemma 6.4 is in `Light/Lists.lean`, and Lemma 6.5 is `exists_sheets` |
| Section 7 | `Test`, `Explicit` | (7.1) is `le_pr_violated`, and the running time is `exists_algorithm` |
| Section 8 | `Walk`, `Stablest` | (8.1) to (8.3) are `bonami`, `eigenvalue_noise_syndrome` and `majority_is_stablest` |
| Appendix A | `Robust` | Proposition 6.3 is `isClose_twoSided`, and Lemma A.1 is `agreement` |
| Appendix B | `Central` | Proposition 6.2 is `SymmetricExtension.injective`, and Lemma B.1 is in `Central/Roots.lean` |

## Differences from the paper

- A hash is linear, and the test reads a uniform bucket. The paper's constant term only renames the buckets. Syndromes are words, as are the sets that represent them.
- Theorem 7.1 holds for odd K too. The constants of Section 4.2 are chosen a little differently, and Lemma 3.6 is proved again, with a bound on the number of digits.
- Lemma 4.1 passes from P to G in one step. Lemma 5.3 is stated for the sums of Section 2.2, without tensors. Lemma B.1 is stated only in the case that is used, and the error locator in Lemma A.1 has a fixed degree.
- Steps 3 and 4 of Appendix B are replaced by a shorter argument, which `Central.lean` explains. So (B.2) and (B.3) are not formalized.
- Theorems 1.2 and 8.1 are both proved for the noise `Walk.noise`. It is defined by one coin for each check, in place of a Poisson number of checks, and has the same eigenvalues (8.2).

One remark at the end of Section 7 is left out: the time to sample the single check of Theorem 7.2. So are the results of others that the paper quotes only for comparison, on BCH and Reed–Muller codes and on the number of large eigenvalues, and the remark in Section 8.1 on solving Unique Games on these graphs.

To check these proofs, run `python3 check.py testable-codes-log-redundancy` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
