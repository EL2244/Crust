# The Lean proofs

These files prove that public-key encryption exists if the key of either cipher of the paper is hard to find. The proofs go all the way from the assumption to the scheme and its running time. They assume no result from the literature, and use Lean 4.34.1 and Mathlib.

## What to read

[Statements.lean](RandomWiring/Statements.lean) states the theorems, and the four short files in [Definitions](RandomWiring/Definitions) contain the two ciphers, the assumptions, and admissibility. Circuits, probability, polynomial time and chosen-ciphertext security are defined in the library [`shared`](../../000017-index-of-encryption-and-complexity-notes/lean/shared/Shared). Everything else, such as real numbers, fields, matrices and the alternating group, comes from Mathlib.

| In the paper | Statement |
|-|-|
| The claim on the front page, for 8 log₂ *n* rounds | `Headline` |
| Theorem 1.1, with both clauses | `EncryptionFromKeyRecovery` |
| Theorem 9.6, its general form | `EncryptionFromAnyKeySchedule` |
| Theorem 1.2, for all words of three bits or more | `EncryptionFromRandomMatrix` |
| Theorem 17.2, its general form | `EncryptionFromRandomColumns` |
| Proposition 16.2, the finite test | `FiniteTest` |
| Example 16.3, two admissible pairs that meet the finite test | `ExamplesAreAdmissible` |

[Sanity.lean](RandomWiring/Sanity.lean) tests the definitions. An attacker sees only a few chosen plaintexts. It can break the network with no rounds, and the other cipher without its later rounds, but it cannot win by guessing blindly. Exhaustive search refutes the assumption on the network for every exponent greater than 1. For the cipher *x* + *f*(*k*), recovering the key amounts to inverting *f*, and counting circuits gives an *f* for which this is hard at exponential size; point functions do the same for `HidesKey`. Words of every width exist, depth means what it does for the circuits of `shared`, and the rounds of the network are shallow and easy to invert. A linear S-box fails (Quartets), (Zero-sum) and (17.1). There is a natural property against depth 0 and none against depth 2μ. It is open whether they exist against NC¹, and `NaturalPropertiesExist` appears only in the last clause of Theorem 17.2. A scheme that shows its message or never decrypts fails the conclusion.

## The proof

Begin with [ImaginaryFault.lean](RandomWiring/ImaginaryFault.lean), which proves that an attack that tampers with random round constants needs no tampering. [NetworkTheorem.lean](RandomWiring/NetworkTheorem.lean) puts together the theorems on the network, and [RandomMatrix.lean](RandomWiring/RandomMatrix.lean) those on a random matrix. Each part below is a file that states the steps, and a folder of the same name with the details.

| In the paper | Part | Theorems |
|-|-|-|
| Fact 8.11, Lemmas 14.2 and 14.3 | `Algorithms` | `pseudorandom_formulas`, `nonempty_keyedFormula` (in `RandomMatrix`), `recovery_of_natural_property`, `recovery_of_solver` |
| Proposition 8.13 | `Scheme` | `scheme_secure_unless_easy` |
| Proposition 10.4 | `Trees` | `trees_evaluate_formulas` |
| Lemma 11.2 | `Comparison` | `double_path_compares` |
| Proposition 11.5 | `Fault` | `gadget_carries_faults` |
| Proposition 12.3 | `Wiring` | `most_wirings_are_good` |
| Proposition 13.2 | `Plaintexts` | `exists_plan` |
| Proposition 14.4 | `Recovery`, `ImaginaryFault` | `faultAttack_of_two_gadgets`, `FaultAttack.rarely_hard` |
| Lemma 15.2 | `Obstruction` | `exists_good_without_attack` |
| Propositions 15.3 to 15.5 | `Hardness` | `no_natural_properties`, `not_both_easy`, `not_easy`, applied to `noTallPair`, `noShortPair`, `noShortOne` |
| Proposition 16.2, Example 16.3 | `FiniteTest` | `finite_test`, `examples_are_admissible` |
| Lemmas 17.3 and 17.4; Proposition 17.7 at one length, from a solver to a search solver | `RandomMatrix` | `broken_of_natural_property`, `broken_of_searchSolver`, `hasSearchSolver` |

The scheme and its security at one setting of its parameters are imported from the [proofs of the Three XORs paper](../../000018-pke-from-three-xors/lean/README.md) and from the library [`block-ciphers`](../../000017-index-of-encryption-and-complexity-notes/lean/block-ciphers). Only the part `Scheme` uses them, and it translates their notions into ours, with the help of the library [`bridges`](../../000017-index-of-encryption-and-complexity-notes/lean/bridges). None of their definitions has to be trusted.

## How it differs from the paper

The theorems are the paper's, up to rounding. Theorem 17.2 is slightly stronger, since its block lengths need only have polynomial gaps. Its words form a field, which is no restriction. Theorem 1.2 asks for later rounds on every large number of words; rounds that exist only for some, like those of the network, fall under Theorem 17.2. Proposition 16.2 does not need words of three bits. Example 16.3 says that two pairs pass the program's test, and Lean proves that they are admissible and meet (Planes) and (Zero-sum). `Headline` concludes polynomial security, and the quasi-polynomial claim is in Theorem 1.1.

The lemmas follow the paper's, but many have other constants, radii or error bounds, and some are stated only in the form that is used. So they verify the paper's argument and not each of its constants. Proposition 8.13 is proved for some γ, where the paper has every γ ≥ 2β. Fact 8.11, which the paper cites, is proved here in the form that is used, with a bound on the size in place of the depth in part (b).

The formalization does not cover the heuristic attacks and the conjecture of Section 6, the pairs that only the program tested (Table 1 and the 16 optimal S-boxes), the short list of predictors in Lemma 8.4, which is not needed, or the cited remarks on the size of the keys and on longer messages.

## Checking it

To check these proofs, run `python3 check.py pke-from-spn-key-recovery` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
