# The Lean proof

This project proves Theorem 1.1 and Corollary 1.2 of "Oil and Vinegar Implies Public-Key Encryption", by the paper's steps and for
the scheme that the paper describes. Nothing is assumed beyond the hardness hypothesis of each statement. Attackers are Boolean
circuits, and the scheme's algorithms are Turing machines that run in polynomial time. It uses Lean 4.34.1 and Mathlib.

## What to read

To see **what** is proved, read three short files in `OilAndVinegar`:

1. `Definitions/Assumptions` defines forms, keys and the hardness assumptions.
2. `Definitions/Encryption` says when a scheme is uniform, perfectly correct and pseudorandom.
3. `Statements` states the results.

Fields, subspaces, matrices, rank, and bilinear and quadratic forms are defined in Mathlib. The rest comes from the `Definitions` modules of
the shared library: probability (`Probability`), circuits and polynomial time (`Complexity`), indistinguishability, one-wayness and
encryption (`Cryptography`), and `PolyBounded` (`LinearAlgebra`). The statements also use the one-line class `Faithful` of
`Shared/Complexity/Bits/Basic`, which says that different elements have different bits. The scheme itself, with operators and
mosaics, is in `Definitions/Construction`, and the steps of the proof are stated in `Statements/Steps`.

To see **why** it is true, start from `Main`, which joins the steps. Each step has a file and a folder of the same name. The heart
of the paper is in `Mosaic/Windows`, `Mosaic/Cells` and `Mosaic/Square`.

`Sanity` tests the definitions. For example, the lists of coefficients in a key correspond one to one to Mathlib's quadratic forms,
and hiding a fixed oil space behind a random invertible matrix gives our distribution of keys. A circuit that holds a table of all
answers breaks each assumption and the scheme, and an attacker that ignores its input breaks none of the assumptions. The conclusion
gives one-way functions, and it fails for a scheme that sends its bit in the clear or ignores it. One random product is an operator
if it may shrink its input enough, and a mosaic without noise does not look random.

## The paper's statements

| In the paper | In Lean | Proved in |
|-|-|-|
| If the secret subspace is hard to find, then public-key encryption exists | `EncryptionFromHiddenOilSpace` | `Main` |
| Theorem 1.1 | `MainTheorem` | `Main` |
| The same two for the scheme of Section 2.3, with operators that keep more than *s*<sup>0.99</sup> rows and look random on *s*<sup>*g*/4</sup> inputs (almost *s*<sup>1/4</sup> for signature keys) | `SchemeFromHiddenOilSpace`, `SchemeFromSearch` | `Main` |
| The scheme resists chosen plaintexts, and gives encryption in the usual sense | `ResistsChosenPlaintexts`, `FairCoinsSuffice` | `Scheme/FairCoins` |
| The polar forms of a key have the distribution 𝒵 | `PolarFormsOfKey` | `Corollary/PolarForms` |
| For signature keys, one-wayness gives the hypothesis | `OneWaynessGivesHypothesis`, through `OneWaynessHidesOilSpace` and `HiddenOilSpaceGivesHypothesis` | `Main`, from the lemmas of `Corollary` |
| Corollary 1.2 | `EncryptionFromOneWayness` | `Main` |
| The same if signatures are hard to forge, for hash values of any distribution | `EncryptionFromUnforgeability` | `Main` |
| The theorem covers the planted totally isotropic space problem of Liu, Qiao, Tang and Zhang | `EncryptionFromPlantedSpace` | `Main`, from the lemmas of `Corollary/Planted` |
| The public map is affine on each coset of the oil space | the lemma `Corollary.publicMap_add` | `Corollary/Inversion` |
| A public key lists inputs and outputs of a secret linear map | the lemma `Search.law_samplesOfForms` | `SearchToDecision/FixedKey` |
| Lemma 6.1, the mosaic lemma | `MosaicLemma` | `Mosaic` |
| Lemma 6.2 and Step 1 | `SolverFromDistinguisher`, `DecisionFromSearch` | `SearchToDecision` |
| Step 2 | `OperatorsFromDecision` | `Transposes` |
| Operators keep rank low and commute, and Step 3 | `OperatorsKeepRankLow`, `OperatorsCommute`, `SchemeFromMosaics` | `Scheme` |

## How it differs from the paper

- Theorem 1.1 needs only *r* > 2, not *r* ≥ 2 + ε. "Hard to find" in the headline asks only that attackers succeed with
  probability at most some constant below 1. A circuit that finds a subspace outputs a basis.
- "Public-key encryption exists" is proved in two senses: that of Theorem 1.1, and the shared library's, which has bit strings, fair
  coins and negligible error.
- The paper restricts the sides of operators, tiles and grids to powers of two. The Lean proof has no such restriction, so its mosaic lemma assumes operators of every large side, which its Step 2 supplies. Exponents need not be rational.
- The scheme of Section 2.3 is correct once the tiles are large. For Theorem 1.1 the security parameter is shifted past that size.
  The paper instead sends the bit unencrypted at the small sizes.
- Some constants inside the proofs differ. In the mosaic lemma, the names of the keys differ in more than a quarter of their places (0.15 in the paper), and Behrend's box has a constant side. Each file's opening comment notes where it departs from the paper's argument.
- The statements assert that the operators, the pattern and the noise exist and can be constructed in polynomial time. One can see from their constructions, `Transposes.sixProducts` and `Mosaic.Design.noise`, that no oil-and-vinegar key is generated along the way.

Not formalized, and not used: the attacks that the introduction mentions and the results that it cites, the side remarks of Sections
2.1 and 2.2 (such as the exchange without noise), and the estimates of size in Section 5.

## Checking it

The only axioms are `propext`, `Classical.choice` and `Quot.sound`.

To check these proofs, run `python3 check.py pke-from-oil-and-vinegar` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
