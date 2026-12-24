# Encryption from plain MinRank, in Lean

Every theorem of the paper is proved in Lean 4.34.1 with Mathlib, from the definition of a circuit onwards. Nothing is assumed from the literature or from another of our papers, and only Lean's three standard axioms are used. The reductions hold for classical and quantum circuits, at polynomial, quasi-polynomial and subexponential hardness. As in the paper, the one from search to decision is for classical circuits only. The two statements that end in textbook encryption are also for classical circuits only; against quantum circuits, security is stated for the scheme itself.

## What to read

[Definitions](PlainMinRank/Definitions.lean) and [Statements](PlainMinRank/Statements.lean), about 200 lines together, say what the introduction says. [Definitions/Primitives](PlainMinRank/Definitions/Primitives.lean) and [Statements/Primitives](PlainMinRank/Statements/Primitives.lean) are needed only for the theorems of Parts II to IV. Matrices, rank and real powers are Mathlib's. Beyond that, these files rest on the shared library's definitions of probability laws, circuits, polynomial time and encryption.

| Paper | Statement |
|-|-|
| The title | `EncryptionAtAnyRank`; from search to textbook encryption, `EncryptionFromPlainMinRank` |
| Theorem 1.2 | `OnePointGivesRegion` |
| Theorem 1.3 | `RegionGivesSupportLearning`; at the scheme's own K and v, `RegionGivesHardKeys` |
| Search to decision, cited in Section 1.1 | `SearchSuffices` |
| Theorem 2.2, and 7.1(f) | `SchemeIsCorrect`, `RegionGivesSecureScheme`; also `SchemeIsEfficient`, `RegionGivesEncryption` |
| Theorems 7.1 and 7.2 | `Equivalences`, `PowersOfTwoSuffice` |
| Theorem 7.3, with Corollary 18.1(a) | `DesignedToUniform`; with its bound on the size of the pads, `SmallPadsSuffice` |
| Theorem 14.1 | `RegionIsOneAssumption`, `PowersOfTwoSuffice` |
| Theorem 14.2 | `RegionExtendsToRectangles`, `ThreeRectangularProblems` |
| Corollary 18.1(b), Remark 13.10 | the quantifiers `∀ 𝒞 level`; for Proposition 10.1, see below |
| Theorem 21.2 | `SingleMatricesSuffice` |
| Theorem 24.1 | `GeneratorReplacesPlantedSystems` |

[Sanity](PlainMinRank/Sanity.lean) tests the definitions. Each kind of circuit breaks MinRank when x + y < 1, it is hard outright when x > 2, and in between it is a computational assumption that no parity test refutes. The noise of the published definitions gives the same problems: uniform among the matrices of rank at most r (Chatterjee, Mu and Vasudevan, Definition 3.1), or among those whose column space is one uniform subspace of dimension r (Debris-Alazard et al., Definition 5). Support learning fails when x < 1 and z > y, and the scheme is insecure without its public matrices. Hardness throughout Ω gives the pads and hinting circuits of Theorem 24.1 within its numerical conditions, so that only the generator is left to assume.

## The proof

Start with [Equivalences](PlainMinRank/Equivalences.lean), which closes the circle of reductions in a page; [Main](PlainMinRank/Main.lean) adds the rest. Once its coins are fixed, every reduction in that circle is an *affine* map of its challenge. So the lemmas are about one distance that affine maps do not increase (`Rules/`), and gates are counted once, in `Attackers/`.

| Paper | File, with the folder of that name | Main steps |
|-|-|-|
| Lemmas 8.2, 8.3 | BlowUp | `hasTiling_two_pow`, `blowUp` |
| Section 3, Lemma 8.5 | Garbling | `gate_sum`, `coefficients_pseudorandom`, `garbling` |
| Section 9 | OnePoint | `FamilyPad.step` (9.3), `familyPad_of_instances` (9.4) |
| Section 10 | Decomposition | `CanDecompose.decomposition` (10.1) |
| Lemmas 11.2 to 11.4 | Relations | `contraction`, `absorb`, `flood` |
| Rest of Section 11; Sections 12, 18 | Uniform | `Standing.ladder` (11.6), `near_of_systematic` (18.2), `allShapesAreHard_of_standing` (18.3) |
| Section 13 | Scheme, Cipher, Primitives, Shapes | `secure_of_supportLearning` (13.3), `Near.exists_planted`, `Near.hasKDMCipher` (13.4), `HasKDMCipher.hint` (13.6) |
| Sections 15, 16 | Region | `UniformRightPad.substitute` (15.3), `five_stages` (16.6), `decrease` (16.9), `pads_of_high_point` (16.10) |
| Section 17 | Rectangular | `pads_of_three_problems` (17.4) |
| Sections 19 to 21 | SingleMatrices | `rank_high_terms_le` (20.1), `exists_square_relation` (20.3), `restrictedRange` (21.7) |
| Sections 22 to 24 | Generator | `PlantedRelation.plantedSystem` (22.2), `Supplies.plantedRelation` (23.2) |

## Where Lean and the paper differ

- The bound t^(15C) on the pads in Theorem 7.3 is not tracked through its proof; [SmallPads](PlainMinRank/SmallPads.lean) deduces it from Part IV. The parameters t and C are integers, and log t is rounded down. Hypotheses (b) and (c) of Theorem 7.1 contain (a), and only (a) is also stated at powers of two.
- Theorems 21.2 and 24.1 also hold for quantum circuits, 21.2 at subexponential hardness too, and 24.1 loses only a polynomial factor. Two-sided MinRank may have any number of rows, and the scheme any side n.
- A quantum gate set contains CNOT and Hadamard as well as NOT and Toffoli. The paper allows any finite universal set with NOT and Toffoli.
- The scheme is proved to run in polynomial time when the exponent is rational. Its security is proved asymptotically at all exponents, without the concrete bound of Proposition 13.3. That step also uses support learning with n²/4 public matrices, where the proposition needs only the K of the scheme.
- The lemmas are proved in the form the theorems require, often with different constants or a shorter argument, as the comment at the top of each file explains. Lean therefore guarantees the theorems, but not every lemma as stated in the paper. In particular, Lemmas 6.2, 13.5, 17.1 and 17.2 and Proposition 17.3(a) are bypassed, and Lemmas 13.4, 13.6, 13.8, 16.4(b), 19.2, 20.3 and 22.2 are proved under narrower hypotheses. Where a lemma on a public part says efficiently computable, as 8.3 does, Lean says affine. Proposition 10.1 is proved for every class of attackers, but with 2^(3ν) uniform matrices, scalar public coefficients and a noise term at every cut.
- Side remarks are not formalized: the cited attack on too many noisy codewords, the footnote on stationary MinRank, the low-rank variant at the end of Section 2, and the estimate n > 2^(2^200).

To check these proofs, run `python3 check.py pke-from-plain-minrank` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
