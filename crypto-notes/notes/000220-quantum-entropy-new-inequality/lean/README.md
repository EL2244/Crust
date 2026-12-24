# An inequality for quantum entropy beyond strong subadditivity, in Lean

Every state of 28 finite-dimensional systems satisfies ZY(a₁, b₁, c₁, d₁) + 10⁵ Δ ≥ 0, and this does not follow from strong subadditivity and weak monotonicity. The theorem, its corollary and the approximate copy lemma are proved with the paper's constants. **Nothing is assumed.** The project uses Lean 4.34.1 and Mathlib. Strong subadditivity and Schumacher's typical subspaces are proved in the shared library.

## What to read

[Definitions](QuantumEntropy/Definitions.lean) and [Statements](QuantumEntropy/Statements.lean), about 200 lines together. Beyond Mathlib, they take density matrices, the partial trace and von Neumann entropy from the shared library, a few lines each (Quantum/Definitions/Mixed and Information). The two statements about random variables also take its Shannon entropy (Probability/Definitions and Probability/Entropy/Definitions). [Main](QuantumEntropy/Main.lean) pairs each statement with its proof.

| Paper | Statement |
|-|-|
| The theorem of Lieb and Ruskai, (1.1) and (1.2) | `StatesAreBasic` |
| **Theorem 1.1**, the inequality | `InequalityHolds` |
| **Theorem 1.1**, the basic inequalities do not imply it | `InequalityIsIndependent` |
| The answer to Pippenger's question | `BasicInequalitiesAreIncomplete` |
| Corollary 1.2 | `ConesDiffer` |
| Theorem 2.2, the approximate copy lemma | `ApproximateCopyLemma` |
| Theorem 7.1 | `ViolationWithoutPenalty` |
| Lemma 7.2, Δ ≥ ε and Δ ≥ 0 (and `CopiesUpTo.nonneg` for ε ≥ 0) | `PenaltyDominates` |
| Pippenger's theorems: the closure is a convex cone, and the two cones agree for at most three systems | `QuantumConeIsConvexCone`, `ConesAgree` |
| Classical copies have Δ = 0, which gives back the theorem of Zhang and Yeung | `ClassicalCopiesHaveNoPenalty`, `SharedClassicalValues`, `ClassicalZhangYeung` |
| A state with S(B\|A) = −1 exists, and has no second sample (Section 2.2) | `NoSecondSampleOfEntanglement` |

[Remarks](QuantumEntropy/Remarks.lean) proves three remarks of the introduction: poor spares make the inequality slack, the constraint Δ = 0 would not separate the closed cones, and four systems would suffice if ZY ≥ 0 held for all states. [Sanity](QuantumEntropy/Sanity.lean) tests the definitions. Marginals, entropies, the basic inequalities and ZY agree with their usual forms, an entangled pure state has Δ = 0 and meets the inequality with equality, a single term of Δ can be negative, and the conclusion of the copy lemma fails for some state when λ < 1/4.

## The proof

Start with `exists_threeProperties`, at the end of [Construction](QuantumEntropy/Construction.lean). It flattens the state, applies the equality test, and glues the result to its mirror image. `exists_secondSample` applies this to many repetitions of a state. The copy lemma and Theorem 1.1 are two instances of it. The theorem does not go through the copy lemma, which needs 72 systems; `inequality_of_copy_lemma` is that route.

| Paper | File | Main results |
|-|-|-|
| Lemmas 2.1 and 4.1 | Tables | `Basic.five_systems`, `.union_le`, `.le_union` and `.replace` |
| Section 4.2, Lemmas 4.2 and 4.3 | Matrices, Systems/ | `exists_normalized`, `Allows.minEntropyGE`, `opNorm_chain_le` |
| Section 4.3, Lemma 4.4 | Typical, Repetition | `HasTypicalProjectors.exists_flat` and `.exists_tie`, `eventually_hasTypicalProjectors` |
| Figure 2 and (5.4) | Moves | `Moves`, `moves_reduced` |
| Proposition 5.1 | EqualityTest, Spares | `Ties.isEqualityTest`, `Setting.exists_equalityTest` |
| Figures 1 and 3 | Gluing | `glue`, `schmidt_glue_le`, `maxEntropyLE_glue_tie` |
| Lemmas 6.1 to 6.3 | Construction | `Setting.exists_flattened`, `.le_norm_glue` and `.exists_threeProperties` |
| Sections 3.3 and 6.3 | SecondSample, CopyLemma | `exists_secondSample`, `disjointLayout` |
| End of Section 2.2 | CopyLemma | `zhangYeung_of_three_parts`, `inequality_of_copy_lemma` |
| Section 7 | Penalty, Inequality, Cones | `vamosTable`, `economicalLayout`, `zhangYeung_of_copies` |
| Pippenger's theorems, which the paper quotes | Pippenger/ | `State.exists_dilution`, `exists_codeState`, `basicCone_three_subset` |

## Where Lean and the paper differ

- We carry out the construction once, for any layout of nested and disjoint sets. Sections 6 and 7.2 each give one such layout. For the 28 systems we use s = 4 where the paper keeps the values for s = 9, and the constant 92 · 708 becomes 92 · 388. Both are below 10⁵.
- Bounds on norms are written in bits, and the number N of repetitions is absorbed into S, ε, δ and η. So the paper's powers of K become multiples of η.
- The lemmas of Sections 4 to 6 are proved in the forms in which they are used, which their comments describe, and some exponents are rounded differently. For (Marginals) and (Independence), the test moves the bounds before the gluing and not after it.
- The glued systems stay in their maximally entangled state instead of being discarded.
- The copy lemma allows A or B to be empty, Theorem 7.1 holds for families of any positive size, and Lemma 7.2 does not need families of even size.

Not formalized: the motivating examples of Section 3, such as the hidden coin, and the other results that the paper quotes as background, such as the constrained inequality of Linden and Winter. No proof uses any of these.

To check these proofs, run `python3 check.py quantum-entropy-new-inequality` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
