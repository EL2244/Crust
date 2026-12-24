# Conjugacy of shifts of finite type, in Lean

This project uses Lean 4.34.1 and Mathlib. It proves every theorem and corollary of Part I of the paper, including the existence of one algorithm that decides conjugacy:

```lean
def ConjugacyDecidable : Prop :=
  ComputablePred fun input : (Σ n, Mat n) × (Σ m, Mat m) => Conjugate (edgeShift input.1.2) (edgeShift input.2.2)
```

Nothing is assumed. Each result that the paper's proofs quote is either proved here or avoided.

## What to read

`ShiftConjugacy/Definitions.lean`, `Invariants.lean` and `Statements.lean` say what is proved, in about 400 lines. Computability, primitive matrices, the shift map and least periods are Mathlib's. The only thing that these files take from the shared library is the numbering of a square matrix by the list of its rows, in `Shared/Complexity/Definitions/Partrec.lean`. Nothing else has to be trusted. `Main.lean` proves each statement and says where to look next.

| Paper | Statement |
|:-|:-|
| Theorem 1.1, for matrices and for lists of forbidden words | `ConjugacyDecidable`, `ConjugacyDecidableFromWords` |
| Theorem 1.2: no missing period | `AllPeriods` |
| Corollary 1.3: the test cases | `FullShift`, `TwoByTwoOrPositive`, `BakerPairs` |
| Equation (3.1) | `ProductFormula` |
| The group (3.2) is finite, and depends only on Δ | `ObstructionGroupFinite`, `OrbitCountsInvariant` |
| Theorem 3.1: the criterion | `Criterion` |
| Corollary 3.2, whose clause on the kernel is `Criterion` for *B* = *A* | `FiniteIndex`, `FinitelyManyClasses` |
| The two examples of Section 3.1 | `KimRoushBit`, `HarmlessMissingPeriod` |
| Classical theorems, which test the definitions | `CurtisHedlundLyndon`, `Williams`, `Krieger`, `ConjugacyInducesIso` |

The statements say "the shift is infinite" where the paper says that a primitive matrix has spectral radius greater than 1. By `exists_represents`, every isomorphism can be given as input to the algorithm of `Criterion`.

`Invariants.lean` follows Section 11 and defines the sign-gyration number of a conjugacy, of a step with entries of either sign, and of an isomorphism. The fact that every isomorphism has exactly one invariant modulo each *k* is in `Criterion`. `sgc_shift` (the shift map turns each orbit by one step), `IsStepConjugacy.induces` (the map of a step is a conjugacy and induces *v* ↦ *vR*) and `IsStepNumber.eq_two` test these definitions, and the last of them is formula (11.2).

## Following the proof

In the proofs, an isomorphism of dimension modules is an integer matrix, and a conjugacy is a sequence of steps *RS* → *SR*. Start with `Equivalences`, which has this vocabulary, and go on in the order below. Each file opens with its idea, and most have a folder of the same name for the details. Power series, their norm and words in elementary matrices are in `Background/`. Square brackets give the number of the nearest lemma, proposition or theorem of the paper.

| File | Paper | Main steps |
|:-|:-|:-|
| `DimensionModules`, `Williams` | Section 5 | `IsConjugacy.decompose`, `HasMatrix.realizable_iff` [5.3] |
| `PolynomialGraphs` | Section 5 | `move_from_recodings` [5.2], `realizable_of_chain` [5.3, from (iii)], `IsEquivalence.related` [5.4] |
| `NegativeCoefficients` | Section 6 | `signedClass` and `class_kept` [6.1], `exists_room` [6.2] |
| `Words` | Section 7 | `suslin` and `WordHom.central` [7.1], `level_with_trivial_rotation` [7.2], `small_word` [7.3], `loops_can_be_filled` [7.4], `WordHom.symbol_pow` [12.5] |
| `CommonLimit` | in place of Section 8 | `matched_hubs`, `satellites_joined` |
| `ClosedWords` | Section 9 | `small_loops_preserve`, `rotation_preserves` [9.5], `ContainsSmallLoops.level` [9.6] |
| `Reduction` | in place of Section 10 | `exists_closedRoute`, `realizable_of_all_periods` |
| `Obstruction` | Section 11 | `signGyration_renaming` [11.1], `exists_polynomial` [11.2], `stepClass_triangle`, `residue_step` and `residue_mul` [11.4], `ob_eq_zero_of_realizable` [11.6] |
| `Winding` | Sections 12.1 and 12.2 | `turn_congr` [12.2], `turn_of_congruent` [12.3], `winding_rotation` and `winding_exchange` [12.4] |
| `Completeness`, `Criterion` | Sections 12.2 and 12.3 | `ResidueMap.inLevel_iff` [12.6], `closed_words_modulo_level`, `ContainsSmallLoops.of_class_zero` [12.7], `realizable_iff_ob_eq_zero` |
| `NamedClass` | Section 11.3 | `hasInvariant_iff` [11.4], `mk_invariants` |
| `Reducible` | Section 13 | `realizableOn_component_of_piece` [part of 13.1], `realizable_iff_components` [13.2] |
| `Signs`, `Arithmetic` | Section 14 | `PositiveSigns.eventuallyNonneg` [half of 14.1], `exists_small_equivalence` [in place of 14.2] |
| `SmallConjugacies`, `Algorithm` | Section 14 | `obstructed_iff`, `exists_small_conjugacy`, `computablePred_conjugate` |

## Differences from the paper

The formal proof absorbs negative edges, rounds a contraction, rotates orbits and counts sign and gyration as the paper does. But it confirms the theorems and not the printed proofs: many lemmas are proved in another way or only in the form that is needed, as their files say. Two larger parts are replaced altogether.

- **Bringing the shifts together.** The paper builds a common star from the determinant and then removes a real multiplier. Instead, this proof puts a new hub on each side, with the two hubs chosen to correspond under the shift equivalence. No multiplier arises.
- **The finite search.** The paper quotes the Jordan–Zassenhaus theorem and the algorithms of Grunewald and Segal. Here lattice reduction shows that conjugate shifts have a realizable filtered shift equivalence over ℤ whose entries and lag are below a primitive recursive bound. The algorithm searches for a conjugacy and, at the same time, for a negative sign or a non-zero class on some piece of each filtered equivalence below that bound. No running time is proved.

In Sections 11 and 12 the formalization follows the paper, but the details differ. The proofs count gyration in the opposite direction, and `NamedClass` converts to the paper's. The numbers of a word come from its Toeplitz matrix, and only words that act on rows are needed. So Proposition 12.2 is proved for rows (`turn_congr`, `turn_conj_letter_mul`), with *N*(0) = *I* and *q* > *m* + 1, and for columns it is argued on paper only.

`KimRoushBit` shows that one isomorphism is not realizable; Kim and Roush's theorem that their two shifts are not conjugate is neither proved nor used.

To check these proofs, run `python3 check.py shift-conjugacy-decidable` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
