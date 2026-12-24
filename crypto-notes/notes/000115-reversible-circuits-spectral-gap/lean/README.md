# Random reversible circuits have spectral gap Θ(1/*n*), in Lean

Both theorems of the paper are proved in full, with the printed constants: the gaps of the three kinds of random gate and of
brickwork, and the sufficient and necessary numbers of gates. Nothing is assumed beyond Lean's three standard axioms. The project
uses Lean 4.34.1 and Mathlib.

## What to read

[Definitions](ReversibleCircuits/Definitions.lean) and [Statements](ReversibleCircuits/Statements.lean), about 260 lines, are
the only files of this project that have to be trusted. They rest on Mathlib, and on two notions from the shared library: finite
probability distributions (`Law`) and, for one remark, attackers with two-way access to a permutation (`QueryIndist`, `bothWays`,
`idealPermutation`). As in the paper, the gap is 1 minus the operator norm of the transition matrix on the subspace of biases.
For *t* ≤ 2ⁿ this norm is the distance, on all tuples, from the transition matrix of a uniform permutation (`norm_sub_unif`).

| In the paper | Statement | Proof, in [Main](ReversibleCircuits/Main.lean) |
|-|-|-|
| Theorem 1.1 | `AllToAllGap`, `AllToAllCount` | `allToAll_gap`, `allToAll_count` |
| Theorem 3.2 (a), the other cases | `WidthTwoGap`, `NearestNeighbourGap`, `BrickworkGap` | `widthTwo_gap`, `nearestNeighbour_gap`, `brickwork_gap` |
| Theorem 3.2 (b), the other cases | `WidthTwoCount`, `NearestNeighbourCount`, `BrickworkDepth` | `widthTwo_count`, `nearestNeighbour_count`, `brickwork_depth` |
| The two displayed bounds of Section 4, for the gates of Theorem 1.1 | `ExplicitCount` | `explicit_count` |
| Pointwise closeness limits adaptive, two-way attackers (Section 1) | `FoolsAttackers` | `fools_attackers` |
| 2ⁿ − 2 is the largest possible *t* (Section 1) | `NoGapBeyond` | `no_gap_beyond` |
| The bound on all tuples, against a uniform even permutation (Section 1) | `MomentGap` | `moment_gap` |
| Most gates may be affine (Remark 2.5) | `MostlyAffineGap` | `mostlyAffine_gap` |
| The conjecture of Feng and Ippoliti on controlled flips (Section 3) | `NeighbourFlipGap` | `neighbourFlip_gap` |

[Sanity](ReversibleCircuits/Sanity.lean) tests the definitions. A uniform permutation has gap 1 and is pointwise close with error 0;
doing nothing has gap 0 and is not close with any error below 1; affine gates alone have gap 0 for four strings; the
transition operator of a random gate is positive semidefinite; the gap does not grow as *t* goes up to 2ⁿ; it implies the usual
Poincaré inequality; and on four wires or more the gates generate exactly the even permutations.

## The proof

Start with [Ring](ReversibleCircuits/Ring.lean), which puts the main idea together in one page.

| In the paper | File | Name |
|-|-|-|
| Averaging over a group; formula (2.1) | `Averaging`, `Gap`, `Sanity` | `le_spectralGap`, `le_spectralGap_iff` |
| The ring and its moves | `Ring/Moves`, `FoldedRing` | `WireRing`, `exists_foldedRing` |
| Proposition 2.1 | `Ring` | `WireRing.half_le_sum_loss` |
| Lemma 2.2 | `Background/Projections` | `gap_of_neighbours` |
| Lemma 2.3 | `Ring/Neighbours` | `WireRing.gap_of_pair` |
| Lemma 2.4 and identity (2.3) | `Ring/Generation`, `BackToGates`, `Adding` | `WireRing.alternatingGroup_le`, `WireRing.generated_eq`, `CanAdd.commutator` |
| Inequality (2.4) and its average | `BackToGates` | `WireRing.half_le_sum_loss_gates`, `half_le_meanLoss` |
| The comparison that closes Section 2.5 | `Comparison` | `le_spectralGap_allToAll_of_hasDepth`, `le_spectralGap_nearestNeighbour_of_hasDepth` |
| Gates on a line; brickwork | `Line`, `Background/Projections` | `le_sum_loss_brick`, `detectability` |
| Controlled flips on a circle | `Flips` | `closure_isLocal` |
| From distinct strings to all tuples | `Moments` | `norm_sub_unif`, `norm_sub_alternating_le` |
| Upper bounds on the gaps | `FirstBit` | `hasSlowBias_of_touches` |
| Section 4 | `Counts/` | `pointwiseClose_of_gap`, `MissesAWire.le_steps` |

## Differences from the paper

- The gaps and the explicit counts are also proved for *t* = 1. Wires are numbered from 0.
- For the other two kinds of gate, the explicit lower bound of Section 4 is the lemma `MissesAWire.le_steps`.
- The quadratic move follows the paper's second description and may be any affine function of the bits of *y* and *y*³, so the trace does not appear. Proposition 2.1 is proved for all block sizes of four or more, with six wires in *y*₂.
- Lemma 2.3 uses a short computation with an eigenvector, not the plane of Figure 2. Lemma 2.4 avoids general affine maps: it reaches a Toffoli gate with a second commutator, and builds a 3-cycle through any two strings that differ in one bit.
- Identity (2.3) is stated the way it is applied: if a group has the first two maps, then it has the third.
- In Section 4, the slow bias is read off where it is largest, and not from its mean.
- For the depth that brickwork needs, the probability 1/8! that a gate is the identity replaces the paper's 1/105. This
  changes only the constant in Ω(*nt*).
- The ring of cards is not formalized, and nor are the results of other authors that the paper compares itself with.

To check these proofs, run `python3 check.py reversible-circuits-spectral-gap` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
