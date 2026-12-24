# MinRank implies LPN, in Lean

If MinRank is hard at one point with few unknowns, or at all points with x + 2y > 2, then LPN is hard at every constant noise rate. This is proved here from the definition of a circuit onwards: for classical and quantum circuits, at polynomial, quasi-polynomial and subexponential hardness, and over finite fields of characteristic two. The proofs use Lean 4.34.1 and Mathlib, and nothing is assumed from the literature. The results of *Encryption from plain MinRank* and *Public-key encryption from LPN beyond Alekhnovich's barrier* are imported from their own formal proofs, the second only for the chain of Section 1.

## What to read

[Statements](MinRankToLPN/Statements.lean) and [Definitions](MinRankToLPN/Definitions.lean) have about 100 lines together. They take MinRank and the meaning of "hard" from `PlainMinRank.Definitions`, and binary LPN, probability laws and circuits from the shared library. Three statements need a little more, as the table shows.

| Paper | Statement |
|-|-|
| Theorem 1.1 | `MinRankImpliesLPN` |
| Corollary 8.2 | `MinRankImpliesFieldLPN` |
| Corollary 8.3 | [`MinRankImpliesSubspaceWithNoise`](MinRankToLPN/Statements/Subspace.lean) |
| The point (3/4, 1/2) | `AnAttackOnLPNBreaksMinRank` |
| Finding the secret (Section 1) | `AnAttackOnLPNFindsTheSecret` |
| The chain (Section 1) | `MinRankLiesBetween` |
| Few products are left (Section 4.3) | [`ProductsMerge`](MinRankToLPN/Statements/Merging.lean), with [Definitions/Merger](MinRankToLPN/Definitions/Merger.lean) |
| Theorem 8.1 | [`PrimitivesImplyLPN`](MinRankToLPN/Statements/Exact.lean), with `PlainMinRank.Definitions.Primitives` |

[Sanity](MinRankToLPN/Sanity.lean) shows that the fields exist, that binary LPN with k² equations is statistically far from uniform, that LPN is easy without noise (in all three forms, for each class of circuits), and that merged noise is sparse but cannot be removed altogether. It also shows that the premises of Theorem 8.1 hold if MinRank is hard, and it has Winograd's example. The formal proof of *Encryption from plain MinRank* shows that hypothesis (a) of Theorem 1.1 implies hypothesis (b), and that MinRank is easy for x + y < 1.

## The proof

Start with [Reduction](MinRankToLPN/Reduction.lean), which joins the steps of Part I and runs the race against 2^g. Once its coins are fixed, each hybrid step is a polynomial map of constant degree, so gates are counted only once, in `Circuits/Costs`. [Main](MinRankToLPN/Main.lean) draws the conclusions, and [Subspace](MinRankToLPN/Subspace.lean) adds Corollary 8.3.

| Paper | File, with the folder of that name | Main steps |
|-|-|-|
| More factors: Sections 3, 9, 10 | Factors | `eventually_splits` (7.5), `Factors.hasKey` (9.2), `HasKeyedPad.hasLists` (9.8), `tablesExist` (10.1) |
| Fewer products: Sections 4, 11 | Merging | `exists_selector` (11.2), `pr_reads_le` (11.3), `exists_layout` (11.4), `canMerge` (11.1) |
| Random equations: Sections 5, 12 | Garbling | `quadratic_generator` (9.6), `hasBlock` (11.5), `hasLabels`, `hasInputPads`, `garbling` (12.1) |
| Two runs of the attacker: Section 7.2 | Conventions | `estimation` (7.2), `combine_twice` (9.3) |
| Independent errors: Section 12.5 | Ending | `blocks_flood`, `few_missed`, `near_fieldLPN`, `fieldLPN_of_randomEquations` |

## Where Lean and the paper differ

- Theorem 8.1 has the same fourth root as in the paper, but the size parameter t is k itself, and the primitives are assumed at sizes from k^(1/B) on, up to k^B for the pads and up to k for the others. The field may have any basis. Quantum circuits may have advice, their input qubits do not count toward the size, and their gate set must contain CNOT and Hadamard as well as Toffoli and NOT. The example, finding the secret and the chain are stated for classical circuits of polynomial size. As in the paper, an attack is one that succeeds at infinitely many sizes.
- The lemmas and propositions of Part II are proved in the form that the theorems need, with other sizes and often by a shorter route, which the opening comments describe. So Lean vouches for the theorems and not for each printed lemma. In particular Lemmas 9.4, 9.7, 10.2 and 10.3 are replaced by other arguments. Lemma 9.3 is proved only for b₀ = 1, and that case serves for Lemma 9.6 too. In Proposition 12.1, Lean bounds the number of noisy positions only on average. In Section 12.5 it counts what the helpers miss in the space of rows, and it reaches the hyperplane by adding basis vectors where the paper deletes coordinates.
- The number of products in the final noise is a larger polynomial in g than the paper's. Lean confirms the count of Section 4.3, that merging leaves G² products with G = O(b²g), for D positions and pads with D^(1/b) cells in a slice. It does not confirm the constants of Section 8.2 or the rate O(b⁶g⁴2^(−g) log g) of Section 5. The figures of Section 6 (127 factors, and the size of k) rest on those constants, and Sanity checks only the arithmetic that leads to them.

To check these proofs, run `python3 check.py minrank-to-lpn` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
