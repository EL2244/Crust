# Merkle's puzzles from worst-case 3SUM and shortest paths, in Lean

The results of the paper, Theorems 1.1, 11.2 and 12.3 to 12.5, are proved here end to end, both for Boolean circuits and
for word-RAM programs. Costs are numbers of gates and of machine steps. The first statement to read is `Headline`: if
every program for 3SUM needs time *N*<sup>1.9</sup> on some inputs of each large size, then an explicit version of
Merkle's protocol, whose parties take time *M*, takes time *M*<sup>1.66</sup> to break.

The proofs use Lean 4.34.1 and Mathlib.
One published result is used without proof: the bound ω ≤ 2.372 on the exponent of matrix multiplication, which Alman,
Duan, Vassilevska Williams, Xu, Xu and Zhou prove over every field (SODA 2025). It is a visible hypothesis, and only in
the statements that give numerical values for graphs. The theorems for graphs hold for the true ω.

## What to read

To trust the theorems, read these files in `MerklePuzzles`, together with the shared library's definitions of finite
distributions, circuits, the word RAM and ω. Everything else that they use comes from Lean and Mathlib.

- `Definitions/Algorithms`, `Problems` and `Security`, and `Statements`: about 400 lines.
- `Definitions/Construction` and its folder, roughly 300 lines, matter only for the claims that the protocol is Merkle's.

| Paper | Statement | Proof |
|:-|:-|:-|
| Abstract | `Headline` | `headline` |
| Theorem 1.1, and the one-way function | `PolynomialGap` | `polynomial_gap` |
| Table 1 | `TableOfExponents` | `table_of_exponents` |
| Section 3, the cost (3.2) | `MerkleFromSums` | `merkle_from_sums` |
| Section 4 | `MerkleFromShortestPaths`, `GapFromCliquesAndCuts` | `merkle_from_shortestPaths`, `gap_from_cliques_and_cuts` |
| Theorems 11.2 and 12.3, with the protocol named | `MerkleAtEveryExponent`, `HeadlineForPaths` | `merkle_at_every_exponent`, `headline_for_paths` |
| Section 5, Eve tries every secret | `ExhaustiveSearch` | `exhaustive_search`, and `BrokenAt.of_implements` for the implementations |
| The two readings of Definition 8.3 | beside the proofs | `SecureUnder.at_all_large_lengths`, `SecureUnder.infinitely_often` |
| Theorem 11.2, Remark 11.6 | `FromThreeSum`, `FromThreeXor` | `from_threeSum`, `from_threeXor` |
| Theorem 12.3 | `FromShortestPaths` | `from_shortestPaths` |
| Theorem 12.4 | `FromCliques` | `from_cliques` |
| Theorem 12.5 | `FromCuts`, `FromCutsWithoutCoins` | `from_cuts`, `from_cuts_without_coins` |

The folder `Sanity` tests the definitions. In both models every problem can be solved at every exponent above the
textbook one, and 3SUM at none below 1. Under this true assumption, a broken protocol fails both parts of
Definition 8.3, a bit that is sent in the clear is not secure, an implementation of Merkle's protocol for 3SUM works but
does not have the security exponent 2,
and the identity is not one-way. A protocol that sends nothing hides its bit and does not work. Messages have at most
*M* bits, writing a value loses nothing, and the ranges of the exponents are not empty.

## The proof

`Gap` joins the paper's three links, `Balance` chooses the size of the pieces, and `Theorems` draws the conclusions.

| Paper | Files | Main lemma |
|:-|:-|:-|
| Section 9: an eavesdropper gives an inverter | `Merkle` | `Suitable.invertible_of_eavesdropper` |
| Lemma 10.6: an inverter lists the false positives | `Method` | `Hypergraph.listing_complete`, `Invertible.lists` |
| Lemma 10.9: count, list and subtract | `Method` | `Hypergraph.never_cleared`, `Lists.decide` |
| Section 11: counting by the Fourier transform | `Sums`, `Vectors` | `Sums.fast_candidates`, `Lists.threeSum` |
| Section 12: counting by matrix products; paths; cuts | `Graphs` | `Lists.cliqueBlocks`, `triangles_solvable`, `cuts_solvable` |
| Section 8.1: one argument for both models | `Cost`, `Models` | `secureUnder_of_reduction` |

The other steps are Fact 8.5 (`Fast.tally`), Fact 8.6 (`Merkle.goldreich_levin`), Lemma 8.8
(`sum_eq_iff_exists_carries`), Lemma 9.6 (`Suitable.invertible_of_attacker`), Lemma 10.2 (`Hypergraph.almostInjective`),
Lemmas 10.3 and 10.4 (`Hypergraph.resampling`), Lemma 11.3(a) with Proposition 11.5 as its oracle
(`Lists.computes_vectors`), Lemma 11.4 for the number of zero sums only (`Sums.fast_count_zeros`), Proposition 11.5 (`Lists.computes_table`) and Lemma 12.9 (`gap_of_cliques`).

The algorithms are built once, from a dozen operations on arrays (`Cost/Model`). The folder `Models` implements these operations with gates and with machine instructions, using the adder, the sorting network and the subroutine calls of the shared library. None of this needs to be trusted.

## Where the Lean differs from the paper

**The statements.**

- A party is *explicit* if a program and a family of circuits both carry it out at the cost *M*. The paper also asks for a program that prints the circuits. *M* is a fixed power of *N* (of 2<sup>*N*</sup> for cuts), and it bounds each of the protocol's three steps.
- A randomized circuit tosses fair coins. This assumes less than the paper, which allows any distribution on circuits. The size of a randomized circuit does not count its inputs and outputs. A program reads and prints one bit in a step. A program for the problem has
  time *T* rather than *O*(*T*).
- ω is the usual exponent, defined by tensor rank over the rationals. Section 8.3 would also accept a smaller exponent
  that circuits of another kind might reach.
- The named protocols have simpler parameters than those of Sections 11.3 and 12.3, which changes the costs by factors
  *N*<sup>*o*(1)</sup>. The parties draw their messages with fair coins, up to a negligible error (`Implements`).
- The protocols for larger cliques and for cuts, and the one-way functions, are only said to exist. The proofs use the
  paper's constructions for them too.

**The proofs.** The lemmas of Part II are proved only in the cases that the theorems use: costs *n*<sup>*a*+*o*(1)</sup>, cliques of constant size and products of square matrices. Each file notes where its proofs depart from the paper's. The most important departures follow.

- The inverter's success stays a small negative power of *n*. It is not amplified to 1/8, and a union bound replaces
  Steps 4 and 5 of Theorem 9.4.
- Resampling is analysed by random colourings and Jensen's inequality, in place of Shearer's.
- Integers are written in a base of about log *n*, and the weights of cuts are reduced modulo a random number rather
  than a random prime.

**Not formalized** are the values for ω ≤ 9/4 in Section 4, the other attacks of Section 5 (among them the quantum one), Section 7, Remarks 8.4 (long keys)
and 12.6, and the passing reductions from 3SUM with one list, cliques in arbitrary graphs and cuts with nonempty sides.

To check these proofs, run `python3 check.py merkle-puzzles-from-3sum-apsp` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
