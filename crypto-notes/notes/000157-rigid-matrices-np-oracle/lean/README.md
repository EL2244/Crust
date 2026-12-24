# Rigid matrices with an NP oracle, in Lean

The three results of the paper's introduction are proved here as the paper states them, with Lean 4.34.1 and Mathlib. Nothing is assumed, and the only axioms are `propext`, `Classical.choice` and `Quot.sound`.

| Paper | Lean | What it says |
|-|-|-|
| Theorem 1.1 | `rigid_at_linear_rank` | Over every finite field, polynomial time with an NP oracle constructs matrices that keep rank ε*n* after *n*<sup>1.03</sup> changes. |
| Corollary 1.2 | `circuit_lower_bound` | Linear circuits of logarithmic depth for these matrices have size Ω(*n* log log *n*). |
| Section 16 | `valiants_argument` | More generally, over any field, rank *r* after *n*<sup>1+δ</sup> changes forces size Ω(*r* log log *n*) at logarithmic depth. |
| Theorem 1.3 | `rigid_at_almost_linear_rank` | Over prime fields, rank *n*/2<sup>8√log *n*</sup> after *n*<sup>3/2</sup>/2<sup>11√log *n*</sup> changes, at an order *n* that the algorithm chooses between *n*₀<sup>1/3</sup> and its input *n*₀. |

Theorem 13.1, the paper's intermediate result over growing fields, is not formalized, because the formal proof goes straight to a fixed field. The value of ε is not computed.

## What one must read to trust it

Paths are relative to `RigidMatrices/`. Read `Definitions.lean` and `Statements.lean`, about 120 lines in all. They take Turing machines, NP and oracles from five short files of the [shared library](../../000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions): `TuringMachine`, `Encoding`, `PolyTime`, `Oracle` and `Classes`. Everything else, such as rank, Hamming distance and logarithms, is Mathlib's. `Sanity.lean` tests the definitions: for instance, the oracle can be taken to be SAT, some family of matrices is not constructible, every circuit computes exactly one matrix, and circuits in the form of the fast Fourier transform have their usual size and depth.

## How the proof goes

Start at `Main.lean`, where the main theorem is put together in twenty lines, and then read `Chain.lean`. Each file below has the result of its part, and the folder of the same name has the details. Three other files set up the paper's ways of speaking. `Checking` says what a small verifier can check, `System` what a system of equations can express, and `Prover` what it is to "compute something or abort". One theorem, `OrAborts.algorithm`, turns any argument of the last kind into an algorithm.

The lemmas are counterparts of the paper's, and not their literal statements.

| File | Idea | The paper's statements |
|-|-|-|
| `Decomposition/` | Compress it or output it | 7.2 `rigid_of_not_decomposable`, 7.3(a) `Decomposable.of_coordinates` |
| `Universal`, `Hadamard` | A computation as matrix equations | 7.8 `universal_system`, 7.11 `hadamardByColors_eq` |
| `Chain` | The chain of proofs has to end | 7.9 `Verifier`, 7.10 `counting_argument` |
| `AlmostLinear` | The simple verifier | 8.3 `finds_dictionary`, 8.5 `trace_queries`, 8.6 `verifiable_of_program`, 8.7 `AlmostLinear.exists_verifier` |
| `Halving` | A verifier by repeated halving | 9.4 and 9.5 `HalvingReduction`, 9.6 `Start.exists_verifier`, 9.7 `HalvingReduction.aborts` |
| `RankCode` | A product that cannot be slightly wrong, and many checks in one | 10.7 `Word.rank_distance`, 10.9 `product_test`, 11.2 `Passes.codeword`, 11.3 `norm_test` |
| `SparseProgram` | Many sparse matrices from a few | 12.2 `exists_erasure_code`, 12.4 `SparseProgram.exists_program` |
| `Curve` | Curves with many points | 14.1 `hasCurves`, 14.6(a) `change_of_multiplicity` |
| `Claims` | Any number of equations become a few claims | 15.7 `reduces_product`, 15.8 `costs_batch`, 15.11 `costs_step`; together `few_claims` |
| `Round` | One round halves a system | 13.2 `Combines`, 13.3 and 13.4 `Resets`, their costs `expressible_combines` and `cheap_resets`, 15.2 `FewClaims.halvingReduction` |

## Where the formal proof differs

**More is left to the oracle.** The paper computes its systems of equations, Behrend's coloring, the program for sparse matrices and the data of the curve. The formal proof only needs them to exist and to be checkable. What the paper hardwires is found by the oracle and passed along the chain as advice.

**Verifiers are formulas** with a guessed table, and not circuits, so the tactic `checkable` reads off their cost. One switching network, in the universal system, does all their look-ups.

**The chain ends** because each step checks that the counter can be compressed, and some value cannot. In the paper it ends for lack of proofs.

**The rank-metric code** is not cyclic. It uses Vandermonde matrices instead of the Fourier matrix, so the order can be a power of two, and the norm is a nested quadratic form. Its distance is proved only as far as it is used: rank above *z* at order at least 5*z*, where Lemma 10.7 has *N* − 2*z*.

**A round** lowers the rank and the sparsity after every operation, so sparse boundary constraints can stay in the system. Lowering them costs a power of log *k* where Lemmas 13.2 to 13.4 have log *k*. The sparsity is *N*<sup>1/33</sup> and not *N*<sup>0.031</sup>. The program for sparse matrices has other constants, and its erasure code is proved to exist and not quoted.

**The curves** form a tame tower of Fermat type, after Garcia, Stichtenoth and Thomas, over the quadratic extension of the given field, in place of the wild tower of Garcia and Stichtenoth. Their properties are proved by computing with Laurent series, without the Riemann–Roch theorem or the Hasse–Weil bound.

Smaller differences are noted at the tops of the files.

To check these proofs, run `python3 check.py rigid-matrices-np-oracle` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
