# Public-key encryption from number partitioning, in Lean

The paper's three results are proved end to end, from the hardness of partitioning or balancing to a scheme that runs on classical Turing machines in polynomial time, decrypts correctly, and is secure against quantum circuits.

```lean
def EncryptionFromPartitioning : Prop :=
  ∀ C : ℝ, PartitioningIsHard (fun N => C * logb 2 N ^ 2) → PostQuantumEncryptionExists (AtSize (2 ^ ·))
```

Theorem 4.2, on random lists, takes nothing as given. Theorem 6.1, on all lists, has one published theorem as a named hypothesis: [`BlockReduction`](NumberPartitioning/Definitions/BlockReduction.lean), the lattice algorithm of Schnorr and of Gama and Nguyen, stated as Section 6.2 cites it. It follows from Schnorr's Theorems 2.7, 3.1 and 3.2, after padding the basis so that the block size divides the dimension.

## What to read

To trust the three results, read the first three [statements](NumberPartitioning/Statements.lean) and the definitions of [coefficients](NumberPartitioning/Definitions/Coefficients.lean), [the two problems](NumberPartitioning/Definitions/Problems.lean), [encryption](NumberPartitioning/Definitions/Encryption.lean) and the hypothesis, about 170 lines in all. They rest on Mathlib, and on the shared library's Turing machines, quantum circuits, encryption schemes and finite probability. The other statements are about [the scheme itself](NumberPartitioning/Definitions/Scheme.lean) and [relations modulo *q*](NumberPartitioning/Definitions/Relations.lean). [Sanity](NumberPartitioning/Sanity.lean) tests the definitions: the circuits can find rough partitions, and cannot find good ones without reading the numbers; a scheme that reveals the bit is broken, and one that drops it is incorrect; the solvers of Theorem 6.1 and the shortest vectors of the hypothesis exist.

To see the idea, read [Main](NumberPartitioning/Main.lean), then [Solver](NumberPartitioning/Solver.lean), which follows the paper's Table 1, and [WorstCase](NumberPartitioning/WorstCase.lean), which goes through the six steps of Section 6.

| Paper | Lean | Proved in |
|-|-|-|
| **Theorem 4.2(a)** | `encryption_from_partitioning`, `scheme_of_part_a` | `Main` |
| **Theorem 4.2(b)** | `encryption_from_weaker_partitioning`, `scheme_of_part_b` | `Main` |
| **Theorem 6.1** | `random_lists_suffice`, `encryption_from_balancing` | `WorstCase`, `Balancing`, `Main` |
| Theorem 4.2, error and time | `noise_is_a_distribution`, `scheme_is_correct`, `scheme_is_efficient`, `both_schemes_are_efficient` | `Scheme/`, `Implementation`, `Security`, `Main` |
| Theorem 4.2, the reduction | `adversary_gives_partition` | `Main` |
| Lemma 5.1 | `finding_the_secret` | `Secret` |
| Lemmas 5.2, 5.3 and 5.4 | `short_solutions`, `pools`, `halving` | `Solver/` |
| Equation (5.1) | `solver_from_adversary` | `Solver` |
| Section 5.4 | `building_the_partition` | `Partition` |
| Inequality (4.1), Section 5.6, and degree 68,000 | `logb_inv_bias_sq_mem`, `parameters_for_part_a`, `parameters_for_part_b`, `degree_is_enormous` | `Parameters/` |

`Background/` has the textbook facts: circuits for arithmetic, sampling primes and noise from fair coins, the quantum Fourier transform modulo a power of two, and the universality of Toffoli and Hadamard gates.

## Where Lean and the paper differ

In the statements:

- The paper names no gate set. Here the assumptions are about Toffoli and Hadamard gates, and security holds against all gates on three qubits. For circuits that output a list of signs, the former simulate the latter on classical inputs with small error, and with size larger by a polylogarithmic factor (`toffoli_hadamard_suffice`).
- The paper gives a running time of *R* poly(*m*). The machines here take time poly(*R*, *m*), and their circuits have size *R* poly(*m*). They are shown to carry out the scheme for *R* ≤ 2<sup>*m*</sup>, a range that covers all three results. The bounds on the degree in part (a) are proved for the number of copies *R*.
- The first three statements say only that some scheme exists. That one fixed scheme serves for every *g* in part (b) is `scheme_of_part_b` with `both_schemes_are_efficient` and `scheme_is_correct`.
- Lemma 5.3 gives a solver on at most 5*m*<sup>3</sup> numbers, not exactly that many. Lemma 5.4 bounds the size of a circuit rather than the number of calls, for *K* ≤ 2*m*.
- The classical reduction of Theorem 6.1 is a Boolean circuit, which may depend on the sizes and on the prime.
- An implementation (`IsRounding`) keeps more digits than Section 5.5 does, and its prime is almost uniform.

In the proofs:

- Lemma 5.1 does not use the cited approximate Fourier transform modulo *q*. It applies the exact transform modulo a power of two and rounds the result, losing a constant factor.
- The coins of the reduction in Section 5 are fixed as advice. Section 5.4 uses one correction term of each size. In part (a) the machines take for *R* a polynomial that bounds the paper's choice from above.
- The algorithm of Section 6 reads only a prefix of the list. As a result its *d* is smaller, its constants are different, and it does not use up the factors polylog *N*. Step 1 does without Fourier analysis, Step 2 calls the solver on several lists for each element, Step 4 tries every place and coefficient instead of shuffling, and Step 5 subtracts one pair at a time.

The algorithms that the paper only cites, Karmarkar and Karp's among them, are not formalized. Nor are the discussion in Section 3, the sizes at which the results begin to apply, or the degree of the scheme in Section 6.

## Checking it

The project uses Lean 4.34.1 and Mathlib. The only axioms are `propext`, `Classical.choice` and `Quot.sound`.

To check these proofs, run `python3 check.py pke-from-number-partitioning` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
