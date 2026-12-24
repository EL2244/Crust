# Random oracles and ideal ciphers are equivalent against quantum attackers, in Lean

Thirteen Feistel rounds on a random oracle are indifferentiable from an ideal cipher under superposition queries, with a simulator whose circuits a Turing machine writes in polynomial time. So the random oracle, ideal cipher and random permutation models are equivalent in single-stage games. This project proves that, together with the theorem on symbolic execution and the result for nine Even–Mansour rounds.

It uses Lean 4.34.1 and Mathlib. Nothing is assumed beyond Lean's three standard axioms. The facts that the paper cites (soundness of compressed oracles for permutations, Bennett's method, composition, transitivity) are proved here. One theorem on iterated hash functions, which only the equivalence needs, is imported with its proof from the [sponge project](../../000094-sponge-quantum-indifferentiable/lean/README.md).

## What to read

[Statements.lean](QuantumIdealCipher/Statements.lean) and the five files of [Definitions](QuantumIdealCipher/Definitions), under 600 lines in all. Beyond Mathlib, they use the shared library's definitions of quantum states, query algorithms, simulators and circuits (Shared/Quantum/Definitions), of polynomial time on a Turing machine and decision trees (Shared/Complexity/Definitions), of the Feistel network and negligible functions (Shared/Cryptography/Definitions), of polynomial growth, and of finite probability. [Sanity.lean](QuantumIdealCipher/Sanity.lean) tests them: for example, one Feistel round fails each notion of security, the lap defeats a simulator that does not query the cipher, interference catches one that keeps a trace of a query, and an attacker can win a game by querying the oracle.

| Paper | Statement | In words |
|-|-|-|
| Theorem 7.6 | `FeistelIndifferentiable` | Advantage O(q^(7/2) / N^(1/4)), with O(q²) queries in each call of the simulator. |
| Theorem 1.1, Proposition 7.10 | `FeistelEfficient` | The same, with circuits that a Turing machine writes in polynomial time. |
| Theorem 7.9, Proposition 7.10 | `FeistelUniversal` | One efficient simulator for all q, with advantage O(q⁴ / N^(1/4)). |
| Definition 7.11, strong notion | `FeistelStronglyIndifferentiable` | The asymptotic form, with all rounds made from one random oracle. |
| Section 1 | `FeistelPreservesSecurity` | A scheme that is secure with an ideal cipher stays secure with the network. |
| Section 15 | `EfficientComposition`, `Composition` | The composition theorem, for efficient attackers and with concrete bounds on queries. |
| Corollary 15.1 | `ModelsEquivalent`, `EquivalentInGames` | Each of the three ideal objects can be built from each other one. |
| Theorems 3.1 and 8.6 | `SymbolicExecution` | A test circuit that is trivial on formal variables is nearly trivial on quantum states. |
| Theorem 7.7, Proposition 7.10 | `EvenMansourIndifferentiable`, `EvenMansourEfficient` | Nine rounds, with advantage O(q^(17/2) / N^(1/4)). |

[Main.lean](QuantumIdealCipher/Main.lean) pairs each statement with its proof.

## The proof

Begin with [Simulator.lean](QuantumIdealCipher/Simulator.lean), where the simulator is `decompress ;; respond ;; decompress.inv`, and [Indifferentiability.lean](QuantumIdealCipher/Indifferentiability.lean), where the main theorem is put together from three steps. The number thirteen is explained in [Chains/Unravel.lean](QuantumIdealCipher/Chains/Unravel.lean). Each folder below has a file of the same name that maps it.

| Folder | Paper | Main results, with their counterparts |
|-|-|-|
| TestCircuits, SymbolicExecution | Section 8 | `symbolic_execution`, a corollary of `TestCircuit.Restores.close`, which the main proof uses. |
| Oracles | Section 9 | Compressed oracles are test circuits: `Query.circuit_closed` (9.10), `Compresses.sound`, `Query.circuit_moves` (9.11). |
| Chains | Sections 10 and 11, Appendix A | Each world has a least database: `Arc.Pinned.unravel` (11.5), `Generic.exists_ideal` (11.9), `Generic.recover` (11.11), `Generic.fitsIn` (11.15, A.1), `Generic.rank_of_learn` (14.1). |
| Programs, Compiler | Section 9.1 | A reversible language for the paper's procedures, and its compiler to test circuits. |
| Simulator, Convert | Section 12 | The simulator and the map Ψ on formal variables: `Sim.simulator_takes` (12.19), `Convert.convert_takes` (12.8). |
| Hybrid, Square, Worlds | Sections 12.2 and 13 | The square commutes: `compressed_worlds_close`, `real_close_to_ideal`. |
| Universal | Section 14 | `growing_simulator_close` |
| Gates | Proposition 7.10 | From programs to Hadamard and Toffoli gates. |
| Composition, Equivalence, MerkleDamgard | Section 15 | `oracle_yields_cipher`, `cipher_yields_permutation`, `permutation_yields_oracle` |

Background has general lemmas. The proof uses a few words that the paper does not:

- **generic** round functions, or a **universe**: functions on formal sums that answer with fresh variables except at finitely many entries. If the attacker knows the subspace K, the real table is `F.held K` and the simulator's table is `ideal F K` (Chains/Presentations).
- **sketch**: a symbolic state in which fresh words have no names (TestCircuits/Sketches).
- **port**: the words of a query and its response (TestCircuits/OracleCircuits).
- **dice**: the randomness that puts a table's entries in a uniform order (Oracles/Tables).
- **pool**: a supply of uniform words, in place of the paper's stack (Compiler/Machine).
- **guard**: a test circuit that checks a memory, like the paper's Verify (SymbolicExecution/Guards).

## Where Lean and the paper differ

The theorems are the paper's, and so is the plan of the proof, but several of its lemmas are replaced and so are not checked as printed. A counterpart in the table above does the work of the numbered lemma, or of the part of it that the proof needs.

- **Compressed oracles.** Their soundness is proved directly, without Kim's isometry (Lemma 9.4), and a table is a Fisher–Yates list. Lemma 9.6 is replaced by a second use of symbolic execution, with the last step of Section 14.
- **Classes of databases** become presentations of one fixed generic oracle, so Lemmas 10.12, 10.13, 10.15, 10.17, 11.6 (b) and 11.13 and Corollary 10.18 are not needed.
- **The simulator** follows the same rule, but builds a second table where the paper completes the first in place, and cuts a cycle back to what all short arcs share.
- **From a permutation to an oracle,** the Lean proof does not use the sponge. Comparing pairs of outputs gives a small random function, and chopped Merkle–Damgård extends its domain, by Theorem 11.2 of the sponge paper. That simulator is exact in Hadamard and Toffoli gates.

In the statements, Proposition 7.10 allows CNOT beside NOT, Toffoli and Hadamard; each interface has its own response register; rounds and calls are numbered from 0; polynomials have natural coefficients; the bound on ℓ in Corollary 15.1 need only hold for large n; and the symmetries in `SymbolicExecution` may be any set, which need not preserve the initial control values.

As in the paper, the constant *C* depends only on the number of rounds and is not computed. The value that this proof gives is above 2<sup>100</sup> for thirteen rounds, so the bounds are statements about large *n*.

An efficient attacker, or simulator in the sense of Definition 7.11, is a uniform family of circuits of NOT, CNOT, Toffoli and Hadamard gates and powers of T. That these gates approximate other gate sets is not proved here. In the asymptotic statements a game has classical interfaces in the sense of Definition 7.8: before each step it measures whether it calls the attacker or queries the ideal object.

Not formalized: the comparisons with other definitions in Section 7, the remarks on how many rounds are necessary (7.12), on optimality (8.7) and on twelve rounds (11.7), and the extension of Corollary 15.1 to inputs of unbounded length. The first notion of Definition 7.11 appears only in concrete form, as `FeistelEfficient` and `EvenMansourEfficient`. Composition for *efficient* attackers is proved from the strong notion, so for Even–Mansour there is only the version that counts queries.

To check these proofs, run `python3 check.py quantum-feistel-ideal-cipher` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
