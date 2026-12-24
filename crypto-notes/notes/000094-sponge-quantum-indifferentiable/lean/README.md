# The sponge theorem in Lean

This project proves that the sponge over a random permutation is indifferentiable from a random oracle. For rate *r* ≥ 8 and any sponge-compliant padding, one simulator, with three hash queries for each call, keeps the advantage of every quantum distinguisher of cost *q* at most 15 q √((q + 4)/2<sup>c</sup>). It also proves the matching attack, the same bound for the SHA-3 family and for chopped and prefix-free Merkle–Damgård, the composition theorem, and the simulator's quadratic cost in gates.

It uses Lean 4.34.1 and Mathlib. Nothing is assumed beyond Lean's three standard axioms. The published results that the argument uses (Kim's embedding, quantum collision search and Zhandry's collision bound) are proved here or in the shared library.

## What to read

For the main theorem, read [Definitions/Model.lean](QuantumSponge/Definitions/Model.lean), [Definitions/Constructions.lean](QuantumSponge/Definitions/Constructions.lean) and [Statements.lean](QuantumSponge/Statements.lean). Composition adds [Definitions/Games.lean](QuantumSponge/Definitions/Games.lean), and the gate counts add [Definitions/Circuits.lean](QuantumSponge/Definitions/Circuits.lean). These five files have about 650 lines. Besides Mathlib, they use the shared library's definitions of states, queries, circuits and finite probability. The random oracle is Mathlib's product measure on infinitely many bits.

[Sanity.lean](QuantumSponge/Sanity.lean) tests the model: probabilities add up to 1, the integrals over the random oracle exist, a simulator learns nothing without queries, and the padding rules of SHA-3 and Ascon meet the hypotheses. It also shows cases where the bound fails: for padding with zeros alone, with *r* ≥ 2, *c* ≥ 40 and unlimited output; for plain Merkle–Damgård with *c* ≥ 18 and blocks of 2*c* bits, by length extension, however many queries the simulator makes; and, with three queries, for the padding 10\*1 with *c* ≤ *r* if the capacity in the bound is raised by 96 bits. [Main.lean](QuantumSponge/Main.lean) gives the proof in five steps. The paper's idea is in [Filing/Tables.lean](QuantumSponge/Filing/Tables.lean) and [Simulator.lean](QuantumSponge/Simulator.lean).

## The paper's results

| Paper | Statement |
|:-|:-|
| Theorems 1.1 and 10.4; rates below 8; Table 1 | `SpongeIsIndifferentiable`; `EveryRate`; `Table` |
| Theorem 7.4 | `ConstructionQueries`, `WithoutPadding` |
| Proposition 8.2, with Lemma 10.2 | `SimulatorCircuits`, `EfficientSimulator` |
| Corollary 10.5; search games | `Composition`, `EfficientComposition`; `SearchGames` |
| Proposition 10.6 | `Tightness` |
| Corollary 10.7 and Section 10.4 | `MultiRate`, `SHA3Family`, `EncodedFamily`, `AsconFamily`, `EfficientFamily` |
| Theorem 11.2; its instances (i), (ii), (iii) | `IteratedConstructions`; `SpongeOverFunction`, `ChoppedMerkleDamgard`, `PrefixFreeMerkleDamgard` |

| Paper | Step of the proof |
|:-|:-|
| Lemmas 6.4, 6.5 and A.2 | `exists_permutation_embedding`, `exists_function_embedding`, `exists_family_embedding`, `Close.missing_le` (shared library) |
| The bound (6.4) and Remark A.1 | `Close.soundness` (shared library) |
| Definition 8.1, its algorithm and its queries | `Setting.simulator`, `Setting.algorithm_eq`, `Serves.three_queries`, `Serves.one_query` |
| Lemmas 9.2 and 9.4, in the forms that the proof uses | `Reaches.of_onTree`, `Good.reaches_insert`, `Good.insert_fresh`; `prob_false_label_le`, `prob_missing_label_le` |
| Lemmas 9.3, 9.5 and 9.6 | `norm_Γ_le`, `search_error`, `extend_error` |
| Lemmas 9.7 and 9.8 | `tracks_call`, `ReadsPath.tracks` |
| Lemma 9.10 | `adjoint_mem`, `raises_size_call`, `ReadsPath.raises_size` |
| Lemmas 9.11 and 9.12 | `norm_adjoint_commutator_le`, `World.hybrid` |
| The bounds of Theorems 7.4 and 11.2, given the embedding | `Setting.withinBounds` |
| Lemma 10.2, for hash queries | `Scheme.simulates`, `Scheme.sponge_simulates` |
| Instance (iv) of Theorem 11.2 | `independent_finalization` |

## Where Lean and the paper differ

- **One proof serves all constructions,** over a permutation or a function. Kim's embedding is proved without representation theory. The attack uses the search of Brassard, Høyer and Tapp, and defeats simulators whose queries are bounded in each call, not only in total. A simulator acts by isometries and keeps its coins and measurement outcomes in its memory. The constant in the cost of the attack is 2·10<sup>6</sup>. A few constants inside Section 9 are slightly larger, and the final ones are the paper's.
- **Circuits are measured by their size alone.** Their uniformity, the bound on auxiliary qubits and the approximation over a finite gate set are not formalized, so the Lean supports reductions from assumptions about non-uniform circuits. As in the paper, the power of the logarithm in the gate counts is an unspecified constant. It is absolute for one sponge, and in `EfficientFamily` it may depend on the set that indexes the functions.
- **Gates are counted** for one padded sponge over a permutation, and for a fixed number of such sponges kept separate as in SHA-3. In the second case each function has its own gates, and this multiplies the number of queries by the number of functions. The statements for the other constructions and families count only queries. In `SimulatorCircuits` the padding must not shorten a message, and it is undone on paths one block longer than those in the paper.
- **In Corollary 10.5** the new adversary does not depend on the game. In return its hash queries cost at most *T*, where the paper has min(*T*, *L*). For circuits this bound is omitted, and a query instead counts as one gate for each of its qubits.
- **cSHAKE, TurboSHAKE and Ascon** are not spelled out. `EncodedFamily` and `AsconFamily` cover any such family, given that its members encode their messages differently or begin with different blocks.
- **Not formalized:** the remark after Proposition 10.6 that the attack also allows prepended blocks, as in Ascon; Remark 11.3, on tightness over a random function; and Appendix C, on the earlier proof.

To check these proofs, run `python3 check.py sponge-quantum-indifferentiable` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
