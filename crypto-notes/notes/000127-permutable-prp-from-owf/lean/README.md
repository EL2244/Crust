# The Lean proof

Lean proves both theorems of the paper, against classical attackers and against quantum attackers whose queries are classical. Nothing is assumed beyond their hypotheses: the step from one-way functions to a generator is proved too. The project uses Lean 4.34.1 and Mathlib.

| Paper | Statement | What it says |
|:-|:-|:-|
| Theorem 1.1 | `PermutableFromOneWay` | One-way functions give a strong PRP, for every domain size, that hides any rearrangement of polynomially many inputs or outputs. |
| Theorem 1.2 | `TrapdoorFromObfuscation` | With perfectly correct obfuscation (Definition 6.2) they give an adaptively one-way trapdoor permutation of all *n*-bit strings. Only polynomial security is needed. |
| Front page, Proposition 9.3 | `SwapsFromOneWay`, `TrapdoorFromSwaps` | Some cipher hides every swap, and the obfuscation of any such cipher, written as a circuit in any efficient way, is that trapdoor permutation. |
| Sections 1 and 6, quantum attackers | `PostQuantumPermutableFromOneWay`, `PostQuantumTrapdoorFromObfuscation`, `PostQuantumSwapsFromOneWay`, `PostQuantumTrapdoorFromSwaps` | The four statements above hold for quantum circuits with classical queries, and with classical or quantum advice. |
| Propositions 8.4 and 8.5 | `PermutableFromGenerator` | The loss against the generator is a factor polynomial in λ, *n* and the number *q* of moved points, plus an additive 2/2<sup>λ</sup>. It does not depend on the attacker. |

Each algorithm is one polynomial-time Turing machine that receives *N* and the points in binary, and it is correct for every key.

## What to read

[Definitions](PermutablePRP/Definitions.lean), [QuantumDefinitions](PermutablePRP/QuantumDefinitions.lean) and [Statements](PermutablePRP/Statements.lean) say what is proved, in about 340 lines. They take permutations from Mathlib, and these notions from the shared library:

- finite distributions (`Probability/Definitions`);
- machines, Boolean and quantum circuits, one-way functions, strong PRPs and obfuscation (the folders `Definitions` of `Complexity`, `Cryptography` and `Quantum`);
- binary digits (`Complexity/Bits/Binary`).

The folder `Sanity` checks that a cipher on two points is correct and hides every Γ, that the definitions reject the obvious non-examples, and that the quantum attackers include all quantum circuits and all Boolean circuits with oracle gates. For either theorem, the quantum conclusion implies the classical one, which implies one-way functions.

[PermutablePRP.lean](PermutablePRP.lean) puts the theorems together. The paper's idea is in `Tables/Bijection`, `Cipher/Construction`, `Cipher/Correctness` and `Cipher/Hiding`.

| Paper | Lean | File |
|:-|:-|:-|
| Lemma 7.1, the sampler | `exists_sampler`, and `mass_hypergeometric` for formula (7.1) | `Sampler`, `Tables/Hypergeometric` |
| Construction 7.3, Lemma 7.4 | `Rule.counts`, `Rule.perm_eq_iff` | `Tables/Bijection` |
| Lemma 7.5, the permutation is uniform | `randomPerm_eq_unif` | `Tables/Uniform` |
| Lemma 7.6, a search draws *n*² tables | `Rule.search_eq`, `Rule.length_search`, and `Rule.perm_transpose` for the inverse | `Tables/Search`, `Tables/Bijection` |
| Lemma 7.7, few tables change | `count_update`, `table_unchanged`, `card_touched_le`, `swap_changes_few` | `Tables/Locality`, `Tables` |
| Lemma 8.1, puncturing where the key was used | `puncturing`, `Experiment.advantage_le` | `Puncturing` |
| Lemma 8.2 | `Sampler.close_perm` | `Cipher/Close` |
| Construction 8.3 | `Sampler.cipher` | `Cipher/Construction` |
| Proposition 8.4 | `Sampler.eval_permute` | `Cipher/Correctness` |
| Proposition 8.5 | `Sampler.hides` | `Cipher/Hiding` |
| The cipher is a strong PRP | `Sampler.strongPRP`, `Sampler.postQuantumStrongPRP` | `Cipher/Pseudorandom`, `Quantum/Pseudorandom` |
| The hybrids of Proposition 9.3 | `Trapdoor.true_preimage_hidden` | `Trapdoor/Hybrids` |
| Proposition 9.3 for any class of tests, and for quantum attackers | `Trapdoor.obfuscatedCipher_secure`, `Trapdoor.runs_quantum` | `Trapdoor`, `Quantum/Trapdoor` |
| Definition 6.2 gives the padded obfuscator of Construction 9.2 | `Trapdoor.ObfuscationAgainst.programs` | `Trapdoor/Obfuscator` |
| Generators against quantum attackers (cited in Section 6) | `PostQuantumOneWayFunctionExists.exists_generator` | `Quantum/Generator` |

The proofs of security are written once, for any class of tests (`Tests`), and for subexponential as well as polynomial security (`subexponential`, against classical attackers).

## Where Lean and the paper differ

- The attacker's choices of *N* and Γ are fixed before it starts. For circuits, and for quantum circuits with quantum advice, this is equivalent to the paper's game. A quantum attacker that computes its choice and keeps its state is covered only by the version with quantum advice.
- Running times, key lengths and losses are shown to be polynomial. Tables are counted exactly, but the factors 2*M* in Lemma 8.1 and *q*² in Proposition 8.5, and the count of seeds, are not checked.
- A patch lists only the top left entry of each table, which determines the others. Permuted keys are padded to a common length. The sampler takes one coin from each seed of the pseudorandom function's value, where the paper takes λ.
- `TrapdoorFromSwaps` assumes security only for swaps, but asks that the cipher's algorithms be efficient and correct for all *N* and Γ. A cipher for swaps of outputs extends to such a cipher, by writing *k*, Γ and *c* in the clear in all other cases. The same goes for its quantum form.
- In Lemma 8.1 the points are chosen by a deterministic experiment, such as Permute, and the attacker sees the outcome. A quantum attacker that chooses the points itself and then receives the punctured key is not covered; neither theorem needs this case.
- The sampler finds its mode by a formula, and computes logarithms of factorials not from Stirling's but from the series for the logarithm. The hybrids of Lemma 8.1 go through the tree one depth at a time.

## Checking it

The only axioms are `propext`, `Classical.choice` and `Quot.sound`.

To check these proofs, run `python3 check.py permutable-prp-from-owf` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
