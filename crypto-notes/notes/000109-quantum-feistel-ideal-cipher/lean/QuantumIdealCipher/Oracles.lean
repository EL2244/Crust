import QuantumIdealCipher.Oracles.Soundness
import QuantumIdealCipher.Oracles.Extension

/-! # Compressed oracles as test circuits

This folder has Section 9 of the paper. One circuit serves for random functions and for ideal ciphers, and two things
are proved about it.

* On quantum states, no algorithm with few queries can tell it from a random oracle: `Compresses.sound`.
* On formal variables, it answers by one fixed function `O`, and while the words in `K` are known outside, its table has
  exactly the entries `O.held K`: `OracleCircuit.Moves.compress`.

| File | What it shows |
|-|-|
| `Entries`, `Families`, `Extension` | The vocabulary, and how to reprogram one answer of an oracle. |
| `Held` | How `O.held K` changes when an answer is learned. |
| `Tables`, `Query/Spots`, `Query/Insertion` | A table forgets the order in which its entries arrived. |
| `Query/Circuit`, `Query/Costs` | The circuit for one query. |
| `Query/Sketches`, `Query/Naming`, `Query/Symbolic` | That circuit on formal variables. |
| `Compress` | The same for a circuit with many queries. |
| `Soundness/Blocks`, `Soundness/Lengths` | Zhandry's oracle on superpositions of sets of entries. |
| `Query/Averaging`, `Query/Quantum` | On quantum states, the circuit is exactly that oracle. |
| `Soundness/Embedding` | A function of the true oracle, as a function of sets of entries. |
| `Soundness/Decompression`, `Soundness/OneQuery` | This embedding almost commutes with a query. |
| `Soundness/Tracking`, `Soundness/Computations`, `Soundness/Circuits` | The errors of many queries. |
| `Soundness` | From amplitudes to probabilities. | -/
