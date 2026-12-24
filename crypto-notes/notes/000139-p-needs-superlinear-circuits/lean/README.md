# The lower bounds in Lean

This project proves that a language in P needs more than *n* (log *n*)<sup>*c*</sup> gates, and the paper's bounds for sorting, for guessing a parity and for solving sparse linear systems. All four hold for Boolean circuits and for quantum circuits with advice. It uses Lean 4.34.1 and Mathlib. Nothing is assumed, from the literature or elsewhere. The only axioms are `propext`, `Classical.choice` and `Quot.sound`.

The theorem of the front page reads

    ∃ L ∈ P, ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ s : ℕ,
      InSize .binary (atLength L n) s → n * Real.logb 2 n ^ c < s

## What to read

[Definitions](Superlinear/Definitions.lean), [Definitions/Channels](Superlinear/Definitions/Channels.lean) and [Statements](Superlinear/Statements.lean) say what is proved, in about 240 lines. They take Turing machines, P, Boolean circuits, quantum gates and channels, and probability distributions from the `Definitions` files of the shared library. Everything else is Mathlib's. [Definitions/Wires](Superlinear/Definitions/Wires.lean) and [Statements/Wires](Superlinear/Statements/Wires.lean) state the quantum bounds once more, for the paper's own circuits with classical and quantum wires. Only the last two rows of the table need them.

| Paper | Statement | Theorem |
|:-|:-|:-|
| the front page | `SuperlinearBound` | `superlinear_bound` |
| the title | `NoLinearCircuits` | `no_linear_circuits` |
| Theorem 1.1, with the paper's language | `LookupParityIsHard` | `lookupParity_is_hard` |
| Theorem 1.2: sorting | `SortingIsHard` | `sorting_is_hard` |
| Theorem 1.3: solving, and the sentence on checking | `SolvingIsHard`, `CheckingIsEasy` | `solving_is_hard`, `checking_is_easy` |
| Theorem 7.4: guessing | `GuessingIsHard` | `guessing_is_hard` |
| Theorem 7.8: signed sums cannot move data cheaply | `NoCheapDataMovement` | `no_cheap_data_movement` |
| Section 20: gates may be channels | `ChannelsAddNothing` | `channels_add_nothing` |
| Definition 7.2 lies between channels on two and on four qubits, and includes Boolean circuits | `WiresAddNothing` | `wires_add_nothing` |
| Theorems 1.1 to 1.3 and 7.4, for the circuits of Definition 7.2 | `WiredBounds` | `wired_bounds` |

[Sanity](Superlinear/Sanity.lean) tests the definitions. It shows that Boolean, unitary and wired circuits solve the three tasks, that a Hadamard gate tosses a coin, that the definition of a circuit of unitaries leaves none out, and that both ways of moving data have polynomial overhead. [Sanity/Networks](Superlinear/Sanity/Networks.lean) proves that a sorting network sorts and predicts the parity perfectly, using *O*(*w*<sup>2</sup>) gates for each bit. [Sanity/Tasks](Superlinear/Sanity/Tasks.lean) shows that wrong answers fail, that a constant guess has a correlation of 1/2 for each bit, and that data do not move without gates. [Sanity/Channels](Superlinear/Sanity/Channels.lean) shows that the definition of a circuit of channels leaves none out, and [Sanity/Wires](Superlinear/Sanity/Wires.lean) that a classical wire is measured and copied as it should be.

## Following the proof

[Main](Superlinear/Main.lean) has the whole chain on one screen. Each of these files opens with its idea and, where there are files beneath it, a guide to them.

| Step | Paper | Theorem | Start at |
|:-|:-|:-|:-|
| a universal repetitive sum | Proposition 8.4 | `universal_sum` | [Universal](Superlinear/Universal.lean) |
| a sum that equals itself plus one half | Lemma 8.6 | `no_halving` | [Diagonalization](Superlinear/Diagonalization.lean) |
| minus signs save wires | Lemma 11.1, Proposition 11.2 | `crossing_wires`, `saving_step` | [Saving](Superlinear/Saving.lean) |
| cheap data movement would halve every sum | Lemmas 15.1 and 15.3 | `stage_of_translations`, `Stage.halving_of_lookups` | [DataMovement](Superlinear/DataMovement.lean) |
| a weak guess would make data movement cheap | Lemma 19.3, Theorem 16.2 | `cheap_data_movement_of_predictors`, `signed_predictor_bound` | [Predictors](Superlinear/Predictors.lean) |
| a quantum circuit is as good as a signed sum | Lemma 20.2, Theorem 20.1 | `Quantum.exists_signedSum`, `quantum_predictor_bound` | [Quantum](Superlinear/Quantum.lean) |
| a circuit for a hard problem would be a good guess | Sections 7.2 and 21 | `sorting_and_guessing_are_hard` (both at the same lengths) | [Language](Superlinear/Language.lean), [Sorting](Superlinear/Sorting.lean), [LinearSystems](Superlinear/LinearSystems.lean) |
| with a qubit for each wire, a gate is a channel on four qubits | Section 20.1 | `WiredCircuit.exists_channels` | [Wires](Superlinear/Wires.lean) |

In place of the appendices there is a tactic that counts gates. The kernel checks its proofs like any others.

## Differences from the paper

- **Quantum circuits.** A gate is any unitary, or any channel, on a fixed number *k* of qubits, and the bounds hold for every *k*. Definition 7.2, with its two kinds of wires, is proved to be a case of *k* = 4, and the bounds for it are corollaries.
- **Some theorems are stronger.** Theorems 7.4, 16.2 and 20.1 hold with any fixed power of *d* in the size, and the last two also hold with a smaller correlation. The proof of Theorem 7.8 does not need the multiple of 129 (`translations_or_lookups_expensive`).
- **The matrices of Theorem 1.3** are simpler than those of Section 21, with one block in place of many.
- **The proofs have the paper's steps, with other bookkeeping and mostly other constants.** So they verify the theorems, not each lemma as printed. In Lean, Part II measures a repetitive sum by its total size alone, and halves only sums with a short input. It works backwards from the halved sums, and does without Lemmas 13.2, 13.3 and 15.2. Part III removes its oracles from the bottom up and uses Spielman's codes. Lemma 20.2 counts the input bits in the size, and Lemma 21.4 is replaced. The files say where they differ.

Not formalized are the estimates of the paper's own constants (Remark 19.4), the average-case bound for linear systems and its key exchange (Proposition 21.3 and Remark 21.5), and the background that the paper cites but these proofs do not use.

To check these proofs, run `python3 check.py p-needs-superlinear-circuits` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
