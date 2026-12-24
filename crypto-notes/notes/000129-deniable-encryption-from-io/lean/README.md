# To Lie, Add One, in Lean

**Theorem 1.1 is proved in full:** an indistinguishability obfuscator and a one-way function, both secure against circuits of polynomial size, give, for plaintexts of any polynomial length, a three-message protocol with a common reference string that is correct, bideniable and off-the-record deniable, with public receiver deniability. Its algorithms are polynomial-time Turing machines, and the coercer is any circuit of polynomial size. A second theorem adds that the view can be simulated from the reference string and the two claimed plaintexts alone, in polynomially many executions whose plaintexts and lies may depend on the reference string.

Nothing is assumed but those two hypotheses. Both theorems say that a protocol exists, and the one in the proof is the paper's: `Assumptions.scheme` supplies the parts of `Scheme.protocol`. In the same way the second theorem says that a simulator exists, and `Scheme.view_alike_ideal` names it as the paper's Ideal. For one execution with choices fixed in advance, every fully deniable protocol has a simulator, which sends Alice's claim and fakes Bob's (`view_of_claims`), so what the second theorem adds is the many executions and the dependence on the reference string.

The project uses Lean 4.34.1, Mathlib and our library `shared`. The generator of Håstad, Impagliazzo, Levin and Luby, puncturable pseudorandom functions and the leftover hash lemma are proved in the shared library, and the dealer of Sahai and Waters is proved here.

## What to read

To trust the result, read `Deniable/Definitions.lean` and `Deniable/Statements.lean` (160 lines), with the shared definitions that they import. `Deniable/Sanity.lean` tests the definitions: a bideniable protocol keeps its plaintext secret, and fake randomness passes the coercer's replay, also when the two stories differ. A correct protocol in which a lying Alice hands over her real randomness is not deniable. Sending in the clear is correct but not deniable, and sending under a pad that Bob lacks is deniable but not correct. `Deniable/Agreement.lean` adds that a protocol for one bit that meets the definitions gives key agreement with no trusted party, and `Deniable/TwoMessages.lean` that no protocol meets them without Alice's first message, as the lower bound of Bendlin, Nielsen, Nordholt and Orlandi requires.

To see the idea, read `Chain.lean` (Alice's keys), `FakeStates.lean` (her lie) and `States.lean` (the whole argument, without the dealers). Hybrid arguments are `calc` chains of experiments, and every reduction comes with a proof that it takes polynomial time.

| Paper | Lean, in the namespace `Deniable` | File |
|-|-|-|
| Theorem 1.1 | `fully_deniable_encryption` | Main |
| Theorem 8.5 and Remark 8.6, for many executions | `view_from_claims` | Main |
| "She lies by adding one" | `Chain.update_adds_one`, `value_addOne` | FakeStates, Counter |
| Definition 5.1 | `FullyDeniable` | Definitions |
| Definition 5.2, and the padding after it | `CircuitObfuscator`, `CircuitObfuscator.perfectObfuscationExists` | Padding |
| Lemma 5.3, Appendix A | `Assumptions.dealer` | Dealer |
| Lemma 5.4 | `PadTree.program_alike_forged` | Pads |
| Lemma 5.5 | `Generators.extend_node`, `Generators.nextBlock_eq` | Pads |
| Proposition 6.1 | `Assumptions.programmable_keys` | Keys |
| Construction 6.2 | `Keys.Encryptor.publicKeys`, `Keys.functionKeys` | Keys |
| Definition 7.1 | `Chain.State`, `Chain.evaluate` | Chain |
| Construction 7.2 | `States.dealAlice`, `States.dealBob` | States |
| Constructions 7.3 and 7.6 | `Scheme.protocol` | Protocol |
| Constructions 7.4 and 7.5 | `Chain.simulate`, `Chain.update` | Chain |
| Lemma 8.1 | `Chain.honest_alike_simulate`, `States.honest_alike` | RealStates, States |
| Lemma 8.2 | `Chain.lie_adds_one` | FakeStates |
| Lemma 8.3 | `Scheme.dealt_alike_simulated` | Protocol |
| Proposition 8.4 | `Scheme.correct` | Protocol |
| Theorem 8.5, Remark 8.6 | `Scheme.view_alike_ideal` | Protocol |

## Where the Lean and the paper differ

- The two assumptions are in the shared library's form. The obfuscator is perfectly correct, takes circuits with `n` inputs, gates and outputs, and writes strings of one length that a public algorithm evaluates. The one-way function has one output length for each `n`. `Deniable/Padding.lean` proves these equivalent to the paper's forms, in which the obfuscator outputs circuits and the outputs may have any lengths. There the sizes of the circuits are computed from `n` in polynomial time.
- The lemmas leading to Theorem 1.1 are stated with `≋`, in which the tests are probabilistic polynomial-time algorithms with advice, so that the lemmas apply to lists and records as well. On strings of polynomial length, this is the same as indistinguishability by circuits (`Alike.indistinguishable`, `Alike.of_indistinguishable`).
- The algorithms of Proposition 6.1 take a function from any polynomial-time family with short descriptions, where the paper says a circuit. Compactness is the order of the quantifiers. Padding a circuit to the size of its variants becomes an obfuscator for one family of programs that includes the variants.
- Alice's counter is not stored, but read off from which layers have spares. Co-paths are tables with zeros in the unused places. The dealer applies the matrix `U` only to the first part of the randomness.
- Lemma 5.5 (i) is proved for whole blocks, which is all that the protocol uses. A block of all 1s, which has negligible probability, gets no special treatment in `nextBlock`, where the paper outputs zeros.
- The discussion in Section 3 is not formalized. In particular, the proofs show only that the messages have polynomial length, not that they have the lengths O(n⁴) and O(n³).

To check these proofs, run `python3 check.py deniable-encryption-from-io` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
