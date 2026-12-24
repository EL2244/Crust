# Unconditional encryption in Lean

This project proves that some public-key encryption scheme takes *n* gates to use and more than *n* (log *n*)<sup>*c*</sup> gates, Boolean or quantum, to break. The scheme is the paper's, with the parameters of Table 1, and the paper's attacks on it are proved as well. Nothing is assumed. The lower bound for permuting and its proof are imported from [the project of the companion note](../../000139-p-needs-superlinear-circuits/lean/README.md). The project uses Lean 4.34.1 and Mathlib.

## What to read

The files are under `UnconditionalEncryption`. For the main theorem, read `Definitions` and `Statements`, about 200 lines. They take Boolean and quantum circuits, polynomial time with its encoding of data, the class NP and finite probability from the shared library, and the rest from Mathlib. The other statements are in the folder `Statements`, and most of them speak of the construction itself, which `Puzzles`, `Construction` and `Parameters` define. They also use the shared library's word RAM, Fourier degree and mixed states.

| Paper | Statement | Proved in |
|:-|:-|:-|
| Theorem 1.1 | `MainTheorem` | `Main` |
| Theorem 10.4: the gap against the length of the message | `Tradeoff` | `Main` |
| Section 1: any such theorem gives a lower bound for NP | `LowerBoundIsUnavoidable` | `Unavoidable` |
| Definition 10.3: gates may be channels, and advice may be mixed | `ChannelsAddNoPower` | `Channels` |
| Definition 10.3 as printed, with classical and quantum wires | `WiresAddNoPower` | `Wires` |
| Theorem 12.1: no bounded polynomial of low degree predicts the key | `KeyDefeatsLowDegree` | `Degree` |
| Lemma 13.1: a few look-ups are cheap | `FewLookupsAreCheap` | `Lookups` |
| Lemma 14.4: the construction is small and correct | `ConstructionIsSmall` | `Size` |
| Section 14: it is secure | `ConstructionIsSecure` | `Security` |
| Proposition 15.1: the attack by circuits, and the cap of 1/400 | `BrokenByCircuits`, `ExponentAtMost` | `Attack/Circuits` |
| Proposition 15.1: a computer breaks the scheme in linear time | `BrokenByRAM` | `Attack/RAM` |
| Section 7: reusing a key; the bound log *n* ≥ 2<sup>5200</sup> on the starting size | `ReuseClosesTheGap`, `StartingSize` | `Attack/Reuse`, `Attack/StartingSize` |

`MainTheorem` is proved by the theorem `main_theorem`, and the other proofs are named after their statements in the same way. Four files test the definitions. `Example` runs the protocol on the table in Figure 4, and `Guessing` shows that a circuit that decrypts wins the game. `Sanity` shows that a quantum adversary's probabilities sum to 1, and that she can do anything a Boolean adversary does. `Wires/Boolean` shows the second of these facts for the adversaries of Definition 10.3. `Sanity` also derives from `MainTheorem` that a language in NP needs more than *n* (log *n*)<sup>*c*</sup> gates, and it tests the protocol, the sign of the advantage and the range of *n* / *ℓ*.

## Following the proof

Start with `Main` and `Security`. The reduction goes from the message to a parity of key bits, then to a parity of cells (`ToParity`, which uses `Degree`), and finally to a permutation (`ToPermutation`). A file's details are in the folder named after it. The numbered steps are:

| Paper | Lean |
|:-|:-|
| Construction 11.2: the keys agree | `Protocol.keys_agree` |
| Lemma 11.5 | `exists_good` |
| Theorem 12.1 as printed, in its dual form | `key_needs_high_degree` |
| Lemmas 12.2 and 12.3, Proposition 12.4 | `exists_slope_formula`, `planted_looksUniform`, `one_execution_to_parity` |
| Lemma 13.1 as printed, with the time to generate the circuit | `fetch_bits` |
| Theorem 13.3 | `permuting_is_expensive` |
| Lemmas 14.1, 14.5 and 14.6 | `exists_pad`, `adversary_to_parity`, `adversary_to_predictor` |
| The heart of Lemma 14.6: a parity of many cells contains a permutation | `Design.parity_to_permutation` |

The expanders, Spielman's codes and the circuits for multiselection and sorting are constructed in the shared library.

## Differences from the paper

- In the main statements, a quantum gate is a unitary on any constant number of qubits. `ChannelsAddNoPower` extends them to channels, and `WiresAddNoPower` to the paper's own circuits, with no loss in gates or advantage. The results are spelled out as `main_theorem_for_wires` and `tradeoff_for_wires`. These two models are taken from the companion's `Definitions/Channels` and `Definitions/Wires`.
- Security and the attacks hold for any good puzzle systems and any map *G* as in Lemma 14.1, and not only for the paper's choice. The number of puzzles in a system is always a power of two.
- The circuits may list the bits of keys and ciphertexts in any fixed order. The computer of `BrokenByRAM` gets them in the natural order, after the dimensions of the scheme.
- In `ReuseClosesTheGap`, the senders may use any circuit that agrees with the paper's circuit for encryption on the keys that Alice can generate.
- Proposition 12.4 and Lemmas 14.5 and 14.6 are about Eve's outputs rather than her circuit, and they say how her inputs are fixed. The gates that this adds are counted in `secure_of_noPredictor`.
- Pratt's sorting network replaces Batcher's. The attack sorts by finding medians, in place of the network of Ajtai, Komlós and Szemerédi. The sizes are the same.

Part I quotes results that the proof does not use, such as Grover's attack on Merkle's puzzles, and these are not formalized. In particular, Lemma 13.1 fetches *M* / log⁵ *M* words, where Holmgren and Rothblum fetch *M* / log³ *M*.

To check these proofs, run `python3 check.py unconditional-pke` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
