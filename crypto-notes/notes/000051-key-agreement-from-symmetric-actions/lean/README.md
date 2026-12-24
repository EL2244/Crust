# Key agreement from any exponentially quantum-hard action of the symmetric group, in Lean

The theorems of Part I of the paper are proved here end to end, in Lean 4.34.1 with Mathlib, for variants of the printed protocols. The parties are Turing machines with fair coins, the attackers are quantum circuits with or without quantum advice, and the running times and circuit sizes in the statements are proved in these models. No published theorem is assumed, and no axiom beyond Lean's three standard ones. The hardness of the action is a hypothesis of the statements, as in the paper.

## What to read

To trust the results, read [Definitions](SymmetricActions/Definitions.lean) and [Statements](SymmetricActions/Statements.lean), under 300 lines. They rest on Mathlib and on the shared definitions of probability (`Law`), machines (`Coded`, `PolyTimeIn`, `Efficient`, `Samplable`), protocols (`Protocol`, `Polynomially`) and circuits (`Bits`, `HasQCirc`, and for `TwoHalves` also `HasCirc`, `Indist` and `Unpredictable`). [Sanity](SymmetricActions/Sanity.lean) tests the definitions; for instance, hardness fails for a symmetric object. [HardObjects](SymmetricActions/HardObjects.lean) shows that it holds at size 8^n, even against quantum advice, for some action that is not efficient.

| Paper | Statement |
|-|-|
| Theorem 1.1: hardness 2^(cn) gives polynomial-time key agreement | `ExponentialHardness` |
| The parties only relabel, send and compare objects | `BlackBox` |
| Sections 6 and 15.3: objects are exponentially hard exactly when one of a sequence of such protocols is exponentially secure on them | `HardnessIsNecessary` |
| Corollary 1.2: no common input | `NoCommonInput` |
| Theorem 5.1 and Corollary 13.10: hardness 2^(n^e), e > 1/2 | `SubexponentialHardness`, `UsualKeyAgreement` |
| Theorem 15.4 for the variant protocol, with δ = 0.976c, and Proposition 15.5 from the two together | `EitherKeyOrAttack`, `HardOnAverage` |
| The bound (2.1), and the attack of cost about 4^n | `SmallClasses`, `AtMostExponential` |
| Section 4.1: Diffie–Hellman on two halves | `TwoHalves` |

## The proof

[Outline](SymmetricActions/Outline.lean) states four steps. [Reduction](SymmetricActions/Reduction.lean) joins them into "either a key or an attack", and [Main](SymmetricActions/Main.lean) chooses the exponents.

| Step | Paper | Theorem | Folders |
|-|-|-|-|
| 1. What survives each point survives all points | Theorem 10.2 | `rotationIsDerivable` | Calculus, Rotation |
| 2. A false symmetry gives a key | Theorem 8.14 | `falseSymmetryGivesKey` | Protocol |
| 3. Without one, the points can be sorted | Sections 13 to 15 | `enoughLayouts_linear`, `enoughLayouts_power` | Classes, Layouts |
| 4. Then a quantum circuit finds the relabeling | Sections 11, 12 | `sortingSolves` | Solver, Quantum |
| Together | Theorems 15.4, 13.2 | `eitherKeyOrAttack`, `keyOrAttack_power` | |
| Steps 3 and 4 alone | Section 3 | `exists_false_symmetry` | |
| From black-box parties to machines that send strings | Lemma 15.2, time and error only | `Ample.exists_common` | Agreement |
| Removing the common input | Lemma 13.9 | `Timed.exists_sampled` | Agreement |

The Lean proof follows the paper's plan, but several steps are proved by other means, so it confirms the theorems and not each lemma as printed. Steps 1 and 2, in particular, are variants of Theorems 10.2 and 8.14 that keep only the bounds the theorems need. The main changes are as follows.

- Claims are partial maps of points. Where the paper holds some points still during a shuffle, the parties "paint" those points, shuffle all the points, and send the object together with its paint. One gadget, which multiplies two shares, runs all the rules of inference.
- Lemma 10.10 is proved with ordinary logic in an infinite model, and a completeness theorem turns this proof into a derivation. So the parties' machines are shown to exist, with no explicit degree or threshold for n.
- One guessed mark halves a class with few blocks, so the quantum search needs no two-level partitions. It finds one solution and never computes a stabilizer.

## What is not formalized

- The protocols take polynomial time, or time n^O(√n), but the counts in Section 6, of O(n^4) messages and n^O(1/c^6) objects, are not proved.
- Theorem 12.1 is proved in the form (2.1). `TwoHalves` is the bound on a classical eavesdropper, without the amplification to a secret bit.
- Monomial groups, the example of codes (15.6), and the remark that the proof holds relative to an oracle are left out.

Circuits here measure only at the end, their advice is a pure state, and their size counts ancillas. This changes sizes by a constant factor, which the statements grant to the eavesdropper. A solver always outputs a permutation. Reading any other output as one costs polynomially many gates (`exists_solver`).

To check these proofs, run `python3 check.py key-agreement-from-symmetric-actions` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
