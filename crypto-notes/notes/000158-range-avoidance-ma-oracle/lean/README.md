# Range avoidance with a Merlin–Arthur oracle, in Lean

This project proves the paper's results from end to end: the algorithm, the circuit lower bound, the corollary on the power of the oracle, and the limit on smart access. Polynomial time is that of Turing machines, and nothing is assumed. In particular, the PCP of proximity is constructed and proved sound. The project uses Lean 4.34.1 and Mathlib.

## What to read

`RangeAvoidance/Definitions.lean` and `RangeAvoidance/Statements.lean` say what is proved. They take Turing machines and the coding of their inputs, oracle algorithms, the usual complexity classes, circuits, decision trees and finite probability from the shared library, and their other notions from Mathlib. Nothing else has to be trusted.

| Paper | Statement | Proof |
|:-|:-|:-|
| Theorem 1.1: the algorithm | `MainTheorem` | `MainTheorem.lean` |
| Corollary 1.2: the lower bound | `HardLanguage` | `HardLanguage.lean` |
| Corollary 5.1(a), (b), (c) | `SamePower`, `WithoutCoins`, `CompleteLanguage` | `Power.lean` |
| Section 5.1: one reduction works with every solution | `OneReduction` | `Power.lean` |
| Remark 8.18 and Section 11: both main results relativize | `Relativizes`, `OneMachine`, `HardLanguageRelativizes` | `MainTheorem.lean`, `HardLanguage.lean` |
| Section 12: the algorithm as a decision tree for a black box | `BlackBox` | `BlackBox.lean` |
| Proposition 12.3 and Section 5.2: such an algorithm asks borderline questions | `BorderlineNeeded`, `NoSmartAlgorithm` | `Smart/DecisionTrees.lean` |
| Proposition 5.2 and Section 5.2: no relativizing proof keeps the promise | `OracleAgainstSmartAccess`, `SmartBoundDoesNotRelativize`, `NoSmartMachine` | `Smart.lean`, `Smart/Solutions.lean` |
| Proposition 7.1: some solution, from 6N questions | `SomeSolution` | `SomeSolution.lean` |

`Main.lean` pairs each statement with its theorem. `Sanity.lean` lists tests of the definitions. For instance, P<sup>prMA</sup> lies between P<sup>NP</sup> and EXP, and the class with exponential time is exactly E when its oracle is no help.

## Following the proof

Start with `Algorithm.lean`. It defines the string `missing G` using only the function G, and shows that Merlin–Arthur questions compute it. A procedure is described by what is true of its result for all answers, and `Oracles/Finds.lean` gives the rules for combining procedures. Each rule also tracks polynomial time.

| Idea | Paper | Lean |
|:-|:-|:-|
| The tree of labels, and longer blocks | Section 2, Lemmas 6.5 and 8.4 | `Tree.lean`, `Stretch.lean` |
| Arthur samples the differences | Section 3.1, Lemmas 9.1 and 9.2 | `exists_checksums` in `Checksums.lean` |
| Merlin cannot fake the checksums | Lemmas 8.8 and 10.6 | `Proximity.lean`, `Encoding.lean`, `Schemes.lean` |
| Better and better guesses reach the root | Section 3.2, Lemma 8.13 | `find_root` in `FindRoot.lean` |
| The checksums fit in half the space | Section 4, Claims 8.15 and 8.17 | `Sequences.lean`, `Decide.lean` and `Solve.lean` in `Halving/` |

The steps of each longer proof are in a folder named after it. `Layers/` defines computation in layers, and `Fields/` shows that arithmetic in a finite field takes polynomial time.

## Differences from the paper

- A machine may use any one problem of promise-MA, where the paper fixes the problem about circuits. Relative to an oracle, Arthur is an oracle machine, where the paper has oracle circuits. The tests show that FP<sup>prMA</sup> and E<sup>prMA</sup> are the same either way, and that the paper's smart machines are among those of Proposition 5.2.
- An oracle algorithm fixes from the input how many questions it asks. A machine that stops earlier can repeat a question that satisfies the promise.
- `BlackBox` counts only probes, questions and the lengths of witnesses and coins. `OneMachine` is the statement that the same polynomial-time machine works for all oracles, and hence for all black boxes. `HardLanguageRelativizes` chooses the machine after the oracle.
- The numbers of questions are shown to be polynomial. The counts O(N⁴) and O(J²N⁶) are not stated.

The proof follows the plan of Part I, and differs from the paper in its details. So it confirms the results, and not every lemma as printed. These are the main changes.

- The checksums put the entries into buckets and are decoded by a vote, in place of power sums and Prony's method. Arthur chooses the size of his sample himself, and charges a fine for a change that is not an improvement.
- The encoding is built for any computation in layers. Unique decoding turns out not to be needed. The proof of Ben-Sasson and Sudan is laid out as polynomially many tables on one cube. The Polishchuk–Spielman lemma comes with its proof from the shared library.
- Corollary 5.1 obtains pseudorandom strings directly from range avoidance, as Korten does, without using the theorem of Impagliazzo and Wigderson (Fact 11.2).
- The descriptions of Lemma 11.1 are less economical, and are short enough for m ≥ 640000, where the paper has 1024.
- Lemma 12.2 colours the points where the paper weighs them, and the oracle of Proposition 5.2 is built by keeping the strings with one prefix free.

The results that the paper only cites for comparison are not proved here. These include Lupanov's upper bound, Korten's equivalence, and the inclusions among the classes above P<sup>prMA</sup>.

To check these proofs, run `python3 check.py range-avoidance-ma-oracle` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
