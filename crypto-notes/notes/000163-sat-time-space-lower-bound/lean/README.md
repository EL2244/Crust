# SAT needs time n^1.9 in small space, in Lean

The project `sat-time-space-lower-bound` proves both results of the paper. It derives the lower bound from the definition of a random-access machine, and it proves the exact limit of the four rules. Nothing is assumed. The project also proves the quasi-linear reduction to satisfiability and the diagonalization. It is written in Lean 4.34.1, and builds on Mathlib and on the library that our papers share.

## What to read

`SatTimeSpace/Definitions/`, `SatTimeSpace/Statements.lean` and four files of the shared library (`CNF`, `Growth`, `DecisionTree`, `WordRAM`) say what is proved, in about 900 lines on top of Mathlib. Theorem 1.1 needs about 300 of them: `CNF`, `RAM`, `Formulas`, and the first lines of `Exponents` and of `Statements`. No other file of this project has to be trusted.

| Paper | Statement | Proof |
|:-|:-|:-|
| **Theorem 1.1**, with Appendix B.1 | `MainTheorem` | `Main` |
| Abstract: time n^1.9087 in space n^o(1) | `Headline` | `Main` |
| The decimal values of the four exponents | `Values` | `Constants` |
| Appendix B.2: Turing machines and other models | `OtherModels` | `Main` |
| Section 6.2: local reductions, NTIME(n) | `OtherProblems`, `ClassSeparation` | `Main` |
| Section 3.2 and Lemma 8.1: hidden bits are found slowly | `RestrictionLemma`, `ShortSeeds` | `HidingTheInput/Restriction` |
| Section 3.5: where each of the three loops stops | `LimitsOfTheLoop` | `Loop` |
| Theorem 9.1: the exponent 1.9032 | `FirstBound` | `Main` |
| **Theorem 11.2**: the limit of the rules | `LimitOfTheRules` | `Optimality` |
| Corollary 11.4 (Buss and Williams), and its converse | `LimitOfAlternationTrading` | `Optimality` |

The theorem that proves `MainTheorem` is `main_theorem`, and so on. Eight more statements test the definitions. For example, a RAM does solve SAT in the DIMACS format if it is given the time and the space, and it recognizes palindromes within the bounds of the theorem. The family of formats also has ambiguous members, for which a lower bound says nothing. DIMACS and the fixed-width encodings are the ones shown not to be of that kind.

`Sanity.lean` has objects that fail the definitions: a model that receives the answer escapes the bound and is not simulated by a RAM, satisfiability has no local reduction to palindromes, and NTIME(T) with too small a T cannot check that all bits are 0. In `Programs/Counting.lean` a Turing machine counts on its work tapes and compares each bit i with bit 2i, within the bounds of the theorem. In `Programs/WordSimulation.lean` the word RAM does what the RAM does with numbers of O(log n) bits in its first s registers, taking 20 steps for each step of the RAM. The number in `run` and `path` is the time, and once a machine has halted it stays as it is (`RAM.answers_mono`, `TM.run_halted`).

## Following the proof

Each of these files puts the steps of one section together, and most have a folder of the same name with the details. The comments carry the paper's numbers, so a search for "Lemma 10.2" finds its counterpart. The main idea is in `HidingTheInput.lean`.

| File | Paper | Definitions to read first |
|:-|:-|:-|
| `Slowdown` | Section 6 | `Background/Programs`, `Slowdown/Hypothesis` |
| `SpeedupAndBatches` | Section 7 | `SpeedupAndBatches/ThreeProperties` |
| `HidingTheInput` | Section 8 | `HidingTheInput/Constructions` |
| `Loop`, `FirstExponent` | Sections 3.5 and 9 | |
| `FullExponent` | Section 10 | `FullExponent/Joining`, `FullExponent/Improvements` |
| `Optimality` | Section 11 | |
| `LocalReduction` | Appendix A | `LocalReduction/Constraints` |
| `Encodings` | Appendix B.1 | `Encodings/LocalEncoding` |
| `Models` | Lemma 6.4, Appendix B.2 | `Models/SmallSpace`, `Models/Simulable` |

`Background/` is the toolbox for building machines, and the table at the top of `Background/Nondeterminism.lean` is the key to it. `Programs/` has the concrete programs behind NTIME(n) and the tests.

## Differences from the paper

In the statements:

- The encodings of Appendix B.1 are one grammar, `Format`, with any base and any words for its symbols. Instances of 3-SAT and xSAT have three distinct variables in each clause and no more variables than clauses, which makes the bounds stronger. So does a somewhat wider notion of local reduction.
- Appendix B.2 is proved for one definition of a random-access Turing machine, and for the word RAM of the shared library, which has a fixed set of instructions and keeps to the first words of its memory. The Turing machine sees the right end of its input but not the left, so it keeps a counter where another would read a marker, at a cost that the exponents absorb. The RAM with logarithmic cost has the instructions of the paper's RAM. It is shown to meet the general condition of simulation by a RAM, and the other two are simulated directly.
- `ShortSeeds` says that there is an independent family with short seeds, and nothing about the time to evaluate it. The main proof uses another family, and does bound that time (`hiddenPosition_pt`).
- The rules of Section 11 are stated without the side conditions on states, since these pass from a conclusion to its premises (`RuleSystem.State.Valid`). As in the paper, they are rules on exponents. What is proved for machines is the list of steps that the lower bound takes, and not that every derivation can be carried out. `no_faster_verification` is the remark at the end of Section 11.3.

In the proofs:

- *The machines.* The algorithm to be refuted is a RAM, but the machines that the proof builds are programs on binary trees. Such a program accepts if some path stops, and only that path is timed. Lengths and times are powers of two, and polynomials in the size of a short parameter replace the powers of q.
- *The reduction* of Lemma 6.3 starts from these programs, and checks the records of a path with a routing network in place of a sorting network.
- *The diagonalization* applies two programs to their own descriptions, and needs the speedup only once.
- *The hiding.* The position h(i) is the leading bits of a polynomial modulo a power of two, so the machines need no field arithmetic. The seeds have about S² log n bits. The family is not quite independent, and making the blocks longer by a constant factor compensates for that. The same union bound, `few_bad_seeds`, is used both for this family and for Lemma 8.1. The lemmas that hide the input assume η ≤ 3.
- *Section 10* does not rewrite predicates. One property, `JoinedComplement`, says what the rewriting achieves, and is proved for larger and larger exponents.
- *The limit.* One list of `Improvements` holds for machines and for the rules with hiding, so the argument of Section 10.3 is given once. The bounds of Lemma 11.3 are extended to all states, and then each rule preserves them.
- *NTIME(n).* The separating language agrees with 3-SAT in the DIMACS format, whereas the paper uses fixed width.

To check these proofs, run `python3 check.py sat-time-space-lower-bound` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
