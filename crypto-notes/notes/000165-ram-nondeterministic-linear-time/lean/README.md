# Nondeterministic linear time beats deterministic linear time, in Lean

All the results stated in the paper's introduction are proved, as statements about actual machines and the number of steps they take. Nothing is assumed.

| Paper | Statement | What it says |
|-|-|-|
| title | `LinearTime` | On word RAMs, DTIME(n) is a proper subset of NTIME(n). |
| Theorem 1.1 | `Separation`, `WorstCase` | Some language in NTIME(n) is not decided in time o(n √(log\* n)). |
| Corollary 1.2 | `GrandjeanSeparation` | DLIN is a proper subset of NLIN, and every NLIN-hard language has that lower bound. |
| Section 1 | `NaturalProblem` | The reduction of incompletely specified automata is in NTIME(n) and has that lower bound. |
| Theorem 1.3 | `Speedup`, `InMemorySpeedup` | Two quantifiers shorten t steps to O(t / log\* t). |
| Definition 4.1 | `ConventionsCompared` | The paper's word RAM and the library's have the same DTIME(n), NTIME(n) and o(n √(log\* n)). |
| Lemma 8.2 | `ModelsCompared` | DLIN ⊆ DTIME(n), and NLIN = NTIME(n). |
| Remark 8.3 | `WordRAMReductions` | Corollary 1.2 holds for reductions by word RAMs, and the automata problem is hard under them. |
| Remark 8.3 | `AllComputationsBounded` | NLIN is the same if guesses are O(n) and all computations must be bounded. |

## What to read

To trust the result, read [Statements](RamLinearTime/Statements.lean), [Definitions](RamLinearTime/Definitions.lean),
[InMemory](RamLinearTime/Definitions/InMemory.lean) and the word RAM of the shared library ([WordRAM](../../000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/WordRAM.lean) and
[WordMachine](../../000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/WordMachine.lean)), about 500 lines in all. Real numbers,
logarithms, o(·) and finite automata are Mathlib's. [Sanity](RamLinearTime/Sanity.lean) tests the definitions: log\* has the right
values, element distinctness is in DLIN, an NLIN-hard language exists, some automata can be reduced and some cannot, and for large t
the verifier has fewer than t steps.

For the proof, start from [RamLinearTime.lean](RamLinearTime.lean). The coding scheme is in three files with no machine in them,
[Orbits](RamLinearTime/Certificate/Orbits.lean), [Labels](RamLinearTime/Certificate/Labels.lean) and
[Recursion](RamLinearTime/Certificate/Recursion.lean).

| Paper | Lean | Module |
|-|-|-|
| Lemma 5.1, the phases | `exists_scale` | `Certificate.Scale` |
| Section 5.1 and (5.3), the constants | `Printed.scale`, `Printed.tree_le`, `Printed.alphabet_le` | `Certificate.Printed` |
| Lemma 5.4 as printed | `Printed.exists_labelling` | `Certificate.Printed` |
| Lemma 5.4 as the proof uses it | `exists_writer_labels`, `card_codedMessages_sq` | `Certificate.Labels`, `Certificate.Orbits` |
| Definition 5.5, the certificate | `Computation.exists_certificate` | `Replay.Format` |
| Construction 6.1 and Lemma 6.2, replaying | `exists_codedMessage`, `exists_tree`, `exists_plan` | `Certificate.Orbits`, `Certificate.Recursion`, `Certificate` |
| The same with the paper's tree, counted in blocks | `Printed.own_decodes`, `Printed.sum_len_le`, `Printed.runs_mul_le` | `Certificate.Printed` |
| Lemma 6.3, the replayer | `exists_replayer` | `Replay` |
| Section 6.3, the tests | `Automaton.PairTest`, `Verifier.Test` | `Speedup.Tests`, `Speedup.Verifier` |
| Lemmas 6.4 and 6.5 | `Verifier.exists_certificate`, `Verifier.accepts_of_tests` | `Speedup.Verifier` |
| Lemma 7.1, the hierarchy | `time_hierarchy` | shared library |
| Lemma 7.2, padding | `Search.remove_quantifier` | `Separation.Padding` |
| Lemma 8.2 | `NTIME_subset_NLIN` | `Grandjean.OnAdditionRAM` |
| cited: automata | `reduces_automatonReduction`, `automatonReduction_mem_NTIME` | `Automata`, `Automata.Membership` |

## Where the Lean and the paper differ

**Statements.** Most statements are about the library's word RAM, which reads its input from a separate array and prints its answer.
The machine of Definition 4.1 keeps its input in memory and has instructions to accept and reject. It has the same classes, and its version of Theorem 1.3 does not count the final instruction as a step. The addition RAM is that of Definition 8.1. In the speedup, t
need not be a power of two. The inclusion NLIN ⊆ NTIME(n) is not in the paper. For automata the paper cites Grandjean's completeness
theorem. Here membership in NTIME(n), hardness and the lower bound are proved directly, for a list of transitions over an alphabet that
is part of the input. The reduction runs on a word RAM, so Grandjean's own theorem, with reductions by addition RAMs, is neither
assumed nor proved. The other input formats of Remark 8.3 are not among the statements.

**Proofs.**

- The header carries the schedule of every replay, not the labels, so the replayer does not recurse. It reruns the scheduled blocks in time order, and for this purpose the readers of each phase have their own XORs.
- Every step accesses a cell, all cells start at zero, and the stamps are written into the cells, above the values. A replay that runs
  out of time gives a row of zeros. The final state has a row of its own, which every test checks with a third replay.
- Records travel in packets of equal length, and the labels are exactly balanced. A count of collisions replaces the variance, at the
  price of saving 2^(k/2) in place of 2^k. Tags name packets, and the constants differ: the smallest alphabet has 2^(3k/2) letters.
  [Printed](RamLinearTime/Certificate/Printed.lean) checks the paper's own labels, constants and counts, apart from the main proof and
  with no program for the recursive replay.
- In Lemma 8.2 the addition RAM guesses and checks its tables and the sorted order, and computes its quotients. The paper's RAM does the opposite: it computes the tables and the sorted order, and guesses the quotients.

To check these proofs, run `python3 check.py ram-nondeterministic-linear-time` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
