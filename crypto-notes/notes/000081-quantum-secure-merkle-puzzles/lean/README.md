# Merkle's quadratic gap survives quantum computers, in Lean

Two classical parties who make n queries, run in time n polylog n and send one message each force a quantum eavesdropper to
make n² / polylog n queries. This is proved in full: the queries and the running time, the error, and the advantage with the
paper's constants. It is also proved that no such protocol has an exponent above 2. For that the paper cites the theorem of Barak
and Mahmoody, and the Lean imports a proof of it from the project `merkle-optimal-ideal-cipher`, which nothing else here uses.

There are no hypotheses, and no axioms beyond Lean's standard three. The project uses Lean 4.34.1 and Mathlib.

## What to read

The reader must trust four files in `QuantumMerkle/`, which come to about 430 lines.

- `Definitions/Protocols`: two-message protocols, their error, and the advantage of a quantum eavesdropper.
- `Definitions/Programs`: what it means for word-RAM programs to run a protocol within given queries and time.
- `Definitions/Construction`: the puzzle and Construction 3.2. The statement of Theorem 1.1 does not use this file.
- `Statements`.

They rest on Mathlib, and on the shared definitions of a distribution, a key encapsulation mechanism, a quantum query algorithm
and the word RAM. `Sanity` and `DecisionTrees` test them. A protocol that shows the point whose hash is its key is broken with one
query, and Merkle's puzzle on m² points is broken with 2m + 1, by Grover's algorithm. A protocol in which Bob outputs a fresh
string is secure, and its keys differ. Programs determine the protocol they run, their time counts every bit they are given, ask for or print, and a program paying for q queries is an ordinary decision tree of depth q.

| Paper | Theorem | File |
|-|-|-|
| Theorem 1.1 | `quadratic_gap` | Main |
| Corollary 6.4, Remark 6.5 | `repeated_gap`, `negligible_advantage` | Main |
| Abstract: the exponent is the largest possible | `exponent_is_optimal` | Optimality |
| Theorems 3.3(a), 6.1(a) | `construction_cost`, `copies_cost` | Time/Parties |
| Theorems 3.3(b, c), 6.1(b, c) | `construction_bounds`, `copies_bounds` | Security/Bounds |
| 2⁹¹ queries against 2¹²⁹ | `concrete_size` | Main |
| Lemma 5.1: there are about m solutions | `many_solutions` | Tree/ListSizes |
| Abstract: sorting lists them all, in time about m | `sorting_lists_all` | Time/AllSolutions |
| Lemma 5.2(b), summed over the nodes: the lists are rarely too long for that | `overflow_is_rare` | Tree/Planted |
| Abstract: even one takes about m queries | `one_solution_is_hard` | Security/OnePuzzle |
| Front page: so does the key of one puzzle | `one_puzzle_is_hard` | Security/OnePuzzle |

## The proof

These are the steps of Sections 5 and 6, which end in `Setup.secure_copies` in `Security/Bounds`.

| Step | Theorem | File |
|-|-|-|
| Lemma 5.2(a): the planted table | `pr_targetsOf_eq`, `ex_planted`, `exists_reverse_sampling` | Tree/Planted |
| Lemma 5.2(b): its lists | `ex_card_list_le`, `pr_long_list_le` | Tree/Planted |
| (5.2): aborts are rare | `pr_abort_le` | Security/Correctness |
| Lemma 5.4: large prizes are rare | `ex_potential_drop_sq_le` | Tree/Potential |
| Lemma 5.5: the potential as an operator | `movesAtMost_puzzleOperator` and its neighbors | Security/PuzzleOperator |
| Lemmas 5.7, 6.2: the adversary method | `IsAdversaryMatrix.correlation_le`, `xorCorrelation_le` | Quantum/Adversary |
| Lemma 5.8: the transcript first | `execution_eq`, `runs_eq`, joined in `Setup.resampling` | Security/Runs, Resampling |
| Lemma 5.9: the two costs multiply | `exists_adversaryMatrix` | Security/ProtocolMatrix |
| Lemma 6.3, with aborts | `Resampling.secure_copies` | Security/Repetition |

The inequalities (3.2) are in `Parameters`. The running time is in `Time/`, where `Wagner`, `Puzzles` and `Protocol` follow the paper.

## Where Lean and the paper differ

- The same programs serve all n. They find the field themselves, by a sieve. They ask their queries in a constant number of
  batches, which is a special case of the paper's machine.
- The exponent is shown to be the largest possible for protocols like that of Theorem 1.1: two messages, fair coins, and keys as
  long as the oracle's outputs. There the programs may depend on n, take any time and ask any number of batches, and the same
  bound holds for any decision trees (`Trees.le_of_secure`). The theorem for any number of messages is
  `usual_random_oracle` in `merkle-optimal-ideal-cipher`.
- Parts (b) and (c) of Theorems 3.3 and 6.1 hold for all representations of the field and of the entries. Part (a) is about one representation, in which queries and messages are written in bits. Writing them in bits does not change either bound (`Security/Formats`).
- The bound (34 T + k + 1) / m at the end of Section 5.3, for a solution together with its entries, is `ex_prob_solution_le` in
  `Security/OnePuzzle`. The bounds 36 (T + k) / m for one solution and 100 (T + k) / m for the key are not printed in the paper.
  They are what Lemmas 5.5 and 5.7 give for one of Alice's puzzles, with its tag and the whole oracle.
- The security of one copy is the case t = 1 of Theorem 6.1. Lemmas 5.8 and 6.3, and the last sentence of Lemma 5.2(a),
  are stated in the forms that the proof uses.
- That a puzzle is cheap to make has no statement of its own. It is part of Theorem 3.3(a), where Alice makes k m puzzles in
  time m polylog m.

The formalization does not cover the other earlier work that the introduction cites, the illustrations (the table for 1% of the work, the worked example and the toy program), the variants in Remarks 6.6 and 6.7, or Section 4, apart from the two figures above.

To check these proofs, run `python3 check.py quantum-secure-merkle-puzzles` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
