# Six Feistel rounds make an ideal cipher, in Lean

The paper's theorems are proved here with their printed constants, and nothing is assumed.

- Six Feistel rounds are indifferentiable from an ideal cipher, by a simulator that runs in polynomial time. Five are not, so six is the minimum.
- Ten Feistel rounds and eight Even–Mansour rounds reach the birthday bound. The exact bounds hold in any finite group, by a simulator that takes O(q²) unit-cost steps. With a suitable choice of t, they become O(n²q²/2ⁿ). Polynomial time on a Turing machine is proved for bit strings, and for Even–Mansour with every round key equal to the key.

The proofs use Lean 4.34.1 and Mathlib.

## What to read

To trust the result, read [Statements](SixRounds/Statements.lean) and the three short files that it imports. [Definitions](SixRounds/Definitions.lean) has the constructions and polynomial-time simulators. [Attack](SixRounds/Attack.lean) has the distinguisher for five rounds. [Machine](SixRounds/Machine.lean) has the paper's unit-cost measure of time, and matters only for the two claims of O(q²) steps. Groups, orders and finite sets are Mathlib's. Distinguishers, ideal ciphers, indifferentiability and Turing machines come from the [shared library](../../000017-index-of-encryption-and-complexity-notes/lean/shared) (`Queries`, `Indifferentiability` and `Algorithms` in `Shared/Cryptography/Definitions`, `PolyTime` in `Shared/Complexity/Definitions`, and what these import).

To see why it is true, start with the outlines at the top of [Six/Main](SixRounds/Six/Main.lean) and [Birthday/Main](SixRounds/Birthday/Main.lean). The paper's central idea, that some chain can always wait, is in [Six/Wait](SixRounds/Six/Wait.lean). [Sanity](SixRounds/Sanity.lean) tests the definitions, and shows that five Feistel rounds and Even–Mansour with colliding inner round keys fail them.

| Paper | Statement |
|-|-|
| Theorem 9.3, six rounds | `SixRoundsSuffice` |
| Corollary 9.4 | `MoreRoundsSuffice`, `SixIsTheMinimum` |
| Example 12.1, the attack on five rounds | `FiveRoundsFail` |
| Theorem 9.5, ten rounds | `TenRoundsInQuadraticTime`; also `TenRoundsInAnyGroup` (queries only) and `TenRoundsEfficiently` (on a Turing machine) |
| Remark 9.6, quasigroups | `TenRoundsInAnyQuasigroup` (queries only) |
| Theorem 9.8, Even–Mansour | `EvenMansourInQuadraticTime`; also `EvenMansourInAnyGroup` and `EvenMansourEfficiently` |
| The bounds O(n²q²/2ⁿ) of the abstract | `TenRoundsReachBirthdayBound`, `EvenMansourReachesBirthdayBound` |
| The choice of t after Theorem 9.5 | `ChoiceOfT` |
| Table 1, last column, for six and ten rounds | `BlocksOf256Bits`, `NoLargerPowerOfTwo` |
| Proposition 9.9, adding rounds | `AddingFeistelRounds`, `AddingEvenMansourRounds` |

| Main step of the paper | Its counterpart |
|-|-|
| Proposition 14.1, some chain can wait | `Six.Configuration.some_chain_can_wait` |
| Proposition 15.1 and Lemma 16.8, the size of the table | `Six.table_small` |
| Section 16, the games | `Six.real_le_ideal` |
| Lemma 19.4, the time | `Birthday.Family.exists_machine` |
| Proposition 19.8, comparing the worlds | `Birthday.Setting.convinces` |
| Proposition 20.2, fresh ends | `Birthday.State.LuckyMove.regular`, a definition that bundles `origin`, `fresh_new` and `exclusive`; `card_exceptional` for part (d) |
| Lemma 20.3, noticing length six | `Birthday.State.Invariant.exists_due` |
| Lemma 20.4, the forest | `Birthday.Network.Regular.forest` |
| Lemma 20.5, the cascade | `Birthday.Network.Orderly.query`, `Birthday.Network.Orderly.complete` |
| Lemma 20.6, the size of the table | `Birthday.State.Invariant.count_le` |
| Definitions 21.1 and 21.2, regular steps | `Occupied`, `Doubled`, `Lucky` and `Good` in `Birthday.State` |
| Lemmas 22.1 to 22.3, coincidences | `Birthday.State.random_fill`, `Birthday.State.Random.ex_collisionRisk`, `Birthday.State.Random.ex_accidents` |
| Lemma 22.4, few long chains | `Birthday.State.Sparse.thin_occupied`, `Birthday.State.card_checked_le` |
| Lemma 22.5, the union bound | `Birthday.State.Random.pr_not_lucky`, `Birthday.State.Sparse.spent_le` |
| Table 4 and the sums at the end of Section 22 | `Birthday.tableFour_adds_up` |

## Where it differs from the paper

The theorems say that simulators exist, and the ones built here are simpler variants of the printed ones. So Lean confirms the theorems, but not the text of Procedures 11.5 and 19.3, nor the Rust program.

Where the printed simulators abort, these have limits, and go on with what they have. The limits belong to the simulator, so a run that reaches one counts in the advantage like any other. The budget of a `Program` and the clock of a `Machine` are the q<sub>S</sub> and t<sub>S</sub> of Definition 9.1. A machine answers 0 once its time is up. The claims hold for every limit from Cq² on, and within its budget of queries the machine follows a simulator that has no clock (`PicksFirst.run`). The limits on `search` and `cascade` stand for the aborts on a full table, and the runs that the proofs follow do not reach them (`Safe.run_search`, `Covered.cascade`). Those on `attempt` and `schedule` never cut a run short (`attempt_is_finished`, `schedule_is_finished`).

- **Six rounds.** The simulator makes its checks only when its table is closed, and solves the equations by correcting a random assignment. The combinatorics is done in the real world from the start, and one induction on the distinguisher replaces the three games. The losses are divided differently: `table_small` bounds the entries by 306q² except with probability 2³⁸q⁸/2ⁿ, where Lemma 16.8 has (393q²)⁴/2ⁿ.
- **The birthday bounds.** Hall's condition takes the place of the allotments of Section 20, and bounds the table without counting completions. A potential replaces the sum over transcripts. The union bound reaches the theorems' constants by a different count, so of Table 4 only the arithmetic is checked. The forest also contains every wraparound chain. `Regular` names parts (a) to (c) of Proposition 20.2, while the paper's regular draws and fills correspond to the `Lucky` ones that end in a `Good` state. `Good` is stricter: it bounds the crossings and the doubled points together by q.
- **Five rounds.** The distinguisher fixes the words that Example 12.1 leaves free. Its advantage is at least 1 − 3(s + 4)⁴/2ⁿ against every simulator with s queries. With twelve queries, this rules out the bounds for ten rounds with t = 8 at words of 128 bits, but those for six only from 265 bits on.
- **More than six rounds.** The efficient simulator takes the further round functions from a family with limited independence, instead of sampling them lazily.

These side remarks are not formalized: the count of the time in Proposition 9.9 (Corollary 9.4 does have its polynomial time), the time for quasigroups (Remark 9.6), the simulator that is not told q (Proposition 16.10), the examples other than the attack in 12.1, and the lower bound on the size of the table (Remark 15.6). Nor are the cited results that the proofs do not use, such as the bound for eight Feistel rounds. The shared library proves the composition theorem for games in which a judge checks the attacker's output (`Indifferentiable.game`).

To check these proofs, run `python3 check.py six-round-feistel-ideal-cipher` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
