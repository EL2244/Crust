# When does a random oracle help two-party computation? The proofs in Lean

All three theorems of the paper are proved, with no assumptions. The oracle never helps with a deterministic task, even on long inputs. It never helps with a randomized task on short inputs. It does help with the vote. The results that the paper takes from others are proved too: the learner of Barak and Mahmoody, the random partition of Călinescu, Karloff and Rabani, the theorem of Kushilevitz and Beaver, the zero-one law of Chor and Kushilevitz as Section 8.9 uses it, and the lower bound for the auction. Newman's argument comes from the shared library. The project uses Lean 4.34.1 and Mathlib.

## What to read

[Definitions](SemiHonest/Definitions.lean) has the model, and [Statements](SemiHonest/Statements.lean) has the claims. Beyond Mathlib they use only a few definitions of the shared library: finite distributions and statistical distance (`Law`, `unif`, `Close`), decision trees (`QueryAlg`), `PolyBounded`, and `Negligible`, which is Mathlib's `SuperpolynomialDecay`. The statement `NeverIfShort` is proved by the theorem `never_if_short`, and so on.

| Paper | Statement | Proof |
|-|-|-|
| The table of results | `NeverIfDeterministic`, `NeverIfShort`, `Sometimes` | with Theorems 8.2, 9.1 and 7.1 |
| Theorem 7.1 | `VoteWithOracle`, `VoteWithoutOracle` | [Vote/](SemiHonest/Vote) |
| Theorem 8.2, Remark 8.20, Corollary 8.21 | `CommonOutput`, `DifferentOutputs` | [Deterministic](SemiHonest/Deterministic.lean) |
| Corollary 8.3 | `DeterministicAsymptotically` | the same |
| Decomposable tables (Sections 3.1 and 8.9) | `PerfectIffDecomposable`, `ShortIffPerfect`, `ShortIffDecomposable`, `BooleanIffXor` | [Decomposable/](SemiHonest/Decomposable) |
| Examples 8.18 and 8.19 | `CycleNearlyPrivate`, `AuctionByCounting`, `AuctionImpossible` | [Examples/](SemiHonest/Examples) |
| Theorems 9.1 and 9.2, Corollary 9.3 | `ShortInputs`, `Imitation`, `SecureImitation` | [Short](SemiHonest/Short.lean) |

The statements about decomposable tables are known theorems, so they also test the model. Six more statements do only that. Without an oracle, security is statistical. Coins do not help a distinguisher. Definitions 6.1 and 8.1 are related as the paper says. What is possible without the oracle is possible with it. [Memory](SemiHonest/Memory/Statements.lean) does not help the parties. The oracle can still be removed if the simulators [answer queries one by one](SemiHonest/Interactive/Statements.lean). The last two need definitions specific to them, so each is in a separate file. In [Sanity](SemiHonest/Sanity.lean), a protocol that is private against few queries but not against someone who reads the whole oracle meets the hypotheses of Theorems 8.2 and 9.1; oblivious transfer is impossible; and a common coin tests the parties with and without memory on a randomized task.

The main steps of Section 8 are `exists_learner` (8.6), `cut_and_paste` (8.7), `change_input` (8.8), `chosen_rare`, `chosen_catches` and `chosen_stable` (8.9), `pr_stops_le` and `Setting.pr_separates_le` (8.13), `distance_adjacent_le` (8.14), `exists_spread` (8.15), `exists_partition` (8.16), `exists_step` (8.10) and `exists_public_coin` (8.17). Those of Section 9 are `apart_le_real` (9.7), `weight_le_imitation` (9.9(a)), `potential_ge` (one learning phase), `risk_le` (9.12) and `good_ge` (9.10).

## Where Lean and the paper differ

The theorems have the paper's parameters. The lemmas need not, so their printed constants have not been checked.

- **The model.** A party does not remember the oracle's answers: it asks old queries again, at no cost. By `MemoryDoesNotHelp`, the theorems that remove the oracle also hold for parties who remember and pay for every query; `Memory.possibleWithOracle` makes this step for the table of results. `VoteWithOracle` counts repeated queries too. Messages come from a finite set, of any size. A party computes its output after the last message. A protocol without an oracle is one whose oracle has no points.
- **Section 8.** The learner has a budget for each message, which costs a power of the number of messages. The output is announced in a message of its own. Thresholds and radii come from a fine grid.
- **Section 9.** Eve defers and releases points as in the paper, but the accounting is simpler. One potential replaces the forest of triples, a second moment replaces the exponential supermartingale, and no extension is interrupted. Her rules (Input) and (Abort) are one rule, and her thresholds differ. A phase has a fixed number of steps, which is shown to be enough unless she gives up or exceeds her quota of points. So Lemmas 9.5 to 9.17 are not proved as printed: the steps named above are their counterparts for this Eve.
- **The auction** on N prices is shown to need 2(N − 1) messages for perfect privacy, where the paper quotes N.

Computation is free in the model, so one side remark is left out: that the vote's protocol runs in polynomial time, and that a pseudorandom generator could therefore replace its oracle. The protocol itself is written out in [Vote/Protocol](SemiHonest/Vote/Protocol.lean).

To check these proofs, run `python3 check.py random-oracle-two-party-computation` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
