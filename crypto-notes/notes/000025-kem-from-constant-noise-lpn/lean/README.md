# Key encapsulation from constant-noise LPN and syndrome decoding, in Lean

This project proves the paper's three theorems with the printed constants: security, the failure probability, and the compression. The only hypothesis is the paper's, that its LPN and SD problems are hard. The scheme is defined down to the bits that are hashed. Attackers and solvers are programs for one machine, and the cost of each solver is proved. The kernel checks all the arithmetic, in integers and fractions. The project uses Lean 4.34.1 and Mathlib.

## What to read

`ConstantNoise/Statements.lean` is one page. It is built on `Definitions/` (870 lines) and Mathlib, and on the shared library for finite probability distributions and binary numbers. The model is in `Strings`, `Machine`, `Problems` and `Game`. The files `Field`, `Code`, `Compression`, `TreeFile` and `Scheme` are the specification of Part II, and `Failure` defines noise and failures.

| Paper | Statement | Proof |
|:-|:-|:-|
| The theorem of the introduction: advantage at most (T + 2^100.1) / 2^143 | `MainTheorem` | `Main.lean` |
| Theorem 11.3: up to 2^7 keys and 2^64 challenges | `Security` | `Main.lean` |
| Theorem 11.4: failures have probability below 2^-117.7 | `FailuresAreRare` | `Main.lean` |
| The same bound for a whole exchange, with the hashing | `Correctness` | `Main.lean` |
| Theorem 16.2 (a), (c): the compression adds true noise, up to 2^-131.4 | `CompressionAddsNoise`, `CompressionCoupling` | `Compression.lean` |
| Theorem 16.2 (b), and the 18.2 MB of Table 3 | `SimIsExact`, `Sizes` | `Compression/Sim.lean` |
| The decoder lists at most 737,568 messages | `ListIsShort` | `Failure/ListLength.lean` |
| With true noise, a bit arrives correctly 51.2% of the time | `FaintChannel` | `Failure.lean` |

The theorem that proves `MainTheorem` is `main_theorem`, and so on.

`Examples/` tests the definitions. Some program of enormous cost wins the game, so it is only the cost that stops an attacker (`brute_force_wins`). A Decaps that also accepts a ciphertext with one bit changed loses the game to an attacker of cost 2^26 (`lenient_loses`). Programs of enormous length solve both problems within the limit on memory (`lpn_is_solvable`, `sd_is_solvable`). And a program pays for the information that it uses: solving LPN provably costs at least about 2^24, for the samples, and solving SD about 2^18, for looking at the rows. The parser of the tree and the search for a class stop at fixed numbers without cutting anything off (`tree_is_the_file`, `classOf_isLeast`).

## Following the proof

Start with `Experiments.lean`, which states the two reductions: a rare event stays rare when uniform bits become noisy parities, and when uniform rows become syndromes. Then read `ask_is_rare` in `Simulation.lean`, which is the hybrid argument. Each part has a top file with an outline of its folder.

| Paper | Lean | Main steps |
|:-|:-|:-|
| Section 12, Lemma 12.5 | `Simulation` | `advantage_le_ask`, `ask_is_rare` |
| Lemmas 12.6 and 16.6 | `RunCost` | `experiments_are_cheap`, `computes_compress` |
| Section 13 | `Coins` | `reading`, `sequential_search`, `reusing_an_instance` |
| Section 14, Proposition 12.1 | `LPN` | `solver_succeeds`, `columns_stay_rare` |
| Section 15, Proposition 12.2 | `Decoding` | `idealCoin_right` and `idealCoin_wrong` (guessing two rows), `keys_stay_rare` |
| Section 16 | `Compression` | `exactVisit_density`, `dependent_rows`, `meanRisk_tree` |
| Section 17 | `Failure` | `Defeats.causes`, `pr_defeats` |

`Programming` has the rules that turn randomized functions into machine code of a known cost.

## Differences from the paper

**The model.** The paper describes its machine in words, and `Machine.lean` gives it instructions. The two differ in these details, so that neither class of programs exactly contains the other.

- Address spaces are named in the text and released by an instruction. In the paper each call of a subroutine has its own.
- Offsets and lengths are fixed in the text, and only addresses are computed. So a computed position in the input or the output is reached by a tree of jumps.
- An instruction counts once toward the length, however long its operands are, and comparing is done by gates. The input counts as memory, and so does the stack, at one unit for each entry.
- All oracles share one array for queries and one for answers. Challenges are free, and the attacker asks for them by number.

So that the probability space is finite, the random oracles are cut off at a length B, and the theorems hold for all B above a bound that depends on the attacker. Sim is defined by conditioning, and `sim_eq` gives it as a procedure. The theorems cover every choice that the specification leaves to Decaps.

**The proofs.** The propositions and lemmas appear in the forms that the theorems need, often with simpler proofs and other constants. Their printed constants are therefore not checked here.

- Propositions 12.1 and 12.2 have 0.256, 1.021 and 0.998 in place of 0.2501, 1.016 and 0.966. Each solver searches for a fixed time and makes one attempt. The one for LPN cancels 157 unknowns and guesses 163 samples, where the paper has 176 and 144.
- The text of the solvers is much longer than in the paper. Loops over the challenges are unrolled, and some functions appear in the text as tables of up to 2^167 lines. The proved bounds on their lengths are about 2^177 lines for SD and 2^210 for LPN. The text counts towards the cost and not towards the memory, as in the paper's model. The theorems therefore do not cover an assumption that also limits the text to 2^144, or one that charges for it by the bit.
- The simulation keeps slightly different records, counts the queries for one challenge on a different scale, and distributes its cost differently within the same total. A second moment bounds the attacker's search for failures.
- For the compression, an inequality between densities replaces the coupling with an ideal process.
- The bound on the true symbol's score is simpler and weaker. The loss is made up for by using the fact that the decoder may ignore either of the two worst blocks.

The attack estimates and the running times of Gen, Encaps and Decaps are not treated. The definitions follow the paper's specification, and have not been run against the Rust code or its test vector. The kernel's computations, in `Compression/Certificate`, `Failure/Numbers` and `Failure/ChoiceCount`, take about ten minutes, and replaying the whole proof in one process needs about 2.5 GB of memory beside Mathlib's.

To check these proofs, run `python3 check.py kem-from-constant-noise-lpn` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
