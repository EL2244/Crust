# Would we see a break coming? The Lean proofs

Every theorem, proposition and corollary of the paper is proved here, with the same constants, apart from one running time in Theorem 9.4
(see below). The two main ones are:

- **`WarnsAt178`.** For decoders whose iteration takes 2^40.5 steps, like Prange's, the splitting test makes at most 2^19.5 calls, which is
  2^60 steps. It warns with probability at least 0.97 about every such decoder whose monotone work factor is at most 2^178, and with
  probability at most 2^-20 about every such decoder within the baseline.
- **`Security`.** If every decoder has work factor at least 2^162, then every eavesdropper with running time T ≥ 2^38 has advantage at
  most T / 2^128 against the key exchange, with ideal hash functions. Running time is that of a program on a concrete machine. The
  reductions are programs too, and their steps are counted.

The only assumption is the paper's Assumption 5.4, which is the hypothesis of `Security`. Lean's kernel checks the numerical bounds. The project uses Lean 4.34.1 and Mathlib.

## What one has to read

| File in `EarlyWarning/` | What it has |
|-|-|
| `Definitions/Procedures`, `Definitions/Tests` | Monotone attacks, the baseline, black-box tests, the challenge and splitting tests, Table 2 |
| `Definitions/Decoding`, `Definitions/MergeTrees` | The decoding problem, the iterations of Prange and Stern, decoders that merge lists |
| `Statements/Tests` | The results of Sections 5 to 7 |
| `Definitions/Programs`, `Definitions/Hardness` | The machine, running time, the assumption |
| `Definitions/Exchange` | The scheme, the exchange with its restarts, eavesdroppers, message recovery |
| `Statements/Exchange` | The results of Sections 8 and 9 |

Besides Mathlib, these files use only `Shared/Probability/Definitions`, for probability distributions of finite support.
(`Shared/Probability/PMF` shows that these agree with Mathlib's.)

`Statements/Sanity` has checks on the definitions. For example, the classes of attacks have members (the strong ones are functions, not fast
programs), the main test misses strong functions that lack either property of a monotone attack, the honest parties have programs (the
Berlekamp–Welch algorithm included), no fast program inverts the hash function that gives the key, and a program that tries every secret
wins the security game.

Two definitions stop at a limit. Both limits are the paper's, and the statements count the case where they are reached.

- **The splitting test** stops and warns when it needs more than N + B calls (by Definition 6.4, each of the N roots takes one call). Stopping counts as a warning everywhere, so the bound 2^-20 on false warnings includes it. It is the second term of Lemma 6.7.
- **The exchange** gives up after 100 attempts (Section 8.1). `PartiesAgree` counts this as a failure to agree, which its 2^-286 covers. In `Security` the eavesdropper still runs, and the key in its view is zero in both cases.

## From the paper to Lean

| Paper | Statement | Proved in |
|-|-|-|
| Example 5.9 | `PrangeIsMonotone`, `SternIsMonotone` | `Prange`, `Stern` |
| The six batches; Theorems 6.2 and 6.5 | `FewerErrorsAreEasier`, `Scaling`, `SplittingWarns` | `Tests` |
| Lemmas 6.1, 6.6 and 6.7 | `shearer`, `decaysGently_survival`, `splitting_false_warning` | `Tests` |
| Theorem 6.8; a = 1; faster iterations; a budget of 2^70 | `WarnsAt178`, `DetectionLevels`; `LevelsForUnevenLuck`; `WarnsAt178IfFaster`; `LevelsWithLargerBudget` | `Tests` |
| Proposition 6.9, and what follows | `BlackBoxLimit`, `UnattainableLevels` | `Limit` |
| Theorem 7.2, Corollary 7.3, and what follows | `MergeTreeBound`, `MergeTreesAreWithinBaseline`, `QuietOnMergeTrees` | `MergeTrees` |
| Proposition 8.1; restarts; sizes | `AttemptSucceeds`; `PartiesAgree`; `MessageSizes` | `Correctness`, `Failure` |
| Lemmas 9.2 and 9.3 | `Finder.exists_hybrids`, `sqrt_accepts_le` | `Hybrid`, `Search` |
| Theorem 9.1 | `Security` | `Security` |
| Theorem 9.4 | `TestOnTheExchange` | `ExchangeTest` |

## Where Lean and the paper differ

- **The machine** makes the paper's convention precise. A step is a multiplication and addition modulo a 16-bit number, a random
  draw, a branch, or an operation on 64-bit words from a set `ops`. The theorems hold for every such set, and the decoders of the assumption
  get the same set as the eavesdropper. Memory costs a further step for each word of the address and the entry. An instruction names the
  words of the input that it reads, so an eavesdropper that indexes into her view first copies it to memory, in under 2^30 steps.
  The length of the program counts, and the reductions build in some advice: a threshold, the seed, and the failed attempts.
- **A query** to a hash function costs the steps that simulate it with a table. These are 62 for G, which gives the matrix, and about 2^21.5
  for F, which hashes both messages and the secret to a tag and the key. So T steps allow only about T / 2^21.5 guesses at the secret. The
  proof uses this charge only to pay for the table. Its bound on guessing allows T guesses among more than 2^153 secrets. The specification
  in `code/exchange` hashes the messages once, and a guess then takes one Keccak permutation, about 2^12 operations. `Security` also counts such a guess as 2^21.5 steps, so for an eavesdropper that mostly hashes, its T is up to 2^10 times the real time. The last paragraph of
  Section 9.3, which removes this factor, is not formalized.
- **The time of an attempt,** the paper's T₁, may be as small as 2^31. Theorem 9.1 is proved from T = 2^38 on, which is the paper's T₀ for
  this least value. In Theorem 9.4 the distinguisher takes 2^37 more steps than the attack, where the paper has T₁, so it is up to 9% slower.
  Lemma 9.2 has 82.9 · 2^30 in place of T₁.
- **Decoders in Sections 5 to 7** are arbitrary functions, and a call to one is charged 2^g, as in Definition 5.6. This makes the
  statements on detection and soundness stronger. It also means that the decoder that a test misses in Proposition 6.9 is a function, not a fast program.
- **A little more is proved.** Section 7 is proved for repeated iterations, as its last paragraph says it can be.
- **Routes.** Lemma 5.3 is replaced by the bound q^-r on the probability that He = 0, for a fixed e ≠ 0. The norm in Corollary 7.3 is
  bounded in closed form. The decoder of Lemma 9.3 selects intervals by a threshold. Level 178 for faster iterations comes from four plans, where
  the paper scales one. Each file says where it departs from the paper.

## What is not formalized

A test is charged only for its calls to the decoder, as in Definition 5.6. The step counts of known algorithms (such as 2^40.5 for Prange's iteration), the published cost formulas, the simulation and the Rust code are not formalized. Nor are some side remarks, such as these:

- that the decoders of Dumer and BJMM merge lists (this is proved for those of Prange, Lee–Brickell and Stern);
- that for iterations like Prange's, challenges come too late with 2^60 steps, and need about 2^70 to reach level 178;
- that the 16 bits are lost when an iteration is a few times slower than Prange's (this is proved from 2^46 steps on);
- the second and third boxes of Section 2.3, the chance 2^-40 for the first (it is proved that the main test is quiet on such a box), and the two example attacks of Section 9.4.

To check these proofs, run `python3 check.py monotone-attacks-early-warning` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
