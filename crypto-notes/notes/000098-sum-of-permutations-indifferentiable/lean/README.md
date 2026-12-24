# The sum of two public permutations, in Lean

Every theorem and corollary of the paper on permutations and ciphers is proved, with the printed constants. This includes the simulator's queries and its running time. The proofs use Lean 4.34.1, Mathlib and our shared library, and nothing is assumed beyond Lean's three standard axioms.

## What to read

Three files in `SumOfPermutations/`, under 400 lines in all:

- `Statements.lean`: the claims.
- `Definitions.lean`: the two worlds and the constructions. It rests on the shared library's `Law` (a distribution with finite support), `QueryAlg`, `idealCipher` and `Indifferentiable`.
- `Programs.lean`: a small programming language with the paper's elementary operations, whose interpreter counts steps. Each construction has **one program, for all groups or lengths**, whose time is derived and not declared. The constant in O(q + n) is not evaluated, so at a fixed n only the count of queries is a number. Tables are persistent and may be nested, and an access is one step however long the key is. A loop runs down a counter that the program holds, and the bounds cover the runs in which it reaches zero.

The first two statements use only the usual notion of indifferentiability, and can be read without `Programs.lean`.

| Paper | Statement | Proof |
|-|-|-|
| The bound of the introduction. With one simulator for all q and its running time, it is `exists_xor_simulator` | `XorOfTwoPermutations` | `Main.lean` |
| Below 0.1 up to 2¹²¹ queries at n = 128 | `At128Bits` | `Main.lean` |
| The abstract's 2ⁿ/n^(2/3) queries, with one fast simulator for all n | `AdvantageVanishes` | `Main.lean` |
| Theorem 6.2, and constant expected time for each of the first N/128 answers | `TwoPermutations` | `Main.lean` |
| Corollary 6.3. Its O(1/√log n) is 3/√log n for n ≥ 1449, where N/n^(2/3) ≤ N/128 | `AlmostAllQueries` | `Corollary.lean` |
| Theorem 6.4. That it too reaches 2ⁿ/n^(2/3) queries is `one_permutation_vanishes` | `OnePermutation` | `Main.lean` |
| Corollary 13.1 | `MoreSummands`, `EDMD` | `Summands.lean`, `Main.lean` |
| Theorem 13.2 | `CipherWithTwoKeys`, `CipherWithOneKey` | `Main.lean` |
| 2ⁿ queries are too many; the term q/N is unavoidable | `NotAllQueries`, `ExtraTermUnavoidable` | `Limits.lean` |

Three theorems test the language. A program is a simulator in the usual sense (`ProgramsAreSimulators`), no program or query is free (`Program.run_spends`), and numbers stay short (`Program.bounded`). `Sanity.lean` tests the definitions on broken objects: a single permutation is not indifferentiable, a simulator that ignores F is caught, and a program that makes N queries for one answer is neither fast nor prompt. It also shows that `IsFast` bounds the cost by the number of primitive queries alone, and that coins do not help a distinguisher.

## The proof

The simulator is in `Simulator.lean`, and the equations for its weights are in `Table.lean`. `Matchings.lean` and `Divergence.lean` put the steps together.

| Step | Paper | Lean |
|-|-|-|
| The weights exist and are unique | Lemma 9.1 | `Table.Valid.existsUnique_weights` |
| For two permutations, they use every output once on average | (3.1), (3.2) | `Table.Weights.one_pair`, `one_input` |
| Coins sample from them exactly, and fast | Lemmas 9.3, 9.5 | `Sim.Sparse.coins_give_weights`, `exactAccept_le_simulatedAccept`, `simulator_isFast`, `Sim.Ready.bill_queries` |
| Real permutations have weights too | Lemmas 10.3 to 10.5 | `Real/Influence.lean`, `View.Early.entryProb_near`, `Real/Step.lean` |
| The histogram cannot be rigged | Lemmas 8.2, 11.1 | `Convolution.lean`, `Distinguisher.rms_Λ_le` |
| So the two sets of weights are close | Lemma 11.2, Proposition 11.3 | `Closeness/Stability.lean`, `View.Early.ε_le` |
| An inverse query is a race | Lemmas 12.1, 12.3 | `Timed.belief_after`, `View.Early.rates_near`, `entryProb_bounds`, `sum_Δ_sq_le` |
| One answer adds little divergence | Lemma 7.1, Proposition 12.4 | `divergence_le_chi`, `Timed.Early.answer_divergence` |
| The unseen values drift together | Proposition 12.5 | `Distinguisher.rms_spread_le`, `Position.κ_le` |
| Adding up | Lemma 10.2, Theorem 8.1 | `Distinguisher.pr_collision_le`, `realAccept_le_exactAccept`, `simulator_simulates` |

## Where Lean and the paper differ

- **The ideal cipher loses no factor √2.** The proof works with keys from the start and sums a potential over them.
- Groups are written additively, and need not be commutative. Distinguishers are deterministic, with no loss of generality. The edges of a matching are oriented.
- The simulator uses counters in place of rational arithmetic. Its coins show ±1, and one coin for the product of three weights decides each trial. It never aborts, not even on a full table or the value 0. It has one credit for trials and one for recursive calls, in place of conditions (i) and (ii) of Procedure 9.4. When a credit runs out it rejects the candidate or gives an arbitrary answer, and goes on. So Lemma 9.3 says that the mean of a coin with credit c, counted as 0 if the credit runs out, is within 2·(5/6)ᶜ of the exact solution, and Lemma 9.5 is one-sided and has 3/L for 2/N.
- The exponential time of the race is replaced by one with finite support, which satisfies the inequalities that the proof uses. The chain rule and Pinsker's inequality are one theorem, and the proof of Lemma 7.2 is part of that of Lemma 11.1.
- Some lemmas are stated only as the proof uses them. Lemma 7.1 keeps only its second inequality, Lemma 10.3(a) takes Φ to be real-valued, Lemma 10.5 is for p = 1 and p = ∞, and Lemma 12.3 omits the separate bound λ ≥ 0.9 λₓ. Lemma 12.1 is about updating the posterior by one answer, and Proposition 12.4 bounds the divergence in the variational form of Donsker and Varadhan.
- For one permutation, Theorem 8.1 is stated for a random function that may take the value 0, and so includes the term 3q/2N. For one permutation and for two, the time in Theorem 8.1 is counted in passes through a loop; programs are given for the constructions.

Not formalized: the attacks of other authors and their bounds (Section 2 and Figure 1), the measurements of Section 3, the remarks and heuristic attacks of Section 5, and two remarks of Section 6 (that an elementary operation takes time poly(n), and that the bound of Theorem 6.4 is O(q/N) for q ≤ N/n²).

To check these proofs, run `python3 check.py sum-of-permutations-indifferentiable` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
