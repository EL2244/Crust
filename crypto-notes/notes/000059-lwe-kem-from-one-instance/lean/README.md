# The Lean proofs

This project proves the two claims in the introduction of *Making One LWE Instance Look Like Many*, and every numbered result for all three parameter sets. The constants and the cost model are the paper's, so every gate of the reduction is counted, down to the adders modulo 8191. It uses Lean 4.34.1 and Mathlib.

The headline is unconditional. In the smallest set, an eavesdropper who recovers the message with probability *p* ≥ 2<sup>−240</sup> gives a randomised Boolean circuit that runs her at most 2<sup>35</sup>/*p* times, has at most 2<sup>48</sup> times as many gates, and solves one LWE instance half of the time. The circuit depends on her through *p* and through one of the 32 steps of the hybrid argument. As in the paper, the model is non-uniform: a randomised circuit is a distribution on circuits, so coins are free, and so is work on the coins alone, such as drawing a shuffle or a secret vector. The security bounds have one hypothesis, the paper's assumption that this instance is hard. Nothing else is assumed.

## What to read

[`Statements.lean`](OneInstance/Statements.lean) says what is proved. It imports three short files: [`Cost`](OneInstance/Definitions/Cost.lean) (programs and black boxes), [`LWE`](OneInstance/Definitions/LWE.lean) (the parameters, the assumption and tests) and [`Scheme`](OneInstance/Definitions/Scheme.lean). Lemma 7.2 also needs [`Challenges`](OneInstance/Definitions/Challenges.lean), and the quantum statement needs [`Quantum`](OneInstance/Definitions/Quantum.lean). Residues, matrices and permutations come from Mathlib. The shared library provides finite distributions (`Law`, which is equivalent to Mathlib's `PMF` with finite support), Boolean circuits, noisy equations, encryption schemes and quantum gates.

| Paper | Statement | Proof |
|-|-|-|
| Introduction: 2<sup>35</sup>/*p* runs solve LWE | `EavesdropperSolvesLWE` | `Main` |
| Introduction: hardness at 2<sup>178</sup> gates bounds her chance by (*T* + 2<sup>48</sup>)/2<sup>143</sup>, the rate of key search on AES-128 | `NoBetterThanKeySearch` | `Main` |
| Section 2.2: one of 437,989 paddings fits 56% of the time | `most_instances_can_be_padded`, in `Sanity` | `Solver/Padding` |
| Theorem 3.3, search to decision | `SearchToDecision` | `Main` |
| Section 3: the limit *W*<sub>max</sub> bounds only the number of trials | `LargerCosts` | `Main` |
| Corollary 4.2, finding the message | `FindingTheMessage` | `Main`, `Scheme/Message` |
| Section 4: the loss is at most 34.86, 32.27 and 34.26 bits | `Loss` | `Scheme/Loss` |
| Section 4: decryption fails with probability below 2<sup>−202</sup> | `DecryptionSucceeds` | `Scheme/Decryption` |
| Lemma 6.1, spare rows | `SpareRows` | `Solver/SpareRows` |
| Lemma 6.2, comparing two counts | `ComparingCounts` | `Solver/Votes` |
| Remark 6.3: the test is a black box | `TestSolvesLWE`, `AnyAlgorithms` | `Solver/Success`, `Gates/Solver` |
| Remark 6.3: quantum attackers | `QuantumAttackers` | `Cost/Quantum` |
| Lemma 7.1, the sampler | `Sampler` | `Scheme/Sampler` |
| Lemma 7.2, hybrid argument | `HybridArgument` | `Scheme/Hybrid` |

[`Sanity.lean`](OneInstance/Sanity.lean) tests the definitions. For example, circuits are programs, the quantum circuits of the shared library are quantum programs, a black box hides no work, the assumption is provably true at a small cost, also for quantum programs with gates at any positive price, and false at a large one, and an eavesdropper with unlimited time does find the message.

To see why the results are true, start from [`Main.lean`](OneInstance/Main.lean). The paper's idea is in three files of the folder `Solver`. [`Trials`](OneInstance/Solver/Trials.lean) defines shuffling, guessing and mixing as layers around a test, [`Solver`](OneInstance/Solver/Solver.lean) defines the solver in four lines, and [`Success`](OneInstance/Solver/Success.lean) follows the steps of Section 6.3.

## Where Lean and the paper differ

- Lean proves the black-box form (Remark 6.3) first and derives the theorem from it. The solver uses no memory, so the results hold for plain circuits too (`AnyAlgorithms` with `circuits_costsAdd`, in `Cost/Distributions`).
- The Gaussian elimination is a plainer circuit than the one estimated in Step 5. It makes about 2*n*³ multiplications and additions, at 1859 gates a pair, and is still within the paper's overhead *G*.
- Lemma 6.1 is proved over every finite field. It is applied to a whole trial, guess included, so Step 3 does not need Jensen's inequality.
- Lemma 7.2 assumes a bound on the cost of only those tests that its proof uses.
- The paper cites the probability that decryption fails from note 000024. Lean proves it, for all three sets.
- As in the paper, a quantum program has no quantum advice, and its memories are classical. In Lean all its quantum gates and measurements have the same price, which is arbitrary.
- Hashing the message into a key, and expanding the matrix from a seed, belong to the companion note and are not here. Nor is the heuristic estimate of what solving the instance costs.

To check these proofs, run `python3 check.py lwe-kem-from-one-instance` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
