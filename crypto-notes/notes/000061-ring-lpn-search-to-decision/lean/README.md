# Search to decision for low-noise ring-LPN, in Lean

The paper's reductions are proved end to end, with their running times: Theorem 1.1(a) and (b), their corollaries about hardness, Theorem 7.1 (few samples), Theorem 8.1 (exact weight), and the extension to sparse secrets and to HQC's decision problems. Nothing is assumed. The project uses Lean 4.34.1, Mathlib and the library that our papers share.

## What to read

[RingLPN/Definitions.lean](RingLPN/Definitions.lean) and [RingLPN/Statements.lean](RingLPN/Statements.lean), about 310 lines together. The ring is Mathlib's group algebra of ℤ/n over F₂, and O, Θ and negligible decay are Mathlib's too. Finite distributions and polynomial time on Turing machines come from the shared library. A reduction is one polynomial-time machine with fair coins, chosen before the prime, the error rates and the distinguisher. It computes its number of steps from the parameters. The distinguisher is any randomized oracle. In the corollaries, hardness is against uniform classical machines.

[RingLPN/Sanity.lean](RingLPN/Sanity.lean) tests the definitions. The ring is F₂[X]/(Xⁿ − 1), an oracle program with a polynomial-time oracle is an ordinary polynomial-time machine, exhaustive tests have the advantage that the theorems ask for (on 16 samples with a uniform secret or in normal form, and from one sample on in HQC's form), parities reveal nothing in HQC's form, decision and search are hard with errors in half of the positions, and every problem is easy with none.

The idea is in three files. In `Detector/Fingerprints`, symmetry makes the fingerprints nearly orthogonal (`gram`). In `Detector/Scores`, that makes false alarms rare (`false_alarms`). In `Many/Squaring`, flipping a position and keeping its equation when the detector fires turns ring-LPN into plain LPN at about the square of the error rate (`squares_error_rate`).

## Paper and Lean

Names are in the namespace `RingLPN`.

| Paper | Lean | Where |
|-|-|-|
| **Theorem 1.1(a), (b); Remark 6.2** | `logarithmic_loss`, `constant_loss`; `wider_range` | `Many/Theorem` |
| **The corollaries for hardness** | `decision_from_search`, `slow_loss`, `search_iff_decision` | `Hardness` |
| **Theorem 7.1** | `few_samples` | `Few/Theorem` |
| **Theorem 8.1** | `exact_weight` | `Exact/Theorem` |
| **Remark 9.1; HQC's problems** | `sparse_secrets`, `normal_form_reductions`; `hqc_form`, `truncation`, `hqc_from_search`, `HQCHard.truncated` | `Sparse/` |
| Lemmas 4.2, 5.2 | `close_unif_of_monomials`, `poincare` | `Noise/` |
| Lemma 5.1 | `acceptance_symmetrized`, `detector_valid`, `exists_slope` | `Detector/Symmetrize` |
| Lemma 5.4 | `Detector.Valid.V_mono`, `.V_le_one`, `.slope_sq_le` | `Detector/Fingerprints` |
| Proposition 5.5 | `Detector.Valid.mean_score`, `.false_alarms`, `.variance_score` | `Detector/Scores` |
| Lemma 5.6(b), (c) | `abs_estimateScore_le`, `ex_estimateScore`, `exists_law_estimateScore` | `Detector/Estimate` |
| Proposition 6.1 | `Many.squares_error_rate`, `Many.searchToDecision` | `Many/` |
| Lemma 7.2 | `Cyclic.window_bijective`, `Cyclic.card_evenIdeals_le`, `Cyclic.leastDim_le` | `Ring/` |
| Lemma 7.3 | `Few.Suitable.pr_positions_le`, `.pr_notMem_sure_le` | `Few/Positions` |
| Lemmas 7.4, 8.3 | `pr_erasures_le`, `pr_unbalanced_dual_le` | `Ring/` |
| Lemma 8.2, Proposition 8.4 | `Exact.abs_ex_exactWeight_le`, `Exact.advantage_squared` | `Exact/` |

## Where they differ

The theorems in bold have the paper's constants, and say a little more than it does.
- The paper treats Bernoulli, Poisson and uniform variables as exactly samplable. The files in `Programs/` prove the rounding to fair coins.
- The solvers work for any number of errors up to the number in the paper. In Theorems 1.1 and 7.1 the solvers are not told the error rates.
- The corollaries of Theorem 1.1 for hardness do not ask that the weights be computable.
- "HQC's form" is that of the introduction: a constant number of samples, with any prescribed parities, which may depend on n. HQC's own problems have one and two samples. The normal form modulo Φ is the case of a distinguisher that ignores the parities (`normalAdvantage_reduce`).

In a few places the proofs argue differently.
- A solver tries every value of a short guess (the hybrid, the level, a threshold, the error rates on a grid) and keeps the candidate that fits eight samples (`Solver/`). One bound on the distance of a random quasi-cyclic code then replaces both verification steps, and makes Lemma 5.6(a) and the estimates of V_k unnecessary. So Lemma 5.1(b) is proved for one hybrid, not for the average over them, and Lemma 7.3 for the threshold V_k/2 and the ratio 1.001.
- Lemmas 5.1, 5.6 and 7.3 and Proposition 8.4 are stated without running times; the running times are proved for the reductions as a whole.
- The ideals of the ring are counted through Maschke's theorem, without factoring Xⁿ − 1.
- Some intermediate bounds are slightly weaker than the paper's: Lemma 5.4 by a factor of 2, Lemmas 7.2(b) and 8.2 in their constants, and Proposition 8.4 by a factor of n. Lemma 8.2 is proved in dual form, as a bound on means. Lemma 7.3 fails with probability at most 1/100 instead of o(1). Proposition 6.1 is proved only in the range where it takes polynomial time.

## Not formalized

- Proposition 8.5, which recovers the secret from 2n samples of exact weight, and which the introduction mentions in parentheses. It explains why Theorem 8.1 stops at few samples, and no reduction depends on it.
- The side remarks of Sections 3 and 8 to 10: the exponent in the number of calls (the statements say only "polynomial"), the reading of Theorem 8.1 as a decoder over the whole ring, the restatements of Theorems 7.1 and 8.1 in terms of hardness (that of Theorem 8.1 is proved for HQC's form), and the ease of search with O(log n) errors.

To check these proofs, run `python3 check.py ring-lpn-search-to-decision` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
