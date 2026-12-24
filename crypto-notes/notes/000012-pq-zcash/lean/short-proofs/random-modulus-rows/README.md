# Naming Reed–Solomon rows by a random modulus

This folder proves the results of [the page](../../../notes/short-proofs/random-modulus-rows.md) for the oracle proof. There is no hash, salt or Merkle tree, and time is not modeled: the decoder and the simulator take any solution of a system of linear equations. Challenges are exactly uniform, except that the draw of the opened points may have a stated bias.

## For any inner protocol

The statements are in `GeneralStatements.lean` (namespace `RandModGeneral`) and `Statements.lean` (namespace `ClaimLayer`), and their proofs are in `RowLevels/` and `LayoutProtocol/`.

| On the page | In Lean | Hypotheses to note |
| --- | --- | --- |
| Lemma 1 | `dot_root_le`, `mod_bijective` | |
| Theorem 1 | `long_sample_names` | The late modulus is a function of a uniform challenge, and meets `Family` |
| Lemma 2 | `deletion_count` | The points lie in a finite field |
| Lemma 3 | `strata_cover`, `cov_strata` | |
| Theorem 2 | `compiled_knowledge`, `compiled_knowledge_pair` | The inner protocol is sound for arrays (`S1`, from [reed-solomon-polynomial-multipliers](../reed-solomon-polynomial-multipliers/)). It, $\Phi$ and $a$ do not depend on the sample, the answer or the claim |
| Corollary 1 | `coin_first_knowledge` | As for Theorem 2, with the agreement above the Johnson bound. The named rows may depend on the early challenge |
| Lemma 4 | `view_uniform_tests` | Plain challenges, honest rows, and a late modulus with no root at the opened points |

`compiled_knowledge_complete` proves completeness at every point that is not a root of $M$. `Ends.sound`, in `GeneralInstance.lean`, restates the conclusion as a bound on acceptance for the case where no witness exists. When the inner protocol is a toy made of one equation, `compiled_at_row` satisfies all hypotheses of Theorem 2 at every parameter set that `rows_hold` checks, with the errors of that set.

## For the flat ledger's inner protocol

These statements are in `Statements.lean`. They take $\sigma$ over $B_0$, and a witness is a solution of the protocol's equations over $K$. That a circuit's tables and masks have the modeled layout is a hypothesis.

- `modulus_row_knowledge` and `knows_CK` give column knowledge, with the clause on true columns and the read symbol (`read_linear`). Their error at $(\zeta,\pi)$ is that of Theorem 2 for a pair of claims, with its term $`\epsilon_{-}`$ replaced by the larger $2/\vert K^{\circ}\vert$, where $K^{\circ}$ is the set of generators of $K$ from which $\zeta$ is drawn. The theorem holds for any layout, so what it says about the rows depends on what that layout's components read.
- `knows_spec` carries this to the test as Section 6 computes it, and `complete` gives completeness off the roots of $M$.
- `plain_coins_hiding` says that, on plain challenges, any two witnesses give the same distribution of the whole view. It assumes that the three sumcheck challenges lie outside their summation sets, as the verifier draws them, and that $\sigma$ takes distinct values at the opened points. By `plain_coins_sim`, any rows of degree below $k$ that vanish where the layout has a zero row and meet two equations in the statement and the challenges (`Starts`) give the same distribution, and `sim_exists` finds such rows with their witness cells empty. `plain_root` and `plain_coprime` bound the probability that the challenges are not plain. The view is an accepted transcript (`view_accepts`), and the four sets of `rowsMain`, among them the joint format's two, meet the theorem's conditions on sizes (`plain_coins_sizes`).
- `rows_hold` checks the three errors of listed parameter sets, among them those of Section 7 and of [the flat design's joint format](../../../notes/systems/flat-parameter-set.md), and `six_bits` adds the term of Corollary 1. `rows32_hold` and `rowsLong_hold` check further sets over $`\mathbb{F}_{2^{32}}`$, and `rowBuilt_holds` the one that [the prototype](../../../code/short-proofs/shorter-proofs-priced/payment-build) runs on $2^{17}$ points. The checker refuses that set with the $\rho$ and $\mathsf{s}$ of its neighbor, which has $k_0$ one less (`rowBuilt_control`). The sets are entered as constants. For set A of that section the certified levels are 119.5, 116 and 111.5 bits, the first well below the page's 226. The last error allows for a biased draw, so set 2 has 110.955 bits there in place of 110.956.

The only instances are toy relations of one equation, which show that these hypotheses can be met at real sizes. In `instance_real`, a true claim passes with probability at least $1-2^{-112}$ and a false one with at most $2^{-107}$. `instance_section7`, in `SectionSevenInstances.lean`, does the same at sets 1 to 3 of Section 7, with $2^{-109}$. `hypotheses_instance`, in `HypothesisInstance.lean`, meets the hypotheses of the hiding theorem with two witnesses that differ at an entry of a cell, and `simulator_instance` meets those of the simulator with a witness that has a nonzero cell. `ConcreteFields.lean` applies these two and `compiled_at_row` to concrete fields (`plan_instance`). It also meets the hypotheses of Theorem 1 at the sets of `rowsMain` with their errors (`naming_instance`), runs the toy relation at the sets over $`\mathbb{F}_{2^{32}}`$ (`instance_wide`), and builds each listed level of the flat block proof (`level_instance`, `last_instance`). `bites`, in `Checks/HonestPremise.lean`, shows that the premise of column knowledge can be met: given honest rows, errors below $1/2$ and $\vert B\vert/\vert K\vert\le 1/2$, column knowledge is false for an agreement above the number of points. Its proof runs the honest prover.

## For other pages

- `DescentStepStatements.lean` and `TowerStatements.lean` (namespace `BlockRowFolds`) serve [the flat block proof](../../../notes/short-proofs/flat-block-proof.md), which is a stack of folding levels. `inner_level_sound` and `last_level_test` treat single levels, `descent_step` passes from one level to the next, and `tower_sound` covers a stack of any height, round by round. For a last level these theorems take as a hypothesis that the samples name one candidate, which `last_names` proves and `last_row` gives at the listed levels. Such a level is a stack of height one (`tower_row`), and the checker refuses the first of them with five samples fewer (`last_control`). `InnerStageCompleteness.lean` proves that levels accept honest tables, and [the flat block proof's folder](../flat-block-proof) builds the listed stacks, with their errors. Grinding enters only as factors $2^g$ in the inequalities of the listed levels.
- `fold_weights_extract` treats the test with sample points in place of $M$, as in Theorem L of [the page on one row per level](../../../notes/short-proofs/folded-row-per-level.md).
- `keyed_hash_divergence`, in `LayoutProtocol/MeanEntropyBound.lean`, is Lemma L5 of [the page on codecs and split merges](../../../notes/short-proofs/proof-codecs-split-merge.md).
