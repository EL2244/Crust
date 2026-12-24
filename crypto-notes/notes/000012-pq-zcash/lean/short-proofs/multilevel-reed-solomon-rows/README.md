# One small-field row per level in multi-level Reed–Solomon proofs

These are the Lean proofs for [the page](../../../notes/short-proofs/multilevel-reed-solomon-rows.md) and [its supplement](../../../notes/short-proofs/multilevel-reed-solomon-johnson.md). They model proofs in which each level hands down one row over the small field, with polynomial multipliers that carry both the test and the claim. The statements are in `LevelStatements.lean`, `SeedStatements.lean` and `Witnesses.lean`, and the proofs, in `PolyMultipliers/` and `ParamCounts/`, build on those for [the polynomial-multiplier test](../reed-solomon-polynomial-multipliers).

In names and comments, a *coin* is a challenge, `pack` is the list bound $\mathcal{J}$, and *built* refers to the parameters of [the prototype](../../../code/short-proofs/multilevel-reed-solomon-rows/prototype). A *pin* is an early answer that singles out one member of a list: the page's early values, outside values and samples.

## What is checked

| On the page | In Lean | Scope |
| --- | --- | --- |
| Theorem 1(a) | `levels_list` | The solver is a given total map, which must succeed on every survivor. The late challenge has its own round |
| Theorem 1(b) | `levels_next` | The equations are given as data that imply the tests |
| Theorem 1(c) | `levels_tower` | Composition only, down to a table sent in the clear. The extractor is any given map; the solvers are named in `two_knows`. `tower_built` is an instance with one level, at the parameters of the prototype's level 1, and the tower assembled below has two |
| The bound on $\mathcal{J}$ | `pack_bound` | |
| Lemma 1 | `padded_list`, `padded_halves`, `level_packed` | With padding |
| Proposition 1 | `early_any`, `merge_powers`, `deferred_terms`, `deferred_clear` | A deferred term is evaluated at the end of its block of rounds, so no saving from deferring is shown |
| Lemma 2 and Theorem 2 | `few_live_offsets`, `long_multipliers_uniform` | For the rows $mU_i$ and offsets $M\cdot U$ of Lemma 1 |
| The closed form for $`(*)`$, Lemma 3 and Theorem 3 | `count_closed_form`, `seed_family_count`, `seeds_common_denominator` | |
| $`(*)`$ and the error of the seeds | `count_built0` to `count_priced1` | Nine parameter sets, over a field of size $2^{64}$ |
| Theorem 4 | `pins_list`, `pins` | Without padding, and with the oracle fixed first. `pins_list` gives the list property, with a solver obtained by choice. `pins` adds the claims, which are fixed before the outside points |
| Lemma 4 | `folds_chain` | The oracle is fixed first |
| Coded samples | `coded_samples` | As early values only, and not in Lemma 4 |
| Corollary 1 | `tower` | Part (a), for one linear outer claim |
| Theorem 5 | `several_trees`, `compiled` | For any round-by-round sound oracle proof with one Merkle root per round. The adversary is deterministic, and its queries include the verifier's |
| Proposition 2 | `hiding_view` | The joint distribution of the plain view, the masked response and the opened values of the two new rows |

For the supplement, `few_live_mean` counts live responses, and `rank_hash` gives a linear hash that keeps rank. Levels whose response is named by such a hash are in `naming_rank`, `naming_count`, `naming_separate`, `named_list` and `named_level_list`. Long names sent as a small oracle are in `long_names_hashed` and `long_names_next`, and product multipliers are in `products_test`, `products_counts` and `products_offsets`. The hashes for the rows of a long name keep rank by `long_names_rank` and `long_names_key`. So does a hash that adds up weighted values of the response at random points (`shorter_key`).

A prover whose oracle holds the values of its table passes each kind of level: `one_row_complete`, `pins_complete`, `tower_honest`, `named_complete` and `long_names_complete`.

## The model

Challenges are uniform on finite types, and lists are only shown to exist. Running times and costs are not modeled. Towers assume the denominators of Lemma 1 for all rows and all offsets.

One kind of tower is assembled from end to end: two one-row levels followed by a table in the clear. Given levels with the list property (`level_plain`, `level_packed`), an outer protocol that is sound for $\mathcal{L}$ tables at once, error bounds for the early value, the points and the merging, and equations that imply the checks, the tests at the points and the early value, `two_knows` shows that the solvers return a witness from a list of at most $\mathcal{L}$ tables that the first oracle fixes. As an oracle proof, its soundness is stated with bad sets rather than doomed prefixes. If honest tables meet the equations, `two_complete` gives, for a table that the first level's columns encode, an honest prover whose first oracle depends on the table alone and serves every statement whose outer protocol the table completes.

`built_compiled` evaluates the bound for such a tower at the prototype's errors, with a large field of size $2^{192}$ and 20 and 18 bits of grinding at the two rounds of points. Given an outer protocol that is sound for $\mathcal{L}$ tables at once, with rounds that err with probability at most $2^{-140}$, and a format as below, an adversary with $m$ queries succeeds with probability at most $`m\,2^{-140}+3m^2/(2L)`$, where $L$ is the number of hash labels.

`Concrete` describes a tower at the prototype's parameters. It fixes the sizes and errors of both levels, their multipliers from seeds, the $2^{192}-2^{64}$ challenges $\zeta$ outside the small field, and merging by powers. It also fixes the extractors, up to the choice of $\sigma$, its basis and a solver. `built_closed` gives such a tower that meets the hypotheses on the levels, the points and the equations. Like the prototype, it draws one point in each of 43 strata of $2^{16}$ points and of 29 strata of $2^{14}$, so that words of 16 or 14 bits name each point of a stratum exactly once (`strata_words`). Both levels have the packed rows of Lemma 1(b), whereas the prototype has them only at level 0; `built_level1` gives level 1 with plain rows and the same bound on its error.

`built_opening` joins `built_compiled` and `built_closed` for the opening of a linear claim with product weights, named after the commitment, with equations that are equivalent to the checks, the tests at the points and the early value. The list has at most 209 members, and the tower is complete for tables of the form that the level's columns encode, whose rows come in pairs $h$, $h+\tau(h)$ for an automorphism $\tau$ of $B$. One hypothesis remains, a format whose hash outputs decode to each challenge with small enough probability (`Decodes`). That is an upper bound, which is all that soundness needs. Completeness is for the interactive tower, and these are statements about the protocol rather than the prototype's code.

## Witnesses

`Witnesses.lean` tests the definitions. For a proof with one oracle and a binary challenge, the hypotheses of `compiled` hold (`toy_meets`) and a three-query prover reaches its event with probability at least 1/2 (`toy_half`), so the bound is false without the term for rounds (`no_round_term_false`). If the chain does not hash the root, a prover always wins (`weak_root_wins`). A verifier that accepts every claimed value has no short list (`accept_all_fails`). The union bound of Theorem 1(a) is false without the factor $\mathcal{L}$ (`no_list_factor_false`), and Theorem 3 without the seeds $\xi_j$ (`no_xi_false`).
