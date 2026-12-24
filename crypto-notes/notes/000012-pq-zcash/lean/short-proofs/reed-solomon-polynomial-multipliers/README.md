# Lean proofs for the polynomial-multiplier test

This folder proves the results of [Testing Reed–Solomon rows with polynomial multipliers](../../../notes/short-proofs/reed-solomon-polynomial-multipliers.md). The main one is that, except with small probability, the rows have a common denominator on every large set where $U_0+\sum z_iU_i$ agrees with a polynomial of low degree. This holds for uniform multipliers $z_i$, and for multipliers made of powers if the basis is a Lagrange basis or the sets have at least $k+3r$ points. A compiler for interactive oracle proofs is built on it.

The theorems are collected in [`Statements.lean`](Statements.lean), and proved in `PolyMultipliers/`. Two more files test what they mean: [`ExampleCommitment.lean`](ExampleCommitment.lean) and [`BrokenVariants.lean`](BrokenVariants.lean). Most of the definitions that they use are in [`TestDefinitions.lean`](PolyMultipliers/TestDefinitions.lean) and [`ProtocolDefinitions.lean`](PolyMultipliers/ProtocolDefinitions.lean). The namespace is `PolyMultLevels`. The sources write `As` for the threshold $A$, *table* for an array, *weight* or `wt` for a cleared degree, and *coin* for a challenge.

| On the page | In Lean | Hypotheses and scope |
|-|-|-|
| Theorem 1 | `basic_uniform_form`, `basic_powers_form` | In full. `basic_uniform_direct` and `basic_powers_direct` follow the steps of Section 3, with `stepCommon_common` for the common denominator |
| Theorem 1G | `split_general` | In full, for distributions with rational probabilities |
| Theorem 2 | `compiler_columns`, `compiler_rbr_knowledge`, `knowledge_iff_doomed` | Given the errors of the first and last rounds and an inner protocol that is sound for fixed fractions, for any solver of the linear system |
| Theorem 3 | `clear_check_defect`, `clear_check_complete`, `second_polynomial_sound` | In full |
| Sections 5.1 and 5.3 | `direct_sound`, `reading_sound` | Given the inner protocol's bad sets. `reading_formula`, `polynomial_part` and `expansion_at_zero` give the reading maps |
| The commitment of Section 5 | `polynomial_commitment`, `example_numbers` | The first takes as hypotheses the error of the first round, from Theorem 1 or 1G, and that of the last round. The second proves them, at the running example's numbers |
| Theorem 4 | `short_agreement_sets`, `short_agreement_weak` | From Theorem 1(b), and from (a) alone for $m=1$ and $k+2r\le A$. `short_agreement_powers` meets the hypothesis on the folds |
| Theorem 5 | `noninteractive_arg`, `noninteractive_stacked`, `noninteractive_trees` | For the compiled proof, for one that follows earlier rounds, and for several Merkle trees |
| Theorem 5 for the commitment | `example_noninteractive`, `example_binding`, `example_commitment_complete`, `example_witness` | At the running example's numbers, in the format of [`ExampleArgument.lean`](PolyMultipliers/ExampleArgument.lean). Binding is for two openings that share the root, the seeds and the response $g$ |
| Lemmas 1 to 5 | `lemma_witnesses`, `lemma_growth`, `lemma_curves`, `lemma_seeds`, `lemma_relations` | |
| Section 6 | `tight_eps` and the other `tight_` theorems, `limit_last_round`, `limit_binding` | The `tight_` examples take $B=K$, and mostly give lower bounds |
| Section 8 | `familyLast`, `familyLast_final`, `familyLast_noninteractive` | See below |
| Challenges S1 to S5 of Section 9 | `row_uniform`, `row_lines`, `delta_values`, `row_field`, `row_bias` | `row_cover`, `row_blocks_any`, `row_projected` and `row_field_powers` are the general forms for blocks of seeds |
| Appendix B | The `variant_` theorems, `points_strata_distinct`, `points_strata_integer`, `direct_from_each` | Each variant on its own |

## The model

A random value is a function of a uniform element of a finite type, so all probabilities are rational. That type must be nonempty for a statement to have content. Protocols are finite trees, $k\ge 1$, and running time is not modeled.

For Theorem 5, the random oracle is a uniform function on a finite set of inputs, Merkle trees are binary, and the attacker is a deterministic classical algorithm. The general theorems take any hash format that meets the grinding bound, and are about soundness alone. [`GrindingFormat.lean`](PolyMultipliers/GrindingFormat.lean) gives every protocol such a format, which decodes nearly as often as the bound allows (`format_ground`, `format_success`).

The format of the running example reads each challenge from a number of 13,568, 135 or 252 bits, and fails if the number is too large, which supplies the grinding (`example_decoding`). `example_commitment_complete` names the columns and the response $g$ as functions of the polynomial and the seeds, shows that the extractor returns the polynomial, and opens every true value whenever the nonces give answers that decode. `example_witness` supplies the fields, the domain and the set of generators, with which an answer decodes with probability at least $2^{-8}$ for $\zeta$ and $2^{-21}$ for the points.

## Broken variants

Everything here lives in the namespace `PolyMultLevels.Broken`. Theorem 1 becomes false if the condition of part (b) is dropped (`needs_three`) or if $w/Q$ is replaced by $1/Q$ (`needs_w`), and `basic_can_fail` exhibits rows on which its conclusion fails. `needs_g`, `needs_claim`, `needs_phi` and `needs_points` are counterexamples to `example_numbers` for a verifier that omits, respectively, the test of $g$, the claim on $h$, the check at $\zeta$ or the test of $g_2$, while `all_checks` recovers it. Dropping its collision term makes Theorem 5 false, as `needs_collisions` shows.

## The last level of a folding scheme

`familyLast` shows that a folding scheme with this test as its last level is knowledge sound, for a threshold $A\ge\max(k+3r,k+1)$ and with the errors that it states for the level's three rounds, under two hypotheses. The first, `hc`, is that the scheme is knowledge sound when it sends the array in the clear. The second, `hl`, is that the later rounds prove the merged equation. `familyLast_final` shows that the final sumchecks meet `hl` and are complete, when the claim to be merged is linear. `familyLast_noninteractive` carries that case through Theorem 5.

In this model, polynomials are sent as polynomials, and a sumcheck message holds all three coefficients. The verifier's fast evaluations and divisions are not modeled.

## The parameter sets

`shapes_hold`, in [`LayerCertificates.lean`](LayerCertificates.lean), checks that each of 906 parameter sets, listed in `RowCerts/` and [matched](../../../code/short-proofs/reed-solomon-polynomial-multipliers/lean_rows.py) with the page's list, meets its error target in each of three rounds. This is a check of arithmetic. A set's sizes, targets and grinding factors are inputs, as are, for some sets, the bound on the challenge and the error of the inner protocol's last round. It does not add the rounds together, feed them into Theorem 5, or tie a set to a program.
