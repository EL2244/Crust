# Lean proofs for the projected-quotient test

This folder proves the main results of [Testing Reed–Solomon rows with projected quotients](../../../notes/short-proofs/projected-quotient-testing.md) and of its [supplement on the staggered test](../../../notes/short-proofs/projected-quotient-staggered.md). The central one is that the answer to an out-of-domain sample names at most one fraction $P/D$, and that a response which agrees on $A$ points lets an extractor find that fraction, with the final claim true of it, provided that the claim has gap $c'\ge 2$: it is taken modulo a polynomial whose irreducible factors have degree at least $c'$. Each half fails with a small, explicit probability.

The theorems are collected in [`Statements.lean`](Statements.lean) and [`StaggeredStatements.lean`](StaggeredStatements.lean), and proved in `ProjectedQuotients/` and `Support/`, apart from one in [`OracleBinding.lean`](OracleBinding.lean). The main definitions are in [`ClaimDefinitions.lean`](ProjectedQuotients/ClaimDefinitions.lean) and [`CompilerDefinitions.lean`](ProjectedQuotients/CompilerDefinitions.lean). Those of probability and of protocols come from the folder for the [polynomial-multiplier test](../reed-solomon-polynomial-multipliers).

| On the page | In Lean | Hypotheses and scope |
|-|-|-|
| Main theorem | `main_theorem` | In full, written out without modules in [`MainTheoremDefinitions.lean`](ProjectedQuotients/MainTheoremDefinitions.lean) |
| Theorem 1 | `long_sample_names` | In full. Its conclusion is called `Names` |
| The bound on $`\mathsf{L}_{*}`$ at $s=2$ | `closed_form` | For $4\le n\le Q$ and $k+r\le A\le n$ |
| Theorem 1G | `general_sample_names_form`, `general_sample_names_masked_form` | For any distribution of samples, given its gap and bounds col and sp |
| Theorem 2 | `compiled_knowledge` | Given `Names` for every oracle, final claims of gap $c'$, an inner protocol that is sound for fractions, and the error of the query points |
| The non-interactive form | `compiled_noninteractive`, `compiled_expanded` | Given the conclusion of Theorem 2, and a bound on every round's error after grinding. One tree with one column for each point, and a classical random oracle that the relation does not call. Parsing and decoding are given functions |
| The polynomial commitment | `commitment_sound`, `commitment_binding`, `commitment_complete`, `commitment_committed` | Interactive, and, except for completeness, given `Names` and the error of the query points. `commitment_committed` also needs the error of each round of the opening below 1. One honest table and answer open every true claim, and, except with the error of `Names`, the array that binding fixes meets them all |
| Binding, non-interactive | `binding_noninteractive`, in [`OracleBinding.lean`](OracleBinding.lean) | Under the hypotheses of `commitment_committed` for every table, and those of the non-interactive form. One function of the table that the list of queries holds under the root, the sample and the answer, fixed before the adversary, gives an array that meets the claim of every accepted opening. So no two that share the root, the sample and the answer differ only in the value (`Bound.one_value`). If table and answer are those of an array, the claims are true of it |
| Theorem 3 and the two readings | `block_fold_gap`, `block_fold_defect`, `block_fold_error`, `reading_part`, `reading_modulus` | The readings assume an inner protocol that is sound for arrays |
| Theorem 4 | `spread_classes_packed` and the other `spread_` theorems | Packed or unpacked, with classes or one set |
| Theorem 5 | `staggered_test_form` | The cells must cover every type, degree and count. The degree of a plane is defined by a reduced basis |
| Theorem 6 | `staggered_compiled`, `staggered_noninteractive` | Given the conclusion of Theorem 5 for every oracle (`NamesStaggered`), final claims of gap $c'$ and dimension at most $e'$, sound inner rounds and the error of the query points. The second is for one tree |
| Lemmas 1 to 10 | `agree_space_kernel`, `deletionProperty`, `rank_two_quotient`, `whole_sets`, `trace_residue`, `column_bound_classes`, `end_bound`, `gen_step_packed`, `agree_plane_codim`, `plane_fraction_points` | One name for each lemma, in order; their other parts and cases have names of their own, such as `rank_two_grow` and `agree_plane_meets`. Lemmas 9 and 10 are in the supplement |
| Rejected samples | `compiled_rejecting` | Theorem 2 for a verifier that rejects the proof on samples outside the allowed sets |
| Section 8 | `tight_points`, `tight_false_claim`, `tight_pole`, `tight_length` | Without the cited list size |
| The running example | `main_theorem_example`, `running_example_long`, `running_example_short`, `running_example_binding` | `running_example_exists` constructs fields, a domain and classes that meet the hypotheses of the last two |

Every distribution is the image of a uniform element of a finite type, so probabilities are rational, and a probability over an empty type is 0. Readings and the extractor are plain functions, with no running time. Earlier oracles, later rounds, rebuilt messages, sorted trees, short seeds, several roots and hiding are not modeled.

## Instances and broken forms

Honest rows with true claims pass the test (`honest_passes`). The files in [`Witness/`](Witness) establish that the statements are not vacuous.

- `example_noninteractive` gives the non-interactive bound at the running example, in a format with 0, 5, 3 and 20 bits of grinding; `example_bound` gives binding in that format. The format is designed for the proof. Each oracle answer holds a label, 20 bits for grinding and a single value per kind of challenge, and its symbols may be read as the projection through any bijection. `format_short` and `format_long` establish the hypotheses on the sample for both kinds, with at most 30,280 and 36,670 bits after the label. `format_accepts` supplies 24 different queries, with any labels, that commit to the zero table and hold an accepted opening of it. The form with expanded challenges has no such instance.
- `example_row_staggered` is Theorem 5 and `staggered_commitment` is Theorem 6 at the supplement's set 1.
- `main_example_exists` satisfies the hypotheses of `main_theorem_example`. At the running example's sizes, `example_defect` satisfies those of `block_fold_defect`, while `example_reading_part` and `example_reading_modulus` apply the two readings of the block fold to an evaluation claim.
- `needs_gap`, `needs_fractions`, `needs_sample` and `needs_threshold` show that `Names` fails without each ingredient, and `example_mutants_false` that it fails at the running example for $c'=3$ or $r_0=0$. `main_needs_gap` and `staggered_needs_gap` do the same for the gap in the main theorem and in Theorem 5.
- `four_broken` shows that the commitment loses knowledge soundness without either check of the fold, the final claim or the query points. `trivial_passes` shows that a scheme with no table is knowledge sound and complete for this relation, so binding carries the meaning of the commitment.

## Certificates for the parameter sets

[`LayerCertificates.lean`](LayerCertificates.lean) verifies the errors of the sample, the projection and the query points for groups 1 to 4 of section 9 (`instances_hold`), for Appendix A (`table_rows_hold`) and for the running example (`example_rows_hold`, `example_rows_more`). For group 5, [`StaggeredLayers.lean`](StaggeredLayers.lean) checks the three errors of Theorem 5 (`staggered_layers_hold`) and the query points of that group (`staggered_points`, `staggered_points_bits`). The folder [`Checks/`](Checks) holds rows that the checkers reject. In it, `StaggeredControls.lean` shows that a single extra bit fails at the points of every staggered layer. [`StaggeredTestRows.lean`](StaggeredTestRows.lean) checks those three errors for the supplement's three sets (`staggered_rows_hold`). There are two `lean_rows.py` scripts, one in the code folder of [the page](../../../code/short-proofs/projected-quotient-testing) and one in that of [the supplement](../../../code/short-proofs/projected-quotient-staggered). They write the rows into `Certificates/`, with their free parameters and cells, except for the running example's rows.

These are inequalities on the listed parameters, which Lean does not compare with any program. `row_long`, `row_classes`, `row_unpacked`, `row_one_set`, `row_points` and `row_points_refused` turn a row's inequalities into `Names` and the error of the query points, the last for points drawn from more values than the domain has, and `points_fit` shows that every row of groups 1 to 4 draws its points in one of these ways. In `Witness/ClosedInstances.lean`, `example_row` meets the hypotheses of `row_unpacked` and of `row_points` for independent points, and `example_row_long`, `example_row_classes`, `example_row_one_set` and `example_row_refused` apply the other four to one row each. Section 9 of the page says what else a layer must meet.

The kernel evaluates a checker whose soundness is proved (`Row.sound`, and `StaggerCheckTables.sound` for the staggered test): a row that passes it meets its inequalities. In it, `force` makes the kernel evaluate a number before using it, and `asc 20` computes a product of consecutive integers by halving, at most 20 levels deep and then term by term. The depth affects only speed, since `asc_eq` proves the result correct at every depth.

## Notation

| On the page | In the sources and their comments |
|-|-|
| Threshold $A$; the set $K^{\circ}$ | `As`; `𝒜` or `gens` |
| Type $(p,m)$ | `(i, u)` |
| $\mathrm{pr}$, $`\mathrm{pr}_0`$, $`\mathsf{L}\,\mathrm{wt}`$ | `wt`, `w0`, `Lw` |
| $`\mathcal{V}_S`$, $\ker S$, $`\mathrm{im}\,S`$ | `VS`, `NS`, `IS` |
| The cross difference $N$ | `bvec` |
| Challenge; distribution; parameter set | coin; law; `Row` |

The files in `Support/` have their own letters. In the proof of Theorem 4, they and `DeterministicPinStep.lean` write `κ`, `m` and `θ` for the page's $d$, $j$ and $\kappa$.
