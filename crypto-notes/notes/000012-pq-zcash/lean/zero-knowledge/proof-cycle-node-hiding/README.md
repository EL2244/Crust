# What one recursive step of a hash-based proof hides

This folder goes with [What one recursive step of a hash-based proof hides](../../../notes/zero-knowledge/proof-cycle-node-hiding.md). It defines the masked proof up to $f_1$ and the opened columns, the step, and the games of the page, and proves the results below for classical attackers. The fields are any with $2^{64}$ and $2^{192}$ elements that carry the data of the setup, and `setup_binary` shows that the concrete fields do. The theorems listed here are in `NodeHiding/` and `Checks/`, and those for circuit files in `circuit-files/`. In the sources, a step is a *node*, a challenge a *coin*, a distribution a *law*, and a masked circuit a *hiding* one.

| Result on the page | Theorems |
|---|---|
| Lemmas 1 to 3 | `hybrid_reads`, `traces_agree`, `digest_hides` |
| Lemma 4 | `field_span_f2`, `field_span_k` |
| Lemma 5 and Theorem 6 | `run_identity`, `view_uniform`, `view_uniform_sampler` |
| Proposition 7(a) | `sampler_law` for the trace. The stop, the nonces tried and the bytes sent are a function of the record (`record_fixes_attempt`), and, under (Z) and for a table that satisfies the circuit, are within divergence $n_0\delta$ of a distribution fixed by $x$ (`attempt_hidden`) |
| Proposition 7(b) | `stops_bound` for the first four tests, `stops_bound_tail` for the last on a simple model, and `step_stops`, which takes their sum as a hypothesis on one attempt and treats eight |
| Lemma 8 and Theorem 9 | `fold_sat_uniform`, `wi_node`. `wi_step_law_node` writes out $\mathcal{D}$, `wi_one_root_free` gives part (a) for any layout of the fold, given that the tables satisfy the circuit, and `wi_ninth_word` has a ninth word in the salts |
| Corollary 10 | `unlink_node`, and `unlink_remask` with `node_premises` |
| Theorem 11 | `seeded_swap_sided`, `seeded_share_alike`, `seeded_share_secret`, `seeded_share_sided`, `seeded_point_fn`, `seeded_ops_sided`, `seeded_ops_classes` |
| Theorem 12 | `sim_branch_range`, `sim_branch`, `sim_output_checks`, `sim_branch_bases_seeded`, and `sim_branch_variant` for Sim′, up to the chance that one of its steps fails |
| A variant of Theorem 13 | `ledger_priv`, `ledger_priv_ideal_splice`, `ledger_priv_uniform`. `ledger_priv_any` lets the game go on in any way after a halt, a visible refusal included. `order_real_sim` and `order_ideal_to_sim` compare the assumptions on splices |
| Lemma S1 of [the supplement](../../../notes/zero-knowledge/proof-cycle-node-completeness.md), for abstract gadgets | `gadget_sat_case`, `gadget_sat_constraint` |
| Lemma 8, Theorem 9, Corollary 10, the bounds of Theorem 11, Theorem 12(b), the seeded form of Theorem 12(c) and the variant of Theorem 13, for circuit files | [`circuit-files/`](circuit-files/) |

Section 11 of the page says where these differ from the written statements.

## What the theorems assume

The tail, the hashes, the encoding of the proof, the verifier and the apps are arbitrary functions. The theorems in `NodeHiding/` about a step take (Z), (S) and (C) as hypotheses on a registry (`Reg`). A registry places the table of each size inside $\mathsf{M}$ by a map of its own and folds a child's claims in the prototype's order, and it can take the prototype's slots, tables and weights (`built_sized`, `layout_fits` and `claims_fit` in `circuit-files/`). The theorems stated for any proof system take the hiding of one proof in place of (Z), and `node_premises` derives it for ours. The three conditions do not ask that a circuit verify its children, so the empty circuit meets them (`zsc_any`), and the toy circuits below verify no proof. In `circuit-files/`, mechanical checks of the prototype's circuits replace (Z), (S) and the first half of (C), with the verifier and the apps of the soundness theorems.

The theorems on seeded randomness bound an advantage by the PRF, generator and collision terms of the page. The reductions are explicit. They have no running times, and they draw random functions whole where a program would draw them lazily.

The theorems about the ledger use its privacy game extended by splices and mints. In that game the adversary corrupts no wallet, steals no seed and asks for no job, a note is disclosed right after the plan that makes it or never, and each plan has fresh randomness. They assume a bound on splices, as in (Y), or, in place of (X), a bound on versions that the hash calls handed over do not account for. They also assume bounds on the PRF, collision, generator and preimage terms and on the chance that a last step gets no valid input or that making Sim's bases fails. They take the signature scheme to be correct, and the bases that Sim makes to be valid inputs.

## Instances and tests

| What is tested | Theorems |
|---|---|
| The hypotheses can be met, in the first two cases by two different inputs at the page's sizes. The ledger's instance does not show its hash terms small | `view_instance`, `toy_instance`, `toy_operation`, `toy_branch`, `seeded_swap_instance`, `secret_instance`, `seeded_ops_depth`, `ledger_priv_instance` with `ledger_priv_applies`, `gadget_sat_instance` |
| The same for toy circuits with the page's fields and fold sizes, with no hypothesis left | `prem_instance`, `tied_instance`, `secret_swap_instance`, `ledger_terms_instance` |
| Honest attempts can run to the end, and their objects pass the verifier's two equations | `records_end`, `attempt_ends`, `typed_honest`, `check_passes`, `tied_family` |
| The definitions agree with the page's: the 140 pads, the round polynomials, the order of messages, the cut trace and the number of draws | `pad_places`, `true_polynomials`, `prover_causal`, `iop_is_trace`, `sampler_law_stops`, `record_fixes_wire`, `draws_count` |
| Stops happen, and seven challenges never span the field | `stops_bound_low`, `stops_bound_tail_low`, `field_span_f2_seven` |
| The games show records, releases and failures | `games_can_be_won`, `release_shown`, `fail_needed`, `sim_games`, `ledger_shows` |
| Without (Z) an honest proof fails the first equation | `needs_Z` |
| Part of the view is left unmasked without a stop or the cut at $\lambda_1=0$ and at a bad $\vartheta$ | `leak_lam1`, `leak_lam2`, `leak_lam3`, `needs_span`, `leak_theta`, `leak_row42` |
| Under some hash, a step leaks or fails without its salts, the key $T$, the check of its children or the conditions of Theorem 11 | `column_salt_needed`, `pad_salt_needed`, `key_needed`, `toy_no_check`, `patterns_needed`, `secret_needed` |
| The ledger's game is won by a splice, lets mints and recorded versions pass, and reads the calls handed over only where it halts | `splice_wins`, `nullifier_wins`, `splice_seen`, `clean_instance`, `mint_runs`, `plain_mined`, `box_unread` |
| The seeding terms can vanish, and an unbounded program makes the generator term large | `terms_vanish`, `prf_zero`, `prg_unbounded` |

`tools/field_constants.py` prints the field constants that the kernel checks.
