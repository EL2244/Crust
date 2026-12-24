# Lean for "What two masked hash-based proofs hide"

This folder checks the results of [the page](../../../notes/zero-knowledge/masked-proof-hiding.md) in models of the tower design's wallet proof and block proof. Part 6 of [the supplement](../../../notes/zero-knowledge/masked-proof-hiding-completeness.md) compares the Lean statements with the page's.

`MaskedHiding/` has the lemmas, and proves the main theorems for any protocol that meets the hypotheses `Hyp`, `HypWI`, `Mass` and `Cut`. These describe the view on passing challenges, the key and salts, the unpredictability of one message, and how random draws are divided. The folder also has the wallet proof as transcribed from the page, an abstract block proof, and small protocols that test the games. `WrittenTop/` treats the block proof with its steps written out. `VerifierStatements.lean` lists classical theorems, proved under `../../shared/`, about the tower's written-out verifiers, and `Checks/` checks their size conditions at the page's shapes (`leaf_shapes`, `top_sizes`).

| Result on the page | Theorems |
|-|-|
| Lemmas 1 and 2 | `hybrid_mask`, `sweep_rank`; `equal_traces`, `traces_full` |
| Lemma 3 | `spans_avoid`, `spans_scale`, `spans_rank`, `spans_cover` |
| Lemma 4, Theorem 5 and Lemma 6 | `leaf_complete`; `fed_coins`, `leaf_traces`, `leaf_e_uniform`; `passing_coins_good`, `passing_fed`, `stop_chance_chain` |
| Lemma 7's second equation, Theorem 8 and Proposition 9(a), abstract block proof | `top_complete_second`; `top_view_blocks`, `top_view_determined`, `top_view_any_input`, `top_view_words`, `top_view_sampler`, `sampler_fibre`; `early_one_law`, `upper_levels`, `top_premises` |
| Early and late tests release the same proofs, unless the late prover hangs | `early_built` |
| Theorem 8(a), (c) and Proposition 9(a), written out | `blocksB`, `starS`, `earlyS` |
| Proposition 9(b), (c) | `early_test_failure`; `capped_stop`, `built_stop` |
| Theorems 10 and 11, any protocol | `wi_true_coins`; `seeded_pattern`, `seeded_pattern_whole`; `repeated_seed`, `repeated_seed_quantum`, `repeated_seed_compiled` |
| Theorem 10 with salt trees, or with an imperfect source, any protocol | `wi_true_tree`, `wi_true_source` |
| Lemmas 12 and 13 | `hidden_sets`, `hidden_sets_halt`; `sample_query_quantum`, and `query_sd_classical` for an algorithm that is classical throughout |
| Theorem 14(a), (b), any protocol | `seeded_wi`, `seeded_wi_top`, `seeded_wi_late` |
| Theorem 14(a) with true randomness, or with classical queries | `sim_bound_long_true`; `seeded_wi_classical`, `seeded_wi_top_classical`, `seeded_wi_classical_long` |
| Theorems 10 and 11(a) for the two proofs | `wi_true_leaf_chain`, `seeded_pattern_leaf_chain`; `wi_top_chain`, `seeded_pattern_top_chain` |
| Theorem 14(a) for the two proofs, and 14(b) for the wallet proof | `seeded_wi_leaf_chain`; `seeded_quantum_top_chain` with `early_ok` |
| Theorems 10, 11(a) and 14(a) for the block prover that also draws the mask words that its format does not use | `wi_top_spare`, `seeded_pattern_top_spare`, `seeded_quantum_top_spare` |
| Theorem 14(c), any protocol and the wallet proof | `sim_formats_long_whole`, `inverse_leaf_chain` |
| Theorem 15, any protocol: classical, quantum, with inverse queries | `extraction_bound`, `extraction_long`, `extraction_inverse_long`, `extraction_log` |
| Queries of the simulator and of the reductions to the PRF | `extraction_sim_calls`, `leaf_sim_calls`, `calls_forward`; `seeded_reductions`, `seeded_reductions_quantum` |
| Collision terms: classical bounds, and cases where they vanish | `seeded_wi_col`, `seeded_wi_col_rom`, `extraction_col`; `seeded_col_zero`, `collision_terms_zero` |
| The figures | `numbersWitInd`, `numbersZeroKnow` |
| Forms of Theorems 5, 8 and 10 for the tower's verifiers | `nlZ`, `nlP`; `hideS`, `zkS`; `nlC`, `topSA` |

A second group of theorems tests the definitions.

| Test | Theorems |
|-|-|
| The hypotheses hold for small circuits at the sizes of the two proofs | `leaf_chain_instance`, `inverse_leaf_instance`; `top_chain_layout`, `top_chain_instance`, `format_instance` |
| The same, with every side condition met | `leaf_chain_closed`, `inverse_leaf_closed`; `top_chain_closed` |
| The same, together with challenges that pass the tests | `fed_coins_instance`, `wallet_premises`; `top_ok_instance`, `blocks_instance` |
| Parts of them hold for the abstract block proof: a toy program with passing challenges, and the last rounds under any universal key | `top_instance`, `top_fits_sep` |
| All hypotheses of `early_one_law` and `top_premises` hold for the last five messages of that program | `top_fits_instance` |
| At both shapes of the wallet proof, the hypotheses of the simulator's count hold beside those on the chain, with digests and seeds read from the hash | `leaf_sim_closed` |
| Draws stay divided when unused mask words are drawn too, and the small program has inputs that read them | `Cut.spare`, `spare_instance` |
| The prover of `upper_levels` goes on when opened points repeat | `upper_repeats` |
| The hypotheses hold for small protocols | `small_case_premises`, `small_case_cut`, `small_case_hides`; `exampleSeeded` |
| Lemma 12 applies to a search for one point | `exampleHidden` |
| Every function of a finite oracle is computed by an algorithm that reads all of it | `computes_all` |
| The hypothesis on salt trees holds for any protocol that opens few columns, once, and for the small wallet circuit under 50 trees, read through any 256-bit value of the statement, the key words and the roots | `example_treed`, `wallet_treed` |
| The hypothesis on extractors holds where every accepted output has a witness, for an extractor that picks one | `example_ks`, `example_ksq` |
| Broken variants lose the games, some under a hash chosen for the attack | `untested_leaks`, `unkeyed_leaks`, `unabsorbed_leaks`, `guessed_seed_leaks`, `whole_state_leaks`, `prf_term_cases`, `single_query_attacks`, `replay_accepted` |
| The protocols send every word of the view | `leaf_words_sent`; `top_words_sent`, `front_is`, `proverM_none` |
| Definitions agree with the page's | `wit_is`, `cof_is`, `star_Q`, `words464`, `inL_is_L`, `pin_indep_coded`, `early_tests`, `stdQry` |

Quantum adversaries have finite dimension and start in a pure state. In the general theorems the simulator runs any prover that depends on the statement and the programmed answer. For both proofs it is the patched prover on a table that is zero outside the masks, which makes them zero-knowledge when the hash is a random oracle that the relations do not call. Its cost is counted in oracle queries and not in running time. With seeded randomness the simulator is told which inputs repeat, and the block proof still needs its PRF. A prover that depends on the statement may pick a witness, so the general theorems alone do not give zero knowledge. In `zkS` the simulator is instead the prover on a second table, which meets the constraints but need not match the list.

The layout of hash inputs and the extractor are hypotheses. So are two finite checks of the block proof's format and circuit, `GoodT` and `cenB`, of which the second says that nothing else reads the pads. In Theorem 15 a wallet proof includes all its roots; a quantum extractor may shift the output's distribution by a distance that is added to the bound. The wallet proof's step 8 and the block proof's upper levels are arbitrary functions. The instances are small circuits in tables of the real sizes, and `SmallClient.good` and `SmallClient.census` prove the two checks for the block proof's, in all seven formats.

In the Lean, a *leaf* is a wallet proof and a *top* is a block proof. *Coins* are challenges, or the prover's randomness in "true coins". *Blocks* are the pieces of Lemma 1, and *pins* are the out-of-domain points. The names `c0`, `c2`, `A1`, `A2`, `D1` and `D2` stand for the block proof's e₀, e₂, α′, α″, ψ and χ.
