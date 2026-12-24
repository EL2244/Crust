# The recursive pruned ledger in Lean

This folder formalizes [The recursive pruned shielded ledger](../../../notes/systems/recursive-pruned-ledger.md) and parts of [its supplement](../../../notes/systems/recursive-pruned-ledger-privacy.md). It builds on [the base ledger's Lean](../hash-signature-ledger/), and replaces the modules of the same name there.

The integrity theorems hold for any hash function. Where a claim could fail by a break, the theorem computes a list of hash calls from the objects that it mentions, and holds unless that list contains a collision or a preimage of zero. Many are first proved for an injective hash and then transferred, since any hash agrees with an injective one on a clean list. An accepted proof is modeled by its derivation.

Start in `PrunedLedger/` with `RecursiveDesign.lean` (rows, anchors and lifts), `Caches.lean`, `Derivations.lean`, `AuthorityFiles.lean` (rosters and modes) and `DeviceClaims.lean`. The sources say *cell* for a group of actions, *form* for a version of a transaction, *place* for a seat, *press* for a run, *node* for a mix step and *file* for a mode.

The steps of a proof are in `Derivations.lean`, and `DerivedChains.lean` adds copies and the simulation trapdoor. They cover all four modes, and the either-order mode (Eo) has one linked token for each version, as on the page. The privacy games with a box of steps use a variant, `StepDerivations.lean`, in which Eo has tokens for each group. The two cannot be imported together.

## Integrity

| Result | Lean names | Scope |
|-|-|-|
| Lemma 8 (lifts) | `lift_lands_below`, `lift_exists_near` | In full. |
| Lemma 9 (roots) | `roots_free`, `copy_zero_free` | In full. |
| Lemma 10 (caches) | `caches_sound` | In full. |
| Theorem 8(a) | `supply_stamp_free`, `supply_derived_free`, `trapdoor_chain` | In full. The last removes copies and the trapdoor from the derivations of a chain, unless a step names a preimage of the trapdoor's constant. |
| Theorem 8(b), the lemmas | `supply_witnessed`, `sweep_read_fresh`, `supply_rows_fix`, `supply_ring_balance`, `supply_ring_overlap`, `supply_anchor_spends`, `supply_leaf_made`, `supply_spend_once` | |
| Theorem 8(b), the theorems | `supply_balance_rows`, `supply_nf_distinct`, `supply_nf_spend_only`, `supply_meet_shared_input`, `supply_covers_apart`, `supply_tags_distinct`, `supply_fresh_form`; joined with (a), `supply_chain` | Absence is a hypothesis for versions that are not mined, and in the remark on covering credited notes (`supply_cover_weak`). |
| Theorem 8(c) | `pruned_check_rows`, `pruned_step_rows`, `pruned_size_rows`, `supply_pruned_named` | N8 is an arbitrary test. The last theorem says that a chain is derived if the pruned validator accepts it under a test that includes the checks on stamps. It takes N6 as a hypothesis. |
| Lemma 11 (quorums) | `quorum_has_backers`, `quorum_eo`, `quorum_wide_range`, `quorum_eo_range`, `quorum_slot_invariant` | Cy is read as its signed slots. Part (c) is an invariant of slots, which `roots_free` gives for a taken $\mathrm{ok}$. |
| Theorem 9 (spend authority) | `authority_seats`, `authority_true_display`, `authority_one_tx`, `authority_press_to_run`, `authority_view_root`, `authority_one_time_keys` | The display is the request. That the witnesses hold no forgery is a hypothesis (`NoForg`), whose failure the forgery bound covers (`noForg_iff`). |
| Corollary 5 | `owners_spend_form`, `owners_safe_account`, `owners_derived_chain`, `owners_theft_bound`, `owners_seen_tx`, `owners_one_name`, `owners_enrol_place`, `owners_enrol_single`; with one-time keys, `owners_theft_bound_host`, `owners_seen_tx_host` and `owners_one_name_host` | Devices know all rows. Part (b) asks for safety and no forgery only where a listed note is spent, so the runs can be those for the listed accounts alone. Part (d) is joined with the MAC in `authority_game`. Signatures that convert to foreign keys are not covered. |
| The forgery bound | `device_forgery`, `device_forgery_ledger`; as one game with theft, `authority_game` and `theft_bound` | The terms are advantages of named reductions, each of which runs the attacker once. The keys and checks are the devices' (`pair_real`, `authority_game_log`). Signers are deterministic, a seed has only two children, and MACs are made directly under the first. The last theorem adds the probability of a break among the listed calls. |
| Theorem 10 (delivery) | `delivery_run_outputs`, `delivery_fingerprint`, `delivery_accept_scan`, `delivery_mint_listed`, `delivery_derived_chain` | Fields are single unbounded words, and all memo versions have one KEM. |
| Theorem 11(a), (c) | `spend_order_sound`, `spend_host_accepts`, `spend_other_signers`, `spend_sweep_sound`, `named_regroup`; steps of the proof, `spendable_first`, `spendable_seeds`, `spendable_place_form`, `spend_enrol_mono` | Seeded words are free (`spend_coins_distinct` gives hashed ones), and there is no MAC, size or cap. The signer of messages is correct on all keys and messages. Of tokens, only those of the plan at hand must verify (`Job.Answered`), since a signer that proves knowledge of its key can refuse. Part (c) assumes that no mint exceeds $M$. The program `der` builds each derivation (`named_stamp`, `named_size`). |
| Theorem 11(b) | `spendable_window`, `spendability_lift_named` | N2 is read as its two inequalities on $\ell$ and $h$. |
| Proposition 2 (co-payers) | `share_bound` | A run that signs for $\mathrm{id}$ is read, by rule 7, as one that funds all of $\mathrm{vb}$. |

In tables, $E$ is a power of 2 and every row has at least one slot. Epoch trees are those of the base ledger, and a cache uses the note's nullifier key itself as its key. The integrity theorems do not list the nullifiers that a cache sweeps under its key (`CStep.no_nf`), so they also have content where, as in the design, the key is a chaining value and a chosen key repeats other hashes. Mint identifiers are nonzero and distinct from input identifiers. To cover [the proof cycle's twins](../../recursion/proof-cycle-twins/), `DerivedChainResults.lean` restates four results for the variant steps.

## Privacy

These theorems assume ideal proofs and a lazily sampled random oracle. The hypotheses `Bounded`, `Counted` and `Asks` cap the numbers of distinct words, secret nodes and oracle points in each run, including those of honest code and of the box.

| Result | Lean names | Scope |
|-|-|-|
| Theorem 12(a) | `privacy_simulation`; with a box of steps, `privacy_step_box` | Leak and Sim are two named programs, and Leak draws each signing key. `privacy_leak_decodes` says which nodes Leak decodes in a move, and `privacy_counters_sim` that the counters are those of the simulated game. `privacy_recipes` holds for any code: Leak's messages are made of words in its table, words written in the code's terms, draws and hash answers. These include the signing keys and hidden amounts, so it does not limit what a move reveals, which has to be read from the program `moveL`. Proposition 3 of the supplement is not in Lean. |
| Theorem 12(b), (c) | `privacy_free_side`, `privacy_handles`, `privacy_handles_game`, `privacy_merge_game` | The first is (b), with no job, request or Steal, for new $z$, and the third is (b) in the game of (c). In (c) the age cap $C\cdot 2^{d'}$ stands for caches (`privacy_age_cached`), and a chain holds a release if a version has its $e$, pairs and change. |
| Indistinguishability with one linked token | `paired_game_eo`, in `linked-tokens/` | The proof box records statements rather than steps. |
| Theorem 13 (encrypted memos) | `enc_memo_kem`, `enc_memo_key`, `enc_memo_filler`, `enc_memo_alone`, `enc_memo_closed` | The game hops for the KEM and the masks, and the case of closed payees and fillers only, with no Scan, Tell or viewer, in which the memo's keys and $\xi$ are drawn independently. The memo code is that of Theorem 10 (`enc_memo_code`, `enc_memo_code_field`). |

Rosters are fixed, and there is no malicious member. Under Eo, the ledger games outside `linked-tokens/` have tokens for each group. Honest code can read its rows from the validators' table, with the largest $\nu$ (`privacy_table_rows`). The box runs the true checks on steps (`privacy_box_checks`), and its test on $\mathrm{ot}$ refuses no release (`privacy_entry_test`). Release does not test the slots. Outside Eo they pass the mode if the signers fit the row (`privacy_honest_evidence`).

## Instances

Attackers are classical and deterministic, and the reductions carry no running times.

| Instance | What it shows |
|-|-|
| `design_table`, `design_instance` | At $C=4$, $E=4096$, $L=511$, $K=16384$ and 16 slots, an account with any threshold up to 16 spends a mint at any later height below $2^{32}-1$. The hash is an injective function on the naturals. |
| `design_privacy`, `design_bounds` | Short plays at the same constants meet the hypotheses of Theorem 12(a) and (c). The second evaluates the bounds at $Q=2^{100}$ and $Z=2^{40}$. |
| `supply_example`, `supply_example_clean`, `supply_bound_needed`, `files_run`, `files_honest`, `delivery_share_runs`, `spendable_example`, `spend_host_example` | Toy chains and runs pass under an 89-bit hash, most of them on lists proved clean, and attacks are refused. |
| `spendable_refusing_signer`, `owners_shared_key` | On the toy chains, a signer of tokens that refuses some label meets the hypothesis of Theorem 11 on tokens, and a safe account that spends its note meets those of Corollary 5(b), although its key also signs for an unsafe account. |
| `authority_examples`, `forgery_broken_signer`, `forgery_guess` | Plays of the forgery games. Forgeable signers lose, a run for an account that was not enrolled counts as a theft, and one guess at a MAC meets the bound of `device_forgery` with equality. |
| `privacy_example`, `privacy_free_side_example`, `privacy_merge_game_example`, `paired_game_run`, `paired_game_eo_run`, `enc_memo_example`, `enc_memo_run` | Toy plays of the privacy games run to their end, or meet the counting hypotheses. |

The kernel checks all of these. One longer play of the merging game, in `MergeCreditToy.lean`, is evaluated by `#guard`.
