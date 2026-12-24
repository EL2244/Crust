# The pruned ledger in Lean

This folder formalizes [A pruned shielded ledger from hashes, signatures and proofs](../../../notes/systems/hash-signature-ledger.md) and parts of [its supplement](../../../notes/systems/hash-signature-ledger-games.md). Words are natural numbers. There is one set of parameters, which meet the inequalities of Section 3, and one deterministic signature scheme, which the games, liveness and privacy take to be correct. Chains start empty. Of the transparent pool, the theorems use only that no input identifier recurs.

The integrity theorems hold for any hash function. Each computes a list of hash calls from the objects that it mentions, and says that either its claim holds or that list contains a collision or a preimage of zero. An accepted proof is modeled by its witness.

Start with `PrunedLedger/BaseDesign.lean`, which defines the ledger. `Ledger/Claims.lean` states the claims, and `Ledger/Statements.lean` proves each on its list of calls. The sources say *cell* for a group of actions, *form* for a version of a transaction, *file* for the list under an epoch tree and *coin* for a seeded word.

## Integrity, pruning and liveness

| Result | Lean names |
|-|-|
| Lemma 1 (paths) | `path_climb_sound_form`, `path_climb_complete` |
| Lemma 2 (openings) | `opening_commit_inj`, `opening_nullifier_inj`, `opening_desc_inj`, `opening_effect_inj` |
| Lemmas 3 and 4 (ring, sharing) | `ring_balance_clean`, `sharing_desc` |
| Lemmas 5 and 6 (birth and absence, window) | `birth_absence_form`, `birth_absence_tri`, `spend_window_case` |
| Theorem 1 (supply integrity) and the remark after it | `supply_upto`, `credited_covered_upto` |
| Theorem 2 (no Faerie Gold, burning or preemption) | `distinct_nullifiers_upto`, `nullifier_needs_spend_upto`, `no_preemption_upto` |
| Theorem 3 (approval equals effects) | `approval_needs_owner_upto`, `approval_truth_obeys_upto`, `approval_runs_disjoint_upto`, `approval_uncovered_net_upto`, `approval_tx_binding_upto` |
| Corollaries 1 and 2 | `owner_decides_form`, `foreign_theft_bound_form` |
| Theorem 4 (pruning), and the sets and anchors that an undo needs | `pruning_check`, `pruning_step`, `pruning_size`, `undo` |
| Theorem 5 (liveness) | `spendable_keys_upto`, `spendable_plan_device`, `spendable_plan_upto`, `spendable_next_block_upto`, `spendable_place`, `spendable_heights`, `spendable_sweep_upto`, `spendable_age_memo`; the limit on age, `spend_window` and `spend_age` |
| The games and the forgery bound of Section 4 | `game_win_forgery`, `forgery_chance`, `witness_forgery_chance`; combined, for one named uncorrupted account and a win without a break, in `game_win_chance` |
| The supplement's Corollary 4 (visible failures) | `events_notes`, `events_nullifier`, `events_form`, `events_owner`, `events_runs` |
| Appendix A (the breaks listed for each claim suffice) | `row_balance`, `row_earlier_birth`, `row_supply`, `row_no_preemption`, `row_approval_owner`, `row_sweep_accepted`, `row_owner_shown` and the other `row_` theorems |

`Ledger/WeakerPremiseClaims.lean` has three kinds of variant. Those like `supply_lift` let each group be proved at its own anchor, those like `supply_mint` add notes minted in the clear, and those like `approval_owner_weak` prove Theorem 3 without rules V1, V4, V7 and V8. The modules for the rows of Appendix A repeat names, so import them one at a time.

## Privacy

These theorems take proofs as ideal. The first three rows use a lazily sampled random oracle.

| Result | Lean names | Scope |
|-|-|-|
| Theorem 6 | `simulation_game`, `leak_sim_split` | The variant described in Section 9 |
| Proposition 1 and Lemma 7 | `leak_table_shown` to `leak_table_uniform`, `leak_table_rep_rest`, `leak_table_log_state` | For some state of Leak that fits what the adversary saw, when a plan's $z$ recurs with equal numbers only in exact replays |
| Corollary 3 | `paired_game` | The bound, for the real games |
| Theorem 7 | `fixed_hash_full` | A variant, for a fixed hash, fresh randomness and early openings, in the game of Corollary 3, which has no Corrupt, job or Steal (`Past.Admitted`). It assumes bounds on the PRF and preimage advantages of explicit reductions, and numbers accounts and fresh words up to $Z$ |

Adversaries are deterministic and classical, and reductions have no running times. The loops that open nodes start a counter at the length of their table, and a larger one changes nothing (`settle_counter`).

The counts $Q$ and $Z$ are read off the simulated game. Two corollaries bound them by the written size of a play. They do not reach the figures given on the pages at $Z=2^{40}$, because they count terms as trees, and steps rather than distinct words and nodes, with one step per account and one per leaf or nullifier of the chain that a move compares with a note, however often it has been compared before.

- In `indist_bound_short`, $Z$ is twice the number of steps of honest code times the size of its largest term, which for a release includes the anchor over the whole chain. Neither factor grows with the adversary's queries, in which the bound is linear. With 256-bit words and $2^{128}$ queries, the bound is below $2^{-85}$ for a toy play (`many_queries`), and below $2^{-80}$ for $2^{40}$ accounts and no moves (`many_accounts`). Moves on terms of size $2^{11}$ raise the second figure to about $2^{-72}$.
- In `fixed_hash_short`, both counts are quadratic in all the steps, queries included. Hence, for 256-bit words and terms of size $2^{11}$, the bound reaches 1 before $2^{59}$ steps. A seed or a fresh word also grows in size with its number, so $U$ accounts make $Z$ at least $192U^3$. This puts the bound at 1 or more for $2^{49}$ accounts (`short_accounts`), and above 1/2 for $2^{40}$ accounts at $\epsilon=2^{-129}$.

## Instances

All of these are proved. Those at toy sizes use one mixing function as the hash.

| What | Lean names | Sizes |
|-|-|-|
| The hypotheses of Theorems 1 to 5 hold together on a clean list | `design_sizes` | The page's constants and a 256-bit hash; a deposit and a payment in the first epoch |
| The same hypotheses hold for a note made in the first block and spent at any age up to the cap | `old_note`, `old_note_design` | Any constants, on a chain that fits the trees, and the page's at an age of 4,096 epochs, with an injective function as the hash |
| Reads, co-payers, forks, lifts, mints and the age cap on clean lists | `nonvacuous`, `PremiseInstances/CleanListInstances.lean`, `PremiseInstances/WeakerPremiseInstances.lean` | Toy |
| A legal output of the games with no forgery and no win; a ring under a hash that is 0 on the tags that the first row of Appendix A omits, those of keys and seeded words apart | `GameTableInstance.legal`, `nowin`, `row_one` | Toy |
| Part (c), (d) or (f) of Theorem 1 fails without V4(b), the bound on values, V7, V8, the lower bound on $e$ in N2, N4 or N6 | `needs_v4b` to `needs_n6` | Toy |
| The rules of the forgery games, a signer that leaks its key and is always forged, and a win of the joined game | `request_rule`, `corrupt_rule`, `win_rule`, `leaky_loses`, `joined_win` | Any; the last is a toy |
| What the moves show, an adversary's own payment, and eight plays that win once the rule that stops the paired game is dropped | `moves_show`, `stranger_pays`, `rule_needed` | Toy |
| A state that meets the hypotheses of the leak table, after a released deposit and a job of a payment from it | `log_met`, `handles` | The page's constants, with the mixing function |
| The counts of Theorems 6 and 7 and Corollary 3 | `leak_sim_example`, `short_example`, `many_queries`, `many_accounts` | Toy; the last has any number of accounts and no moves |

The PRF and preimage bounds of Theorem 7 have no instance.
