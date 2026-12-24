# Lean proofs for the stateless hash-based signer

This folder goes with [the page on the signer](../../../notes/signing/stateless-hash-signer.md). It defines the scheme for general widths, heights and chain parameters, proves the bounds on forgery, and applies Theorem A to the ledger's signer and Theorem B to our parameters. Start with [`Statements.lean`](StatelessSigner/Statements.lean), which gathers the results under the names below. The folder imports [`shared/recursive-ledger`](../../shared/recursive-ledger/), which holds the model of the ledger, the model of quantum attackers and the proofs of Lemmas 3 and 4.

| On the page | In Lean |
|-|-|
| Signatures verify | `correct` |
| Lemma 1, encodings | `encodings_injective` |
| Lemma 2, descent | `forgery_case_split` |
| Lemma 3, hidden sets | `qu_bound` |
| Lemma 4, cover | `cover_bound` |
| Theorem A, fixed functions | `forgery_bound_case`, from `forgery_sum_keys` in `AbstractForgeryBound.lean`; `forgery_bound_shape` in the page's form; `forgery_bound_quantum_form` for a quantum attacker; `forgery_bound_ledger` for the ledger's signer |
| Theorem B, random functions | `random_fn_bound`; `random_fn_bound_built` and `random_fn_bound_bits` at our parameters |
| The ledger's signer is this scheme | `ledger_key`, `ledger_sign`, `ledger_verify`, `ledger_game`; `ledger_same_set` matches its parameters, on words, with those of Theorem B, on bytes |
| Lemma 5, routing | `rows_verifier_sound`, `rows_verifier_full` |
| Lemma 6, quorums | `quorum_is_sound`, `quorum_is_complete` |
| Lemma 7, derived seeds | `derived_seeds_games`, `derived_seeds_rf_total` |
| The step from theft to forgery in Proposition 1 | `theft_join_runs` |
| Theorem C, compressing chains | `win_bound` |
| Lemma 8 | `hit_chance`, `hit_chance_std` |
| The figures in bits | `bits_classical`, `bits_quantum`, `decay_bits` and the names that begin with `num_` |

Running time does not appear in the model. Bounds for fixed functions add together the advantages of named reductions, and those reductions act on whole tables. The figures in bits for Theorems A and C are conditional on the games' values, which enter as hypotheses. By `local_events`, the events that the reductions test depend only on the key's parameter, the randomizers of the messages signed, and the parts of its table that signing computes for their digests and for the digest of the forgery. A quantum attacker's registers are finite, and its initial state is pure. The step from theft to forgery is proved for individual runs, up to a collision or a preimage of 0. In the terms of the page's Section 7, it assumes that honest parties' records of notes and runs are true, that an account's honest seats hold keys of the game, which sign only in recorded runs, and that every statement of the transaction comes with a witness.

## Witnesses and broken variants

The files in [`Witness/`](StatelessSigner/Witness/) show that the games are not weaker than they should be.

| File | Theorems | What they show |
|-|-|-|
| `RandomFunctionRuns.lean` | `sign_succeeds`, `corrupt_opens`, `verify_free`, `superposition` | In the game of Theorem B at our parameters, signing succeeds, a corruption opens the key, checking an answer of Sign is free, and a quantum query is made in superposition |
| | `tables_win`, `blind_falls` | A forger wins by reading all of the hash, or from one signature if every digest selects the same leaves |
| `FixedFunctionRuns.lean` | `replay_wins`, `thief_signs`, `ledger_falls` | In the game of Theorem A, a forger wins from one signature if the digest ignores the message, can sign after a corruption, and breaks the ledger's signer on a bad compression function |
| | `games_on_scheme` | The standard games in Theorem A are played on the scheme's own functions |
| | `theft_happens` | The premises of `theft_join_runs` hold together, in a small ledger with that compression function in the signer |
| `AssumptionGames.lean` | `tcr_lost`, `pre_guess`, `pre_lost`, `ud_lost`, `dspr_lost`, `itsr_lost`, `prf_lost`, `cr_lost` | Each standard game is lost against a suitable function (for SM-PRE, by an algorithm that guesses) |
| | `rules_refuse`, `itsr_rules_refuse`, `swap_renumbers` | The games' rules refuse repeated tweaks and excess queries, and the swap only renumbers counters |

The test `VectorRun.lean` runs the ledger's signer and verifier on BLAKE3 and prints a key and a signature for comparison with [the Rust signer](../../../code/signing/stateless-hash-signer/circuit/). To run it, use `python3 runs.py StatelessVector` from the Lean folder.

The sources say *chance* for probability.
