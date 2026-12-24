# Lean for feed-forward notes

The Lean files here machine-check the oracle lemma, the counting arguments and the algebra underlying [feed-forward notes](../../../notes/systems/feed-forward-notes.md). Since an attacker is modeled as a bounded-depth decision tree querying a uniformly random function, all the bounds concern classical queries.

Full proofs are given for Lemma 1(a) and (c), Lemmas 2, 3, 5 and 6, Theorem 1 and Proposition 3. Theorem 1 appears as `FeedForward.supply` and, like the page, assumes a bound on the failure of extraction, and candidate sets of bounded size that are fixed by the time their input is queried. Lean covers individual steps of Theorems 2, 5, 6 and 8, and the page gives the reasoning that connects them.

| File | Namespace | What it checks |
| --- | --- | --- |
| `QueryDatabase.lean` | `QueryDatabase` | Decision trees and databases. One layer of commitments and challenges (`capacity`, `commit_challenge_rom`), for [masked sums](../../../notes/commitments/masked-sum-balance.md) |
| `QueryTrace.lean` | `FeedForward` | Bounds on single queries add up along a run (`sm_lemma`, `tr_lemma`), in a model where queries happen (`one_query`) and a run's trace gives its database (`lg_tr`) |
| `Closures.lean` | `FeedForward.Rules` | Classes, pointers, closures and edges; Lemma 1(a) (`database_classical`), Lemma 1(c) (`early_bound`, `closure_frozen`) and the flip probabilities for Lemma 1(b) (`good_to_bad`, `bad_to_good`). Edges with one input have the density of their lucky answers (`density_lucky`), and a binary tree obeys the rules (`merkle`). All oracles share one type of answer, from which digests and challenges are read |
| `FeedForward.lean` | `FeedForward.Setting` | Lemma 2 (`feed_forward`) and its sum over a run (`coincidence_bound`) |
| `LedgerAccounting.lean` | `FeedForward` | Lemma 3 (`accounting`) and Theorem 1 (`supply`) |
| `Instances.lean` | `FeedForward` | Section B over a vector space (`linear`); the square term at P1 (`single_P1`, `batch_P1`), with settings of these sizes over GF(2^272) and over L^3, for any rules that list the candidates (`single_sizes`, `batch_sizes`); an extracted ledger without a coincidence, with a mint of 5 and a claim of 5 (`extracted_exists`), and one in which Share holds and a mint of 5 backs two claims of 5 (`share_wins`) |
| `LinkCounting.lean` | `LaneOpening` | Edge 3 of Theorem 5 (`edge_three`); a full lane passes every challenge (`lane_complete`), and a copy has few candidates (`cands_card`) |
| `Folding.lean` | `TableFolding` | A wrong entry rarely folds to a right one (`binary_fold_step`, `fold_step`, `fold_chain`), and a right one always does (`chain_complete`); bits select an entry of the table (`mle_bits`) |
| `LineDecoding.lean` | `LineDecoding` | Lemma 5 (`two_good`, `pair_unique`) and edges 6 and 7 of Theorem 5 for one slot (`alpha_round`, `strat_equal`), joined under the conclusion of Lemma 4 (`slot_assembly`) |
| `RejectBitAdversary.lean` | `SketchChecks` | A random linear form (`hyper`), Lemma 6 (`true_passes`, `freivalds`, `stream`) and Proposition 3 (`cheat_upper`, `cheat_tight`) |
| `Blinding.lean` | `SessionBlindness` | The bijection of Theorem 6 (`free_bij`), and, for a nonzero masking challenge and distinct opened positions, equal laws for two witnesses under fixed challenges (`blind_fixed`) and under adaptive ones, for wallets whose messages depend only on earlier challenges and are read from that view (`blind_adaptive`). The test with polynomial multipliers is an instance (`multipliers`), and two witnesses can differ (`two_witnesses`) |
| `QuotientStep.lean` | `TileQuotient` | Tiles and quotients exist (`tile_crt`, `quot_exists`), and the sum in step 4 expands as written (`a0_eq`); step 1 of Theorem 8(b) (`lin_form`, `qc_sample_sound`), which fails without the bound on the quotient's degree (`need_degree`) |
| `QuotientSoundness.lean` | `TileMembership` | Theorem 8(b) without the link, for the sum of the round errors (`qc_sound`) |
| `Games.lean` | all of these | Runs, wins and honest passes, listed below |

`Games.lean` establishes that the games can actually be played and won; otherwise the bounds would say nothing.

- **Queries.** Running an adaptive tree issues every one of its queries (`walk_run`), a single query returns a given answer with the exact probability (`guess`), and a candidate, once recorded, remains recorded while other inputs are queried (`Rec.later`).
- **Supply.** The bound of Theorem 1 is attained for one candidate and one query (`pad_attack`). Meet creates value: on a trace where it holds, 1 is issued and 5 exits (`meet_wins`). `supply_P1` is Theorem 1 for extracted ledgers, taken at P1 with the sizes of Section C.
- **Databases.** When a database records one path of a tree of depth 2, the closure of the challenge on the root holds both of its nodes (`merkle_closure`), a database for edges with one input is bad if and only if it contains a collision or a lucky answer (`bad_cases`), and solutions exist for one layer of commitments (`sol_holds`).
- **Honest provers.** They get through the checks underlying edges 3, 6 and 7 of Theorem 5 (`err_complete`, `check_complete`, `near_line`, `view_columns`).
- **Sketches.** A Lemma 6 adversary keeps playing after either verdict, and only its false claims count against it (`list_wins`). Such a claim passes precisely for keys orthogonal to the error (`false_passes`).
- **Blindness.** The view of Theorem 6 contains every free message (`view_injective`), and a two-round wallet satisfies the hypotheses of `blind_adaptive` (`blind_wallet`). In a toy over GF(7), with a wire that must be a bit, two different witnesses give every event of the view the same count (`bit_blind`).

In the sources, a *coin* is a verifier's challenge.
