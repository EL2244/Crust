# Lean proofs for folded Reed–Solomon towers

This folder proves Lemmas 1 to 5 and Theorem 1 of [Folded Reed–Solomon proofs are sound when close tables lie on few lines](../../../notes/short-proofs/folded-tower-openings.md). It models a folded tower as an interactive protocol, and proves round-by-round knowledge soundness and completeness for any depth and any mix of the three ways.

The theorems are collected in [`TowerOpeningStatements.lean`](TowerOpeningStatements.lean), and proved in `FoldTower/`. The main definitions are in [`TowerDefinitions.lean`](FoldTower/TowerDefinitions.lean) and [`TowerProtocol.lean`](FoldTower/TowerProtocol.lean), where `Level.OK` and `Tower.OK` collect the hypotheses of Theorem 1. The sources write `r + 1` for $R$, *coin* for a challenge, *label* for a round's error, *ground* for its value after grinding, *leaf* for a wallet proof and *top* for the block proof.

| On the page | In Lean | Hypotheses and scope |
| --- | --- | --- |
| Lemma 1 | `fold_fit_card` | In full |
| Lemma 2 | `fold_budget` | Inside any claim protocol, with one bound on $D+\lambda c$ for all the folds |
| Theorem 1 | `tower_rbr_sound` | Given a claim protocol that is sound for tables, and whose first fold uses the slopes sent in step 1. It asserts that a list $\Lambda$ exists, depending only on step 1, with at most $\mathcal{L}$ members |
| Honest tables pass | `tower_rbr_complete` | Given `Tower.Fits` and a claim protocol that they pass. The prover commits to the columns of the table |
| Lemma 3 | `samples_line_folds`, `lined_by_values_uniform`, `lined_by_values_coded` | For distributions with rational probabilities. The last two give $\kappa$ for uniform and coded samples |
| Lemma 4 | `unique_decoding_line`, `unique_decoding_lined` | In full |
| Lemma 5 | `johnson_count`, `johnson_count_floor`, `lists` | In full. `johnson_count_closed` shows that the closed form is a certificate |
| Masks | `mask_fold`, `mask_merge` | The fold of equal rows, and the merging of the residuals. Pads are not otherwise modeled |
| Last levels | `last_level`, `last_level_dual`, `last_level_direct`, `last_level_any` | The first three are given the first-round bound of the polynomial-multiplier test, for one entry per cell. The last takes any compiled proof that is knowledge sound, and makes it the end of a tower. Completeness of the replacement is a hypothesis, and there is no concrete instance |
| Wallet proofs | `leaf_levels_hold` | The arithmetic of their three rounds. The protocol with these numbers, given an inner protocol that is sound for fixed tables, is `leaf_built` in [`trusting-proximity-bound`](../../systems/trusting-proximity-bound) |
| The running example | `example_level` | Its bad challenges per fold, and its bits at the points |

## The model

The claim protocol of level 0 is a hypothesis. Later levels, the maps that hand a row down and the rules for merging are fixed in advance, extended weights read no message after the claim protocol, and one field $B$ serves all levels. Running time is not modeled: the extractor uses any map that meets the specification of unique decoding, and the inverse of each hand-down map.

A challenge is a uniform element of a finite type, which must be nonempty for a statement to have content. With $\tau=0$, the samples are still a round, with error 0.

## The tower design's numbers

The parameters of the 31 levels are given as data, in [`ParameterRows.lean`](FoldTower/ParameterRows.lean). They are the rows of [`levels.tsv`](../../../code/short-proofs/folded-tower-openings/levels.tsv), with the choices of $a$, $j$ and $D$ in Appendix A of the page. [A program](../../../code/systems/proof-tower-machine-checks/rounds.out), not Lean, compares them with the circuit file. `tower_levels_hold` checks their arithmetic, and the theorems that follow it check other figures of Sections 1 and 6, such as the levels under Lemma 5 alone (`levels_by_count`), the tuned history proof (`history_tuned`) and level 0 of Pool and Seal (`merge_sizes`). `row_ok` and `row_bits` show that a level with these numbers, suitable points and samples, and a unique decoder meets the hypotheses of Theorem 1 and reaches the listed bits.

`chains_closed` shows that the hypotheses can be met at full size. It constructs towers with the numbers of nine chains (the batch, the seven formats of the block proof and the history proof), and one more that mixes two ways. Each has a base field of $2^{32}$ elements, plain sumcheck as its claim protocol, and independent uniform points. As an interactive protocol, without grinding, each has a total error of at most $2^{-100}$.

## Oracle proofs and hashing

`tower_rbr_oracle` restates Theorem 1 for a verifier that queries columns only at the points. A first message may set their positions and the way they are parsed, as with the cosets and reading rules of Section 5, but the parsing cannot vary with the point. `tower_rbr_erasures` handles the verifier that rejects erased columns, and `tower_rbr_oracle_complete` states completeness. Both sound forms keep the list $\Lambda$: after the first step, at most $\mathcal{L}$ candidates are left for the extracted table.

`tower_rbr_hashed` checks that the bad sets compose with the bound for hashing that Section 5 quotes. Take a random oracle with $M$ possible digests, and a tower whose rounds each have error at most $\epsilon$ after grinding. An attacker that makes $Q$ classical queries, among them those that check its challenges and openings, opens a transcript from which extraction of a member of $\Lambda$ fails with probability at most $Q\epsilon+3Q^2/(2M)$. The hash format is abstract, with one Merkle root per round, and its properties are hypotheses of the theorem. The verifier is the one that does not reject erasures.

[`LiveFormat.lean`](LiveFormat.lean) shows that these statements have content. For each of the nine chains, `hashed_closed` gives a tower with the samples, points and merging weights of `chains_closed`, in which every set of challenges is nonempty, reading rules that can store every word, and a format with 256-bit digests that parses every message and has $\epsilon=2^{-132}$ after 22 bits of grinding. The format is built for the proof, and is not the one that the design uses. With these numbers the bound is below 1/2 at $Q=2^{127}$ and above 1 at $Q=2^{128}$ (`hashed_numbers`). `block_closed` meets all hypotheses of `tower_rbr_sound` and `tower_rbr_complete` at the first format of the block proof, with an honest commitment to every table in format and the claim that it hands down. A verifier that accepts everything fails both definitions of knowledge (`accept_all_fails`).
