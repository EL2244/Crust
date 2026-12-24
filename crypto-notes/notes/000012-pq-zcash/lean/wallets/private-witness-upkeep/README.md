# Private witness upkeep in Lean

These files prove parts of [Three barriers to private witness upkeep, and a private path refresh](../../../notes/wallets/private-witness-upkeep.md), whose result numbers are used below. All probability spaces are finite. The files are in `WitnessUpkeep/`, and each section below has its own namespace under `WitnessUpkeep`. They import Mathlib and the file `SharedTools.lean` of [signing/seed-device-proofs](../../signing/seed-device-proofs).

## Lower bounds on state and downloads

Names are in `WitnessUpkeep.RetainedStateBound`.

- **Theorem 5** (`ArchiveBarrier.lean`). `Worlds.card_divergence_bound` and `Worlds.card_counting_bound` bound the retained state when an unspent note is rarely rejected, a replay is almost always rejected, and the public transcripts of the two worlds are statistically close. `Worlds.card_divergence_bound_exact` is the case of perfect privacy and no replays. The model has one label and one distribution of wallets, the wallet's secret is independent of earlier slots, and the state and rejection maps are deterministic.
- **Its instances** (`Instances.lean`). `prefix_worlds` is the page's ledger that keeps the set of prefixes of uniform nullifiers, for any number of slots and any lengths. `marked_worlds` is a ledger without privacy that keeps one bit for any number of slots, and `privacy_needed` concludes that the bound fails without the hypothesis on privacy.
- **Theorem 8(c)** (`FilterLowerBound.lean`). The notes are independent given public side information, each with its own distribution, and the test may read the index and may be randomized. `Indexed.kl` bounds the number of values of the download by the divergence, `Indexed.exact` is the case γ = 0, and `Indexed.bits108` is the page's 108 bits per note. `whole`, which downloads every note, meets the hypotheses and attains the bound, for uniform notes and ε the inverse of their number. `independence_needed` shows that one bit is enough for any number of notes that are all equal.
- **The information step of both** (`SequentialFilter.lean`). `Seq.kl`, `Seq.counting` and `Seq.exact` are the membership-filter bound for messages drawn in sequence and a randomized test.

## Path refresh

Names are in `WitnessUpkeep.SkylineRefresh`, in `SkylineLift.lean`, `PathLiftAbsence.lean` and `LiftCollision.lean`. As on the page, ρ is even. The *window* of level l is its nodes from the page's index a_l on, and to *lift* a path is to refresh it. The node hash is any function. A `Clash` is a collision between the recomputed and the true inputs of a node of the tree whose children lie in a window, so it can be computed from the list received and the true list.

- **Theorem 10(a) and (b).** `cut_last` and `cut` show that the skyline's nodes are complete and partition the existing blocks, `size_le` that there are at most ρ + (ρ/2)k of them up to time ρ·2^k, and `recomp_complete` that they determine every node in a window. `honest_accepts` is the case of the root. `val_stable` says that complete nodes never change.
- **Theorem 10(c).** `lift_absence` shows that after an absence of at most (ρ−1)(α+1)/2 blocks, each sibling of a path held at age α was either complete already or lies in its level's window.
- **Theorem 10(d).** If the recomputed root equals the true one, every node in a window has its true value (`recomp_sound`) and the list is the true one (`list_sound`), or there is a clash. The true list passes the comparison (`honest_accepts`) and gives no clash (`honest_no_clash`).
- **Both together.** `lift_or_clash` concludes that after such an absence and an accepted list, the refreshed path is the true one or there is a clash. `sib_path` shows that the nodes it speaks of are the siblings on the path.
- **Theorem 10(e) and (f), and Proposition 11.** `first_path`, `first_path_fails`, `table_refresh` and `last_leaf` are their inequalities on node indices.
- **Instances.** `picture` is the page's skyline for 22 blocks, `size_attained` its 4,352 nodes at T = 2^24 and ρ = 512, and `absence_tight` shows that at age 1 one more block of absence loses a sibling.

## The fold lookup

Names are in `WitnessUpkeep.PaddedFoldLookup`, in `FoldLookup.lean` and `FoldView.lean`. The field is any finite field of characteristic 2, such as the page's field of 2^192 elements (`field192`). The witness is taken as fixed before the challenges, which is the job of the page's ideal commit-and-prove system.

- **Theorem 12(a) and (b).** `complete` gives completeness, and `sound` the error (m+1)/|F| against an adaptive prover. `round_beta` and `round_r` give the error of each round, and `round_r_tight` shows that the latter is attained.
- **Theorem 12(c).** `view_sim` shows that against any adaptive verifier the view (the messages, the last entry and the system's verdict) has the same distribution as the output of `sim`, which reads only the table. It uses `hides`, which says that the messages are uniform.
- **The side conditions are needed.** `honest_iff` shows why the prover checks the table, and `slope_leaks` that a slope can give away the index if its pad is missing or shared by two inputs. `reuse_leaks` shows the same for two runs on one pad with different challenges β, which is why pads are used once. A false value passes without the public claim (`public_needed`), with a wrong sum of the products z_i p_i (`sigma_needed`), or with an index that is not Boolean (`boolean_attack`).
