# The recursive wallet: Lean

This folder proves the safety arguments of [the recursive wallet](../../../notes/wallets/stateful-light-wallet.md) in a symbolic model. Hashes are free terms, short fields are arbitrary functions, masks are malleable, and the KEM is correct, with a key that fixes its randomness. There are no probabilities.

The ledger facts L1–L5, the assumptions (Dev), (V) and (N), and the user's duties are hypotheses. So are the sender's rules Parent and Wipe and the test of Meet: the theorems say what follows when a host has obeyed them. Two things are modeled as machines, the list that Meet shows and the reader's needs and heights.

| On the page | Theorems | Files in `LightWallet/` |
|-|-|-|
| The fee note fixes its bundle (Lemma 9.1) | `build_eq`, `build_keys`, `fee_leaf` | `Build.lean` |
| Safe bundles are mined, and dead plans are not (Lemma 9.2) | `safe_mined`, `safe_row_honest`, `link_final`, `dead_sound`, `dead_trigger`, `lo_first` | `Credit.lean`, `Dead.lean`, `Sync.lean`, `SendList.lean` |
| Rec finds approved notes (Theorem 9.3(a) and (b)) | `find_own`, `find_chg`, `find_first`, `find_open`, `find_late`, `find_pay` | `Build.lean`, `Credit.lean` |
| Sync finds payments (steps 2 to 4 of FIND-0, and the end of a session) | `ruleP_good_label`, `sync_finds`, `compare_step`, `session_ends`, `session_finds`, `own_walk` | `Sync.lean` |
| Audit and Scan (FIND-2) | `audit_finds`, `audit_walk`, `scan_eq_rec` | `Sync.lean`, `Credit.lean` |
| Credits are true (Theorem 9.5(a), for rows of the chain) | `rec_leaf`, `rec_twin`, `spent_iff`, `sync_sub`, `rewind_true` | `Credit.lean`, `Sync.lean` |
| Paying once (parts of Theorem 9.7) | `one_effect`, `barred_unmined`, `list_all`, `once_all`, `once_listed`, `list_full`, `sweep_bars`, `sweep_doubted`, `once_wipe`, `once_doubted` | `Dead.lean`, `SendList.lean`, `Sync.lean` |

**Bundles.** The model has no tail, $\xi$, fee cap, transparent digest or ground, and only the last descriptor holds the last epoch. Masks take values of any size, so the device's tests of range and overlap have nothing to do.

**Finding.** The theorems here and below that credit a payment take its value to be positive and its number to be below the model's bound, $2^{16}$ on the page. `find_open` credits such a payment, whatever its number, once an opening of its channel is mined. `find_first` takes the opening from the same bundle, and `find_late` from another bundle of the payer's device that has number 0 on the channel, at any height and of any value. The channel's index is given, so the search over 1,024 values is outside the model.

**Safe and dead.** Assumption (N) enters in three places: `Link` puts the tested anchor on the chain, and two fields of `Led` say that a mined plan had a recorded anchor on the chain and was mined no earlier than its first epoch. These two fields are the first steps of cases (b) and (b′) in the proof of Lemma 9.2. What remains, and what `dead_sound` proves for those cases, is that two anchors of one chain are not off each other, and that a mined plan files a nullifier in one of the epoch trees that the gaps cover. In `Dead`, sharing an input counts as one of the ways to be barred. For a row, `safe_mined` needs a form of (V): the row is deep in a view that the chain extends, or it shows an own nullifier on a view where the account signs only well-formed bundles. `safe_row_honest` is the case without it, outside loans: only honest code holds vr, so a fee note that fits is that of a well-formed bundle, and no tag collides by accident.

**The reader.** The machine models one address, with its four labels all asked from the start, and one paying account that uses a label for one channel. Its hits are the rows of that payer, on true tables. By `sync_finds`, after any run with rewinds of any depth, every payment below the cursor has been credited. A reader that does nothing, with its cursor at 0, satisfies this. `Sess` therefore defines a session, which reads the hits of needs until none is left below a height $t$. `session_ends` proves that a session terminates, and `session_finds` that it credits every payment below $t$. `St.rewind` models the rewind of §7 for needs, heights and seen marks. `compare_step` and `rewind_true` assume what Compare finds, namely a height below which the old and new chains have identical blocks, and `rewind_true` further assumes that the rows from higher blocks are gone. The model omits the digest tree, the two stored tips, rounds with their quotas, and posts as restored state. By `audit_finds`, any set of fits that contains all openings and is closed under a pass of Audit contains every payment.

**Paying once.** `once_all` takes as hypotheses that named plans are barred and that the user names what the list shows. What it adds is that the answered list misses no plan. `sweep_bars` bars an unlisted lost plan that spends a note for which the rule Wipe holds. `sweep_doubted` takes the rule for a given set of notes, on the page those that Sync read, and adds that an input of a lost plan from below $W$ lies under the tested anchor. `once_doubted` is the last claim of ONCE-2 for one wipe: it derives from the user's first mark that every later try is doubted, and applies `once_wipe`. Its hypotheses (`AfterWipe`) include that the user stops if a lost try is listed, that later tries are new bundles, that each lost try has an input among the notes for which Wipe was tested, and the bound on its epoch that the page derives from $W$, the rules Epoch and H4, and (N). The theorems on dead plans and on paying once are about safety, and a host that never sends meets them. Waits are outside the model.

**Instances and broken rules.** `PlaysReal.lean` meets the hypotheses at the page's parameters (epochs of 4,096 blocks, a lag of 511, depth 100, $2^{16}$ numbers), on chains with one or two payments: `real_find`, `real_late`, `real_deep`, `real_rival`, `real_once`, `real_absent`, `real_trigger`, `real_wipe`, `real_sweep` and `real_session`. Each but the last states the hypotheses of a theorem on its chain, and then the conclusion. `real_session` states the ledger facts, the rule Parent, the blocks that two chains share and a session on each. The second session sees the payment in the block to which it moved, and the rows of the second chain credit it. `real_inv` states the reader's invariant on the first chain, at the start and after a session.

The chains of `real_rival`, `real_once`, `real_absent`, `real_trigger` and `real_wipe` do not hold the barred or lost plan, so these conclusions hold by inspection. Each of the five therefore also states a chain of three blocks that meets the same ledger facts and mines that plan. For `real_rival`, `real_absent` and `real_trigger`, `Link` fails on that chain, and for the other two the chain pays the debt twice. In `real_wipe` the one retry is marked, and nothing is named or listed. The main chain of `real_absent`, `real_trigger` and `real_wipe` has 12,801 blocks, `CL_led` states the ledger facts for it, `tL_env` the link of its anchor, and `real_gaps` the rule Wipe. Until there are epoch trees that show absence, the rule cannot be demanded of every large note under the anchor: in `real_unread` a stranger pays the account without a memo, so no row credits the note, and Wipe holds for the two notes the host swept but not for the stranger's. The chain of `real_deep` has 103 blocks, and its test relies on a row 100 blocks deep, under (V) (`deep_led`, `deep_env`). The others have at most four blocks, in the first epoch.

With epochs of two blocks, the file also refutes Lemma 9.2 for five weakened tests (`mut_place`, `mut_absent`, `mut_off`, `mut_loan`, `mut_other`), pays twice if doubt is not passed on (`mut_doubt`), and has a sender who opens two channels on one label, which obeys Parent (`label_reuse_passes`) and breaks the reader's invariant (`label_reuse_fails`). `PlaysFind.lean`, `PlaysOnce.lean` and the end of `SendList.lean` hold further chains, with epochs of two blocks, that meet the hypotheses or that strand a note or pay twice when a clause is removed.

Four statements fix parts of the model that the theorems above do not depend on: an entry's pad hashes its nonce (`mask_point`), an opening needs its number 0 (`copied_opening`), the reader has a step in which a seen hit falls and is mined again higher (`play_fork`), and an anchor does not cover a memo's openings: two valid chains that differ in one opening have the same anchor, and only one of them credits the payment (`anchor_blind`).

**Assumption (N).** `LiftLemma.lean`, `LiftQuorums.lean` and `LiftPlays.lean` hold the deterministic cores of §11, in the namespace `Lift`. The relation `Der` is a model of the design's steps that we wrote by hand, and `der_moves` shows that it lets the adversary split, join and lift a release.

| On the page | Theorems |
|-|-|
| Lemma 11.1 | `der_good`, `action_under_release` |
| Claim 11.2: the rule on bits that makes a group show the ground where the plan does | `shown_forced` |
| Proposition 11.3, without hiding | `derX_true`, `sound_steps_move` |
| Claim 11.4, after the swap to bound signatures | `bound_sig_anchor`, `bound_quorum_anchor`, with the instance `quorum_plays` |
| The planted key | `token_anchor`, with the instance `token_plays` |

The theorems for Lemma 11.1 assume that a count of signatures under a release has those signatures behind it (`NoCount`). Those that place an anchor on the chain assume that an anchor which lifts to one on the chain is on it too. The last two rows are for whole derivations, which do not stop at releases.

Privacy, probabilities, waits, balance and history (§8) are outside the model, as are split payments, second hosts and, in the wallet model, quorums.

## Names in the source

A *form* is a version, a *press* is an approval, a *build* is a well-formed bundle, and a *coin* is a random value. In the send list, a *file* is a plan's record and a *line* is a closed record. In tests of absence, a *file* is an epoch tree. `RuleP` and `RuleW` are the rules Parent and Wipe. `Depth` and `PremV` are the assumption (V), for one test and for the list.
