# Paying a debt once: Lean models

These models accompany [the page on paying a debt once](../../../notes/wallets/paying-once.md). Each subfolder extends the recursive ledger of `shared/recursive-ledger` with one change, and has its own tags and check numbers. `shared-accounts` also imports `signed-floor`.

The theorems about chains assume a valid chain with a witness for each proof, and no collision or preimage of 0 among a list of hash calls. Each subfolder has instances on a toy hash, which show that its hypotheses can be met, the condition on hash calls included. An instance states the hypotheses for its chain, or applies a theorem to it, or both. Where it only applies a theorem, its proof meets the hypotheses, and its statement is the conclusion on that chain. A *deletion* test switches off a numbered check, or drops a premise, and runs the attack that it prevents. The kernel checks both kinds. A run that is refused shows only that this attack fails, and the general statement is the theorem. A *schedule* changes parameters with the height, but not the depths of the trees, the length of an epoch, the lag or the cap on values.

The sources use some short names:

| In Lean | On the page |
| --- | --- |
| cell | group of four actions |
| V; S | the action statement; the statement that checks signatures |
| form | version of a transaction |
| press | approval on the device |
| gate | the device's approval check |
| lane; fee note | transparent pool; fee change |
| ground | the input from which a bundle's nonces descend |
| line; origin; look | the log of chained change, or an entry that pays; its start; an entry that only shows a log |
| founding; F | setup of a shared account; the setup payment |
| place | seat on a roster, or position in a group |
| bare bundle | bundle with no input |
| file; record | epoch tree; the word that commits to it |

## signed-floor

Two extra conditions in the action statement bind an approval to a chain prefix, given as a hidden root that the proof's anchor must extend. The binding covers the leaves of the original note tree.

- `floor_bind` and `Fam.Ok.floor_form`: every mined version of a plan with a floor, by any prover, lies on a chain with the prefix's leaves. The prefix must have odd length or end in a block whose root is not 0. The first two runs of `flr_runs` mine a payment inside or above a different last block when it does not.
- `floor_complete`: the conditions can be met at every anchor that extends the floor.
- `Fam.Ok.read_len`, `read_lt`, `read_at`, `read_blk`, `read_off` and `Fam.Ok.place`: what a host learns from the root and paths alone. `place` assumes the order of leaves in a block, which `lay_of` derives from the validator's chains.
- `floor_at` is an instance at the page's parameters, within one epoch. It states the condition on hash calls, a valid chain with witnesses and a mined payment that meets both conditions in each group, and then the conclusions of `floor_form`, `read_len` and `floor_complete`. In `fork_at` an approval is proved again on a fork below its floor, which passes on the unedited ledger or with either condition deleted. `read_dels` deletes the parts of the host's test.
- `CircuitOpCount.lean` is a program with no theorem. It runs in the interpreter when the file is compiled, and prints the statement's hash calls and gates. The calls number 290 without the floor and 355 with it. It leaves out the check that notes were not spent in earlier epochs.

## descent

A spent note whose nonce is the value of a listed call, under a tag other than that of mints, was made by a bundle in a lower block (`NoteDescent.maker`), and the nonce tells more about that bundle. This holds under any schedule of parameters, with mints.

- `desc_out`: if the nonce is that of an output and descends from a shielded note, the bundle shows the output, spent that note, and was signed by its account.
- `desc_fee`: if the nonce is a descriptor, it is the bundle's last one, and the note is the bundle's fee change, at any fee.
- `desc_lane`: if a version with no shielded input, mined or not, makes a note with the same nonce, then that version has a transparent input, and the bundle has the same one.
- `kid_on`: a chain that spends a note made by a plan has mined that plan, if the plan has no transparent input and its account signed no other transaction that makes a note with the same nonce. `kid_ver` applies it to a version at another fee, which has witnesses and is not itself mined, and `orphans` shows that it fails without either premise, or without the check that ties a nonce to an input.

## chained-change

Each payment spends and extends a log hidden under a change note. There is one log for each key.

- The dated dummy that starts a log runs once on a chain: `Ok.donce`, with `Ok.dlemma` and `Ok.dwords`. Only the account can use it or block it (`BOk.dauth`, `Ok.droad`, `COk.dlive`). `dummy_date` runs it twice without the test of its date.
- `Fam.Ok.pay`: among the mined bundles that follow the rule, the shielded outputs of a class number at most its debts. The class must be entered in one log that is started once, the user must respect the count shown, and the screen must reach back far enough. An entry that describes an output of the class, and has the date of its approval, must be an entry of the class. The class holds no void output and none to the account's change addresses. The parts are `payX`, which counts entries, `payN`, which goes from entries to outputs, and `KLog.fit`. Public payouts are counted by the entries shown for them. The fee change goes to the account (`LRun.fee`).
- `oneX` and `oneD`: where every start spends the log's dated dummy, a log is started once if all its starts have the same date, which holds if its key binds the date and every approval tests this.
- `lineX`, `shownX`, `trueL` and `chanX`: if the key's log is started once, the mined steps on it form one walk, each displayed the newest true entries before it, and payments are numbered in turn. `deadX`: two approvals on one change note are not both mined.
- `heldX`, `Lead.pass` and `carry`: a log that is started once stays under one unspent change note, if the key of its dummy differs from those for the root key and for other logs, and no bundle outside the logs is mined after its start, and outside strict mode plain requests on it pass the rule. `reachX`: a reader that follows change notes from the account's root key meets every bundle on the logs.
- In strict mode every approval also shows the account's common log, so `payX` applies to a class whatever address it pays (`KRun.strict`).
- `DummyByteSlot.bytesQuad`, `DummyByteSlot.witBytes`, `kC_tg` and `payBytes` restate the dummy and the bound at the level of bytes.
- `pay_K` is an instance with two debts, three approvals and two mined payments. `twice`, `misfiled_runs` and `premises` pay more than the debts when a check or a premise is deleted. `del_keyed` tests a mined chain against the true logs (`Sk.fine`): what was shown, how entries are numbered and dated, and whether each output has its entry. None of its attacks breaks this test with all checks in place, and each does when its own check is deleted. The exception is check 176, that an opened root is among the plan's roots, whose deletion gains nothing in the run tried. `del_live` loses a log, or starts one unseen, when a check that keeps logs alive is deleted, and `del_dials` has further runs for those checks and for strict mode.

Each message signed under the account is assumed to be an approval that follows the rule, or an approval of a whole bundle with no output in the form of the log's change note. Bundles of the second kind are not counted. `BOk.own` shows that every bundle that spends the account's notes is of one kind or the other, and `logged_quorum` gives the assumption for a threshold account with fewer lax seats than its threshold. Keys, the form of change notes and the rules are fixed for the account's life. Replay of logs, plans funded by transparent inputs, other accounts, field widths and circuits are outside the model.

## shared-accounts

A shared account is set up by one payment that all members sign.

- `policy` and `Safe.spend`: whatever the hosts do, an address that a device shows belongs to the policy compared, and its notes move only with that policy's approval. `spend_honest`: with fewer corrupt seats than the threshold, an honest member approved the spend. `policy` takes the comparison among the members as a hypothesis. In `extra_seats` the host adds seats and the word still matches, and `gate_join` says that the screen shows the threshold and the number of seats.
- `ready_show`: once one host has seen the nullifier on a true view, every honest member signed the setup payment and finds the roster in it. It assumes that both devices have one account in mind, and `ready_word` gets that from the word kept for the account's name. `found_end` draws the same conclusion from a different test, where the payer's honest host checks that the root shown together with the address is a prefix of the root on which it proves.
- `Safe.restore`: members who find the roster and reach the threshold can sign for the account. `open_seal` reads an honest roster back unless the pad of an earlier seat also opens, `heads_see` finds the payment by a scan of short hints, and `found_keeps` says that its outputs return to the account if the check of memos reads them correctly (`KeepsBy`). `host_issue` and `Safe.slots` treat addresses issued from several hosts, with the payer's test.
- `floor_join`: even if no host is honest, every honest member signed the setup payment in a block lower than the payer's, thanks to a test that the payer's device runs on the root a member's device showed. `flrJ_of` shows that the conditions of `signed-floor` imply its hypothesis, and `fp_link` that one fingerprint determines both address and root.
- `gate_world`, `gate_sigs`, `gate_tags`, `gate_spend`, `ready_gate`, `gate_ready`, `gate_dated` and `gate_end` relate these results to what the device releases. For the requests that it passes on to the underlying device, they assume that shielded signatures come only from approvals and tags only for single-key accounts (`Safe.Law`). `Safe.one_law` proves this of the device in `shared/recursive-ledger`. `word_named`: if the test of the kept word is added to the device's checks and names do not collide in the account's label, every reply under a name, for a roster the device joined under that test, stands on that word.
- `plants` and `dominates` treat the page's second look-ahead, in which a payee also asks ahead from the least unseen number of a channel. The model keeps only the numbers. This reader misses no entry of a sender who follows the numbering rule (`plants`), and finds all that the original reader finds (`dominates`). `fault` has the planted entries that hide a payment from the original reader. A number that was posted before counts as seen, through the list of repeated tags.
- `split_quorums` says when two quorums can have no honest member in common.
- The instances are named `inst_…` and the deletion tests `del_…`. They have three seats.

We assume that every signature is under a corrupt key or has left a device, that every valid tag was issued, and that no other seed leads to an honest member's key. The check of the memos on the setup payment's outputs is a parameter, instantiated by a toy in the instances. The model leaves out hiding, paying once, circuits and bytes.

## txid-note-tree

Notes hang in the tree of transaction ids, and anyone can prove an epoch tree correct. `BlockLayout.lean` has the layout of the page.

- `path_any`, with `pathB_sound`: a word that passes a path is a leaf of a mined bundle or mint, if it is the value of a call under a tag other than *block* and *wtxid*. `liveT` shows that paths exist, for bundles of at most 4,096 actions at the page's depths.
- `OkT.shadow`, `OkT.ledger` and `OkT.noRoadblock`: a chain on this tree has a shadow on the original tree. Hence value is conserved, no note is spent twice, nonces are unique, and a pending payment is blocked only by a common input, shielded or transparent, or at a word of one of its virtual actions. The same three also allow a sparse tree of blocks, in which two empty children have the parent 0 (`pathS_sound`).
- `linkT` and `ledgerT` derive the same from a validator's verdicts at fixed parameters, and `linkF` under a schedule. Transparent inputs and mint ids must be used once, virtual actions must make no leaf, and the cap on leaves per block stays.
- `TxidNoteTree.mem_bind` and `mem_txid`: a member fixes the txid, the fee change, the word that packs epoch and fee, and, among bundles whose pairs have no word equal to 0, the pairs. `head_bind`: for parsed blocks below the cap on stamps, the header fixes the bodies under each stamp, the mints and the stamp digests. The anchor beside each body is not in its conclusion.
- `record_runB` and `recordT`, with `rec_exact`: for a closed epoch, a proved tree equals the tree computed by a sorting validator. No filed word may be all ones, and counts are reduced modulo a number that is at least $2^{39}$ under the page's parameters. `recordT` states this for the history check that the design itself uses, and `claim_sound` builds the claim from facts that merge. `rec_live`, `covB_live`, `open_live` and `up_live` are steps by which the correct tree passes, each proved separately, and `here_live` joins reads of that tree that pass one by one.
- `path_at` and `ledger_at` are instances at the page's depths, within one epoch. `ledger_at` states every hypothesis of `ledgerT` for its chain, and then the conclusion. `del_birth` spends a note twice when the birth epoch is not read from the path, and `RuleTraces.lean` deletes the tags and the rules for epoch trees.
- `noRoadblockT_instance` meets the hypotheses of `OkT.noRoadblock` with a bundle that is not on the chain, once for each kind of input, and `noRoadblockT_slot` with one that has a virtual action. In `virtualT_blocked` and `virtualT_refused` a bundle is blocked at a word of its virtual action with no common input. All four are on a toy hash.

Games, privacy and circuits are outside the model.

## input-free-bundles

In this variant a bundle with no input shows one extra pair, derived from the key of its last group. The modules under `LedgerRules` replace those of the same name in the shared ledger.

- `Safe.ledger`: value is conserved, no note is spent twice, nonces are unique and a txid is mined once.
- `Safe.block`: with no virtual actions, a bundle's words can be blocked only by a common input, by its transparent input, or by a bundle that the same account signed.
- `Safe.shape`: a bundle shows the extra pair exactly when it has no transparent input and its fee and payout sum to at most 0, with or without shielded inputs. `class_of`: every bundle with no input is in that class.
- `good_G` is an instance on a toy hash, and `vok_G` states the action statement for two of its groups, one that spends a note and one that shows only the extra pair. If the new checks are deleted, `bare_dels` has a txid mined twice and `del_used` has a note spent twice.
- `NoRoadblockInstance.lean`, on the same hash, meets the hypotheses of `COk.noRoadblock` with bundles that are not on the chain, one for each case of its conclusion, and those of `Fam.Ok.noRoadblock` under a schedule with a mint. In `road_virtual` a word of a virtual action is already on the chain, with no common input.

Liveness, games and privacy are outside this variant.
