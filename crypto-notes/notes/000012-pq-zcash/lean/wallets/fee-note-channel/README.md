# Lean for the fee note as a channel

These files model the protocol of [the fee note as a channel](../../../notes/wallets/fee-note-channel.md) on the recursive design's ledger: its keys, its memo bytes, the device's check, Send, and readers on whole blocks, on lists and on heads. They build on [shared/recursive-ledger](../../shared/recursive-ledger).

The files use their own names for some things.

| In Lean | On the page |
|-|-|
| baton | channel note |
| press | approval |
| thin, fat | short, long |
| cell, place | group, position |
| file | epoch tree |
| advice | saved state |
| memo version | memo format |
| `got`, or Cr in comments | the credit set |

## What is proved

Most of the theorems are in the namespace `LedgerRules.ChainCircuits.FeePay`. A name that also occurs in `own-tag` means the theorem of `FeeChannel/`, except in the section on that folder.

| On the page | Theorems |
|-|-|
| Lemma 2 | `Fam.Ok.baton` gives the lower bundle, the account's signature on it and what any approval of that message saw. H1 says that there is such an approval |
| Lemma 3 | `down`, and `downV` beside other memo formats. `K_binds`: the key K fixes *ovk* |
| Theorem 1(a), (b) | `received`, `sent`. On bytes: `finalS`, under H1 as the page states it |
| Theorem 1(c) | `walk_append`, `got_sound`, `got_output`, `one_reading`, `found_twin`, on a chain with witnesses and, for `got_output`, with no virtual action. On bytes: `whole_owned`, the last sentence, for a wallet whose notes are all listed under one policy (`held_ok`) |
| Theorem 2 | `found_sound`. On bytes: `bytes_firm`, `bytes_heads`, which cover a short lead only if no lower approval paid that channel from inputs that are not held. `MineH.honest` is the last sentence, given that every bundle approved for the account and mined up to that height has a transparent input or a held one |
| Theorem 3 | `day_ends`, and `day_phi` for the set Φ. `session_ends` is one pass with any choice of what is asked where, as long as receipts are followed to the end of the tip's window and each other fact is looked up in the epoch trees up to the new tree cursor or a fixed height limit for that fact, whichever is lower. `topH` joins it to Theorem 1 |
| Other readers | `exactV`: in one honest session, the incoming viewing key alone finds the credit set, with windows of one block and a birthday below every credit, unless a stored list differs from the true one under the same digest, and `topV` joins it to Theorem 1. `key_mode_ends`: key mode, on valid branches only |
| Proposition 4, with a shielded input | (a) `evid_some`, `strict_rest`. (b) `send_answers`, `build_press`. (c) `bytes_pay`, `baton_signed`, `whole_owned` |
| Lemma 5(a), first half | `bytes_once`, with no virtual action |
| The memo's bytes and C1–C6 | `parse_putF`, `runs_strict` |
| Masks and ciphertexts, on symbolic terms | `OpaqueMemo.lean`: each field is a plaintext plus a mask (`entry_eq`, `head_eq`, `tag_eq`), equal masks come from one nonce, note or last descriptor, and so from requests with the same randomness (`meet_N`, `N_inj`, `meet_cm`, `meet_A`, `apart`, `one_plan`), an entry's masks on its note differ and so do those on its nonce (`cm_nodup`, `n_nodup`), and values under secret keys cannot be rebuilt from what the observer holds, if the words between them and the key are not shown (the theorems `*_opq`, with the example `opq_ex`). Terms have no decapsulation, xor or truncation |

The byte-level theorems hold unless a collision or a zero output among listed hash calls, a forgery or a decapsulation failure occurs. A forgery is a policy fulfilled by signatures that no logged approval produced, the valid signatures being the ones in the extracted witnesses. `bytes_pay` allows a listed call with the all-one value too, and the page regards that as a collision. `bytes_heads` and `bytes_tag` assume that each logged approval ran a check of H1, including one made for some other account through a shared member key.

Extraction, the single use of transparent inputs, Merkle paths, listing and epoch trees are hypotheses. `bytes_light`, `bytes_heads` and `bytes_view` show that an accepted chain meets what the readers' theorems ask of it. `send_answers` assumes that the ledger's draft exists and that no output reads as two payments, or as a payment and the change. That draft leaves $e_{\max}$ unbounded when the request has an expiry or the wallet signs no window of epochs, and C6 then refuses a short lead, so `send_answers`, `build_press` and `bytes_pay` cover short payments only with a window and without expiry. `bytes_pay` gives witnesses, and a block with the bundle alone is accepted if the proof system accepts its proof and the transparent pool accepts the block.

The reader of Theorem 3 differs from the page's as Section 7 says. The test that marks a held note as a channel note is a parameter, and the theorems hold for every choice. Sessions are relations (`Sys.Loop`, `SyncH`, `SyncO`, `SyncK`, `Day`) with at most one end (`Day.det`) and no step counter. The height up to which the stored headers are the final chain's is given, and a session starts by cutting the saved state back to it. The programs `syncH`, `day` and `sync` compute them in proofs and examples (`Day.of`), and stop after a given number of steps.

### Examples and tests

Example chains show that the hypotheses can be met, with toy parameters, a toy KEM and toy signatures. The kernel checks all of them. An example either states hypotheses for its chain or applies a theorem to it. In the second case its proof meets the hypotheses, and its statement is the conclusion on that chain.

| Hash | Files in `FeeChannel/` | For |
|-|-|-|
| BLAKE3, with twelve-round Keccak for epoch trees, and true memo sizes | `NodeKernel`, `PayerNode`, `HonestNode`, `HeadNode`, `PayNode` | Theorems 1 to 3, `exactV` and Proposition 4(b), (c), on bytes |
| Toy | `ChannelWitness`, `SignaturePremise`, `NonceWitness` | Theorem 1, key mode, H1 and Lemma 5(a) |
| Toy | `HeadWitness`, `ViewerWitness` | Readers after lying servers, fake blocks and forks |
| Toy | `DayWitness` | Theorem 3 over more than one pass, and `day_phi` |
| Toy | `EvidenceWitness`, `BatonWitness` | Proposition 4 |

The tables of BLAKE3 values are collected by `unsafe` code in `KernelScene.lean` and `PayNode.lean`. The kernel then checks every entry, so no theorem trusts that code.

`GamePins.lean` fixes the adversary of Theorem 3 and of key mode: its statements fail if servers are allowed less, or if the state saved at a birthday, after a session with owed rows, or after a session in key mode is dropped. It also has an approval for another account, of the kind that `finalS` allows in the log. In `LosingChecks.lean` the kernel checks runs with one check switched off, on chains with a toy hash that pass the ledger's rules. For each of 13 checks of the device, the weakened device approves a plan that Check refuses, the plan is mined and a note is lost. As a control, an unedited long payment and an unedited short one pass Check, are mined and reach the payee (`device_keeps`). For each of 18 checks of the readers, the weakened reader ends with other notes than the full one: it misses a note, or takes one that it should refuse. `CheckMutants.lean` and `HeadMutants.lean` define those runs and print them, with a few more and with random liars. `MemoVersionDuty.lean` tests that two memo formats need different values of *ver* in their fingerprints.

## games

This folder has the games of Section 2 as programs, over an ideal ledger and on symbolic terms, with our protocol as the one under test. There are searches over short plays, directed traces with and without single checks, pairs of plays for the leak game, random traces and a cost test. `GamesDriver.lean` takes the options, the checks to switch off and a mode. The mode `twomemo` plays the trace that loses change. The commands are in [`runs.txt`](../../runs.txt), and the outputs are the files `GamesDriver-*.out` in [`runs/`](../../runs/).

These runs are tests, and a wallet's walk in them stops after a fixed number of steps. Proofs, signatures, hashes and the KEM are ideal, and the KEM is key-private, with the sizes of ML-KEM-1024. Other parameters are toy: a window is one block, and a bundle has one range.

A verdict ignores the flags whose names start with *extra*, *count*, *note* or *keys*, and leaks to the coalitions whose names start with *keys*. One of these flags marks an approval that cannot be proved again after its last epoch. The family *flip* reverses the order of the actions on the chain. The mode `all` reports its losses as a *note* on that order; `GamesDriver-flip.out` lists them. The two traces marked *(extra)* explore a late birthday and replayed randomness, which the games exclude. They have no game to lose, so their label is *pass* and their result is in the flags printed after it.

When an attacker has many moves, the search tries a sample. The families in which a malicious host has the device approve payments, *host0* and *host1*, pass with the checks `C1` and `C4` to `C6` off (`GamesDriver-unchecked.out`, `TagDriver-unchecked.out`), while the directed trace for each of these checks loses without it.

`LeakTest.lean` adds two items to the leak, which payments are short and which long payments reach a held address, and asks whether anything else leaks. Payments crafted by the attacker (the template *craft*) are outside this test. The driver's mode `leak`, which runs the leak game itself, plays them.

## own-tag

This folder has the optional format of Section 7, in which every approved bundle carries an own tag or spends a channel note at position 0, and a reader that follows the lists alone. Its theorems are about funds, under the hypotheses of the base format, and its checks and reader treat the largest watch epoch, $x=2^{24}-1$, as a watch that never ends (`endE`).

- `bytes_tag`: if every approval of the account runs this check, then each mined, approved bundle is recognized as own from the lists, for any host and any inputs, and its change and fee note are held. Its short payment is found as sent. Each long payment has an entry, and is found as sent if that entry is among the first $k$, which the reader takes from an own bundle. The theorem assumes that a long lead's entry is among them, and `tag_bytes` shows that the check on bytes gives this with $k=1$.
- `sessionT_ends`: given a correct birthday, one honest session ends and finds exactly what the lists give, unless a stored list differs from the true one under the same digest, and by `topT` that includes those notes. `StoredT.any` fixes the adversary.
- `balT_exact`: if every approval of the account runs this check, the balance is then exactly the unspent notes of the closure, taken as for the reader of Theorem 3, with no limit on a channel note's age. Its premise that each bundle has $n$ pairs is met on bytes by `bytes_cnt`.
- `looks_ends`: if the facts are then handed to the reader of Theorem 3 (`StoredT.feeds`), it also sees spends of plain notes by other software, unless a stored list differs from the true one under the same digest.
- `runs_tag`, `tag_bytes` and `bytes_payO` connect the check, the bytes and the building of a request.

The kernel checks the example in `FeeChannel/TagWitness.lean`, on a toy hash and with $k=2$. It applies `balT_exact` and the theorems under `bytes_tag` and `sessionT_ends` (`tag_any`, `exactT`). On the same chain, `PayeeWitness.lean` applies this folder's `exactH`, `exactV` and `topH` to the payee. The example in `TagNode.lean` is for `bytes_tag` itself, with $k=1$. It uses BLAKE3 and is funded by a mint, and the interpreter evaluates its hypotheses. `ListReaderRuns.lean` prints runs of the reader and of checks switched off.

## games-own-tag

This folder plays the games against the own-tag format, with traces for one note under two memos, for locks held by drafts, and for replayed list items. As in `own-tag`, the tag takes the start of the unused slot, and a bundle with no payee carries 512 bytes of masked filler text. The model shows the slot's first eight bytes as a word of their own, which makes its memos eight bytes longer. `TagDriver.lean` is the driver for this format. Its outputs and those of the traces are in [`runs/`](../../runs/), under the names of the files.
