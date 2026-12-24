# Lean for payments found by an eight-byte tag

This folder goes with [Finding payments from the seed with an eight-byte tag](../../../notes/wallets/flat-lookup-payments.md). It models that page's memo format, with its tags, marks and two kinds of seed, on the recursive design's ledger. It also models the wallet's reads through a private lookup, as steps that may come in any order and may leave a backlog.

## What is proved

The names are in the namespace `LedgerRules.ChainCircuits.FL`, and the files in `FlatLookup/`. The *scan* is what the reader of kind 1 finds on whole blocks.

| Theorem | File | What it says |
| --- | --- | --- |
| `final` | `ApprovedPagesFound` | An approved, mined payment to an honestly issued address is found by payer and payee, of either kind. This is Theorem F1(a). `shw_spec` shows that an address displayed by a device has the form assumed. |
| `by_tags` | `ByTags` | A reader that is shown only the listed entries and marks that match its keys finds exactly what the scan finds. This is Theorem F1(b). |
| `named` | `ScanClosureSync` | Take an entry or mark from which the scan takes a note, a table that covers its block, and any part of the filter that includes it. Then under one of the wallet's keys it passes that part of the filter and the test on the whole tag. |
| `sync_exact`, `join` | `ScanClosureSync` | Below the backlog, a cache holds exactly what the scan finds, and so holds what `final` promises. This is the second sentence of Theorem F2(a). |
| `restore` | `ScanClosureSync` | If no read is aborted, the reads from the seed alone end, and they end in such a cache. |
| `spends` | `ScanClosureSync` | A note that was asked about at every height from its birth up to some height, with nothing found, is unspent below that height. This is the core of Theorem F2(b). |
| `sync_lied` | `ScanClosureSync` | If the lookup lies about tags and words, but each body and mint that it serves below true headers is the chain's, in every field, then the notes and spends that the cache holds there are real. |
| `bytes_sync` | `ScanClosureSync` | A chain accepted from bytes meets the hypothesis on the ledger that `spends` and `sync_lied` take. |
| `bytes_marked` | `ApprovalsMarked` | If every approval of an account of kind 1 runs this format's check, a spend of a found note is in a marked body, or else its policy was met by signatures that the account's devices did not make. |
| `bytes_once` | `ScanningKindReads` | The hash of a bundle's last group, from which its nonces come, is mined only once. |
| `kind0_back`, `kind0_exact` | `ScanningKindReads` | On a single entry, kind 0 reads what the eight-key memo's reader does. |
| `bytes_pay`, `whole_seed` | `FlatCompleteness` | Within the ledger's limits, a plan that the host builds has witnesses, and a credited note has such a plan from the seed alone. A block with that bundle alone is accepted if the proof system accepts its proof and the transparent pool accepts the block. |

## Hypotheses

The theorems on bytes assume a witness for each accepted proof and the single use of transparent inputs. They hold up to a hash collision or a zero output among listed calls, or a decapsulation failure, on the one key and the one choice of randomness at hand. `bytes_pay` and `whole_seed` also allow a listed call with the all-one value. One memo format and one kind serve the device, the readers and the server's tables. The device is this model's own, not the full device of the specification.

The session theorems are for a seed of kind 1. `sync_exact`, `join` and `restore` assume a true birthday, a height below which the seed has received nothing. The session theorems also take as hypotheses an ideal lookup (except in `sync_lied`), true headers, true hash paths and a true filter, and a cache that is written honestly and atomically. True paths (`Sy.Paths`) mean that a body served below true headers is the chain's whole body. The direct tests of [the lookup page](../../../notes/delivery/private-batch-lookup.md) cover only its leaves, so for memos, heads and second words this hypothesis rests on the tie, in `sync_lied` too. The step that pages through Tags is a relation (`Sy.StepN`) with no step counter. A request that overflows is repeated at twice the size, and the wallet gives up after one try more than the request has needs, which a true lookup never forces (`again_some`, `asks_spec`). The cursors, the schedule, padding, warnings and privacy are not modeled.

## Instances and tests

Small scenes show that the hypotheses can be met together, and the kernel checks them. Each applies the theorems to its chain, so its proof meets the hypotheses and its statement is a conclusion on that chain. All use a toy KEM, cipher and signatures. The scene of `SceneKernelCheck` also uses a toy hash and epochs of two blocks. Those of `ByteNodeKernel`, `MarkedNodeKernel` and `SeedNodeKernel` use BLAKE3 and the true memo sizes. The scene of `SceneKernelCheck` applies `named`, `join` and `spends`, whose hypotheses include those of `sync_exact` and `sync_lied`, and `lawL` states those of `asks_spec` on its chain. The instance of `final` and `restore` has 4,096 keys, while those of `bytes_sync`, `bytes_marked` and `whole_seed` cut the reader to one. The scene for `whole_seed` ends with the host's plan and the device's approval of it.

To make these scenes quick to check, the three `*Data` files generate tables of hash values with `unsafe` code. That code is not trusted: the kernel checks every entry of each table and then the scene, and the theorems above do not import it.

`Kept.any` and `Kept.healed` in `LookupDebts` fix what lying servers may leave in a cache, and `backlog_ex` is a cache with a backlog above the height to which it is exact. In `LosingChecks` the kernel checks that a reader which skips the tag test breaks `by_tags`, and that a device with one of five checks switched off approves a plan that is mined and loses a note. As a control, an unedited payment and an unedited sweep pass the device, are mined and are found (`device_keeps`). `FlatMutants` and `LateDepositDrops` are tests: they switch off more checks in the interpreter and show what changes. `FlatMutants` has four more plans that the device refuses. In three of them the note still arrives when the check is off, and the fourth tests only the refusal.

## Reading the sources

`FlatLookup/FlatModel` defines the format, `LookupDebts` the session, and `LookupInstance` connects the two. `LookupModel/` has the abstract facts, jobs and lookup on which the session is stated.

In names and comments, `PS` is the eight-key memo, a *press* is an approval, a *cell* is a group of four actions, and the *lane* is the transparent pool. The *box* is the lookup, a *void* of it is an abort, and the *box word* is the word of an entry that carries the tag. In comments, N (or Nm), Wd and F are the tables Tags, Words and Files, and a *Get* reads Bodies.
