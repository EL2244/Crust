# Short shielded payments that a wallet finds from seed and chain

Lean model of the light wallet of [the page](../../../notes/wallets/seed-chain-payment-recovery.md). Addresses, notes, the memo codec, the device's Check, Accept and the reader are executable programs, and an account's record is a log over rows. Start with `WalletDefinition.lean` and `MainTheorems.lean` in `SeedRecovery/`.

| On the page | In Lean |
|-|-|
| Theorems 1 and 2 for one memo format, except that credits can be spent | `funds_T` (ledger I), `funds_pin` (ledger II), `funds_floor` (the floor edit with ledger II's extra leaf) |
| The same on a ledger II that starts on a later branch | `funds_pin_late` |
| The same without the test $X\ne 0$, or with Base only on the branches that the device takes as live | `funds_any0`, `IXW.funds` |
| Theorems 1 and 2 with several memo formats whose parameters differ, on a record that runs Accept under each | `foundM`, `foundM_fee`, `seenM`, `balM_iff`, `RecM_mono`, `RecM_distinct`, `one_readingM` |
| The ledger facts and Base, with the rules from genesis | `endT` (ledger I), `NodeIX.endP` (ledger II) |
| Parts of Theorem 2 | `Rec_mono`, `Rec_sound`, `one_reading`, `bal_iff` |
| Lemma 3 | `true_view` and `ordered`; for each ledger, `view_true_tree` with `ordered_tree`, `view_true_pin` with `ordered_pin`, `view_true_floor` with `ordered_floor` |
| Parts of Theorem 4 | `thin_live`; on a ledger with the extra leaf, `send` and `stays`, and for one input and one group, `goes_pin` and `goes_floor` |
| The record in Theorem 6(a) | `true_or_stays`; `cache_true` with the extra leaf, `cache_true_tree` on ledger I |
| The frontier in the proof of Theorem 6 | `front`, `leafF_index` |
| Progress in Theorem 6(b), for one pass on a ledger with the extra leaf | `sync_reaches` |
| The option with no change to the ledger (Section 7), if hosts and provers obey its rule | `found0`, with its ledger hypotheses from `end0` |

## Hypotheses

The chain is valid and comes with a witness for each proof. Virtual actions are off, and no id of a transparent input or of a mint is used twice. There is no collision and no preimage of 0 among the listed hash calls, which include those that open the wallet's credits and give their nullifiers. Each message on which a mined group passes the signature check under the account was approved by a device, on a request that passed Check. This is H1 together with unforgeability and the step from a quorum to such a device.

In the first row each ledger's new rules hold from genesis. In `funds_pin_late` and `IXW.funds` early blocks may lack the extra leaf, and the rule that binds a prefix holds only on the branches where the device signs. The theorems about each ledger's reader take the extra leaf or the tree edit from genesis, and so do `goes_pin`, `goes_floor` and `thin_live` on each ledger.

On ledger II the signed word that holds the transparent digest either binds an anchor, or is 0 or the value of a listed call in another domain (`Pin`). The hash is a parameter, so that domain may be the transparent pool's SHA-256, and a collision between the two hashes then counts as a collision.

The theorems in the first two rows and `IXW.funds` derive the ledger facts and Base from each ledger's rules, while `funds_any0`, the theorems with several formats and the parts of Theorem 2 take what they need of them as hypotheses. The theorems about the reader take a true birthday and true lists: on ledger I that a list which passes is true of every prefix of the chain that has its root, and with the extra leaf that it hashes the true list. `true_or_stays`, `true_view` and `ordered` are the general forms, for any reader whose accepted feeds are true. On ledger I the view of Lemma 3 ends at $b$ or $b-1$, as the page's $h$ does, and `sync_reaches` is for a true server.

Xor, truncation and the KEM are parameters, and each field of the memo is modeled by whole words. The conclusion for a payment is that it is credited, or decapsulation errs on the mined and approved ciphertext that opened its channel.

Extraction, transparent outputs, the choice of inputs, waits, paying once and privacy are outside the model.

## Instances

Kernel-checked runs show that the hypotheses can be met. A run either states hypotheses for its chain or applies a theorem to it. In the second case its proof meets the hypotheses, and its statement is the conclusion on that chain.

`PageSizeInstance.lean` (ledger I) and `PinSizeInstance.lean` (ledger II) apply the two main theorems at the page's sizes, with a stand-in hash and KEM, one signer and two history reads per group. On ledger II the run also mines three bundles that bind no anchor, with digests of both kinds. `LateStartInstance.lean` applies `funds_pin_late` to a chain that starts ledger II at height 16, after a bundle whose digest is neither 0 nor the value of a call that the run lists. All three files also run their tests on BLAKE3 words with `#guard`, which the interpreter evaluates and the kernel does not check. `TreeReaderInstance.lean` applies `cache_true_tree` and `ordered_tree` to the run on ledger I. For this file and for the first the kernel needs 8 GB.

The other runs are at toy sizes.

| Run | For |
|-|-|
| `HonestRun.lean`, `HonestRunKept.lean` | Funds and the balance, with the extra leaf |
| `FloorRowTreeInstance.lean`, `TreeFloorInstance.lean` | Base and funds on ledger I |
| `BranchInstances.lean` | Two branches, two formats, and an error of decapsulation |
| `SendingInstance.lean` | `send`, `stays`, `goes_pin` and `goes_floor` |
| `NoRoadblockInstance.lean` | `OkY.noRoadblock` for bundles that are not on the chain, with virtual actions off and on; a bundle blocked at a word of its virtual action with no common input |
| `ReaderNonVacuity.lean` | The reader and Lemma 3, with the extra leaf, under the floor rule and the pin rule |
| `NoLeafInstance.lean`, `BaselessDemo.lean` | `found0`, and a payment hidden when its rule is broken |

`CheckDeletions.lean`, `ClimbDeletions.lean`, `NodeRuleDeletions.lean` and, for ledger I, `TreeClimbDeletions.lean` switch off one test or rule at a time and show what goes wrong. The numbers there are the tests' labels, given out in blocks, as `WalletDefinition.lean` explains.

## Names

| Lean | Page | Lean | Page |
|-|-|-|-|
| cell | group | version | memo format |
| press | approval | cut | excerpt |
| form | version of a bundle | trip | batch |
| link | channel | pin rule | ledger II's rule that binds an anchor |
| line | one payee's payment | `lx` | ledger II's extra leaf |

The files named `Baseless…` treat the wallet without the ledger property Base.
