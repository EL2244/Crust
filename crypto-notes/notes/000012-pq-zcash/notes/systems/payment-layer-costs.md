# What a payment costs without curves, and which costs are our own

Take the curves out of a shielded payment, and what does its user pay? We add up the bill on [the recursive design](recursive-design.md), which checks sums and signatures inside hash-based proofs that anyone can merge. Our yardstick is [Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, whose sizes we [take from its public documentation and code](../../code/shared/tachyon-sizes/).

Three things grow. A 32-byte key share becomes a 1.6 kB ciphertext. (Tachyon already pays for a ciphertext.) The 128 bytes that a signing device sends become 29 kB. And proofs get longer: a wallet's goes from 6.2 kB to 81 or 128 kB, and a block's from 17.7 kB to 60 or 107 kB. But none of them has to go on chain with every payment. The ciphertext can be sent once per payer and payee, the signature stays inside a proof, and the wallets' proofs merge into one that a block's payments share. Our wallet's two-hour waits and its exposure to junk have another source: they come mostly from rules that we chose.

## What replacing the curves costs

We price a payment with two inputs, a payee and change. The design has an 81 kB variant and a 128 kB variant, named for the proof that a wallet uploads. Network links are assumed to be post-quantum already.

**Delivery.** In Zcash today, Diffie–Hellman delivers a note with a 32-byte key share. Addresses are short, and one viewing key tests many unlinkable addresses in a single trial decryption. Standard ML-KEM gives none of this. Its ciphertext takes 768, 1,088 or 1,568 bytes, by parameter set, and we use the last, ML-KEM-1024. Its public key is about as long, so a short address has to be looked up in a registry.

Tachyon already delivers without curves, and our *channel wallet* takes the same approach. Alice's first payment to Bob is tagged with a hash of the public key in his address. It carries a ciphertext, which sets up a shared key, the *channel*. Her later payments need no ciphertext, and their tags derive from the shared key and a counter. Bob knows which tag comes next, and asks a server for it by private information retrieval. So they pay for one ciphertext, but both must remember the key and the counter. The wallet's rules are in Appendix A of [the design's specification](recursive-design-specification.md).

The wallet lacks two other options that curves allow: the fuzzy message detection of [Beck, Len, Miers and Green](https://eprint.iacr.org/2021/089), and a proof of sending under a spend's randomized public key. [Pu, Thyagarajan, Döttling and Hanzlik](https://eprint.iacr.org/2023/1148) build fuzzy detection on lattices, with [a 17 kB clue on each payment and an address of 346 kB](prime-design.md#appendix-e-ways-out-of-the-scan). A far cheaper form of theirs trusts the server to route each clue.

**Signing.** With curves, the *device* that holds the seed sends two 64-byte signatures to its *host*, the untrusted computer that proves. Our device sends one hash-based signature of 29 kB, after a mean of [317 million cycles](../../code/signing/recursive-hash-signer/device_wallet.out) on an emulated Cortex-M4. That size is partly our choice, since [a device on standard ML-DSA](../signing/stock-mldsa-proof.md) would send 3.8 to 7.3 kB, by parameter set, counting its signature, its public key and a 32-byte salt. The signature is checked inside the proof, so the last step of proving waits for the device, and we lose [signing and proving in either order](../../goals.md#r6). A quorum of $t$ out of $n$ needs $t$ signatures, where a threshold scheme such as [Komlo and Goldberg](https://eprint.iacr.org/2020/852)'s FROST gives one.

A [device that signs with a small proof](../signing/signer-proof-payments.md) partly frees the order again. It takes [94 million cycles](../../code/systems/recursive-design-specification/firmware.out). A form that signs twice and compares, as our device does, takes 138 million and does not fit the emulated device's memory. The small proof adds 11.6 kB to the 81 kB upload, and block provers do 1.6 to 2.7 times the work. The channel wallet does not use it.

**Proofs.** The *body* of a payment, meaning everything it writes to the chain other than the proof, no longer contains signatures, verification keys or value commitments. Holding the *memos* (the encrypted data meant for the recipients) equal, the body is 0.6 kB shorter than Tachyon's. This saving must offset a block proof of 60 kB (107 kB in the larger variant), compared with 17.7 kB for Tachyon. The [break-even point](../../code/systems/payment-layer-costs/costs.out) is about 70 payments per block (150 in the larger variant), corresponding to 0.9 or 2.0 payments per second. When traffic is lighter, our payments use more space.

With unequal memos the lead can be [much slimmer](recursive-design.md#d5-bytes). If Tachyon's memo takes only 96 bytes, the channel wallet's later payments, at 896 bytes, [break even](../../code/systems/recursive-design-specification/bytes.out) at some 290 per block. In the larger variant that is 610, past the 500 that our relay rules allow. The wallet's backups on chain, at 138 bytes per payment, then take almost all of the lead.

Tachyon's counterpart to the 81 or 128 kB upload is a 6.2 kB wallet proof, which an aggregator verifies within its own proof. Further merging of an aggregator's proof is possible only prior to compression, at which point it occupies 145 MB.

**Witnesses.** Spending a note requires the wallet to demonstrate that the note exists and has not been spent in any earlier *epoch* (a 3.6-day period). On our ledger this means obtaining a Merkle path for the note plus a portion of each epoch's sorted tree of published values. A channel wallet holding 12 notes downloads 1.4 MB of this data daily at a rate of one payment per second, and 9 MB at 100. A wallet on curves needs such evidence too, so this is the whole cost of the job and not the cost of leaving curves.

## What five wallets write and read

The channel wallet relies on its files. What does it cost to be *stateless*, treating them as a cache that may be lost or copied? We compare the channel wallet with a baseline and three stateless wallets.

- The *baseline wallet* is Tachyon's delivery flow, costed by us on this ledger, with one tag per channel and a bare 64-byte memo. On *lookup tables*, asking for a tag returns its whole entry. On our *tag index* it returns a position, and only a hit needs a second read.
- The [*two-action wallet*](../wallets/forgetful-wallet-payments.md) adds two kinds of *action* besides spends and outputs. They move no value, and make the order of a channel's payments part of their validity. It needs a change to the ledger.
- The [*fee-note wallet*](../wallets/fee-note-channel.md) uses the *fee note*, in which every payment returns the unused part of its fee. The next payment to the same payee spends that note, and the nullifier that marks it spent is the tag.
- The *scanning wallet* puts a ciphertext in every payment, and tries to decrypt every payment on the chain.

| Bytes in a body | First payment | Later payment |
|-|-|-|
| Baseline | 2,016 | 416 |
| Channel | 2,464 | 896 |
| Two-action | 2,304 | 512 |
| Fee-note | 2,176 | 512 |
| Scanning | 2,272 | 2,272 |

The sizes use the recursive design's format. The two linked pages count bytes in the format of [the tower design](tower-specification.md), which is 4 bytes shorter. In the channel and scanning wallets there is space for 64 bytes of text. If the change is folded into the fee note, a later payment shrinks to 352 bytes for the baseline and 416 for the two-action wallet.

The read figures assume a wallet holding 30 channels and 12 notes that syncs three times a day and sends once, on a chain where a fifth of all payments open a channel. An *unchecked* read is answered by a single server. A *checked* read is verified against a digest of the server's table that two servers have to agree on, since no block header commits to it. The two kinds rely on [different lookup schemes](../sets/pruned-epoch-nonspend.md), both resting on key-dependent Ring-LWE, and the unchecked kind is not always cheaper.

| MB per day, at this many payments per second | 1 | 10 | 30 | 100 |
|-|-|-|-|-|
| Baseline, on lookup tables, unchecked | 11 | 12 | 13 | 16 |
| Baseline, on the tag index, unchecked | 9.5 | 9.8 | 9.9 | 10.5 |
| Two-action, unchecked | 9.2 | 13 | 19 | 36 |
| Fee-note, unchecked | 9.1 | 19 | 39 | 110 |
| Baseline, on the channel wallet's tables, checked | 7.1 | 9.6 | 13 | 22 |
| Channel, checked | 12 | 20 | 32 | 69 |
| Scanning | 198 | 1,965 | 5,891 | 19,632 |

Up to ten payments per second, the two-action wallet stays within 4 MB of each baseline row in the table, and at 30 it reads 6 to 9 MB more. The fee-note wallet reads about twice as much as the baseline at ten per second, and drops well behind above that. Both of these stateless wallets carry other costs: they have leaks that the scan avoids, and they can miss their own change.

[The chapter on delivery](../../09-delivery.md#the-download) compares other routes. At ten per second, two more stateless wallets of ours read [17 MB](../delivery/private-batch-lookup.md#8-costs) and [15 MB](../wallets/seed-chain-payment-recovery.md), by other cost models and with leaks of their own. On the table's checked reads the second comes to [25 MB](daily-reads.md#short-reads-without-files), for four syncs, eight accounts and no send. In the oblivious message retrieval of [Liu and Tromer](https://eprint.iacr.org/2021/1256) a server scans under encryption, at the price of a clue in every payment, a large key to upload and trust that it computes correctly. Whether a stateless wallet can read this little while avoiding all such costs is still unknown.

The scan is in another class, and two thirds of it is the price of the KEM: 1,536 of each body's 2,272 bytes are the ciphertext's excess over a key share. Even with ML-KEM-512, it reads 1.3 GB per day at ten payments per second. At that rate, replacing a lost cache takes about 2 GB per year of age for the two-action wallet and 6 GB for the fee-note wallet, against 717 GB for the scan in the table.

The layout of the servers' tables matters too. On a day with no send, at ten payments per second, the baseline reads from 5 to 10 MB, the least with a short public filter in front of the index. [A closer comparison](daily-reads.md) puts it on the channel wallet's own tables. On such a day the channel wallet reads 18 MB.

Both tables [are computed](../../code/systems/payment-layer-costs/costs.py) from the wallets' cost models. The channel and fee-note wallets pad their lookups with dummy requests, the two-action wallet pads lightly, and the baseline does not pad at all. The rows exclude block proofs, the registry, restores and notes minted from public coins.

The design's relay rules permit 6.7 payments per second, so the last three columns go past that limit. The rules count a payment of these sizes, and set its fee, by its groups of four actions. In the first table, the fee-note wallet's later payment and both payments of the two-action wallet need a second group, which doubles the fee and the wallet's proving steps. The fee-note wallet's limit is then [3.7 per second](../wallets/fee-note-channel.md#bytes).

## The costs of our own choices

**The ledger.** Consensus [makes every note unique](../../goals.md#r42). Following Zcash's Orchard protocol, it derives each output's nonce $\psi$ from an input of the same transaction. That adds 32 bytes to each entry of the channel wallet's memo, and every transaction needs an input. Two more limits are partly our choice, and partly follow from hashes, whose signatures do not rerandomize and whose commitments do not add. All of an account's addresses share one authorization key, which the prover of the signature step sees, and two accounts cannot fund one transaction.

**Keys and backups.** The channel wallet backs up its notes, incoming channels and address counter in encrypted *posts* on chain, each good for 64 new addresses. A post records nothing about the wallet's own sends. The delivery and backup keys all derive from the viewing key, so a holder of that key can read later addresses and sends, and post a false state. This wallet has no narrower viewing keys, payment disclosure or payment by URI. A payer who proves one delivery reveals the key of the whole channel.

**Waits.** Payments carry no expiry by default, and the sender cancels a payment by spending one of its inputs in another. A fork that removed those inputs would prevent the cancellation, which is why the wallet spends only *final* notes, meaning notes 100 blocks deep. Receipts and change thus wait 2.1 hours unless the payment sets an expiry, which is visible on the chain. The second payment on a new channel needs an anchor covering the first, even if the wallet holds another final note. Since anchors are 8 to 15 blocks deep, that payment must wait 10 to 19 minutes after the first is mined, or, if proving is delegated, until the first is final. A channel permits at most two unsettled payments simultaneously, and no payment of value zero. Every payment sent leaves behind a fee note that has to be swept, and if [a year's worth is left unswept](daily-reads.md), the wallet's 18 MB per day becomes 53.

**Junk and lying servers.** Because any party can copy a tag, each channel wallet downloads, in the clear, a list of the repeated tags together with the tags of all first payments. [Our cost computation](../../code/systems/payment-layer-costs/costs.out) puts that list at 0.8 GB per day when blocks are full of junk. Junk can also target a single wallet of our design. Seventeen copies per sync of the tag of one of its addresses make the wallet download the entire file of repeats each time, and blocks full of such copies drive this to 15 GB per day. A single block of *dust* (roughly 8,800 tiny-value notes on one channel) costs the wallet 5 GB immediately at ten payments per second, because each round turns up only two of the notes. After that it costs about 1 GB per day until the dust is swept. That is the cost of watching the notes. On the same tables the baseline would pay 0.6 GB of it, or all of it if it padded its reads. With that much dust, the channel wallet's state also grows too large to post.

One server that returns a false digest voids the session, and the retries are not counted in the table. Two servers that lie alike can hide entries, show spent notes as unspent and, through a full scan, get a debt paid twice.

## Where the channel wallet stops

One property is checked [in Lean](../../lean/shared/recursive-ledger/LedgerRules/NoExpirySender.lean), in a small model with one channel and one sender, who never loses its files and knows which debt each payment settles. An approved payment may be mined at any later time, so a careless retry could *pay twice*, settling one debt with two valid payments. The sender therefore keeps each approval until it is final, or a final rival has spent one of its inputs. A new payment must share an input with every kept one for the same debt or nonzero counter value, and may not reuse such a debt or value once it is settled. The sender closes a debt as paid, or counts a counter value as settled, only when a final payment carries it, and drops a final approval only after doing both. Since no input is spent twice, at most one of the rivals lands.

Assuming that forks never replace a final block or shorten the chain, no two payments by the sender on the chain have a debt in common, or a nonzero value of the channel's counter ([`run_once`](../../lean/shared/recursive-ledger/LedgerRules/JoinedLiveness.lean)). The value 0, which the channel's first payment and payments on other channels carry, may repeat. A debt the sender has closed as paid never reverts to unpaid, and a payment that loses to a final rival is never mined (`run_shown`). The model's moves allow a payment, its retry and a second payment ([`PaymentProtocol.pays`](../../lean/shared/recursive-ledger/LedgerRules/NoExpirySenderRuns.lean)), and the network alone would mine a retry on other inputs beside the first (`careless`). Cryptography, servers and other payers are all absent from the model. In the specification's fuller model of the chain, the first claim is conjectured.

No theorem covers the wallet's sync, privacy, recovery or liveness, nor any of the wallet security games in the specification. Three of those games the wallet loses: the game that its history is true, the game that its behavior leaks no more than is allowed and, against a malicious host only, the game that no funds are lost. Below are four ways in which it fails.

- **Lost state.** After a restore or a rollback, or with a second copy of the wallet, notes can stay hidden until a full scan, addresses and counter values can repeat, and a debt can be paid twice.
- **A malicious host.** As the device keeps nothing but a seed, it has no means to check the state of a channel, and the host can send a payment to a place the payee will not look. No rule of the wallet repairs this. The host's choices are bounded, so we conjecture that a search by the payer, a new opening of the channel and a scan of the bodies under all of the payee's address keys, which is wider than the wallet's full scan, would recover it.
- **An overridden warning.** Even with intact files, if two payments have been dropped, and the user corrects one of them and overrides the wallet's warning, the wallet can pay twice. The correction has an input in common with only one of the two, and that one may be the wrong one.
- **Leaks.** Anyone can tell a first payment from a later one, and a holder of an address can find the first payment to it. Dropped payments and lost state leak more.

For the known leaks see Appendices G and H of [the specification](recursive-design-specification.md), and for the wallet's assumptions and its other faults see Appendix I.
