# Tables printed by calc.py

These are the computed figures behind [the table VRFs](README.md) and [their proofs](proofs.md). Sizes, in bytes, are *computed*, and times, in milliseconds, are *estimated* for SHA-256. Measured times for five rows are in the README of [the C prototype](c/README.md). The prover's state is mostly a cache.

Each design commits to secrets by hashing them into its key, and proves an output by opening some of them. Except in the secret walk, an output belongs to a *slot*, an input numbered in advance, which may be paired with any message. In the [chain tree](README.md#1-the-chain-tree) the secrets form hash chains, in which each value is the hash of the next, and the key is the Merkle root of the chains' *heads*, the values computed last. An opening also exposes the earlier values of its chain, so the slots of a chain are used in order. The *chain* is the case of a single chain. In its row the verifier keeps the last proof, and is timed at the next slot. The *Merkle table* is the case of chains of length one, with 16-byte secrets and a salt in the key, and its slots may be opened in any order.

Two forms of the VRF use hashes shorter than 256 bits. In the [self-salting chain](README.md#the-self-salting-chain) each 136-bit value is a hash of the next two, and the verifier holds the two values before the one that it checks. In the [audited](README.md#the-audited-table) forms a trusted *registrar* reads the owner's heads, then draws a salt and builds a tree of 128-bit nodes over them. The setting "32 KiB read" gives the size of the heads that the registrar reads for the chain tree.

The [spend-on-win lottery](README.md#3-the-spend-on-win-lottery) proves only wins. Each slot has a value that depends on the owner's secrets and on a *beacon*, a public random value, and the slot wins if its value is below the owner's rate of winning. The owner registers a *cap* on that rate before the beacons, and the settings give it as "rate at most". The slots are cut into *windows*, each with a fixed number of consecutive secrets of one chain, and a secret is spent only at a *candidate*, a slot whose value is below the cap. Wins that come after a window has spent its secrets cannot be proved, and are *forfeited*. The verifier finds the position of a secret on its chain by hashing it until it leads to the key, except in the setting "position sent", where the proof carries the position in two more bytes.

Some rows add a forward-secure [signature](README.md#6-signatures-and-stock-verifiers) from Winternitz one-time keys, each with 16 chains of 256 values and 128-bit nodes. The signer tries counters until the digits of the digest have a fixed sum. A signature in every slot takes a separate key for each slot. A *clocked signature* gives each run of 1,024 slots eight keys, spent in turn. Each key has a *clock*, a hash chain that the owner moves one step forward in every slot and that a thief cannot wind back. The variant with 13 chains of 1,024 values leaves some of the 16 vector lanes of SHA-256 spare, and the clock is hashed in one of them. The VRF inside a stock, or unmodified, LMS signature (RFC 8554) takes the one-time public key of a leaf as the slot's secret.

The last rows serve [several messages in a slot](README.md#5-several-messages-in-a-slot), or have no slots. The *one-input VRF* is a unique Winternitz signature, so that one proof leaves the outputs on the slot's other messages secret. *Two opposite chains* are its form for a ten-bit input i, with the digits i and 1,023 − i, which opens one slot in each 1,024 and hides the rest. In the rows for LMS and the one-input VRF, the chains are those of the Winternitz key. The *secret walk* allows a fixed number of proofs on arbitrary inputs. A proof opens one secret in each of several Merkle tables, at an index hashed from the input and the secrets met so far. With the tables in the key, the public key lists their leaves and the proof needs no paths.

| Design | Setting | Proof | Public key | Prover state | Key generation | Evaluate | Prove | Verify |
|---|---|---|---|---|---|---|---|---|
| Merkle table | 2^10 slots, any order | 336 | 48 | 2,080 | 0.15 | 0.001 | 0.0057 | 0.0079 |
| Chain tree | 2^10 slots, in order; chains of 1,024 | 32 | 32 | 32,864 | 0.35 | 0.001 | 0.001 | 0.35 |
| Merkle table | 2^20 slots, any order | 656 | 48 | 65,568 | 150 | 0.001 | 0.15 | 0.015 |
| Chain tree | 2^20 slots, in order; chains of 1,024 | 352 | 32 | 98,336 | 38 | 0.001 | 0.001 | 0.36 |
| Merkle table | 2^30 slots, any order | 976 | 48 | 2,097,184 | 160,000 | 0.001 | 4.7 | 0.022 |
| Chain tree | 2^30 slots, in order; chains of 1,024 | 672 | 32 | 67,141,664 | 39,000 | 0.001 | 0.001 | 0.36 |
| Chain | 2^20 slots, in order | 32 | 32 | 672 | 360 | 0.0041 | 0.0041 | 0.001 |
| Self-salting chain | 2^20 slots, all opened in order | 17 | 50 | 714 | 360 | 0.0041 | 0.0041 | 0.001 |
| Audited Merkle table | 2^20 slots, any order | 336 | 48 | 32,800 | 150 | 0.001 | 0.15 | 0.0082 |
| Audited chain tree | 2^20 slots, in order; 32 KiB read | 192 | 32 | 65,568 | 38 | 0.001 | 0.001 | 0.35 |
| Spend-on-win lottery, one beacon | 2^20 slots, rate at most 1/1,000 | 32 | 32 | 47,936 | 0.51 | 0.0021 | 0.0021 | 0.77 |
| Spend-on-win lottery, one beacon | 2^30 slots; position sent | 354 | 32 | 113,472 | 56 | 0.0021 | 0.0021 | 0.77 |
| Spend-on-win lottery, a beacon in each slot | 2^20 slots, rate at most 1/1,000; windows of 4,096 with 16 secrets, forfeiting 2^-21.0 of the wins | 128 | 32 | 16,896 | 0.3 | 0.00034 | 0.001 | 0.43 |
| Spend-on-win lottery, a beacon in each slot | 2^20 slots, rate at most 1/1,000; windows of 8,192 with 24 secrets, forfeiting 2^-21.6 of the wins | 32 | 32 | 98,368 | 1.1 | 0.00034 | 0.001 | 1.5 |
| Spend-on-win lottery, a beacon in each slot | 2^20 slots, rate at most 1/1,000; windows of 256 with 6 secrets, forfeiting 2^-24.5 of the wins | 160 | 32 | 50,176 | 0.89 | 0.00034 | 0.001 | 0.55 |
| Spend-on-win lottery with a clocked signature | 2^20 slots, rate at most 1/1,000, one beacon | 514 | 64 | 310,496 | 1,500 | 0.0021 | 0.18 | 1.3 |
| The same, with 13 chains of 1,024 | 2^20 slots; a three-byte counter, and the clock in a spare lane | 467 | 64 | 310,496 | 4,300 | 0.0021 | 0.69 | 1.4 |
| Lottery with a clocked signature, a beacon in each slot | 2^20 slots | 610 | 64 | 279,456 | 1,500 | 0.00034 | 0.18 | 0.93 |
| Chain tree with a clocked signature | 2^20 slots; chains of 1,024 | 674 | 48 | 360,896 | 1,600 | 0.001 | 0.18 | 0.86 |
| Chain tree with a clocked signature | 2^20 slots; chains of 2,048 | 658 | 48 | 360,896 | 1,600 | 0.001 | 0.18 | 1.2 |
| Chain tree with a signature in every slot | 2^20 slots, in order | 786 | 48 | 33,554,432 | 160,000 | 0.001 | 0.18 | 0.51 |
| Merkle table with a signature in every slot | 2^20 slots | 930 | 48 | 67,108,864 | 160,000 | 0.001 | 0.18 | 0.17 |
| VRF inside a stock LMS signature | 2^20 slots, SHA-256, chains of 256 | 1,772 | 56 | 67,108,864 | 330,000 | 0.32 | 0.32 | 0.34 |
| One-input VRF | 2^0 slots, chains of 256 | 528 | 48 | 32 | 0.15 | 0.18 | 0.18 | 0.18 |
| One-input VRF | 2^0 slots, chains of 65,536 | 272 | 48 | 32 | 38 | 43 | 43 | 43 |
| One-input VRF | 2^20 slots, chains of 256 | 1,168 | 48 | 67,108,896 | 160,000 | 0.18 | 0.18 | 0.2 |
| One-input VRF | 2^20 slots, chains of 16 | 1,680 | 48 | 67,108,896 | 20,000 | 0.027 | 0.027 | 0.048 |
| Two opposite chains | 2^20 slots, one opened in each 1,024 | 384 | 48 | 65,568 | 76 | 0.35 | 0.35 | 0.36 |
| Secret walk | 4 proofs on arbitrary inputs; 17 tables of 2^10 | 5,712 | 48 | 34,848 | 2.5 | 0.032 | 0.11 | 0.047 |
| Secret walk, tables in the key | 4 proofs on arbitrary inputs; 35 tables of 2^6 | 560 | 71,696 | 112 | 0.16 | 0.086 | 0.086 | 0.086 |
| Secret walk | 1,024 proofs on arbitrary inputs; 14 tables of 2^20 | 9,184 | 48 | 917,536 | 2,100 | 0.025 | 2.1 | 0.051 |
| Secret walk, tables in the key | 1,024 proofs on arbitrary inputs; 35 tables of 2^14 | 560 | 18,350,096 | 112 | 42 | 0.086 | 0.086 | 0.086 |
| Secret walk | 1,048,576 proofs on arbitrary inputs; 23 tables of 2^26 | 19,504 | 48 | 12,058,656 | 220,000 | 0.049 | 27 | 0.096 |

## Proof bytes for a stateless verifier

A stateless verifier stores nothing from earlier proofs. The table shows [the trade-off](README.md#2-the-whole-trade-off) for chain trees whose public key holds one level of the tree, which is the root when it has one node. Each column heading gives the length of the chains and the time to verify at 2^20 slots with one node in the key. A chain is cut short where fewer slots lie under one node of the key.

| Slots | Nodes in the key | chain 2^0 (0.015 ms) | chain 2^5 (0.022 ms) | chain 2^8 (0.096 ms) | chain 2^10 (0.36 ms) | chain 2^11 (0.71 ms) | chain 2^12 (1.4 ms) | chain 2^16 (22 ms) |
|---|---|---|---|---|---|---|---|---|
| 2^10 | 2^0 | 336 | 192 | 96 | 32 | 32 | 32 | 32 |
| 2^10 | 2^5 | 176 | 32 | 32 | 32 | 32 | 32 | 32 |
| 2^10 | 2^10 | 16 | 16 | 16 | 16 | 16 | 16 | 16 |
| 2^20 | 2^0 | 656 | 512 | 416 | 352 | 320 | 288 | 160 |
| 2^20 | 2^5 | 496 | 352 | 256 | 192 | 160 | 128 | 32 |
| 2^20 | 2^10 | 336 | 192 | 96 | 32 | 32 | 32 | 32 |
| 2^30 | 2^0 | 976 | 832 | 736 | 672 | 640 | 608 | 480 |
| 2^30 | 2^5 | 816 | 672 | 576 | 512 | 480 | 448 | 320 |
| 2^30 | 2^10 | 656 | 512 | 416 | 352 | 320 | 288 | 160 |

## Other figures

- Proof bytes at NIST category 3, with 384-bit nodes, at 2^20 slots: 984 for the Merkle table, 528 for the chain tree with chains of 1,024, and 48 for the chain or the lottery.
- Proof bytes at NIST category 5, with 512-bit nodes, at 2^20 slots: 1,312 for the Merkle table, 704 for the chain tree with chains of 1,024, and 64 for the chain or the lottery.
- Mean bytes delivered at 2^20 slots to a *follower*, a verifier that has seen the earlier proofs: the Merkle table needs 48 if every slot is opened and 339 at 1 in 1,000, while the chain tree with chains of 1,024 needs 32 and 61 in the same two cases. A path occupies 640 B, and a follower stores at most one for each key when slots come in order.
- A chain verifies in 0.34 ms after a gap of 1,000 slots. After the longest search for a counter, of 2^17 trials, the one-input VRF with chains of 256 verifies in 4.9 ms.
- Trying one key after another on a known message: on average 22,000 hashes win one chosen slot of a Merkle table of 2^20 slots at 1 in 1,000, or 2,000 if the owner sacrifices half of its slots.
- Lottery over 2^20 slots with a cap of 1/1,000: on average there are 1,049 candidates, and a chain of 1,498 secrets is exhausted with chance 2^-128.0. Eight clocked keys for each 1,024 slots forfeit 2^-19.4 of the wins.

The next three items concern the self-salting chain and [the proof of Theorem 4](proofs.md#4-the-self-salting-chain-theorem-4), which bounds its *forks*, two values accepted for one slot, with q the number of hash queries. A *load* counts queried inputs at one step of the chain, either those that hash to a given value or those that offer a second value in place of a given one. The proof needs all loads to stay below 32. The chance that one reaches 32 is bounded for up to 2^128 classical or 2^63 quantum queries, and the figure for the mean number of values in a slot is an upper bound too. A *final fork* gives two values for the last slot that the owner can open, which the theorem allows. A fork that *continues* lets the owner open a later slot as well, and this is what the bounds limit. The search for one prepares several values that share a predecessor and each have a valid successor, its *targets*, and then looks for a second value in place of any of them. The second and third items count hashes.

- Self-salting chain: a load of 32 has chance 2^-68.7·q/2^136, or 2^-152.0 for quantum queries. The bounds are 0.97·q/2^128 and 9.7·q²/2^128. The mean number of provable values over all 2^20 slots is 1 + 2^-15.1. A final fork takes 2^45 quantum queries.
- 128-bit values: a final fork costs 2^64.3, and one that continues costs about 2^124.4, using 14 targets.
- 136-bit values: a final fork costs 2^68.3, and one that continues costs about 2^132.3, using 14 targets.

The remaining items return to the other designs.

- A [deadline](README.md#the-audited-table) can replace the registrar, with the salt taken from the account and a beacon just before registration. Then 192-bit nodes give the Merkle table of 2^20 slots a proof of 496 B, and fail with chance 2^-33 after 2^80 classical hashes between the beacon and registration.
- Winternitz counter for 16 chains of 256: one that fits takes 748 trials on average. The chance that none fits is 2^-253 among the 2^17 counters of the one-input VRF, and 2^-15.8 among the 2^13 counters of a clocked key. Two messages with equal digits cost 2^69.1 hashes when the randomiser in the digest is known in advance. The one-input row with eight chains of 65,536 takes about 137,000 trials on average, and so needs a higher limit than 2^17.
- Signatures without the VRF's proof: 594 B with a key for each slot, and 482 B clocked.
- The secret walk of 560 B with 35 tables of 2^14 allows 1,024 proofs. After twice as many, 2^108 trials of plain search break it, each of which evaluates another input on the exposed secrets.

The next item gives the number q of queries at which each of six quantum bounds of [proofs.md](proofs.md) stops giving a guarantee. In its order, the bounds are those on forging a clocked signature, on forking the self-salting chain, on distinguishing outputs from random when secrets have 128 bits, on the collisions that the bound on bias allows for, on forking a chain tree, and on distinguishing the outputs of chain trees that hold M secrets in all. Its last sentence takes the bound on distinguishing for queries made in d sequential layers. The item after it evaluates one bound at the counts that Lean charges.

- Quantum bounds reach 1 at q = 2^61.7 for 24q²/2^128, 2^62.3 for 10q²/2^128, 2^63 for 2q/2^64, 2^83.7 for 30q³/2^256, 2^84.3 for 8q³/2^256, and 2^97 for 2q√(M/2^256) at M = 2^60 secrets. At depth d = 2^40, 2√(qd/2^128) reaches 1 at q = 2^86.
- Beside the signing keys of the 514 B lottery, [the quantum bound on forks](proofs.md#7-clocked-keys-theorem-7) is 30q³/2^256. It is 2^-8.1 if 2^36 owners count as 2^26 queries each and 2^64 requests as 2^17 each.

The last two items concern what a dishonest owner can gain.

- For wanted outputs that occur with chance 1 in 1,000, [the bounds on bias](proofs.md#1-the-chain-tree-theorem-1) are q/1,000, or 10q²/1,000 for quantum queries, apart from collisions. Both are soon trivial: a verification counts as 1,035 queries for chains of 1,024 at 2^20 slots, and 10q²/1,000 reaches 1 at q = 10.
- Accounts whose outputs are equal [are elected together](README.md#1-the-chain-tree): there is then a 30% chance that 20% of the stake, split into 200 accounts, fills a quorum of 200 in a committee with a mean of 300 seats.
