# The cell design: a shielded pool built from one fixed unit

How little can a shielded wallet remember if it is built without curves? We would like a wallet that needs only its seed and the chain, so that its owner can lose its files, restore it or copy it to a second computer without harm. This page designs a pool around that wish, from hashes and one lattice KEM.

The idea is to build every transaction from copies of one small unit, the *cell*, which spends two notes and makes two. One circuit proves a cell. It checks the signatures and carries a running balance, and it knows nothing about which nullifiers have appeared before. A note has one fixed nullifier, which is public as soon as the transaction is broadcast, so showing that it is new can be left to others.

A payment with two inputs, a payee and change is one cell. Header and proofs apart, it takes 2,250 bytes on chain, including a 512-byte memo. Its share of the block's proof adds 0.8 kB at one payment per second, or 8 bytes at 100. In our prototype its own 59 kB proof takes 0.07 s to make, whatever the age of the notes, and anyone can merge such proofs into one 60 kB proof for the block. In return, wallets must try to decrypt every payment on the chain, signing must come before proving, and a dropped payment can be linked to its retry. One piece of wallet state also survives: a short log of pending approvals, without which a retry can pay the same bill twice.

We prove that no value is created and that only approved spends pass, given a witness for each accepted proof. For shielded funds, the only cryptography in these theorems is hashes and a signature built from them. Carrying them to real proofs takes correct circuits and, as is usual for recursion, a heuristic. For ideal hashes, $2^{40}$ cells and devices without faults, our bounds then come to about 122 bits against classical attackers and 62.8 against the class of quantum attackers in C.11. Hiding who is paid, and how much, rests also on Module-LWE, through a reduction whose loss grows with the numbers of addresses and payments.

References such as A.7 are to the appendices, which give the rules, proofs and costs in full. [Chapter 1](../../01-tachyon.md) introduces Tachyon, the proposed Zcash protocol that is our point of comparison, and [Chapter 11](../../11-designs.md) sets this design beside our other eleven.

## What wallets must keep

A wallet here has two halves. The *device* holds the seed, shows each payment to the user and signs when the user approves. The *host* is the computer that reads the chain, builds transactions and proves them. It sees the wallet's payments but is not trusted with its funds.

We call a wallet *stateless* if its files are only a cache. Everything that it outputs should depend only on its keys, the chain, the user's request, fresh randomness and a list of pending payments that expire. Restoring it, cloning it, rolling it back or reusing an address should harm neither funds nor on-chain privacy, apart from the loss of that list. This is our own addition to [the goals that we read in Tachyon](../../goals.md), and Appendix D holds the design against all of them.

State is tempting because post-quantum ciphertexts are large. The natural economy is to send one only on the first payment to a payee, remember the shared key, and mark later payments with short tags. Our [registry design](registry-specification.md) does this, and its later payments take 342 bytes plus any memo text. But two copies of such a wallet repeat a tag on chain, and a host can *strand* a payment, leaving it where the payee will not find it unaided. The cell design keeps that design's proof system and gives up the economy.

## The design

### One cell, one circuit

A transaction is a row of $m$ identical cells. A cell has two *actions*, and as in Zcash's Orchard protocol, an action spends one note and makes one. It publishes the old note's nullifier and the new note's commitment. The cell's proof shows that the notes it spends lie in the Merkle tree of all notes, as that tree stood at a recent block, the *anchor*. An action with nothing to spend uses a *dummy*, a note of value zero that need not be in the tree.

Every note names a *policy*, which asks for signatures from $t$ of up to 15 independent keys. An account with several keys is a *shared account*. Each action has room to check one signature. Dummies carry their account's policy too, so no nullifier can be published without approval. Even a hired prover, who sees inside a dummy, cannot void the transaction by spending that dummy first.

Each new note commits to the nullifier published beside it, again as in Orchard. Consensus never accepts a nullifier twice, so no two actions make the same note. Uniqueness thus comes from the chain, and no wallet keeps a counter for it.

Signatures are checked inside the proof, so neither they nor their keys reach the chain. Their length hardly matters, and what counts is how cheaply a circuit can check them. We measure circuits in *hash calls*, each of which is one BLAKE3 compression. In our *preimage-proof signature* (A.4), the public key is the output of one keyed compression, and the device signs by proving that it knows the key. A signature has 16 kB and takes 330 calls to check. The two checks make up 660 of the cell's 826 calls.

### A hidden state joins the cells

A larger payment needs several cells. They are proved separately, and something must make them balance together. With curves, one adds up commitments to the values and checks the sum with a *binding signature*. Hash commitments cannot be added, so our cells pass a running total from one to the next.

Suppose that a 3-of-5 account pays 1,000 out of notes worth 500, 400 and 300. That takes two cells.

| Cell | Action | Spends | Makes | Running balance | Signature checked | Signatures still needed |
|-|-|-|-|-|-|-|
| 0 | 0 | 500 | 200, the change | 300 | Key 1 | 2 |
| 0 | 1 | 400 | 1,000, the payment | −300 | Key 2 | 1 |
| 1 | 2 | 300 | 0 | 0 | Key 4 | 0 |
| 1 | 3 | A dummy | 0 | 0 | A public filler | 0 |

Cell 0 ends 300 short and one signature short. It commits to that state in a 32-byte *link*, and cell 1 opens the same link inside its own proof and carries on. The last cell must end with the balance at zero and no signature owed. Validators see two cells and the link between them. The link shows neither the amounts nor why the payment needed a second cell.

The state also keeps track of who approved what. A signature covers the digest of the whole transaction together with a hidden *scope*, which names the *range* of consecutive actions that the signer answers for. A range cannot close until its quorum is complete, with keys taken in rising order so that none counts twice. The next range opens where the last one ended, and the transaction cannot end with one open. So approvals cover every action exactly once (Lemma T in C.6). Several payers can share a transaction by signing one range each, and they then learn the running balance where their ranges meet.

Payees and those who watch the mempool see more than the chain shows. A payee's cell can reveal that the payment is joint, and a second attempt can reveal how the actions divide among accounts or payers (B.7, Appendix D).

### The fee can change after signing

The signature is an input to the proof, so signing comes first. And a proof does not last, because consensus accepts an anchor for only 64 blocks. A Tachyon proof can be *lifted*, or moved to a newer anchor, but here the host must prove again. It should be able to do so without troubling the user, even if fees have risen.

So the device signs neither the anchor nor the fee. The fee comes from a public *price* per action, which follows the load on the chain and is read at the anchor (A.9). The device signs a *cap* on the fee and a *deadline*, both inside the hidden scope. Validators deduct the fee from the transaction's first output, which is always the builder's own, as they add it to the note tree. No commitment has to change when the fee does. In the example, a price of 10 makes the fee 40 and leaves change of 160. At a price of 15 the same signatures leave 140, if the cap allows it.

Each proved instance of a transaction, with its anchor and fee, is a *version*. A version lives about 50 blocks, and the host can make new ones as long as they expire by the deadline. A wallet sets the deadline 112 blocks past its first anchor by default, or up to about a day on request. We take a block to last 75 s.

### Absence is proved after broadcast

Validators would like to *prune* old nullifiers, and then someone has to prove that each new one is absent from the pruned history. Tachyon divides the chain into *epochs*, its nullifiers evolve from one epoch to the next, and a *sync service* makes such proofs for each note and epoch ([Chapter 5](../../05-sets.md)). The cell design keeps the *static* nullifiers of Zerocash ([Ben-Sasson et al.](https://eprint.iacr.org/2014/349)), one per note forever, and waits. Once a transaction is broadcast, its nullifiers are public, so their absence is a fact about public data. Anyone can prove it, with no zero knowledge and no help from the wallet. The wallet never asks anyone about a nullifier, and so it has no queries to remember.

Old nullifiers move in batches into Merkle tries, one for each *shard* of the space of nullifiers, and each update comes with a proof. Validators keep only the roots and a window of recent nullifiers. *Index holders* keep the tries and serve the paths that show absence (A.11). [Daix-Moreux and Zhang](https://eprint.iacr.org/2026/634) likewise have third parties prove absence and insertion under a root, and [Szepieniec and Værge](https://eprint.iacr.org/2023/1208) pair a root with a sliding window.

We have no rule that pays for this work, and pruning is switched off on the chain's *first branch*, the set of consensus constants in force from genesis. Validators then keep every nullifier. A later branch can switch pruning on without changing the cell's rules or what the device checks.

Static nullifiers have a known cost, here as in any Zerocash-style pool. If a transaction is broadcast and then dropped, a retry from the same notes shows the same nullifiers. Whoever saw the first attempt can link the two, however much later the retry comes.

### Proofs merge in a tower

The [proof system](../short-proofs/blake3-leaf-proof.md) is hash-based and works over binary fields. A wallet releases one zero-knowledge *wallet proof* per cell. An *aggregator*, who can be anyone, makes a *merge proof* that verifies up to 64 wallet proofs, along with their absence paths once pruning is on. Merge proofs merge in turn, up a fixed *tower* of levels numbered 0 to 12, whose last level gives the *block proof* (A.8). A proof at any level, together with the digest of the statements that it covers, is a *stamp*.

That digest is the root of a Merkle tree over the cells' statements. So a miner who finds a conflict inside an aggregate can drop any subtree, by showing its digest in place of its cells. This *cut* takes 32–44 bytes and no proving. Aggregates do not hide how they were made: the cuts show, and so does the shape of the tree.

### Every cell carries a ciphertext

A cell's first output always returns to its builder, who can derive it again from their own keys. The second comes with a KEM ciphertext if it pays someone, and with filler that looks the same if it does not. So a cell pays at most one payee. A wallet finds its payments by *scanning*, which means trying to decrypt every cell.

Sapling and Orchard give an account any number of unlinkable *diversified* addresses for the price of one trial decryption. [Our diversified KEM](../delivery/lwe-diversified-addresses.md) does the same on Module-LWE. An account has one short secret $s$, and each address is a fresh set of rounded samples $As+e$. The addresses look unrelated, yet all their ciphertexts decode under $s$, so one trial covers them all (A.3). We use the parameter set L34, in which an address takes 1,507 bytes and a ciphertext 1,488.

![The device signs for the host, which sends cells and their proofs to aggregators. Aggregators make one proof for the block, validators check it, and archives and index holders serve blocks to wallets and absence paths to aggregators.](figures/cell-design-1.svg)

### Two ways to call BLAKE3

BLAKE3's keyed compression takes a 32-byte key and a 64-byte block. Putting data in both lets one call hash 96 bytes, and a cell built that way needs 634 calls in place of 826. We call this the *keyed-data mode* (A.12). It asks more of BLAKE3, such as collision resistance when the attacker chooses the key. Our default is the *standard mode*, which uses BLAKE3 only through its public interface (A.2), and the figures in the main text are for that mode unless they say otherwise.

Most of the long proofs are written for the keyed-data mode. [A companion page](cell-standard-blake3-mode.md) proves their standard-mode counterparts for the ledger, the tower, the signature and privacy against classical attackers. C.2 lists the few results that are proved for the keyed-data mode only. Our bounds assume that keyed BLAKE3, called as each mode calls it, [acts as a random oracle](hash-modes.md).

### What replaces each use of curves

| Job | Tachyon | Cell design |
|-|-|-|
| Balancing values | A 32-byte commitment per action, and a 64-byte signature | A sum inside the circuit, and a 32-byte link per extra cell |
| Authorizing a spend | A rerandomized key and a signature, 96 bytes per action | A signature inside the proof: 330 hash calls, and nothing on chain |
| Proving a payment | Folded steps, with further steps to rerandomize the proof | One zero-knowledge proof per cell, made in one piece |
| Showing absence from pruned history | Proofs by a sync service, per note and epoch | Proofs by anyone after broadcast, 126–174 hash calls per nullifier |
| Combining what merged proofs cover | A few proof steps | A Merkle tree of statements |

## The life of a payment

1. **Address.** The payee's host makes an address from a viewing key, which cannot spend, and the device can show a 32-byte fingerprint of it. There is no date, counter, directory or handshake. The address stays payable until a branch changes the KEM or retires that kind of account.
2. **Build.** The payer's host lays out the cells. It derives all their randomness from fresh bytes, a secret key and the whole request, so that two different requests get independent randomness even if the bytes repeat.
3. **Approve.** The host writes the payment in its log. The device recomputes each nullifier, output and payment ciphertext in the actions that it signs for. It shows the inputs, the value kept, the payees, the cap, the deadline and any outflow that it cannot explain. If the user approves, it signs.
4. **Prove.** The host proves each cell at the newest anchor and broadcasts the transaction. If the version expires, it can prove again without the device.
5. **Aggregate.** Anyone verifies and merges proofs. A miner cuts out conflicts and compresses the rest into one block proof.
6. **Validate.** Validators check that proof, record the nullifiers, deduct the fees and append the new notes to the tree.
7. **Receive.** Any copy of the payee's wallet reads ranges of blocks and tries each cell, in any order. The note can be spent after 11 to 18 blocks, once the wallet has read every block.

The log in step 3 is there for retries. Suppose that a payment seems to have failed and the user tries again. If the retry spends other notes, both may be mined, and the user has *paid twice*, with two valid transactions and no double spend. So the user marks the request as a retry of the logged one. It then spends the same inputs, so that the two conflict, or else waits until the first is dead (B.7).

Some ways to pay twice remain. A repeat that the user does not mark spends other notes. The wallet refuses it if it recognizes the payee's address, but the user can override that. A wallet that has lost its log, or a clone that never had the entry, can pay twice while the first approval lives. Since the deadline is hidden, a restored wallet has to assume a day. A wallet that starts its scan too late in the chain can also pay twice (B.13).

The wallet's notes, by contrast, come back from the seed, given an *archive*, a node that keeps every block. A shared account also needs a backup that lists its members, which the user checks on the device (B.2, B.10).

## Costs and trade-offs

[Our Rust prototype](../../code/shared/cell-prototype/README.md) has the cell circuit, the tower, the ledger, the tries, delivery and the wallet. It runs on x86 processors with AVX-512, which it needs even to verify, and has a placeholder for Zcash's public coins, the *transparent pool* (Appendix G). Its [sizes](../../code/shared/cell-prototype/counts.out) and its [times on one core](../../code/shared/cell-prototype/times.out) are these.

| Task | Time | Result |
|-|-|-|
| Proving a cell | 0.07 s | 59 kB |
| Merging, in batches of 512 | 9 ms per cell | |
| Merging a lone pair | 0.3 s | 68 kB |
| Making the block proof | 0.7 s | 60 kB |
| Validating a block of 511 cells | 14 ms | |
| [Scanning one cell](../../code/systems/cell-design/scan.out) | 69–128 µs | |

Signing comes on top. On an emulated Cortex-M4, [the signer's firmware](../../code/signing/one-call-device-signatures/device/cycles.out) takes 70 million cycles and 20 kB of RAM. The device then sends its 16 kB signature to the host. A session that pays someone else also runs the KEM's self-test, which in the prototype's form we estimate at over 5 billion cycles (B.10).

### The scan is the main cost

A transaction's *body*, which is everything but its proofs, takes 2,250 bytes for one cell, not counting the header (A.6). Two thirds of that is the ciphertext. Every wallet reads every body, so we compute the following daily downloads. They leave out headers, transparent traffic, the mempool, block proofs (69 MB per day) and mints, which add up to 39 MB per day with or without a server (Appendix E).

| Transactions per second | 1 | 100 | 50,000 |
|-|-|-|-|
| A wallet on its own | 194 MB | 19 GB | 9.7 TB |
| With a detection server | 26 MB | 2.6 GB | 1.3 TB |

A *detection server* is given the key that opens the account's KEM ciphertexts, and does the trials itself. It learns when payments arrive, links the account's addresses and can read payments to any address that it knows (B.8). Even with its help, the wallet's reading stays linear in everyone's traffic, and the time that it allows per cell does not fall.

A server need not learn so much. In the oblivious message retrieval of [Liu and Tromer](https://eprint.iacr.org/2021/1256) it scans under homomorphic encryption, learns nothing about which messages match, and at their parameters returns a few bits per message scanned. The price is a clue of under 1 kB on each payment, a clue key of 133 kB that payers must obtain, a detection key of 129 MB to upload, and homomorphic work on every message for each wallet. The fuzzy message detection of [Beck, Len, Miers and Green](https://eprint.iacr.org/2021/089) hides the matches among decoys instead. This design uses neither. With either, a wallet under its rules would still read 200 bytes of each cell to find its change, follow spends and compute paths (B.8). [Chapter 9](../../09-delivery.md) compares the ways of finding payments.

The download is the larger cost, and at 100 transactions per second a phone needs a node at home or a detection server (B.8). At one transaction per second, a wallet on its own reads 5.8 GB per month and spends 6 to 11 seconds of a server's core per day on the trials of one account. And the traffic need not be honest. On the first branch, spam at the minimum price can force up to 21.2 GB per day on every wallet, and a wallet cannot spend until it has read it all.

Some of this cost is forced. Suppose that a payment is a single message that does not depend on the chain, that payees do not register, and that no helper holds a secret. Then [lookup tags cannot replace the scan](../wallets/memoryless-wallet-barriers.md) while the payee stays hidden. Whether some cleverer index can do so at a usable size is open (Appendix F).

### Pruning moves the history elsewhere

At 100 transactions per second, the full set of nullifiers grows by 0.2 TB per year. With pruning on and updates arriving promptly, [we compute](../../code/sets/static-nullifier-exclusion/costs.py) that validators keep 0.29 GB of nullifiers, beside 2.2 GB of recent bodies. The window is that small partly because anchors live only 64 blocks. But index holders store 0.18 TB more of keys each year, and every spend needs one of them to answer. With or without pruning, validators also hash every new note into the tree.

### Beside Tachyon

By [our count](../../code/shared/tachyon-sizes/tachyon_sizes.out), a merged Tachyon payment with two new notes keeps 0.77 kB on chain, plus its memo. With a 512-byte memo on both sides, our body is 1.75 times as large, or 1.5 times if Tachyon makes a third note for the fee. Our memo field is always present, so against a payment with no memo the factors are 2.9 and 2.3. Tachyon adds a KEM ciphertext of 0.8–1.6 kB at a first contact, and with equal memos such a payment is about as large as ours, or larger.

Our block proof is 60 kB no matter how many cells it covers, since the last level's shape is fixed, against 17.7 kB in Tachyon for each 1,820 payments that make three notes. The bytes would tie near 6,200 cells per block, or 82 transactions per second.

Our wallet proof is 59 kB per cell. A Tachyon wallet sends a compressed proof of 6.2 kB, which an aggregator can merge. Our merge proofs range from 68 to 371 kB and can be merged again, while Tachyon's aggregators pass merged work to each other as an uncompressed proof of about 145 MB. Tachyon's proof also does more than ours. It can be made before the user signs, lifted and rerandomized, and its anchor lasts two epochs.

### Beside the registry design

The registry design has the same base prover and tower, with stateful wallets, evolving nullifiers and a different signature.

| | Registry design | Cell design |
|-|-|-|
| On-chain bytes, without the block proof | 342 plus any memo text, and 1.3–2.1 kB for each new payee | 2,250 with the memo |
| Wallet proof | 89 kB, in 0.23 s | 59 kB, in 0.07 s |
| The wallet must keep | Counters, and a record of its past queries | A log of pending approvals |
| Address | A short handle that expires, and a handshake | 1,507 bytes, reusable, with the payee offline |
| A transaction shows | Its numbers of inputs, outputs and parts, and its memo's length | Its number of cells, anchor and transparent items, and its place in the aggregate |
| A retry is unlinkable from a dropped attempt | [After 129 epochs](../sets/routed-nullifiers.md), or 1.3 years | Never |

The number of cells still says something. More inputs, more payees, co-payers and retries can all raise it, and a threshold of $t$ needs at least $t/2$ cells.

## What it rests on

### The ledger is safe, given witnesses

The first theorems hold *given witnesses*: they take each accepted proof's witness as handed over. *Supply integrity*, that no value is created, then follows from collision resistance (Theorem 1). So does the fact that no nullifier is accepted twice, even under pruning (Theorem 4). *Spend authority*, that only approved spends pass, fails only with a collision, a preimage of zero or a forged signature, whatever the host does (Theorem 2). And if a device approved a payment to an honest address and it is mined, the payee's own full scan finds it, unless the KEM fails to decrypt (Theorem 3). That needs devices and wallets to compute the KEM exactly as its text says (A.3), and to hold the same table of versions and branches (B.2), with no two KEMs under one identifying byte (B.5). The transparent pool is a parameter of the design, and every statement that involves it takes the assumption in A.6.

Lean checks symbolic models of the ledger and the wallet, with ideal hashes and with unforgeability assumed. The two models are not joined, and they do not follow the appendices clause by clause (C.12).

### From witnesses to proofs

Real blocks hold proofs, and two more things are needed to reach them. The first is *correct circuits*, whose constraints express the stated relation. We check this mechanically, with [checkers that are proved sound in Lean](../../lean/systems/cell-design/README.md) and largely run as compiled code (C.12). They leave out the algebra inside the signature check, and they compare the verifier inside a merge only with a program that we assume to be right.

The second is extracting the witnesses through the tower. Each level, taken alone, has an extractor in the random-oracle model. The trouble is that the level above computes the same hash in a circuit, which leaves the random-oracle model ([Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728)).

So we assume, at each level, that any attack has a counterpart in which that level's hash is a random oracle. We call this the *recursion heuristic*. It is close to the conclusion that we draw from it. What Theorem 0 adds is the accounting: an attack that treats one level's hash as a black box reduces to an attack on the level below, and the errors of the levels only add. The preimage-proof signature is itself a Fiat–Shamir proof checked in a circuit, so spend authority takes one more such step.

### Privacy

A proof of privacy has to replace real proofs by ones that use no wallet's secrets. We use the technique of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010): the cell circuit also accepts a preimage of the all-zero digest, the *simulation trapdoor*. Nobody generates a secret for this, since the target is a public constant. Privacy assumes that such a preimage exists. Soundness assumes that nobody finds one, since whoever did could forge proofs.

Theorem 5 compares two runs of the wallets that leak the same things, such as numbers of cells, anchors, timing and repeated nullifiers, and bounds the advantage in telling them apart. It takes any revealed keys as revealed from the start, and transparent keys as public. Such a theorem is only as good as its list of what leaks. We assume that the game describes every branch that a wallet takes and every value that it sends, since a missed one could tell two runs apart at once. Three items of our list, and one keyed identifier in the wallet's log, lie outside the proof (C.9).

The classical form of the theorem is proved in both hash modes. [The quantum form](../delivery/delivery-kem-quantum.md) is proved for the keyed-data mode only, and leaves out retries, the enrollment of shared accounts, payments laid out by the attacker and one kind of viewing key.

The KEM reduces to two published Module-LWE games, one for the account's secret and one for the sender's randomness (C.10). For set L34 the [core-SVP estimate](../../code/delivery/lwe-diversified-addresses/sizes.py) gives them block sizes 937 and 624 under the primal attack, against 624 for ML-DSA-65.

The second reduction loses a factor that grows with the numbers of addresses and payments, and the block size makes no allowance for it. To see the scale, model the advantage as running time divided by the core-SVP cost, which at block size 624 is $2^{182}$ classical or $2^{165}$ quantum operations. If each of $2^{40}$ addresses is paid once, [we compute](../../code/systems/cell-design/losses.out) that this term of Theorem 5 reaches 1 near $2^{140}$ classical operations, or $2^{60.6}$ quantum ones in sequence. With $2^{64}$ addresses and $2^{64}$ payments to one of them, it does so near $2^{52}$ classical operations, fewer than the payments themselves. For set L35 (A.3) the three figures are $2^{209}$, $2^{91.9}$ and $2^{121}$. They leave out the time that the reductions spend on simulating oracles. With that time, the quantum bound says nothing at $2^{64}$ queries for either set (C.10).

### The assumptions together

| Property | Rests on |
|-|-|
| Supply integrity | Collision resistance of BLAKE3 under public keys, BLAKE2b and cSHAKE; that nobody finds a preimage of the all-zero digest; correct circuits; the soundness of each level of proof; Fiat–Shamir for the folds of A.8, which defer part of each check; the recursion heuristic |
| Spend authority | The above; one-wayness of keyed BLAKE3; one more heuristic step; cSHAKE and the derivation of transparent keys as random oracles, since keys come from one seed; firmware without faults; the assumption on the transparent layer (A.6) |
| Hiding which note is spent, and the change | BLAKE3 as a PRF, and as a hash with no likely output; the other hashes as random oracles; that a preimage of the all-zero digest exists; witness-indistinguishable proofs; honest hosts whose branches and data flow the game describes (C.2); spend authority, while wallets run; the KEM, for change in a cell's second output |
| Hiding who is paid, and what | The row above, and the KEM, so Module-LWE at our parameters |
| Liveness | An archive and an aggregator; under pruning, provers of updates and a holder for each shard |

### What the bounds come to

We size hashes and proofs for [profile P1](../../conventions.md#security-bounds), which aims at $2^{128}$ classical and $2^{64}$ quantum queries. On this page, "$`n`$ bits" means that our bound on an attacker's success reaches 1 at $2^n$ queries to ideal hashes. The figures leave out the Module-LWE terms, which a count of queries does not measure.

| Our bound on | Classical bits | Quantum bits |
|-|-|-|
| Supply integrity and spend authority | About 122 | 62.8 |
| Privacy while wallets run, at advantage one half | About 122 | 62, in the keyed-data mode |
| Delivery, against a member of a shared account who picks its KEM seed | 93 | 44 |

The first row is for $2^{40}$ cells, one signature scheme and no transparent keys. It grants the recursion heuristic with no loss, correct circuits, the computed errors of the proof system and, for spend authority, an assumption on the firmware. It is [computed](../../code/systems/cell-standard-blake3-mode/figures.out) from Theorem E of [the page on the standard mode](cell-standard-blake3-mode.md), and holds for the class of attackers described in C.11. At success one half, its figures are about half a bit lower. The classical one rises to 125.8 if a long hash input is charged by its number of blocks, which is one more heuristic.

The second row counts only forged spends and hash collisions, and C.11 has the other terms. The term for contents under a hidden address key gives 69.2 quantum bits with an ideal compression function, and 50.5 without one. The bound also has terms that do not depend on the attacker's work. One is $2^{-23}$ at $2^{40}$ proving attempts, for the prover of A.3, which keeps its seed after an abort (C.9). The row's quantum figure and the 44 come from sketched calculations.

The last row is where our bound on decryption failures becomes vacuous, and so stops ruling out a stranded payment or a false proof of delivery (C.10).

These figures take keyed BLAKE3 at the generic strength of its 256-bit key. Its designers claim 128 bits. From that claim alone, our reductions give 97 classical bits for $2^{30}$ signing keys, and 82 for hiding nullifiers and the prover's randomness, a figure that must also cover the honest wallets' work.

One short value in our design allows a real attack. A shared account is named by a 16-byte index, which its members derive when they enroll. An attacker who relays between two enrollments can match their indices with $2^{64}$ hashes, or $2^{43}$ quantum queries, and so gain the view of the new account that results. Where the index is known, it also adds a term to the privacy bound. That term reaches 1 at 123 classical and 60 quantum bits with one shared account per seed, and at 97 and 47 at worst (C.11). B.2 describes a 32-byte index that would raise the relay's cost to $2^{128}$ hashes.

### The device, the log and liveness

Given that keyed BLAKE3 is one-way in its key, the signature is unforgeable in the random-oracle model, for $2^{64}$ signatures per key on a device without faults. That is proved in both hash modes (C.10). The signer hides its key under random masks, and one reuse of them gives the key away.

A.4 describes four attacks that recover the signer's key. Three take repeated randomness, with one fault, the running time of many faulted runs, or two builds that share a digest. Against these, the rules bind the masks to the whole firmware and to randomness that the device draws itself, though we have not proved that fresh randomness stops the attack on running time. The fourth takes 256 approvals with one precise fault in each, and no rule prevents it.

Lemma ML shows that an attacker gains nothing, short of a hash collision, by making a host lose its cache, run from a copy or roll back to an old one. It does not cover the log. Lemma Y gives conditions under which a logged payment and its retry cannot both be mined. The ledger theorems extend to hosts that keep a log, and a user can waive the waits and refusals that an entry causes once its deadline has passed, both under the conditions of Proposition L of [the specification](cell-specification.md). How much the log's choice of a plan shows is open (C.3).

Liveness needs aggregators. A block has room for only two unmerged cells, so without them, policies with $t>4$ cannot spend at all. A miner who does not merge proofs takes what an aggregator offers, which lets aggregators, and relays that make cuts, censor with no hash power (A.10). Under pruning, spends also stall if their shard has lost all its holders.

## Defaults and alternatives

The design has four *slots*: the proof system, the signature, the KEM and the way that nullifiers are checked. The ledger theorems use only each slot's interface, while privacy and the bit counts depend on what fills it (A.3). Appendix E has the costs behind the following choices.

**The KEM.** Of our KEM's five parameter sets with Gaussian errors, L34 is the one whose failure rate, computed for exact sampling, is below $2^{-256}$. Some others have shorter ciphertexts, and the rules do not fix a set. The prototype also runs on ML-KEM-1024, with a 2,378-byte body. Our wrapper for it gives an account eight keys, so a scan makes eight trials, and the account's addresses fall into eight linkable classes. A third choice, [our eight-sample KEM](../delivery/lwe-diversified-addresses.md), keeps diversified addresses and reduces to the Module-LWE instance of ML-DSA-87. Its ciphertext is 896 bytes longer than L34's, and its reductions lose factors of $2^{69}$ for keys and $2^{129}$ for senders when all counts reach $2^{64}$. L34's classical reductions lose nothing for keys, and [the same](../../code/systems/cell-design/losses.out) $2^{129}$ for senders.

**The signature.** Checking ML-DSA-87 inside the proof gives the device a standard signer and removes the signature's heuristic step, though we only sketch its theorem on this tower (C.10). The price is a larger circuit, which takes longer to prove and to merge. Letting all keys share a matrix makes it smaller, under a further hypothesis. [The standard-parts design](standard-parts-design.md) builds a whole ledger on this signature.

**The hash.** Counted in [the words that a prover commits](../../code/zero-knowledge/hiding-binary-iop/hashes.out), TurboSHAKE256 and SHAKE256 cost 1.6 and 3.1 times as much per call as BLAKE3. Their calls take more input, so a Merkle path would cost 0.8 and 1.6 times as much.

**The block proof.** [A further layer of proof](../recursion/keccak-layer-tower.md) would shrink it to about 15 kB, by our estimate, and make it much slower to prove and to check. It rests also on Keccak, SHA-256 and an assumption of that page, and it lies outside our bounds.

**The security profile.** Profile P2 aims at $2^{128}$ quantum queries. At the registry design's size it [takes](../../code/zero-knowledge/hiding-binary-iop/hashes.out) 4.9 times the proving time and 3.2 times the bytes, and [we estimate](../../code/systems/cell-design/traffic.out) nearly 100 times the aggregation. The cell design at that profile is a sketch. It needs wider digests from genesis on, and none of our bounds for the KEMs reaches it.

## Variants

### Signing the anchor and the fee

Much of the wallet's complexity comes from letting an approval outlive its version. In the *signed-anchor variant*, the device signs the anchor and the fee, and consensus ends every approval 64 blocks after its anchor. The circuit and the body stay the same, and the log becomes shorter. A retry that names its earlier attempt then [cannot be mined beside it](../zero-knowledge/cell-privacy-standard-mode.md), given that the hosts are honest, that each transparent coin is spent once and that the wallet's scan did not start too late. That result needs no heuristic about proofs.

The host can no longer prove again or follow a rising price. Signing, proving and relay must fit into 30–39 minutes, and that takes a change to the relay rule. So a slow quorum can enroll and receive, and then be unable to spend.

### Delivery with no ciphertext

If the payee can answer each request, no ciphertext need reach the chain. The payee hands the payer a key that its own viewing key can derive again later, in person or over a link secured by a KEM. A body without its ciphertext has 762 bytes, about a third of 2,250. The scan stays linear, on shorter records, and static addresses and offline payees are lost.

This is a sketch, with no proof of safety or privacy. The two users must compare their screens at every payment, and in person a payee can probe recent amounts. Over a remote link, anyone who holds the payee's contact data, such as a viewer or a past host, can answer for the payee and be paid, or read or strand the payment. Values that repeat on such a link tie requests together and identify payees. A payment can also strand at an upgrade, and a restored wallet can pay twice with no limit in time. The payee's answer fixes part of the payer's cell, and what follows from that is open.

### Neighboring designs

[The sealed-cell design](sealed-cell-design.md) keeps these notes, nullifiers and ciphertexts, and splits the cell's proof into one for value and one for spend authority. [The oracle-free variant](end-to-end-theorem.md) removes the recursion heuristic, for classical attackers, by having validators derive the proofs' challenges from digests on chain.

[The lattice-node design](lattice-node-design.md) follows Tachyon's architecture with Module-SIS folding. It gains pruning from the start, lifts, hidden quorums, retries that become unlinkable, and a device that never proves. Its wallet proof takes 286 kB against our 59, its aggregation takes 81 ms per payment against our 9, and its work grows with a note's age. [The hash-node design](hash-node-design.md) runs the same architecture on our proof system, and [the recursive design](recursive-design.md) also has hash-based proofs and evolving nullifiers.

## Open problems

- **A thinner scan.** Can a stateless wallet find its payments with sublinear reading, or even much less per cell, at a practical size and without a server that works through every cell for it?
- **Retries.** Is there a rule that serves slow signers without a day-long log? How much does the log's choice of a plan show, and does privacy hold when keys are revealed adaptively?
- **Censorship and relay.** Unless many miners merge proofs themselves, an aggregator can censor. Our relay rule does not prevent this, and it passes almost no aggregate small enough for a block. We also have no bound on the cuts that a miner can be forced to make (A.10).
- **Payment for services.** Nothing pays archives, index holders or aggregators. At high load, a minimum price that deters spam also burns much of the supply (A.9).
- **A hardened signer.** The device needs resistance to faults and to power analysis.

Behind these lie the things that curves do and that this design does without, such as merging proofs without verifying them, rerandomizing a proof without proving again, and adding short commitments. We state [eight conjectures](../../13-open-problems.md) on what such objects must cost under post-quantum assumptions.

## Appendix A. The ledger core

This appendix gives the rules that validators enforce, at profile P1. Sections 1 to 5 of [the cell specification](cell-specification.md) state the same rules more briefly. Keys, delivery, the wallet and the device lie outside consensus and are in Appendix B.

### A.1 Notation

- A *word* is a little-endian 64-bit integer, and $[a,b,\ldots]$ is a list of words. Every integer hashed in a circuit is one word, apart from the one-byte suffixes in the nullifier. Comparisons check their carries.
- The prover treats words as elements of $\mathrm{GF}(2^{64})$ and draws challenges from $\mathbb{F}=\mathrm{GF}(2^{192})$.
- A *hash call*, or just a *call*, is one BLAKE3 compression proved inside a circuit. A *core-ms* or a *core-second* is that much time on one processor core.
- Heights count from genesis. $y$ is the height of the block being validated, $h$ is an anchor's height, and the epoch of $y$ is $\lfloor y/4096\rfloor$.
- A *branch* is a consensus branch id with its constants. Branches start at multiples of 64, and $A$ is the first height of the branch of $y$.
- A transaction has $m$ cells. Action $a=2i+j$ is action $`j\in\{0,1\}`$ of cell $i$. It spends one note, makes one note and checks one signature.
- $X$ denotes a transaction's *transparent items*, its inputs and outputs in the transparent pool.
- To *file* a nullifier is to record it as spent.

The cell specification uses other letters for a few things.

| Section | Here | In the specification |
|-|-|-|
| A.1 and A.9 | Height $y$, load counter $\xi$ | $t$, $y$ |
| A.2 and A.5 | $\mathrm{Exp}$, $\hat{x}$, $\omega_x$, $`k_{\lambda}`$, depth $d_B$ | $\mathrm{Ex}$, $x'$, $s_x$, $kn$, $d$ |
| A.3 | Diversifier $\delta_v$, Release, wallet proof | $d$, Rel, cell proof |
| A.11 | $\kappa$, $\sigma$, $P$, Absent, Update | $c$, $s$, $F$, X, U |

### A.2 Hash functions and constants

Circuits compute only BLAKE3. This section describes the standard mode, which calls it through its public interface, and A.12 gives the keyed-data mode. A chain keeps one mode from genesis on.

**Domain hashes.** Most uses of the hash belong to a *domain*, which fixes a public key. $`H_{\mathrm{dom}}(x)`$ is BLAKE3's `keyed_hash`, with a 32-byte output, under the key $`K_{\mathrm{dom}}`$ given by `derive_key("pq shielded " || network || dom, "")`. Some domains share a key, and `dom` in this derivation is then the name in the first column of the table below. The hash costs $\lceil|x|/64\rceil$ calls, plus one for each 1,024-byte chunk after the first. $`\mathrm{KH}_k(x)`$ is `keyed_hash` under a key $k$ that is part of the witness, and $`\mathrm{XOF}_k(x)`$ is its extended output.

We want any confusion between two values to yield a collision under one fixed key, since that is what we assume to be hard. Four rules keep the uses apart.

- Two kinds of value that can meet at one position, such as a trie's leaves and its inner nodes, share a key and differ in length. Elsewhere the position fixes the function.
- The inputs of the hashes inside proofs, folds (A.8) and signature proofs are whole words. Inputs under a witnessed key never are: they have 33 or 60 bytes. So a prover who chooses such a key cannot make the two kinds of call coincide.
- The chunk counter, length and flags of a call are constants of the circuit. The exception is the signature's grinding nonce, which is checked to be below $2^{32}$.
- No ledger rule needs collision resistance across keys, or of a call under a secret key.

**Coset commitments.** The usual way to hide a value is to hash it beside a random salt. That treats the hash as a PRF keyed through its message, and we would rather ask only for a PRF under its key. With a much longer uniform mask, hiding needs no such property.

Let the value $w$ have 4 words and the mask $\omega$ have 12. Let $`\gamma_0,\ldots,\gamma_{14}`$ be constant words, the output of the hash $H_2$ (below) on a tag and the network. Over $\mathrm{GF}(2^{64})$, for $`0\le p<4`$, put

```math
(T\omega)_p=\sum_{l=0}^{11}\gamma_{p+l}\,\omega_l,\qquad\mathrm{Com}_{\mathrm{dom}}(w;\omega)=H_{\mathrm{dom}}\big((w\oplus T\omega)\,\Vert\,\omega\big).
```

This is a variant of the commitment of [Halevi and Micali](https://doi.org/10.1007/3-540-68697-5_16), with one public matrix for all uses. [Unruh](https://eprint.iacr.org/2015/361) states theirs as Definition 18, and notes that Damgård, Pedersen and Pfitzmann found an almost identical one independently and earlier. Ours costs 2 calls, since $T$ is linear. The map from $(w,\omega)$ to the hash's input is injective, so collision resistance fixes both.

To see why it hides, let the mask vary. The input then ranges over one coset of a 768-dimensional subspace of the 1,024-bit strings, and $w$ picks the coset. The subspace was drawn independently of the hash, and each coset has $2^{768}$ points against only $2^{256}$ possible outputs. So for almost every $\gamma$, the hash's outputs have nearly the same distribution on every coset. Lemma C in C.2 makes this exact for fresh uniform masks.

Only two uses still put a secret in a hash's block as a PRF key. They are the 16-byte salt $s$ of A.6, and the six calls from key leaf 15 to the policy (A.5).

**The expander.** Wallets keep their secrets at 32 bytes and stretch them when they need a mask. For a 32-byte secret $x$, $\mathrm{Exp}(x)=(\hat{x},\omega_x)$ is $H_2$ of $x$ under a tag that names its kind, the network, the hash mode and the mask's length. The key $\hat{x}$ has 32 bytes and the mask $\omega_x$ has 96.

The expander runs outside the circuit, which takes both parts as free witnesses. It applies to four secrets of A.5: the nullifier key $nk$, the blind $bl$, the note randomness $rcm$ and a link's salt. Devices, wallets that open a note, provers, co-payers and verifiers of disclosures all read the 32-byte secret and apply $\mathrm{Exp}$ themselves.

**The domains.** The table lists the keys, for objects that are defined in A.5 to A.11. An entry such as "64, then 128" is a hash of 64 bytes followed by a coset commitment to the result.

| Key | Use | Input bytes | Calls |
|-|-|-|-|
| pl | Key leaf; filler leaf $`H_{\mathrm{plf}}`$ | 64; 32 | 1 |
| pn0 to pn3 | Nodes of the key tree, with pn0 just above the leaves | 64 | 1 |
| pol, msg | Policy; approval message | 48 | 1 |
| ow, pk, lk | Owner; address key; link | 64, then 128 | 3 |
| cm | Note commitment | 112, then 128 | 4 |
| leaf | Note leaf; empty leaf $`H_{\mathrm{empty}}`$ | 64; 0 | 1; a constant |
| nf | Nullifier: a coset commitment, with a mask from four hashes under witnessed keys | 33 each, and 128 | 7 |
| nt | Node of the note tree | 64 | 1 |
| td | Simulation trapdoor | 64 | 1 |
| st | Node of a statement tree, $`H_{\mathrm{sn}}`$ | 64 | 1 |
| st | Statement of a trie update, $H_U$ | 104 | 2 |
| st | Digest of a *cleared* cell, whose nullifiers are shown absent, $`H_{\mathrm{cl}}`$ | 168 | 3 |
| st | Statement of a cell, $`H_{\mathrm{stmt}}`$ | 320 | 5 |
| agg | Statement of a merge proof | 1,352 to 1,472, fixed by the circuit id | Up to 24 |
| qt | Trie leaf; trie node | 96; 64 | 2; 1 |
| kd | List of $n$ trie keys | $32n$ | By length |

Any new kind of value under the key st takes an unused length. The *proof tags* are the proof and fold keys of A.8, together with the key agg.

**Hashes outside the circuit.** No circuit of the ledger core evaluates the following functions. Their inputs are encoded injectively. Every use has its own tag, which names the network, except that the blind $bl$ has one tag for its two uses.

- $B_2$ is personalized BLAKE2b-256. It makes identifiers, the registry digest and the lists in a block header. Lists are prefixed with their length.
- $H_2$ and $G$ are cSHAKE256 under different customization strings. Wallets use them for derivations.
- $F(k;\mathrm{tag},x)$ is $H_2$ used as a PRF, cut or stretched to the length needed.

These values keep a full 32 bytes: labels, account names, view seeds and roots, request ids, upgrade words, nullifier keys, note randomness, note keys, address tags and address fingerprints. The KEM seed of a payment is cut to its canonical form.

**What is assumed.** Given witnesses and an unforgeable signature, ledger safety uses collision and preimage resistance of `keyed_hash` under one fixed public key, and collision resistance of the hashes outside the circuit. The first two are BLAKE3's stated claims, read under a public key. Privacy adds that keyed BLAKE3 is a PRF under a secret key.

The rest of the argument asks more of BLAKE3. Fiat–Shamir and extraction treat it as a random oracle, and recursion is heuristic. Privacy assumes that some input hashes to zero, for the simulator, and that no output of a commitment is likely, which follows from preimage resistance at every target. It also takes the two uses of a secret in the block as PRFs, and $H_2$ as a random oracle for $\mathrm{Exp}$ and $T$. C.2 states the assumptions, and Section 5 of [the page on the standard mode](cell-standard-blake3-mode.md) lists every one that goes beyond the stated claims.

**Constants.**

| Constant | Value | Remark |
|-|-|-|
| Epoch | 4,096 blocks | 3.6 days at 75 s per block |
| Anchors | At multiples of 8, and 11 to 64 blocks old | 6 or 7 anchors are live at a time |
| Deadline | From $h+64$ to $h+1216$ | Up to one day of proving again |
| Finality depth, fin | 128 blocks | How far a validator can undo |
| Depth $d_B$ of the note tree's block tier | 15 on the first branch | Binary, and may only rise. Our costs take 15 at 100 transactions per second and 24 at 50,000 |
| Depths of its epoch and chain tiers | 12 and 21 | Binary |
| Values | Below $2^{51}$ | In base units |
| Cells per transaction | At most 2,048 | Relay allows 64 |
| Policy | $1\le t\le n\le 15$ | $t$ of $n$ keys |
| Price $b$ per action | $`8\le b_{\mathrm{min}}\le b<2^{36}`$ | Follows the load counter (A.9) |
| Minimum price $`b_{\mathrm{min}}`$, price $b_X$ per transparent item, cap $B_c$ on cells per block | $`b_X<2^{36}`$ and $`1\le B_c<2^{32}`$ | Constants of a branch, whose values we leave open |

### A.3 The four slots

Four parts of the protocol can be swapped: the proof system, the signature, the *exclusion backend*, which keeps a nullifier from being filed twice, and the KEM. Each fills a *slot*, an interface with a list of requirements. One instance of each is live per branch. The signature slot has one circuit, which may accept several algorithms.

#### What every branch keeps

A note may be spent many branches after it was made. So whatever defines a note or its nullifier is fixed from genesis on:

- The domains pl, plf, pn, pol, ow, pk, cm, leaf, nf and empty, and the nodes of the note tree's block tier, with their keys.
- The words $\gamma_i$ with their field and order, $\mathrm{Com}$, $\mathrm{Exp}$ with its tags, the derivation of the nullifier's key and mask, and the fixed block behind a signer's public key $ak$ (A.4).
- The hash mode. It is named in the text of the *account version*, which fixes an account's signature algorithm and all its derivations (B.2).
- $H_2$, and the layouts of key leaf 15, $rcm$, $bl$ and $nk$ (A.5 and Appendix B).
- The layout and derivation of the upgrade word (A.5), and the rule that a signature algorithm's number selects one verifier.
- Three things in the cell relation (A.7): the value that rule S1 gives a note, the equation $\rho=nf_a$ of rule O, and the bound $t\ge 1$ on thresholds.
- The set of filed nullifiers.

A later circuit may replace an algorithm's verifier. But every note of an account made as in Appendix B must stay spendable by its algorithm, at the same value, and under the same nullifier and no other.

#### The proof system

The proof system offers four operations, which follow [our study of how proofs merge](../recursion/release-then-absorb.md).

- *Release* takes a statement $x$, a witness and randomness, and gives the digest $`d=H_{\mathrm{stmt}}(x)`$ with a wallet proof.
- *And* merges stamps, over a tagged tree of their digests. It may also check facts given in the clear, such as a nullifier's absence (A.11).
- *Cut* drops a subtree, with no proving.
- *Seal* makes the block proof.

A merge never has to hide the proofs that it takes. So the slot needs no way to add proofs together or to rerandomize them, and asks only for the following.

- An extractor recovers, without rewinding, one witness for each cell, fact or trie update that a proof covers. This must hold even beside a signing oracle, provided that the oracle never hashes under the proof tags of A.2.
- Wallet proofs are witness indistinguishable, for the relation of A.7 with its simulation trapdoor.
- The prover's randomness comes from 32 fresh bytes, through a PRF of the registry of circuits (A.8), the prover's build, the proof's shape, the statement, the witness and the number of the attempt. In the standard mode this PRF is a cascade of keyed BLAKE3 calls, whose first key $H_2$ derives from the fresh bytes.
- When it searches for a proof-of-work nonce, the prover takes the least one that passes. It ends an attempt whose challenges fail its tests for degenerate values, which zero knowledge needs, and it verifies its own proof before releasing it.

Theorems 1 to 5 do not need *simulation extraction*, which is extraction from a prover who has seen simulated proofs. That enters statement V2 of C.8, on proving a new version without its signatures, and through V2 the last clause of Lemma Y(b), on retries. The weaker statement V1, which covers only later anchors, does without it. The slot is filled by the tower of A.8.

#### The signature

A signature algorithm has a number $\mathrm{alg}$, a binding 32-byte key digest $ak$ and a fixed verifier circuit $\mathrm{Vf}$. Most of its requirements come from the device, which holds a seed and remembers nothing else. The device's keys must survive a firmware update, while two builds must never derive the same secret randomness for a signature (A.4).

- Key generation and signing need only the seed and the request. There is no counter, stored nonce or table.
- Key generation is deterministic and exact to the bit. Signing is either deterministic, or hedged with bits that the device draws, and safe when a request or those bits repeat.
- The scheme is unforgeable (multi-user EUF-CMA) for at least $2^{64}$ signatures per key.
- The signer never hashes under a proof tag.
- Keys hash the derivation path and the text of the account version, and never the firmware's build.
- The secret randomness that the signer derives for a signature also hashes a digest of the build, the message and 256 bits drawn by the device.
- The seed enters only $H_2$ and one hash that derives the transparent keys, the *transparent-key call*.

On each branch, $\mathrm{alg}$ fixes the parameter set. A verifier that replaces another keeps the text from which keys are derived and the function that makes them. It takes an unused parameter-set id, which enters every hash key of the signature's proof and all the randomness that the signer derives.

The default is the preimage-proof signature of A.4. A second instance is [ML-DSA-87 checked inside the proof](../signing/hidden-stock-signatures.md). Its key digest is defined for the keyed-data mode only.

#### The exclusion backend

An exclusion backend has a state, a test of whether a nullifier is new, and public facts that proofs can check. No value may be filed twice, whatever index holders, provers and miners do. A value that has not been filed must have short evidence of that, given one honest copy of its shard. There are two instances: the full set of nullifiers, which runs on the first branch, and the queued tries of A.11.

#### The KEM

The KEM delivers output 1 of each cell. It is *diversified*, meaning that many addresses share one secret, as in Sapling and Orchard. It is also *labeled*: a ciphertext is tied to the label $ad$ of its action, a value that occurs at most once on a chain (B.6). Consensus reads only the ciphertext's fixed length $|c|$.

An account has a KEM seed $sd$, derived from the *detection key* that it may hand to a detection server (B.3). Each of its addresses is named by a 16-byte *diversifier* $\delta_v$ and a 32-byte tag $sg$. The tag is a keyed function of the diversifier, and marks it as one that the account issued (D.1 of [the sealed-cell design](sealed-cell-design.md)). The secret that a ciphertext carries is the *sender's seed* $\mu_s$.

- $\mathrm{Addr}(sd,\delta_v,sg)=ek$ is the address's encapsulation key.
- $\mathrm{Enc}(\delta_v,sg,ek,\mu_s,ad)=c$ is deterministic. It refuses a seed $\mu_s$ that is not canonically encoded.
- $\mathrm{Dec}(sd,c,ad)$ returns $(\delta_v,\mu_s)$ or rejects. It is given the map from $\delta_v$ to $sg$, and checks its result by encrypting again. One run of it is a *trial*.
- $\mathrm{Lab}(\mu_s,c,ad)=\delta_v$ recovers the diversifier from the sender's seed, with no need for $ek$.
- $\mathrm{Fill}$ turns randomness into a filler $c$, for a cell that pays nobody.

Both sides then have the *note key* $k=G(\mathrm{note};\mu_s,ad,\delta_v,pk)$, where $pk$ is the address key of A.5. It gives the note's randomness and opens its value and memo (B.6).

Each KEM has a one-byte identifier, which addresses carry. Hashes take the longer *KEM id*, which is $H_2$ of that byte, the KEM's defining text and its tables.

The slot's requirements are these, and C.2 states them exactly.

| Label | Requirement |
|-|-|
| DK1 | An honest ciphertext fails to decrypt with small probability $\delta$, on average over keys |
| DK2 | Addresses show only which of them share $ek$, and $(c,k)$ looks like filler and a uniform key, even to an attacker who chooses labels and has one oracle that credits payments for all wallets together |
| DK2′ | The same holds beside a decryption oracle that withholds the seeds of challenges. Privacy and detection keys use this form |
| DK3 | Beside one note commitment $cm$, a pair $(c,ad)$ is valid for only one $(\delta_v,sg,ek)$ |
| DK4 | A trial takes constant work, whatever the secret and decoded values |
| DK5 | There is no counter or limit on use. We read the failure and collision terms at counts of $2^{64}$ |

We have three KEMs for the slot, all on Module-LWE. Our diversified KEM has the shortest ciphertexts, at parameters that we chose. Wrapped ML-KEM-1024 is built on the standard's algorithms, and gives up some unlinkability. Our eight-sample KEM keeps unlinkable addresses and reduces to the Module-LWE instance of ML-DSA-87, at a cost in bytes and time.

| KEM | Ciphertext, bytes | $ek$, bytes | An account's addresses |
|-|-|-|-|
| Our diversified KEM, set L34 | 1,488 | 1,408 | Are unlinkable |
| Wrapped ML-KEM-1024 | 1,616 | 1,568 | Fall into eight linkable classes |
| Our eight-sample KEM, set D87 | 2,384 | 2,464 | Are unlinkable |

#### Our diversified KEM

In LWE encryption, the public key is $As+e$, and a ciphertext is a pair $u\approx rA$ and $v\approx r(As+e)+\text{message}$. The receiver computes $v-us$, which is the message plus a little noise, and never looks at $A$. So an account can give every address its own $A$ and $e$ under one secret $s$, and a single decoding serves them all. [Liu and Tromer](https://eprint.iacr.org/2021/1256) make unlinkable keys in this way for oblivious message retrieval (their Section 9.3). Here the message is the sender's seed. The seed unmasks the diversifier, the diversifier names the address, and the receiver can then rebuild the whole ciphertext and compare.

We develop the scheme in [our page on diversified addresses](../delivery/lwe-diversified-addresses.md). Its letters are local to this subsection. Let $`R_q=\mathbb{Z}_q[X]/(X^{256}+1)`$ with $q$ prime, and let $\kappa_1$ and $\kappa_2$ be the ranks of the secret and of the sender's randomness. Let $\chi$ be a centered normal distribution of standard deviation $\sigma$, rounded to integers. All oracles are cSHAKE256 under the KEM id.

To save bytes, $`\mathrm{Rd}_B`$ rounds a coefficient to $B$ bits, with the help of $B$ pseudorandom bits and a public offset, and $`\mathrm{Lf}_B`$ lifts it back. Both maps give an exactly uniform output when all their inputs are uniform.

- *Key.* The secret $s\in R_q^{\kappa_1}$ has coefficients from $\chi$. It is drawn from $sd$ by a sampler that takes constant work.
- *Addr.* The matrix $A\in R_q^{\kappa_2\times\kappa_1}$ comes from $(\delta_v,sg)$, and the error $e$, with coefficients from $\chi$, comes from $(sd,\delta_v,sg)$. Then $`ek=\mathrm{Rd}_{B_k}(As+e)`$.
- *Code.* The seed $\mu_s$ has 247 bits, followed by 9 zero bits. The Reed–Muller code $\mathrm{RM}(6,8)$ turns it into a codeword $C(\mu_s)$ of 256 bits, one for each coefficient.
- *Enc.* The sender's randomness $(r,e_1,e_2)$ is centered binomial with parameter $\eta$, and comes from $(\mu_s,ad,\delta_v,sg)$ and a hash of $ek$. The ciphertext is $c=(u,v,x)$, where $`u=\mathrm{Rd}_{B_u}(rA+e_1)`$, $`v=\mathrm{Rd}_{B_v}(r\cdot\mathrm{Lf}(ek)+e_2)+2^{B_v-1}C(\mu_s)\bmod 2^{B_v}`$, and $x=\delta_v\oplus G(\mathrm{mask};\mu_s,ad)$.
- *Dec.* Decode $\mu_s$ from $\mathrm{Lf}(v)-\mathrm{Lf}(u)s$ and unmask $\delta_v$. Recompute $sg$, $ek$ and the ciphertext, and accept if it equals $c$.

Every step of Dec runs on every input, with no branch, index or division on a secret or decoded value. Even a sampling loop whose length depended on the decoded diversifier would give a decoding oracle, of the kind that [Guo et al.](https://eprint.iacr.org/2021/1485) turn into key recovery. A trial [takes](../../code/systems/cell-design/scan.out) 51 µs with AVX2, or 107 µs with SSE2, in the Rust prototype.

Every string of the right length is a ciphertext or a key, so Fill returns uniform bytes. No two addresses share $ek$, and a scan makes one trial per cell for the whole account.

**Parameters.** With Gaussian errors, as here, the scheme has five parameter sets, which trade bytes against the failure rate and the size of the lattice problems (Appendix J of [its page](../delivery/lwe-diversified-addresses.md)). We use L34, the only one of the five whose failure rate is below $2^{-256}$ with exact sampling, though the rules allow another. The table sets it beside two of the others, and C.10 gives the theorems for L34 and L35. All three have $q=65537$, and an address takes $|ek|+99$ bytes.

| | L34 | L35 | L24 |
|-|-|-|-|
| Ranks $\kappa_1,\kappa_2$ | 3, 4 | 3, 5 | 2, 4 |
| Noise $\sigma,\eta$ | 23, 2 | 23, 3 | 29, 2 |
| Bits $B_k,B_u,B_v$ | 11, 14, 4 | 11, 14, 4 | 10, 14, 4 |
| Ciphertext, bytes | 1,488 | 1,488 | 1,040 |
| Address, bytes | 1,507 | 1,859 | 1,379 |
| Failure rate $\delta$, with exact sampling | $2^{-278}$ | $2^{-204}$ | $2^{-205}$ |
| BKZ block size, for the account's secret | 937 | 937 | 623 |
| BKZ block size, for the sender's randomness | 624 | 860 | 632 |

The block sizes are [core-SVP estimates for the primal attack](../../code/delivery/lwe-diversified-addresses/sizes.py), against 624 for ML-DSA-65 and 863 for ML-DSA-87. The failure rates are bounds on the average over keys and over the public offsets, which [we compute in floating point](../../code/delivery/lwe-diversified-addresses/failure_gaussian.c).

The real sampler only approximates a Gaussian, to within statistical distance $2^{-193}$ (Lemma 4 of [the KEM's page](../delivery/lwe-diversified-addresses.md)), and counting its error raises L34's bound to $2^{-192}$. The theorems keep that error apart, since they pay it only once for each key or address, while they pay $\delta$ for every seed that an attacker tries.

We want $\delta$ so small because someone who holds an account's detection key can search offline for a payment that fails to decrypt. A member of a shared account may even pick the KEM seed, and for L34 our bound against such a member becomes vacuous at $2^{93}$ classical queries. C.10 has all these limits.

**Assumptions.** Hiding the payee and the contents of a payment rests on two Module-LWE instances, beside the hash terms of Theorem 5. We assume that both are hard at our parameters, since the published worst-case theorems cover neither.

The first is for the account's secret. Every address publishes more samples under $s$, so we use the decision problem of [Langlois and Stehlé](https://eprint.iacr.org/2012/090) (Definition 4.6), which allows any number of samples, with spherical Gaussian errors. The [Arora–Ge](https://doi.org/10.1007/978-3-642-22006-7_34) and BKW algorithms profit from many samples, the first when errors are narrow, as [Albrecht, Player and Scott](https://eprint.iacr.org/2015/046) survey. Our errors are wide. In L34 their width $\sigma\sqrt{2\pi}$ is 1.04 times $2\sqrt{256\kappa_1}$, the width that [Regev](https://doi.org/10.1145/1060590.1060603)'s reduction asks of plain LWE in that dimension. By published formulas, coded-BKW costs at least $2^{364}$ on this instance and Arora–Ge $2^{838}$, against $2^{274}$ for the primal attack (Section G of the KEM's page).

The second is for the sender's randomness. It is the game that [Bos et al.](https://eprint.iacr.org/2017/634) define for Kyber at $q=7681$, taken at our modulus.

For L34 and L35, with hashes as random oracles, we prove DK1 to DK3 against classical queries, in the games of [the delivery proofs](../delivery/cell-labeled-kem.md), and also [against quantum queries](../delivery/delivery-kem-quantum.md), where a lattice term falls under a square root. The reduction to the first instance loses nothing. One instance covers all wallets whose keys stay hidden, provided that they are marked as such at creation, and the case of adaptively revealed keys is open. The reduction to the second loses a factor of 1.09 times the number of addresses times the payments per address, and is used twice (Theorem D in C.10).

#### Wrapped ML-KEM-1024

With ML-KEM's own algorithms, each encapsulation key needs its own decapsulation. Our wrapper therefore gives an account $g=8$ key pairs and spreads its addresses over them. It calls only KeyGen_internal, Encaps_internal and Decaps of FIPS 203, and its seed $\mu_s$ has 32 bytes.

- *Key.* Pair $`j<g`$ is $(ek_j,dk_j)$, the output of KeyGen_internal on $F(sd;\mathrm{key},j)$.
- *Addr* returns $ek_j$ for $j=F(sd;\mathrm{scope},\delta_v)\bmod g$. A wallet that wants a particular $j$ redraws $\delta_v$.
- *Enc* sets $m'=G(\mathrm{coin};\mu_s,ad,\delta_v,sg)$, and runs Encaps_internal on $(ek,m')$ to get $(K,ct)$. The ciphertext is $c=(ct,w,x)$, with $w=\mu_s\oplus G(\mathrm{wrap};K,ad)$ and $x=\delta_v\oplus G(\mathrm{mask};\mu_s,ad)$. A payer also runs FIPS 203's check of $ek$.
- *Dec* decapsulates under every $j$, and each time recovers $\mu_s$, $\delta_v$, $sg$ and $m'$. It accepts the least $j$ to which that $\delta_v$ maps and under which encapsulation gives $(K,ct)$ again.
- *Fill* makes a throwaway key from its randomness and encapsulates to it. The other two fields are uniform.

A trial thus costs eight decapsulations and eight encapsulations. A *cheaper test* saves the encapsulations. It keeps the test that $\delta_v$ maps to $j$, and in place of encapsulating again it checks that $K$ is the first half of SHA3-512 of $m'$ and the hash of $ek_j$. It adds a collision term to the bound.

The ciphertext has $1568+32+16=1616$ bytes, and $\delta$ is the standard's failure rate, $2^{-174.8}$. The identifier byte is $32+g$. The KEM id is computed as for set L34 (below), from [a defining text](../../code/shared/cell-prototype/delivery/src/mk.txt) that fixes the tags and lengths above, and from empty tables. Built on ML-KEM-768, the same wrapper has 1,184-byte keys and 1,136-byte ciphertexts; built on ML-KEM-512, it has 800-byte keys and 816-byte ciphertexts.

Our eight keys sort an account's addresses into eight classes, and two addresses in one class visibly share $ek$. Unless the request for an address names its class, two addresses link with probability 1/8, and among four addresses some two link with probability 59%.

One step is exempt from DK4. ML-KEM expands its matrix by rejection sampling, usually in a time that depends on the public key. [Arriaga, Barbosa and Jarecki](https://eprint.iacr.org/2025/1399) study this for protocols that must keep a public key secret, and here the public key identifies the payee.

The wrapper is proved in the same models as our diversified KEM (C.10). The proofs cover all three ML-KEM sets, each with its own $\delta$, though with $2^{64}$ wallets and payments a rough estimate puts the classical bound's lattice term above 1 for the two smaller sets. They are in Section 2 of [the delivery proofs](../delivery/cell-labeled-kem.md) and Section 3 of [their quantum companion](../delivery/delivery-kem-quantum.md).

#### Our eight-sample KEM

This is our diversified KEM at [its eight-sample set](../delivery/lwe-diversified-addresses.md), D87. It needs only eight Module-LWE samples in its assumption, however many addresses an account issues, and that instance is ML-DSA-87's. Its reductions lose factors of $2^{69}$ for the account's secret and $2^{129}$ for the sender's randomness when all counts reach $2^{64}$. Its failure rate is $2^{-227}$ with exact sampling, and counting the sampler's error raises the bound to $2^{-170}$. Bad keys add a term of $2^{-128.2}$ per wallet.

The proofs are for classical queries, and C.10 says how far the bounds on failures reach. Against quantum queries, it is open whether the steps for Dec and for adaptively chosen diversifiers carry over.

#### Set L34, byte for byte

Dec accepts a ciphertext only if it can rebuild every bit of it. So if the payer's and the payee's implementations round one coefficient differently, the payment is mined and the payee never finds it. The KEM therefore has a short *defining text* that fixes every byte, and the KEM id hashes this text. The proofs are about the scheme that the text fixes, with its hashes as oracles. They apply to real programs, and Theorems 3 and 5 with them, under the following assumption.

**Assumption (one function).** Every honest host, device, server and verifier computes Addr, Enc, Dec, Lab and Fill exactly as the defining text says, on all inputs.

**The defining text** is the twelve ASCII lines below, each ending in one line feed. It writes `d` and `mu` for $\delta_v$ and $\mu_s$, `M` for the oracle that masks $\delta_v$, and `T` for the offsets that the KEM id fixes. `Chi` is the sampler for $\chi$. A coarse table `C1` settles nearly all of its values, and the rare *escapes* go to a fine table `C2`.

```text
DK L34. Integers and bit strings are little-endian; bit i of a string is bit (i mod 8) of byte floor(i/8). Pack_B writes values in order at B bits each. q = 65537, h = 32768, R = Z_q[X]/(X^256 + 1). Value i of any list is coefficient i mod 256 of entry floor(i/256). Inputs of other lengths than stated are refused.
Oracles. O(tag; x) = cSHAKE256(x, N empty, S = net || "/K/" || tag || "/" || id), id 32 raw bytes. O4(tag; x; 4n) = the n-byte outputs O(tag; byte i || x), i = 0, 1, 2, 3, concatenated.
T. Read O("T"; empty) as u32 words, each mod 2^17, keep those below q: the first 768 are Tu, the next 256 Tv.
Tables. p_i = Pr[|round(23 g)| = i], g standard normal; a_i = floor(2^31 p_i); C1[i] = a_0 + .. + a_i, i < 139; pe = 1 - C1[138]/2^31; C2[i] = floor(2^189 sum_(j <= i) (p_j - a_j/2^31)/pe), i < 400.
Chi(l; w), w of 4l + 384 B: l u32 words x_i, then 48 u64 words y_i. For j < 11, Y_j = 2^126 (y_j >> 1) + 2^63 (y_(16+j) >> 1) + (y_(32+j) >> 1) and f_j = the number of i with Y_j >= C2[i]. m_i = the number of n with (x_i >> 1) >= C1[n]. An i with m_i = 139 escapes; the j-th escape in index order, from 0, takes m_i = f_j if j < 11 and else keeps 139. Value i is m_i, negated if x_i is odd. The other 15 y words are unused.
Rd_B(y; j, t) = floor((2^B y + j + t)/q) mod 2^B for y reduced to [0, q); Lf_B(b; t) = floor((q b - t + h)/2^B) mod q; floor rounds down also below 0; both act by coefficient.
Key. s = Chi(768; O4("S"; sd; 3456)), sd 32 B.
X. O4("X"; d || sg; 8192) as u16 words, d 16 B, sg 32 B. A[i][j], i < 4, j < 3, is the element of R whose value at 3^(128 (2 rev(p) + 1)) is word 256 (3i + j) + p, plus 1, p < 256, rev = reversal of 8 bits. t = words 3072..4095.
Addr. w = O4("E"; sd || d || sg; 5888); e = Chi(1024; first 4480 B); jk = 1024 values of 11 bits from the last 1408 B; b_i = Rd_11(sum_j A[i][j] s_j + e_i; jk_i, t_i); ek = Pack_11(b), 1408 B.
mu has 32 B and bits 247..255 are 0, else Enc and Lab refuse. C(mu): w_0..w_3 = bit 0; p = 1; for n = 4, 8, 16, 32, 64, 128: g_i = bit p + i for i < n - 1, g_(n-1) = their xor, w_(n+i) = g_i, w_i = w_i xor g_i for i < n, p = p + n - 1.
Enc(d, sg, ek, mu, ad). b = ek unpacked. G = O4("Gc"; mu || ad || d || sg || 32 B of O("Hb"; ek); 2496), ad 32 B. The first 1024 B are 2048 values of 4 bits, each read as its number of ones less 2: r (4 entries), e1 (3), e2 (1). Then ju, 768 values of 14 bits, and jv, 256 of 4 bits. u_j = Rd_14(sum_i r_i A[i][j] + e1_j; ju_j, Tu_j); v = (Rd_4(sum_i r_i Lf_11(b_i; t_i) + e2; jv, Tv) + 8 C(mu)) mod 16; x = d xor 16 B of O("M"; mu || ad); c = Pack_14(u) || Pack_4(v) || x, 1344 + 128 + 16 B. Lab = x xor the same mask. Fill = 1488 uniform bytes.
Dec(sd, c, ad). z = Lf_4(v; Tv) - sum_j Lf_14(u_j; Tu_j) s_j in [-h, h]; L_256 = q - 4|z|. For n = 128, 64, 32, 16, 8, 4: L_n[i] = min(|a|, |b|), negated if exactly one of a = L_2n[i], b = L_2n[n + i] is below 0. Bit 0 = w_0..w_3 = [sum of L_4 < 0]. For n = 4, 8, 16, 32, 64, 128, with w as the last step left it: y_i = L_2n[n + i] + (-1)^(w_i) L_2n[i], g_i = [y_i < 0], i < n; if the xor of g is 1, flip g at the least i of least |y_i|; bits and w follow as in C, and bits 247..255 are 0. Then d = Lab, sg from the wallet, ek = Addr; output (d, mu) iff Enc gives c, else only reject, d and mu zeroed by mask. Every step runs on every input; no branch, index, loop bound, division or variable-time instruction depends on a secret or decoded value.
```

The identifier byte is 0x14, which is 16 plus the number of rows of `A`. Set L24 would get the same byte (B.5). Let `net = "pq shielded " || network`, as in the keys of A.2. Two digests then give the KEM id, and each is 32 bytes of cSHAKE256 with an empty function name.

- `tab` has the customization string `net || "/H/dk.tab"`. Its input is the table `C1` as 139 words of 32 bits, followed by the 400 entries of `C2`. Each entry takes three 64-bit words that hold 63 bits each, top word first. All words are little-endian.
- `id`, the KEM id, has the customization string `net || "/H/dk.id"` and the input `0x14 || tab || text`.

**Vectors.** These are for `net = "pq shielded test"`. Another network has another `id`, and so other offsets and vectors. Strings are in hexadecimal, `H` is SHA3-256, and the map from `d` to `sg` is constant at the listed `sg`. The *first S stream* and *first E stream* are the outputs of `O4` in Key and Addr for the first `sd`, `d` and `sg`.

- `Tu0` is the first four values of `Tu`, and `Tv255` is the value of `Tv` at index 255, its last.
- `dec.zero` and `dec.ek1488` give Dec's verdict and its inner `d` and `mu`, before they are zeroed. In the first, `c` is 1,488 zero bytes, and in the second it is `ek` followed by 80 zero bytes.
- `chi.esc` is the first 16 values of `Chi(768)` on the first S stream, with bits 1 to 31 of `x_0` to `x_12` set. `chi.edge` is the same with `Y_j = C2[39j + 9] - (j mod 2)` for `j < 11`.
- `chi.long` is the values at indices `1023 - 80 (12 - j)`, for `j = 0..12`, of `Chi(1024)` on the first 4,480 bytes of the first E stream, with bits 1 to 31 of those `x_i` set.
- `decode.m` is the `mu` decoded from `L_256[i] = ((floor(i^3/11) + floor(i/3)) mod m) - floor(m/2)`.

```text
tab 272d0bd34e4eb7013048ef20e53abf9984c7b313e1cbacb43ad04d12036c1941
id 215ef2abbadef5c9a57a1081211c62f03f66b2655d3cb20a3a970b114c4edf91
Tu0 [62279, 19826, 53235, 39692]
Tv255 36605
sd 0101010101010101010101010101010101010101010101010101010101010101
d 02020202020202020202020202020202
sg 0303030303030303030303030303030303030303030303030303030303030303
mu 0404040404040404040404040404040404040404040404040404040404040400
ad 0505050505050505050505050505050505050505050505050505050505050505
H(ek) d9edb5a939756bd4e24130dd62206676211184b0396a1fbf6fdf1d80c7eb40d9
H(c) e6b23dd7d0e5a77ce1d2bc3c41dcc14c3d215bd5a1c52524214e49b2d4242e34
dec.zero 0 9f945a2e1c0511011643d7ba07b9c4dc 0000000000000000000000000000000000000000000000000000000000000000
dec.ek1488 0 c98949634c9ec7a2105497fe352f5664 f1d11da4c52eb809a712ebcef77ad5c87b718415c9fe30ea43a4c5f784dc3500
sd 9191919191919191919191919191919191919191919191919191919191919191
d 92929292929292929292929292929292
sg 9393939393939393939393939393939393939393939393939393939393939393
mu 9494949494949494949494949494949494949494949494949494949494941400
ad 9595959595959595959595959595959595959595959595959595959595959595
H(ek) 8104b0dbbee55fb12c7376b630803e3f0ef0fad1e7409a76e519a99e686df065
H(c) 830c5c678cdf88748336ba0e0f5f78ce2ed3b26a72a6a7af08c8424dee1e7dfe
dec.zero 0 291fbf7516357815f7412819e1902745 0000000000000000000000000000000000000000000000000000000000000000
dec.ek1488 0 af8c90b8b6cb85a8295e62a2f513a54b e36f6a49a69e1b240ce1a207dfc6d45b514ad2adbc5a808efeb1a8a510260200
chi.esc [18, 139, -136, -39, -40, 118, -24, -59, 67, 122, -63, 139, -139, 29, -48, 42]
chi.edge [10, 48, -88, -126, -166, 204, -244, -282, 322, 360, -400, 139, -139, 29, -48, 42]
chi.long [-41, -112, 71, 89, -17, -25, 122, 0, -122, 110, 139, -139, 139]
decode.3 00300101009280ac4f4a480a7f484f0f80e593840fb695c2ff93b47d00241900
decode.5 001800140409672d4b69000184b40ae774b37de50af288043c418d7a32aa3a00
decode.7 302851381010082a3b7b435f6aea8cfae47edfef64aa151c91687085277a7100
```

The 18 computed lines and the two decryptions of `c`, which return `(d, mu)`, make 20 vectors. [A second implementation](../../code/shared/cell-prototype/delivery/c/reference.py), written from the defining text, matches all of them, and also computes `bulk.256` below.

**Edge vectors.** These reach cases that random inputs seldom do, such as ties and extreme values. They come from [the Rust prototype](../../code/shared/cell-prototype/delivery/src/bin/edge.rs). Lists are hashed as signed 32-bit little-endian words. Inputs that are not named are the first ones above, and an integer `n` used as a string is little-endian and padded with zeros.

- `T` is `H` of `(Tu, Tv)`.
- `chi.tie` is `H` of `Chi(768)` on the first S stream, with `x_i` set to `2 (C1[floor(i/2) mod 139] - (i mod 2)) + (floor(i/4) mod 2)` for `i < 768`.
- `rd.B` is `H` of `Rd_B(y; j, t)` for `y = 0..q-1`, inside that `j = 0, 2^B - 1`, and inside that `t = 0, q - 1`. `lf.B` is `H` of `Lf_B(b; t)` for `t = 0..q-1`, and inside that `b = 0, 1, 2^B - 1`.
- `key.tie` gives the least `n` for which `sd = n` has some `x_i >> 1` equal to an entry of `C1`, and then `H(ek)`. `key.esc` does the same for an escape in `s`. `err.esc` and `A.top` do the same for `d = n`, with an escape in `e` and with a 16-bit word 65,535 (value 65,536) among those of `A`, respectively.
- `enc.x` is `H` of the eight `c` for `ad = 0..7`, with every byte of `ek` equal to `x`. `z.x` is `H` of `z`, with every byte of `c` equal to `x`.
- `z.top` and `z.low` give the least `n` for which `c = n` has a value `h`, or `-h`, in `z`, and then `H` of `z`.
- `L.dn` and `L.up` give the least `n` for which `c = n` decodes differently with `q - 1`, or `q + 1`, in place of `q` in `L_256`, and then the inner `mu` under `q`.
- `bulk.N` is `H` of all `ek || c` for `n < N`, with `sd = d = sg = mu = ad = n`.

```text
T 4b3d84f6c269001a7a0c7c4fc8b95cba70c2d5c0f84b66059a139575da047346
chi.tie a1b421e3fab1ea3378acdb5adf54b68623747d5e450372d21f3709513b07186a
rd.11 b6d8067ab60e7cd506c990371a7d1b4ba5511a0fe1acb35d61110e056c737bd7
lf.11 b32ac6ba3e61a24711143c2a8968ea0d6fe87bf3bdf254761696792df49f8142
rd.14 f2d9dd9603b073f41eaf8e5d75bb8fd01819d57efad25e3ab0f40e11844e6266
lf.14 ec3235510af79a6da07a9a5a0540af875cfa6657e17bc3696083723b3ffe6743
rd.4 ae1a70b0da2727d97476a0805f165975faef474943fbd02cfea4c1d70026e9fa
lf.4 45f82655cb7221da46b17c2823dbd5c66cd39fb3ee174fe755467c55b085f1f4
key.tie 18521 81e26bcca9d5ecf940a2aa8b5fa30f4ccdb6707caf25bf5ec639ae56d420a7f1
key.esc 36247 0e419aa94feddeded8dbc15d1e6b1b5b075880adc260eb151d6a12385778f9c8
err.esc 44775 4c6724d8e69077ca98c5371f04576ac2c831e4032e8ce2160ad9609f2188dedd
A.top 18 7d7e14f0738b47b240630c2abcad94c90f4ab543dad6bdded5085585c6e037dc
enc.0 72552ed5d29e15e2e69ca6c9347a4c4420a15f71884bcdfe407caf0b0083a45c
z.0 c83c9972543131c780526c472ed38b5f1beddf3e0b9c5a245ee6fd9881d7fca1
enc.255 4aa97aefbce14e64801377bb01e597ff84efd78987c41bcf59117f9e8e59d7e3
z.255 96174c143000c560ef5a0f6c2a3a561570ce3985919005d4ce52d1013b13e71a
z.top 204 5a23a0de60cbfd94686b2b9e43be71e9aaa8fa71cd04e7bad2d04eb8502c6d7b
z.low 895 5fd7c1639a86b23c644bcc16e5aa5580855a49ba783b592624950e9324d26409
L.dn 1229 4c56cfb0f24cfe9fd3520ebb3aed43f5f3718c5db6127d46e92a9738a2f55600
L.up 1483 01a813c1be905b08f86e153375e49d9082c02649c72ce5d355504bca47dd1800
decode.1 0000000000000000000000000000000000000000000000000000000000000000
decode.2 0000000000000000000000000000007f9b64fbff36c9f6ff6d92edffdb245b00
decode.4 007002089a5142808c6529000b8a547bffd57bfdef98c499ec02bb206a364700
bulk.16 90e0dc74ed5d405d135968de759cb9c36387fb23e2c086067ab35d4aac3e6d46
bulk.256 d3862e7281c9aed7fd89d11fa75d25439d62a033af74a273790abaf4f2f459c2
bulk.10000 06657dd2fd45acf1ff9e0a051b9a7aa29d401f5d34baccee7f413e07fe0d64b1
```

**The self-test.** The KEM id binds the defining text, but nothing binds the code to that text. So an implementation must refuse key generation and Enc until a self-test has passed on the code in use. The test runs each arithmetic step of Key, Addr, Enc and Dec against slow arithmetic written from the text. Its quick form, which [the prototype runs](../../code/shared/cell-prototype/delivery/src/self_test.rs) at first use, covers:

- on all inputs, taken one coefficient, word or byte at a time: reduction, the words of `A` and `t`, the filter of `T`, the binomial randomness, the steps of the number-theoretic transform, packing and the final comparison;
- on a basis: the encoder;
- at their edges: rounding, products and the tables;
- on samples, and on the vectors `id` and `bulk.256`: the decoder and the wiring between steps.

Slower forms run once per release and processor. They add every numerator of Rd, every pair of inputs to Lf, every pointwise product, Dec on every flipped bit of one ciphertext, and all $2^{32}$ input words of the sampler. Testing supports Assumption (one function) but does not prove it. Of 185 faults [planted by rule](../../code/shared/cell-prototype/delivery/mutants.out) in the prototype's code, the quick form notices 166, and the other 19 change no output on 10,000 cases. A wrong error $e_2$ is among the hardest to see. It moves each of 256 coefficients by about 1, against a rounding step of $q/16$, and so changes about one ciphertext in 15. Hence the test takes 256 ciphertexts.

### A.4 The default signature: a preimage proof

A zero-knowledge proof of knowledge becomes a signature when the message enters its Fiat–Shamir transcript. [Chase et al.](https://eprint.iacr.org/2017/279) build signatures from symmetric primitives in this way. In ours, the device proves that it knows the key of a single BLAKE3 compression. That statement is small enough for a microcontroller to prove, and the proof is cheap for a circuit to check.

The device writes the compression's intermediate values, its *trace*, into the coefficients of a few short polynomials, beside random *masks*. It commits to the polynomials' values at many points in a Merkle tree, and shows by sumchecks that the trace is valid. At the end it opens $q$ of the points, which are too few to see through the masks. In this section $q$ is that number of *queries*, and the design fixes $q=24$. The preimage-proof signature's [full construction](../signing/one-call-device-signatures.md) has its own page, and here we give the form that the cell uses.

**Key.** The secret is a pair $(ask,cn)$ of 32-byte strings, from $H_2$ of the seed and the derivation path. The first is the signing key, whose derivation also takes $\mathrm{alg}$, and the second keys the signer's randomness. The public key is $`ak=\mathrm{KH}_{ask}(M_0)`$, one hash call on a fixed 60-byte block. A smaller parameter set, with 23 queries, uses the same block. In the prototype each 32-bit word of $M_0$ is 0 or $2^{31}$, so that adding it modulo $2^{32}$ is just an XOR.

**Commitment.** The trace has 7,680 committed bits. They are packed with one-time pads into 16 rows over $\mathrm{GF}(2^{64})$, and 9 more rows hold only masks. Each row is a polynomial with 43 coefficients, evaluated at 1,536 points. A leaf of the Merkle tree hashes the 25 words at one point together with the point's index, which takes four calls. The tree is binary, and its paths end at a layer of $2q=48$ nodes, with no root above them. The hash keys are public, with a fixed key for each parameter set, height in the tree and step of the transcript.

**Rounds.** After committing, the signer sends 34 messages: a degree test, 32 rounds over $\mathrm{GF}(2^{128})$ whose messages the pads hide, and a final opening. The last challenge picks one point from each of $q$ *strata*, which are runs of 64 points.

Each message ends in a nonce, which the signer *grinds*, trying values until the transcript's hash has enough zero bits. It needs 10, 5, 7 or 4 of them, by the kind of round, and 8 in the last. A nonce is the number of a block in BLAKE3's extended output, and all later challenges depend on that block. With this grinding we compute an error of $2^{-132}$ per round, against $2^{-130}$ for the sets on the construction's own page.

**Rules.** The signer follows eight rules, none of which costs the circuit a hash call. They correspond to rules A1 to A8 in [the signature's security proof](../signing/preimage-proof-signature.md). [Runs of our firmware](../../code/signing/one-call-device-signatures/device/rules.out) test rules SR1 to SR5.

- *SR1.* The transcript first absorbs the 48 nodes at which the Merkle paths end, and then $ak$ and the message.
- *SR2.* Every later call of the transcript holds two words of fresh, masked data.
- *SR3.* The signer skips any nonce whose challenge fails one of five tests for degenerate values. Zero knowledge needs these tests, which rule A3 there lists.
- *SR4.* The signature uses only its own hash keys, each of which names the parameter set.
- *SR5.* The key for the masks is a hash of $cn$, $ak$, the parameter set and the *build digest*, which covers the whole firmware. Under that key, the masks are hashed from the message and 256 bits of the device's own randomness, in 32-byte outputs.
- *SR6.* The secret is used nowhere else, and $ak$ comes from the device's own trace. Once the randomness is fixed, no input from the host is read for the first time.
- *SR7.* Another party's key is always handled as a pair of $\mathrm{alg}$ and the key.
- *SR8.* The device runs twice from the seed, on the same randomness, and releases only those chunks of output on which the two runs agree. It gives up unless every recomputation of the trace agrees, and it withholds the last message unless the verifier's final identity holds.

**Costs.** The verifier [takes 330 hash calls](../../code/shared/cell-prototype/sigrows/tests/count.rs), or 318 with 23 queries. A signature has 15,944 bytes, which go from the device to the host and never reach the chain.

On an emulated Cortex-M4, [the two runs take](../../code/signing/one-call-device-signatures/device/cycles.out) 70 million cycles on average in constant time, and 20 kB of RAM. That includes 3 million cycles for the digest of the signer's own 71 kB of code, a share that grows with the firmware. With 23 queries the last round needs more grinding, and the runs take 77 million.

**Security.** Theorem A of [the security proof](../signing/preimage-proof-signature.md) gives unforgeability for $2^{30}$ keys with $2^{64}$ signing runs each, under adaptive corruption and with no faults. It models the proof's hash as a random oracle, and assumes that keyed BLAKE3 is one-way in its key, over many targets. It also needs one of rule SR5's two defenses to hold: either a build digest names exactly one program, or the device's random generator works. And every build must meet the five conditions of Section 1 there, among them that its tests and its order of nonces read only the transcript and values that need not be secret, and that it outputs nothing but the signature.

That theorem is stated for the keyed-data mode and covers our set of 24 queries, which is the tighter set of Section 1 there. Theorem S of [the page on the standard mode](cell-standard-blake3-mode.md) is its form in that mode. With one-wayness at its generic strength, the bound on forgery comes to [125.9 classical and 65.4 quantum bits](../../code/systems/cell-standard-blake3-mode/figures.out) in the standard mode, and to 128.4 and 65.4 in the keyed-data mode. From a 128-bit PRF claim for a single key, our reduction gives one-wayness at 127 bits for one key and 97 for $2^{30}$ keys, which is less than these figures need (Lemma O of the security proof).

The cell circuit checks this Fiat–Shamir proof under the concrete hash. So spend authority takes one more step of the recursion heuristic, even for a validator that checks wallet proofs directly, while supply integrity does not. C.10 connects the theorem to the device's commands, given an assumption on the firmware.

We do not claim strong unforgeability, and no rule needs it. The verifier allows any values in the 512 spare bits that are committed beside the trace, and accepts any nonce that passes, not only the first.

#### Attacks on our signer

**Reused masks.** A row has 43 coefficients, and a signature opens it at 24 points. Two signatures with the same masks and different challenges almost always open at least 43 distinct points between them. Interpolation then gives the trace, and with it the key (Proposition 2 of [the construction](../signing/one-call-device-signatures.md)). A firmware update can bring this about: two builds that derive the same masks but try nonces in different orders reach different challenges. If they share a build digest and are handed the same message and randomness, two such builds [give our signer's key](../../code/shared/cell-prototype/sigrows/src/one_call_tests.rs). Either of rule SR5's defenses stops this, since another digest or fresh randomness gives other masks. The digest must cover the whole firmware, since a change to any part that it leaves out makes two builds with one digest. [Runs of our firmware](../../code/signing/one-call-device-signatures/device/reuse.out) show all three cases.

**One fault, with repeated randomness.** A fault can also change the challenges and leave the masks alone, as in the attack of [Groot Bruinderink and Pessl](https://eprint.iacr.org/2018/355) on deterministic lattice signatures. Without rule SR8, one faulted signature and one clean one, on the same message and randomness, [give our signer's key](../../code/shared/cell-prototype/sigrows/src/one_call_tests.rs). The second run stops this attack, unless the same fault strikes both runs. It does not hide the running time. With repeated randomness, the lengths of 131 or 132 faulted nonce searches [give the key of our emulated firmware](../../code/signing/one-call-device-signatures/device/timing.out), for the set with 23 queries in the keyed-data mode, with nothing sent (Section F of the construction). With fresh randomness we expect the time to show only the round at which the two runs part, but have not proved it.

**Many faults, with fresh randomness.** Comparing the two runs leaks something too, as in an ineffective-fault attack (see [Dobraunig et al.](https://eprint.iacr.org/2018/071)). The trace is the same in every signature, and its bits select public weights in a sum. Flipping a bit of one weight changes the output exactly when the trace's bit is 1, so the attacker learns that bit from whether the device answers or stops. With one precisely placed fault in each, 256 approvals [give the key of our emulated firmware](../../code/signing/one-call-device-signatures/device/stops.out) (Section F of the construction). None of our rules prevents this, and resistance to power analysis is also open.

### A.5 Policies, notes and links

A note hangs from a chain of hashes. An account's signing keys make a policy, the policy makes an owner, the owner makes an address key, and the address key goes into the note's commitment. Consensus wraps the commitment in a leaf, and the leaf gives the nullifier. Each value commits to the one before it, so a nullifier fixes both its note's value and who may spend it (Lemma N in C.6).

Let $vs$ be the account's *view seed*, from which its viewing keys derive, and let $nk$ be its nullifier key (B.2, B.3).

**Policy.** The account's $n\le 15$ keys sit in a binary tree of depth 4, hashed under the domains pn0 to pn3. Its root is the *key root* $kr$.

- Leaf $`i<n`$ is $`H_{\mathrm{pl}}(ak_i\Vert uw_i)`$, with the keys $ak_i$ in strictly increasing order. The member's *upgrade word* $uw_i$ is [reserved for a later change of signature scheme](../../conventions.md#terms). It has 32 bytes, derived from the member's seed and the path (B.2).
- Leaf 15 is $`H_{\mathrm{plf}}(H_2(vs))`$. Through it, the policy binds the whole description of the account (B.2).
- Any other leaf $i$ is $`H_{\mathrm{plf}}(F(vs;\mathrm{fill},i))`$. The input of $`H_{\mathrm{plf}}`$ is shorter than that of $`H_{\mathrm{pl}}`$, so neither these fillers nor leaf 15 can be opened as a key.

With threshold $t$, the policy is $`pol=H_{\mathrm{pol}}([\mathrm{alg},t]\,\Vert\,kr)`$.

**Owner and address key.** The *owner* $ow$ joins the policy to the nullifier key. The *address key* $pk$ hides the owner under a 32-byte *blind* $bl$. Each address has its own blind, and so does each output that an account makes to itself.

```math
ow=\mathrm{Com}_{\mathrm{ow}}\big(H_{\mathrm{ow}}(\widehat{nk}\,\Vert\,pol);\ \omega_{nk}\big),\qquad pk=\mathrm{Com}_{\mathrm{pk}}\big(H_{\mathrm{pk}}(ow\,\Vert\,\widehat{bl});\ \omega_{bl}\big).
```

As in A.2, $\hat{x}$ and $\omega_x$ are the key and the mask expanded from a secret $x$. Because there are two steps, a host that knows $ow$ can make address keys without knowing $nk$.

**Note.** A note is $(v,\rho,rcm,pk)$, with value $v$, *predecessor* $\rho$ and randomness $rcm$. When an action makes the note, $\rho$ is the nullifier spent beside it, as in Orchard. The note's commitment is

```math
cm=\mathrm{Com}_{\mathrm{cm}}\big(H_{\mathrm{cm}}([0,v]\,\Vert\,\rho\,\Vert\,\widehat{rcm}\,\Vert\,pk);\ \omega_{rcm}\big).
```

The first word names the note's format, and is fixed at 0.

**Note leaf.** Consensus wraps each commitment in four public words before it enters the tree. This lets it take the fee out of a note, or put new money into one, without opening the commitment. The leaf is

```math
\lambda=H_{\mathrm{leaf}}(cm\,\Vert\,[\mathrm{mode},\mathrm{amt},w_2,w_3]).
```

- A *proved* leaf comes from an action. It has mode 0 and $w_2=w_3=0$. Its $\mathrm{amt}$ is the fee $\phi$ for action 0 of a transaction, and 0 otherwise. It is worth $v-\mathrm{amt}$.
- A *mint* is a shielded output of the coinbase. It has mode 1, and its $\mathrm{amt}$ is the minted amount $\mu$. The words $w_2$ and $w_3$ are the block's height and the mint's rank in the coinbase. Here $v=0$, and the leaf is worth $\mu$.

Short of a hash collision, no two leaves of a valid chain are equal (Lemma N in C.6), since proved leaves differ in their predecessors and mints in their height or rank.

**Nullifier.** The nullifier is a coset commitment to the leaf, so collision resistance alone ties it to that leaf. Its mask is pseudorandom, under a key made from three secrets. With the suffixes 0 to 3 as single bytes, and 96 bytes of extended output,

```math
k_{\lambda}=\mathrm{KH}_{\widehat{nk}}(\lambda\Vert 0)\oplus\mathrm{KH}_{\widehat{rcm}}(\lambda\Vert 1)\oplus\mathrm{KH}_{\widehat{bl}}(\lambda\Vert 2),\qquad nf=\mathrm{Com}_{\mathrm{nf}}\big(\lambda;\ \mathrm{XOF}_{k_{\lambda}}(\lambda\Vert 3)\big).
```

The leaf fixes the three keys, and hence $`k_{\lambda}`$, the mask and $nf$. So a leaf has one nullifier, which never changes. Computing it takes all three secrets. A payer knows $rcm$, an incoming viewing key gives $rcm$ and $bl$, and a proving key gives $nk$, but none of these alone shows when the note is spent (B.11).

**Note tree.** The leaves form an append-only binary tree in three tiers, for the block, the epoch and the chain. A leaf's position in the block tier is its rank in the block. Block $y$ sits at position $y\bmod 4096$ of its epoch, and an epoch's position in the chain tier is its number. We write $\mathrm{root}(h)$ for the root after block $h$, in the tree of the branch of $h$.

A node is $`H_{\mathrm{nt}}(c_0\,\Vert\,c_1)`$. The empty subtrees have roots $`Z_0=H_{\mathrm{empty}}()`$ and $`Z_{l+1}=H_{\mathrm{nt}}(Z_l\,\Vert\,Z_l)`$, and an empty block is an empty subtree. Positions enter no hash, so an upgrade may rebuild the upper tiers from the blocks' roots. If the block tier's depth $d_B$ rises, older blocks' roots are padded to the new depth by $`H_{\mathrm{nt}}(\mathrm{root}\,\Vert\,Z_l)`$.

**Scope.** A scope says what a signature answers for: the range of actions from $lo$ to $hi$, a deadline height $D$, and a cap on the fee. It takes two words,

```math
sc=[lo+2^{12}hi+2^{24}D,\ \mathrm{cap}],
```

with $`lo,hi<2^{12}`$, $`D<2^{32}`$ and $`\mathrm{cap}<2^{51}`$. The device signs $`msg=H_{\mathrm{msg}}(sh\,\Vert\,sc)`$, where the *sighash* $sh$ is the digest of the transaction (A.6). The scope never appears on chain.

**Link.** The hidden state between two actions is $st=(u,\mathrm{open},sc,pol,\mathrm{need},\mathrm{last})$. Here $u$ carries the running balance, $\mathrm{open}$ says whether a range is open, and $sc$ is that range's scope. The other three follow the quorum: $pol$ is the current policy, $\mathrm{need}$ counts the signatures still needed, and $\mathrm{last}$ is one more than the last key index used. Between cells, the state is committed under a 32-byte salt as the link

```math
lk=\mathrm{Com}_{\mathrm{lk}}\Big(H_{\mathrm{lk}}\big([u,\ sc,\ \mathrm{open}+2^8\,\mathrm{need}+2^{16}\,\mathrm{last}]\,\Vert\,pol\big);\ \omega_{\mathrm{salt}}\Big).
```

### A.6 Wire format and identifiers

The host must be able to prove a transaction again without changing what the device signed. So the body has three *effecting* sections, which say what the transaction does and which signatures cover, and one *mutable* section, which may differ from version to version.

| Section | Fields | Bytes |
|-|-|-|
| Effecting: *core* | $m$; per cell, $nf_0,nf_1,cm_0,cm_1$ | $1+128m$ (2 more if $m\ge 253$) |
| Effecting: *compact* | Per cell, a nonce $N$ (24 bytes), $hdr_0$ and $hdr_1$ (8 each), and $c$ | $`(40+\vert c\vert)\,m`$ |
| Effecting: *rest* | Per cell, $\mathrm{out}$ (48) and $\mathrm{mem}$ (528) | $576m$ |
| Mutable, absent if $m=0$ | The anchor as $(h/8)\bmod 256$, a salt $s$ (16), and $m-1$ links | $17+32(m-1)$ |

The count $m$ is a compact-size integer with $0\le m\le 2048$, so it takes 3 bytes from 253 on. Each $hdr$ is an output's masked value, $\mathrm{out}$ is the sender's record of the payment, and $\mathrm{mem}$ is the encrypted memo (B.6). Of the compact and rest sections, the rules of validity check only the lengths. The salt $s$ enters every cell's statement, so that the digest left by a cut should not give away the dropped version to someone who reads only the chain (C.9).

Leaving out the transaction's header, a one-cell body takes $762+|c|$ bytes, of which the core and mutable sections are 146. To try a cell, a scanner needs its core and compact fields, or $168+|c|$ bytes. With set L34 the body has 2,250 bytes and the scanner needs 1,656, and with wrapped ML-KEM-1024 these are 2,378 and 1,784. Each further cell adds $776+|c|$ bytes, which is 2,264 with L34.

**Digests.** Identifiers are trees of hashes, as in Zcash's transaction digests. Each effecting section has the digest $`B_2(\text{section tag};m,e_0,\ldots,e_{m-1})`$, where $e_i$ is $B_2$, under a tag for cells, of cell $i$'s fields in that section. In the compact section, $c$ enters by its own digest.

- The txid and the sighash $sh$ are hash trees over the header's version field, the branch id, the lock time, the expiry height, the three section digests, the mints and the transparent items $X$. The amount and script of each *prevout*, the transparent output that an input spends, enter $sh$.
- Every digest that is signed covers the three section digests, for any $m$.
- If $m>0$, a transparent signature verifies only under the hash type that signs all inputs and outputs. The lock time and expiry height are then 0, unless $X$ has a prevout.
- The *authorization digest* covers the mutable section and the authorizing data of $X$. A *wtxid* pairs the txid with this digest. Stamps and evidence of absence are in no identifier.

A *version* is a txid together with a mutable section. A coinbase has $m=0$ and at most 16 mints $(\mu,cm,N,c,\mathrm{out},\mathrm{mem})$, which its txid covers.

#### The transparent layer

The rules of the transparent pool, which we call the *transparent layer*, are a parameter of the design. Each branch fixes one layer. We choose none, and instead list what we need from it, which is roughly Bitcoin's model of unspent outputs with a post-quantum signature. Every statement on this page that involves $X$ takes the following assumption. Rules C1 to C5 are the consensus rules of A.9.

**Assumption (transparent layer).**

- *Items.* $X$ is a list of inputs and a list of outputs, canonically encoded. An output is an amount and a script. An input names a prevout by its txid and output index, and carries authorizing data, which enters neither the txid nor $sh$. Amounts, and a transaction's totals of inputs and of outputs, are integers in $[0,2^{51})$.
- *Coins.* A *coin* is an unspent output, recorded under its txid and output index, with its amount, script, height and a mark if it comes from a coinbase. The set of coins is empty before genesis and passes unchanged from branch to branch. It is a function of the chain, and is undone with the chain's blocks. Taking transactions in chain order, the inputs of each name distinct coins of the set, at their recorded amounts and scripts. These coins are removed, and the outputs are added under the txid and their indices. Nothing else changes the set. A transparent output of a coinbase is spent only after a maturity that the branch fixes.
- *Form.* A block has exactly one coinbase, which has an output or a mint, and holds the height in a field that its txid covers. Every other transaction has an input or a cell, and an output or a cell.
- *Scripts.* A script is a byte string with a deterministic test on the data listed under *Scope* below. The *single-key script* has a fixed length and holds a binding digest of one verification key. Its test passes exactly when it is given a key with that digest, a hash type, and a valid signature under that key on the input's signature digest for that type. *Address scripts* are a fixed class of scripts, which includes the single-key script and has an injective text form.
- *Signature digests.* Under the hash type that signs all inputs and outputs, an input's digest is $B_2$ of the type, $sh$ and that input's prevout. Every digest, under any type, fixes the type, the version field, the branch id, the prevout and the three section digests.
- *Signature scheme.* The scheme is post-quantum, and signs from the seed, the request and any randomness that the device draws, with no stored state. It is multi-user EUF-CMA for at least $2^{64}$ signatures per key, even when a request or its randomness repeats, against adversaries that hold the account-level key and every value that the devices release. Keys come from the transparent-key call of A.3, at (network, account index, change, address index). The *account-level key* of B.9 is a string from which a host computes the single-key scripts at all indices below a set count, such as the list of key digests. We leave open how the device exports it.
- *Fee at $m=0$.* Outside the coinbase, the inputs are worth at least the outputs, and the fee is the difference. The coinbase has no fee.
- *Constants.* $\ell_X$ is the serialized length of a single-key output, and is the same at every amount. An input whose prevout is not the single-key script has a weight $w_X\ge 1$, which is an integer constant of the branch. The two byte limits of rule C1 on authorizing data are also branch constants, and the lower one admits every honest single-key input. The byte limits on a block and on a transaction keep the count $n_X$, defined next, below $2^{32}$. We leave their values open.
- *Scope.* The layer's rules read only $X$, its authorizing data, the coins, the digests, $m$, the number of mints, the version field, the branch id, the lock time, the expiry height, the byte counts of C1, and the block's height and time. They accept an empty $X$ when $m>0$, and in a coinbase that has a mint. Standardness (A.10) is a relay test on $X$ that accepts an empty $X$, single-key inputs and outputs to address scripts.

[The prime design has a transparent layer with no scripts](prime-transparent-spec.md), complete with signature schemes and sizes. Its identifiers and coinbase rules differ from ours, and it is open whether it can be adapted to this assumption.

**Values derived outside the circuit.** Validators compute three numbers for each transaction. They are exact integers, and all three are 0 if $m=0$.

- $\mathrm{pub}$ is the total of the transparent outputs, less that of the transparent inputs.
- $n_X$ counts transparent items for the fee. It is the larger of the weighted number of inputs and $\lceil\ell/\ell_X\rceil$, where $\ell$ is the total length of the outputs, without the prefix that counts them. An input weighs 1 if its prevout is the single-key script, and $w_X$ otherwise.
- $`\phi=2m\,b(h)+n_X\,b_X`$, with the price $b(h)$ read at the anchor. This is the fee if $m>0$. At $m=0$, the layer's own rule gives the fee.

With the assumption, the transparent and shielded sides keep one set of books. Below, the *pool* is the balance of the shielded pool, which rule C5 tracks. Rule C1 gives the miner a share $`m\,b_{\mathrm{min}}+n_X\,b_X`$ of the fee $\phi$, and *burns* the rest.

**Lemma (transparent side).** Take Assumption (transparent layer), and let the pool be 0 before genesis. For (a) and (b), also take Theorem 4 and the collision resistance $`\mathrm{CR}_3`$ of C.2. Like Theorem 4, these two parts hold given witnesses, in the game $`G_{-1}`$ of Appendix C. On a valid chain:

(a) No txid occurs twice, so each coin is made once and spent at most once.

(b) After each block, the amounts of the coins, the pool and the value burned so far sum to the issuance so far.

(c) A transaction with $m>0$ burns $`m(2b(h)-b_{\mathrm{min}})`$, whatever $n_X$ is.

*Proof.* (a) Take the first place in chain order where a txid occurs again. Unless we have found a collision, the two transactions have the same version field, branch id, lock time, expiry height, effecting sections, mints and $X$, apart from authorizing data. If $m>0$, then a nullifier is filed twice, against C4 and Theorem 4. If $m=0$ and there is an input, then its coin was in the set before the first occurrence, was removed there, and is in the set again before the second. So the coin was added twice, and the txid in its name recurred at an earlier place. If $m=0$ and there is no input, then both transactions are coinbases of the same height, and a chain has only one.

(b) By (a), no added coin overwrites another. A transaction with $m>0$ changes the coins by $\mathrm{pub}$ and the pool by $-(\mathrm{pub}+\phi)$, by C5. One with $m=0$ lowers the coins by its fee. Either way, coins and pool together lose the fee. The coinbase adds to them the block's issuance and the fees, less the burn (C1, C5). So over a block they gain its issuance less its burn.

(c) Subtract the miner's share from $\phi$. Both use the $b_X$ of the block's branch, so the terms in $n_X$ cancel. ∎

The length $\ell_X$, the weight $w_X$ and the byte limits set prices, capacity and which inputs fit. Of all this, the proofs in Appendix C use only that $n_X$ is an integer in $[0,2^{32})$, computed from $X$ and the scripts of its prevouts.

### A.7 The cell relation

There is one wallet circuit. It opens the hidden state that the previous cell left, runs two actions on it, and commits to the result for the next cell. That state is $st=(u,\mathrm{open},sc,pol,\mathrm{need},\mathrm{last})$, where $u$ carries the balance and the other fields follow the approvals (A.5).

The statement of cell $i$ has 320 bytes:

```math
x_i=\big([\mathrm{kind},i,m,h],\ \phi,\ \mathrm{pub},\ \mathrm{root}(h),\ sh,\ nf_0,nf_1,\ cm_0,cm_1,\ lk_{\mathrm{in}},lk_{\mathrm{out}},\ s\big).
```

Here $\mathrm{kind}$ is a constant of the circuit, $\phi$ is the fee, $\mathrm{pub}$ is the net value sent to the transparent pool, $sh$ is the transaction's sighash and $s$ is the version's salt (A.6). The only public input is $`d_i=H_{\mathrm{stmt}}(x_i)`$.

The circuit computes a digest from a witnessed statement that meets the rules below. It accepts if that digest equals $d_i$, or if $`H_{\mathrm{td}}`$ of a witnessed 64-byte string equals $0^{256}$. The second case is the simulation trapdoor, which needs no reference string.

**Range checks.** $`i<m\le 2^{11}`$, $`h<2^{32}-64`$, $`\phi<2^{51}`$, and $`|\mathrm{pub}|<2^{51}`$ in two's complement. The values $\mathrm{mode}$, $\mathrm{open}$, $\mathrm{sw}$ and $\mathrm{act}$ are bits. Every packed word is decomposed, and its spare bits are 0.

**Start.** If $i=0$, then $`lk_{\mathrm{in}}=0`$, $u=2^{62}-\mathrm{pub}$ and the rest of the state is 0. Otherwise $`lk_{\mathrm{in}}`$ opens to $st$ with every field range-checked, so that $`u<2^{63}`$ and both $\mathrm{need}$ and $\mathrm{last}$ are below $2^8$.

The following rules then run for action $a=2i$ and again for $a=2i+1$. The first three spend a note and make one.

- **S1, opening.** The witness gives the spent note as $(t_a,kr_a,nk,bl,v,\rho,rcm,\mathrm{mode},\mathrm{amt},w_2,w_3)$. The secrets $nk$, $bl$ and $rcm$ enter already expanded, as free pairs $(\hat{x},\omega_x)$, and so do the salts of links.
  - The circuit recomputes the policy $pol_a$, with $1\le t_a\le 15$ and an algorithm $\mathrm{alg}$ that the circuit lists. It then recomputes $ow$, $pk$, the commitment, the leaf $\lambda$ and the nullifier, which must equal $nf_a$.
  - Both $v$ and $\mathrm{amt}$ are below $2^{51}$. In mode 0, $\mathrm{amt}\le v$ and the note is worth $\mathrm{val}=v-\mathrm{amt}$. In mode 1, for a mint, $v=0$ and $\mathrm{val}=\mathrm{amt}$.
- **S2, source.** Either $\mathrm{val}=0$, or $\lambda$ is in the note tree under $\mathrm{root}(h)$. A dummy escapes only this test. It is a zero note of the same policy, so it needs the same approval.
- **O, output.** $cm_a$ is the commitment of A.5 to $(v',nf_a,rcm',pk')$, where $rcm'$ is a free pair, $pk'$ is free and $`v'<2^{51}`$.

The next four count approvals. A scope $sc$ holds a range of actions from $lo$ to $hi$, a deadline $D$ and a cap on the fee. A range may spend notes of several policies, so it is divided into *runs*, each a stretch of consecutive actions under one policy.

- **A1, scope.** If $\mathrm{open}=0$, a range opens here: $sc$ is witnessed in fields of 12, 12, 32 and 51 bits, $lo=a$ and $\mathrm{sw}=1$.
  - In every action, $a\le hi$ and $h+64\le D\le h+64+1152$.
  - If $a=0$, then $\phi\le\mathrm{cap}\le v'$.
- **A2, policy run.** If $\mathrm{sw}=1$, a run starts here: $\mathrm{need}$ must be 0, and then $pol:=pol_a$, $\mathrm{need}:=t_a$ and $\mathrm{last}:=0$. If $\mathrm{sw}=0$, then $pol_a$ must equal $pol$.
- **A3, signature check.** The signature verifier $\mathrm{Vf}(ak',msg')$ accepts on witnessed values. If $\mathrm{act}=0$, the check counts for nothing, and a public filler signature fills it. If $\mathrm{act}=1$:
  - $\mathrm{Vf}$ is the verifier of the algorithm in $pol_a$, $\mathrm{need}>0$ and $`msg'=H_{\mathrm{msg}}(sh\,\Vert\,sc)`$;
  - $`H_{\mathrm{pl}}(ak'\Vert uw)`$, for a witnessed upgrade word $uw$, is leaf number $\mathrm{idx}$ under $kr_a$, where $\mathrm{idx}$ is given by the four bits of the path;
  - $\mathrm{idx}+1>\mathrm{last}$, and then $\mathrm{last}:=\mathrm{idx}+1$ and $\mathrm{need}:=\mathrm{need}-1$.
- **A4, close.** If $a=hi$, then $\mathrm{need}$ must be 0, and $\mathrm{open}$, $sc$, $pol$ and $\mathrm{last}$ become 0. Otherwise $\mathrm{open}$ becomes 1.

The last rule moves the value.

- **B, balance.** $u:=u+\mathrm{val}-v'$ over the integers, with $`0\le u<2^{63}`$.

**End.** If $i=m-1$, then $u=2^{62}$, $\mathrm{open}=0$ and $`lk_{\mathrm{out}}=0`$. Otherwise $`lk_{\mathrm{out}}`$ commits to $st$.

Across the cells of a transaction, rules A1 to A4 make the signed ranges cover every action exactly once (Lemma T in C.6). A run needs $t$ signature checks and each action has one, so a quorum shows on chain only as $m\ge t/2$.

Rule B and the two ends give $\sum\mathrm{val}-\sum v'=\mathrm{pub}$. The offset $2^{62}$ lets the balance dip below zero on the way while $u$ stays unsigned. The fee is not in this sum. Consensus deducts it from output 0 through the note leaf, and A1 makes sure that this output can bear it. So a newer anchor needs new proofs but no new signature, as long as $h+64\le D$ and the fee stays within the cap.

The table counts a cell's hash calls, and [the prototype's circuit](../../code/shared/cell-prototype/counts.out) has the same totals.

| Part | Calls | Times per cell |
|-|-|-|
| The spent note's hashes, in S1 | 19 | 2 |
| Its path in the note tree | $d_B+33$ | 2 |
| The signer's key leaf and path | 5 | 2 |
| The signed message | 1 | 2 |
| The output's commitment | 4 | 2 |
| The two links | 6 | 1 |
| The statement | 5 | 1 |
| The simulation trapdoor | 1 | 1 |
| Subtotal | 166 at $d_B=15$, or 184 at $d_B=24$ | |
| A signature check | 330 | 2 |
| Total | 826 at $d_B=15$, or 844 at $d_B=24$ | |

A mechanical check finds that the circuit's constraints imply a formal statement of these rules, apart from the algebra inside the signature check. C.12 gives its scope, and Appendix E gives the cost of proving.

### A.8 Stamps, the registry and the tower

A block should need one short proof, however many cells it has. We get there by the tower of merges from [the registry design](registry-specification.md), without that design's proofs for pruning. It runs on [our base proof system](../short-proofs/blake3-leaf-proof.md), with two changes to the prover that are described below.

One obstacle shapes the format. To verify a proof, one must evaluate the multilinear extension of its circuit's constraint matrices at random points, which would be costly inside another circuit. So a merge proof takes those values as *hints*. It then *folds* the hints, together with the claims that its children deferred, into a single claim of the same kind, the *accumulator*. Validators check that one claim outside the circuit. Deferring a check in this way goes back to Halo, by [Bowe, Grigg and Hopwood](https://eprint.iacr.org/2019/1021), which [Bünz, Chiesa, Mishra and Spooner](https://eprint.iacr.org/2020/499) formalize as accumulation. [Paslis, Ràfols and Zacharakis](https://eprint.iacr.org/2026/538) likewise accumulate the evaluations of public polynomials that encode the circuit.

**Registry.** All these claims must refer to one list of circuits, the *registry*. A registry has a number $\mathrm{gen}$ and a table that is a constant of every circuit. The table maps a circuit id, from 1 to 255, to a geometry, the levels at which the circuit may be used, the geometry of its children and an arity of 1, 2, 8, 16 or 64. A *geometry* says whether the circuit makes a wallet proof or a merge proof, and fixes the proof's *shape*: its dimensions, codes and numbers of queries. There are at most 16 geometries and 16 registries.

Every shape must have a round-by-round error of at most $2^{-132}$, which bounds the probability that any one challenge rescues a false claim. It must also carry a *proximity certificate*, a few integers that establish [the coding bound](../short-proofs/johnson-correlated-agreement.md) behind that error.

Let $M$ be the list of all constraint matrices, read as one function on $\nu$ bits, with id 0 holding the matrices of a BLAKE3 compression. The registry digest is $reg=B_2(\mathrm{gen},\text{table},\text{shapes},M)$, with $M$ written out in full.

**Stamp.** A stamp is $(\mathrm{gen},\mathrm{id},\mathrm{level},\mathrm{root},\mathrm{acc},\mathrm{proof})$.

- A wallet proof has level 0 and no accumulator. Its statement and its root are the cell's digest $d$.
- A merge proof has the statement $`H_{\mathrm{agg}}([\mathrm{id},\mathrm{level}]\,\Vert\,reg\,\Vert\,\mathrm{root}\,\Vert\,\mathrm{acc})`$.
- The accumulator $\mathrm{acc}=(r,z)\in\mathbb{F}^{\nu}\times\mathbb{F}$ claims that $\tilde{M}(r)=z$, where $\tilde{M}$ is the multilinear extension of $M$. Its format depends on the id's shape, with $\nu$ from 52 to 57. The children of one merge proof have the same format, which is padded with zeros to the parent's.

**What a merge proof proves.** Each child has its id and level in the table, has the expected geometry and a lower level, and verifies on its recomputed statement under the same $reg$, given the hints. Children may repeat. The merge proof's root is that of the complete binary $`H_{\mathrm{sn}}`$ tree over its *slot values*. These are of three kinds, and the last two serve pruning (A.11).

- *Plain:* the root $w$ of a child.
- *Cleared:* $`H_{\mathrm{cl}}([\kappa]\,\Vert\,w\,\Vert\,nf_0\,\Vert\,r_0\,\Vert\,nf_1\,\Vert\,r_1)`$, with $\mathrm{Absent}(r_j,nf_j)$ proved on these same values for each $r_j\ne 0$. Here $r_j$ is the trie root, or zero, that rule N2 names, and $\kappa$ is the number of digits that name a shard.
- *Update:* an $H_U$ value, with $\mathrm{Update}$ proved on its inputs. This kind occurs in an *update proof*, which has no child.

**Fold.** The fold has its own transcript, under *fold keys* that are derived from $\mathrm{gen}$ and the circuit id with a tag of their own. The transcript starts at $reg$ and absorbs each child's last transcript state, id, level and hints. The hints and the children's accumulators are all linear claims on $M$, and one challenge batches them. Then $\nu$ sumcheck rounds of degree 2 reduce the batch to one claim $(r,z)$, where $z$ times the batched weight at $r$ must equal the last sumcheck claim.

**Levels.** The tower has these levels.

| Levels | Role |
|-|-|
| 0 | Wallet proofs, one per cell, in zero knowledge |
| 1 | Merges of up to 64 cells, with their absence checks; update proofs |
| 2–10 | Merges of 8 proofs, or of 2 at low load. One level steps down from the large proofs of the wide prover (below) to a smaller shape |
| 11, 12 | Two *wraps*, which prove an aggregate again to shorten it. Level 12 is *sealed*, and is the block proof |

**Map.** A block may use only part of a stamp's tree of statements, and the stamp's *map* says which. Each position in the map is an inner node, a cut or an *active* leaf with its index. A cut is a 32-byte digest in place of a subtree, and adds 32 to 44 bytes. A leaf has one of three kinds: cell, cleared cell (with two bits) or update. The root is never sent, since validators compute it from the map. This is the construction of [subset-closed stamps](../recursion/subset-closed-stamps.md), without that page's fee ladder.

**Hashing inside a proof.** Each level hashes under its own *proof keys*. A merge proof evaluates only the proof keys of lower levels, so no circuit computes its own Fiat–Shamir hash.

- Proof keys come from BLAKE3's `derive_key` on $\mathrm{gen}$, the geometry and the level. Each use XORs in a derived constant, one for each kind of tree node (leaf, inner node or root) and height, and one for each step of a transcript or fold.
- The proof and fold keys of all registries, the domain keys and the signature's keys must be distinct. [A test](../../code/shared/cell-prototype/cell/tests/keys.rs) checks this for the test network. Domain keys depend on the network (A.2), so another network needs the same check.
- Merkle nodes are binary, the root hashes all the top pairs at once, and a leaf holds a word that names its tree and index.
- A hiding leaf hashes a salt beside its row of code symbols, shifted by a linear map of the salt. The map is drawn for each proof and absorbed with the first root.
- A transcript step hashes the last state and at most 124 words, and challenges are output blocks of the last step. The first state is $reg$, and the first step absorbs the statement, the id and the level.

**Duties of circuit builders.** Correct circuits must also observe the following, which adapt Section 4.9 of [the page on the hiding proof system](../zero-knowledge/hiding-binary-iop.md).

- Wire the constant bit, key, counter, length and flags of every hash call in use, and prove that the unused bits of a variable length word are zero.
- Prove that every selector is a bit tied to its index, and decompose all 64 bits of each challenge word in use.
- Keep the sequence of calls independent of the values, and commit to every nonlinear wire.
- Absorb Merkle roots into the transcript, and never a carried state. Salt hiding leaves with 8 words.
- Hash no 64-byte input under a key that the prover chooses, since such a call could be made to coincide with one of the proof's own (A.2).

**The pinned prover.** The first change makes every proof shorter. The base prover commits to its trace, and then to ever shorter foldings of it. At the last of these commitments, [the pinned prover](../recursion/pinned-folding-level.md) combines the committed rows with random polynomial multipliers and sends the combination in the clear. This early answer is a *pin*: it singles out one candidate for the rows, so that fewer queries suffice. The whole trace stays committed. Together with four smaller changes, the pin saves 15 to 20% of the bytes and of the verifier's calls on that page's keyed-data circuits, and wallet proofs take 10 to 30% less time to make.

So the last commitment of every shape in the prototype rests on Theorems 1 and 2 of [the seeded polynomial pin](../short-proofs/seeded-polynomial-pin.md). Standard arguments give weaker guarantees for the same protocol. At our parameters, the Johnson bound [gives](../../code/systems/cell-design/certificates.out) that commitment's query round 79 to 83 bits, against 132. Counted through the tower as in C.11, that round alone would [hold](../../code/systems/cell-design/losses.out) the bound against quantum attackers to 36 to 38 bits, in place of 62.8. Other rounds can fare worse. For the two parameter sets in Section 8 of [the page on polynomial multipliers](../short-proofs/reed-solomon-polynomial-multipliers.md), the weakest round gets 29 to 34 bits from unique decoding, and 39 to 42 from an argument by the Johnson bound.

One can also do without the pin. For circuits of the same size and trees of the same depth, [we compute](../../code/shared/cell-prototype/unpinned.out) that wallet proofs, merged pairs and block proofs are then 14 to 17% longer and take 13 to 26% more calls to verify, so the merge circuits grow as well. Two wallet proofs of 67.7 kB no longer fit under the cap of rule C3. Trees four levels deeper, and so a longer code, bring the excess down to 9 to 10%.

**The wide prover.** The second change makes merging faster. Verifying one wallet proof takes 1,393 calls, and a merge of 64 takes about 89,400, over a hundred times a cell's 826. But a merge has nothing to hide, and its circuit is many copies of one verifier. So large merges use [a front end that packs many copies into one round](../recursion/verifier-trace-batch-prover.md), without zero knowledge. [Our form of it](../short-proofs/wide-aggregation-level.md) keeps the base commitment, so that a wide proof can verify other wide proofs.

A wide proof has 371 kB, against 60 kB for the block proof, and a batch of fewer than 64 cells costs as much as a full one. The wide prover also needs the processor's GFNI instructions, which wallets and validators use only for speed.

**What is proved about the two provers.** Their round-by-round soundness is Theorem A of [the page on the pinned prover](../recursion/pinned-folding-level.md) and Theorem W of [the page on the wide one](../short-proofs/wide-aggregation-level.md). Theorem I in Appendix G of [the standard-parts design](standard-parts-design.md) joins them, for any wiring between hash calls and either hash mode, in shapes that meet the conditions of Lemma (round errors) in [the page on this design's bounds](cell-transfer-bounds.md). In the keyed-data mode, Lemma (new hashing) of the first page carries them through Fiat–Shamir. It covers drawing challenges from all 64 bytes of BLAKE3's output block (step D1 there), and chaining a Merkle tree's top nodes into its root (step D4). In the standard mode, Lemma D′ of [the page on that mode](cell-standard-blake3-mode.md) does the same. These proofs are on paper.

The errors depend only on the shape. [The prototype's registry](../../code/systems/cell-transfer-bounds/registry_sizes.out) proves absence checks and updates in the shapes of its merges. [We compute](../../code/systems/cell-design/certificates.out) an error between $2^{-132.04}$ and $2^{-132.78}$ for each of its full-size shapes, or between $2^{-132.03}$ and $2^{-133.03}$ in the keyed-data mode, with the certificates that the registry asks for.

### A.9 Consensus rules

The proofs vouch for what is hidden, and these rules check what is public. Above all, every cell must lie under a valid stamp, every nullifier must be new, and the fees must add up.

The *anchor context* of a height is $\mathrm{ctx}(h)=(\mathrm{root}(h),b(h),\xi(h))$, the note tree's root with the price and a counter of recent load. The last two are defined after the rules, and each takes 8 little-endian bytes. Each branch fixes the registry, $d_B$, the ciphertext length $|c|$, $`b_{\mathrm{min}}`$, $b_X$, the transparent layer with its constants (A.6) and all caps. They change nowhere else.

**C0, header.** The header commits separately to six things.

1. The txids.
2. The wtxids.
3. The *evidence*: stamps, and any *raw paths*, which are absence paths that validators check themselves (A.11).
4. The *durable section*: one map per stamp, in the order of the stamps, and the update items of A.11.
5. $\mathrm{ctx}(y-1)$.
6. The scan digest $cs$. This is a $B_2$ list with an entry for each transaction and for each whole mint. A transaction's entry holds $m$, $n_X$ in 4 bytes, $h$, and the digests of its core and compact sections (A.6). One without cells enters with $m=n_X=h=0$ and the empty digests.

The evidence and the durable section are canonically encoded. The header also commits to the number of transactions, in 4 bytes, which fixes the shape and padding of both trees of ids. The height is read from the coinbase, and the branch id follows from it. The caps must keep the number of hash evaluations that open a block below $2^{32}$. The chain starts from the empty state, and $\mathrm{ctx}(-1)$ holds the empty root, $`b_{\mathrm{min}}`$ and 0.

**C1, transactions.** The first clauses concern form.

- Encodings are canonical, and the branch id is that of $y$.
- Lock time and expiry height follow the transparent layer, and bind for every $m$. The value 0 sets no limit, and no block above a nonzero expiry height may hold the transaction.
- Where a rule asks for at least one input or output, cells count as both and mints count as outputs.
- For every $m$, the items $X$ obey all the rules of the transparent layer: the ranges of each item and total, scripts, signatures and maturity. The one exception is that inputs need not cover outputs when $m>0$.
- If $m>0$, the authorizing data of a transparent input stays within a byte limit, which is lower for a single key.

The next concern value.

- If $m>0$, then $|\mathrm{pub}|$ and $\phi$ are below $2^{51}$, and the fee is exactly $`\phi=2m\,b(h)+n_X\,b_X`$. The miner's share is $`m\,b_{\mathrm{min}}+n_X\,b_X`$, whatever the price, and the rest is *burned* and never reissued. If $m=0$, nothing is burned.
- Mints occur only in the coinbase, with amounts $`0<\mu<2^{51}`$.
- The coinbase has no inputs. Its value rule is that its transparent outputs plus $\sum\mu$ equal the block's issuance plus its fees, less what is burned.

The last concern size.

- A block has at most $B_c$ cells, where $B_c\le\lfloor(2^{d_B}-16)/2\rfloor$ so that their notes and 16 mints fit in the block's tier of the note tree. That allows 16,376 cells at depth 15, and 8,388,600 at depth 24.
- The transparent layer's limits on blocks and transactions count three things only: the header, transactions with $m=0$ less their mints, and the serialized $X$ of the other transactions, with its counts, if $X$ is nonempty.
- Maps take at most 2,048 bytes, plus 40 per cell or update item.

**C2, anchors.** A version has one anchor and one salt. The anchor's height $h$ is a multiple of 8, with $y-64\le h\le y-11$ and $h\ge A$. The last condition pauses cells for 11 blocks at each upgrade. It ensures that the fee was priced under the block's own $`b_{\mathrm{min}}`$, so that the burn is never negative (C.6).

**C3, stamps.**

- Each stamp verifies under the registry of $y$, with its id and level in the table, its accumulator checked and its root computed from its map.
- Every cell is an active leaf, under the digest $d$ that the validator recomputes or under the digest $d'$ of rule N2. The links $`lk_{\mathrm{out}}`$ of cell $i$ and $`lk_{\mathrm{in}}`$ of cell $i+1$ are read from one field of the transaction, and the links at its two ends are zero.
- Every update item is an active leaf, and every active leaf indexes a cell or item of the block.
- Every stamp has an active leaf whose digest no earlier stamp of the block makes active.
- A block has at most two stamps, of at most 131,072 serialized bytes in all, counting length prefixes but not maps.
- Raw paths take at most 65,536 serialized bytes, and appear only where N2 needs them.

**C4, filing.** In order, each nullifier must be nonzero and new under the exclusion backend, and is then filed. Note leaves are appended in order, with mints last. Equal commitments are not an error.

**C5, pool balance.** The pool's balance starts at 0. It changes by $\sum\mu-(\mathrm{pub}+\phi)$ with each transaction, taking mints last, and is never negative.

**Price.** As in Ethereum's EIP-1559, the price rises after a block that is more than half full and falls after one that is less. A full block adds $B_c$ to the *load counter* $\xi$, a block without cells takes $B_c$ away, and the price doubles for every $`W=64\,B_c`$ on the counter. Starting from $`b_{\mathrm{min}}=1000`$, for instance, 32 full blocks take the price to 1,500, another 32 to 2,000, and 64 more to 4,000. At the target of half the cap, depth 15 sustains 109 one-cell transactions per second, and depth 24 sustains 55,900.

All arithmetic is in exact signed integers, and products can exceed 64 bits. The branch constants satisfy $`8\le b_{\mathrm{min}}<2^{36}`$ and $`1\le B_c<2^{32}`$. For $\xi\ge 0$, write $\xi=\alpha W+\beta$ with $`0\le\beta<W`$, and put

```math
b[\xi]=\lfloor b_{\mathrm{min}}\,2^{\alpha}\,(W+\beta)/W\rfloor.
```

Let $`\xi_{\mathrm{max}}=\alpha W`$ for the greatest $\alpha$ with $`b_{\mathrm{min}}2^{\alpha}<2^{36}`$, and let $m_y$ be the number of cells in block $y$. Each height uses the constants of its own branch, and its price is $b(y)=b[\xi(y)]$.

- At every height $y\ne A$, the counter is $`\xi(y)=\min\big(\xi_{\mathrm{max}},\max(0,\ \xi(y-1)+2m_y-B_c)\big)`$.
- The first height $A$ of a branch carries the old price over: $\xi(A)$ is the least $\xi\ge 0$ with $b[\xi]\ge b(A-1)$, or $`\xi_{\mathrm{max}}`$ if that is smaller.

A wallet that signs a cap needs to know how fast the price can move.

**Lemma (price bounds).** On any one chain, $`b_{\mathrm{min}}\le b<2^{36}`$ at every height. Within a branch, and given the cap $m_y\le B_c$ of C1, a price $b$ moves by at most $\lfloor b/8\rfloor+1$ in 8 blocks and stays at most $2b$ for 48 blocks. Also within a branch, 64 blocks without cells take it to $`\max(b_{\mathrm{min}},\lfloor b/2\rfloor)`$. At a new branch the price may jump to the new $`b_{\mathrm{min}}`$, any other rise is less than $b/64$, and if it falls, it stays above $b/2$.

*Proof.* Put $`f(\xi)=b_{\mathrm{min}}2^{\alpha}(W+\beta)/W`$, so that $b=\lfloor f\rfloor$. This function is increasing, continuous and piecewise linear, with $f(\xi+W)=2f(\xi)$. The range of $b$ follows from $`0\le\xi\le\xi_{\mathrm{max}}`$.

Within a branch, $\xi$ moves by at most $B_c=W/64$ per block. Comparing the slopes on the two sides of a multiple of $W$ gives

```math
f(\xi+W/8)\le\tfrac{9}{8}f(\xi),\qquad f(\xi)-f(\xi-W/8)\le b/8,\qquad f(\xi+3W/4)\le\tfrac{7}{4}f(\xi).
```

Since $`b\le f<b+1`$ and $b\ge 8$, the first two give the bound for 8 blocks, and the third gives the bound for 48. Sixty-four blocks without cells lower $\xi$ by $W$, or to 0. At a new branch the price can fall only to $`b[\xi_{\mathrm{max}}]\ge 2^{35}`$, which is more than half of any price. If it rises there with $\xi>0$, then $`b[\xi-1]<b`$, so $f(\xi-1)<b$, and one step of the counter adds at most $f(\xi-1)/W<b/64$ to $f$. ∎

These bounds, which [two](../../code/systems/cell-design/price-rule/bounds.py) [scripts](../../code/systems/cell-design/losses.py) also test, limit what can be gained by choosing an anchor for its price. Relays admit the two newest anchors (A.10), which are 8 blocks apart, so the cheaper saves up to about 1/9. A miner can take an anchor up to 48 blocks older than the newest, which saves up to about 3/7, and can sell that discount off chain.

[A simulation](../../code/systems/cell-design/README.md) shows how the rule behaves under load. The price follows mined cells, so it stays low despite demand if there is no aggregator, or if more than half of the blocks carry no cells. And when demand lies near the target and hardly responds to the price, the price is cheap to push up. We leave the constants open. They are hardest to choose at high load, since every cell burns at least $`b_{\mathrm{min}}`$. At 50,000 transactions per second, $`b_{\mathrm{min}}=1000`$ would burn $1.6\cdot10^{15}$ base units per year, three quarters of [the largest amount](../../conventions.md#costs), and a much lower floor makes spam that much cheaper.

### A.10 Mempool and roles

These rules are relay policy, and a block's validity does not depend on them. Fees come from the price rather than from bids. So a node keeps the first of two conflicting transactions that it sees, and chooses at random when it is short of room.

**Admission.** The first seen wins, with no replacement apart from the rule for side blocks below.

- A transaction is relayed only if $2m+n_X\le 128$, its items $X$ are standard under the transparent relay policy, and its transparent inputs spend mined outputs.
- The checks run in this order: size, C1 with the authorization of $X$, C2, the window of nullifiers, absence paths, and all $m$ proofs. An entry node, which receives a version without its paths, checks the proofs before it fetches them (A.11).
- Only then does the node make *conflict records* for what the version spends. They stay until the version's height $h+64$, or until its branch or $\mathrm{ctx}(h)$ is gone.
- When a version is first seen, $h$ must be one of the two newest allowed heights, and any expiry height must be at least $h+64$.
- A version already in the mempool is not taken again. A new version of the same txid is relayed once the old one has fewer than 16 blocks left or its $\mathrm{ctx}(h)$ is gone.
- Failures are cached by the hash of $d$ and the proof, or of the root, nullifier and path, or by the wtxid if it fixes them. So a tampered copy cannot bar an honest one. The cache is never used for blocks, and a section that does not match its commitment in the header does not condemn the block's hash.

**Eviction and selection.** Eviction is random, weighted by $2m+n_X$, and an evicted txid may return once before its $h+64$. Miners choose uniformly among versions, within the limits of C1 and C3. A miner who deviates earns more from a transaction with a padded $n_X$, so such padding can serve as a visible bid.

**Transactions without cells** follow the transparent relay policy in a mempool of their own, and the two mempools share their conflict records. Such a transaction's records stay until its expiry height, and for at most 64 blocks from first sight. It then leaves the mempool, and its txid is not taken again for 64 blocks or until it is mined. When a block is full under the limit on transparent data, these transactions can still crowd out those that have both cells and transparent items.

**Side blocks.** When a block loses a race, its versions should still be mined, even where nodes never saw their wallet proofs. C3 leaves room for a block to carry one old block proof beside its own. So take a side block with valid work, forked fewer than 16 blocks below the tip.

- Its versions qualify if they lie under one stamp, and pass the size rules and C1 to C4 on this node's chain.
- They travel with the block's cut stamps in place of wallet proofs, and need only have 16 blocks left.
- If the block arrived at most one below the tip, they replace, once, conflict records that were first seen after the block's parent and were not themselves made in this way. A replaced version counts as evicted.
- Their wallet proofs are still taken, once. An equal version that is already in the mempool keeps its proofs.

**Aggregates.** Wallets release their wallet proofs as they are, and relays keep them until $h+64$, so anyone can merge them without permission or help. Unmerging and dropping a conflict are both cuts, which need no proving. The rules have no step that lifts a proof to a newer anchor. A version lives 47 to 54 blocks, and then the wallet proves again.

An aggregate holds whole versions with one anchor, and a node that receives it cuts the leaves that it has not seen. Suppose that $n$ distinct live cells remain. The aggregate is relayed if its level is at most $1+\lfloor\log_8(\max(n,8)/8)\rfloor$, and if it doubles the coverage, at that level, of cells that pass N2 with no raw path. Wraps are not relayed, except as the stamps of a side block.

**Where relay falls short.** A block need not be sealed to be valid. An unsealed stamp of 68 kB fits the cap of C3 and can cover any number of cells. But the cap has room for only two wallet proofs, or for one if they check ML-DSA-87 signatures. With no aggregation, then, a block holds two cells, and policies with $t>4$ cannot spend. A miner who does not merge depends on other people's aggregates, and our relay rule serves such a miner badly in three ways.

First, the bound on levels leaves no room to shorten a proof. An aggregate of 50 cells, say, must be at level 1, where it is a wide proof of 371 kB against a cap of 131 kB. Almost no aggregate both passes the bound and fits in a block. With the prototype's shapes, the exceptions are a merge of just two cells, and a single step down from a completely full wide tree, of 64 or 512 cells and so on, all of them live and seen.

Second, whoever supplies the aggregate chooses the miner's transactions. An aggregator can thus censor with no hash power, and so can a relay, by cutting. An aggregate that leaves out a few cells and arrives first also keeps a complete one from being relayed, since the complete one does not double the coverage. The omitted versions then expire unless a miner merges them or carries them unmerged. No rule prevents this.

Third, the cuts that a miner is forced to make can overflow the cap on maps in C1, and we have no bound on their number.

The rule of one anchor per aggregate belongs to relay alone. Consensus puts no such condition on a stamp, and a miner who merges [covers versions at several anchors](../../code/shared/cell-prototype/cell/tests/anchors.rs) with one block proof. The integrity theorems of Appendix C hold for these stamps as they stand. Their games ask for a chain that meets every rule apart from the verification of stamps, and for evidence of each named item (C.3). A merge proof's relation (A.8) treats its slot values separately and reads no anchor. The validator computes each leaf's digest from that cell's own transaction, with the height, note root and price of its own anchor and, under pruning, the trie roots after that anchor. So Lemma A follows each item down its own path, and no step compares the anchors of two transactions. Relaying such aggregates would cost some privacy, because dead versions would be mined as visible cuts, and under pruning their nullifiers would link a retry on chain.

**Who keeps what.** Validators keep the frontier of the note tree, the block roots, the anchor contexts and the exclusion state, with bodies and undo data for the last 128 blocks. Archives keep every section of every block. Recovering a wallet, joining the network and any deeper reorganization all need an archive, and we do not specify joining from a snapshot.

A node that replays the chain may skip the compact and rest sections (A.6) of blocks more than 1,152 deep, and read their two digests per transaction instead. It can disagree with an archive only on a chain that has that much work on top of an invalid block.

Appendix E computes what each role stores, relays and proves under load. At 50,000 transactions per second, wallet proofs arrive at 3 GB per second. They must then be divided among aggregators, and how to handle conflicts between their mempools is open.

### A.11 The exclusion backend: queued tries

This backend lets validators forget old nullifiers. A nullifier is public once it is broadcast, so anyone can prove in the clear that it is absent from the pruned history, and wallets, devices and the cell circuit take no part. [The page on static nullifiers](../sets/static-nullifier-exclusion.md) develops the construction and credits the earlier work that it draws on.

Each shard's nullifiers form a queue in chain order, with a pointer. Those before the pointer have been inserted into a Merkle trie, of which validators keep the root. The difficulty is that the root keeps changing while a transaction waits to be mined. So absence is shown under the root as it stood at the transaction's anchor, and validators check the rest of the queue themselves.

Suppose that a shard holds 1,000 nullifiers, and that its pointer stood at 512 at the anchor and has since moved to 768. A path under the old root shows that a new nullifier is not among the first 512. Validators see that it is not among the other 488, because they keep the 256 newly inserted ones for as long as a live anchor may need them. Between them the two checks miss nothing, and an update never spoils a path that is in use.

**Shards.** Read a nullifier as a little-endian integer, and split its 256 bits from the top into 85 octal digits and a last digit of one bit. The nullifier's shard $\sigma$ is its first $\kappa$ digits, and $`\mathrm{Log}_{\sigma}`$ lists that shard's nullifiers in chain order. The number $\kappa\le 68$ is fixed when pruning (rule N3) is enabled, and is a constant of every later registry. Our costs take $\kappa=5$ at 100 transactions per second and $\kappa=8$ at 50,000.

**Trie.** The trie branches eight ways on each further digit, until at most three keys remain. Let $L$ be a list of keys at level $i$. If $|L|\le 3$, then $`R_i(L)=H_{\mathrm{qt}}(k_1\Vert k_2\Vert k_3)`$, with the keys in list order and padded with zeros. Otherwise let $c_j$ be $`R_{i+1}`$ of the keys whose digit $i$ is $j$. Then $R_i(L)$ is the root of the binary $`H_{\mathrm{qt}}`$ tree over $c_0,\ldots,c_7$, which has seven nodes. Write $Z$ for the root of the empty list.

The trie is a function of the chain alone, and never needs keys to be sorted. Leaves have 96 bytes and nodes 64, so neither can be read as the other. But no hash names its level, so every circuit must start at level $\kappa$ and skip none, and the digests $d'$ and $H_U$ below both bind $\kappa$. Otherwise a circuit built for another $\kappa$ could follow the wrong digits to a leaf that does not hold the value. [In a test](../../code/shared/cell-prototype/exclusion/tests/shard_digits.rs), a circuit that starts one digit early accepts absence paths for more than 290 of 300 filed values, and only the $\kappa$ in $d'$ keeps its digests from matching the validator's.

**State.** Each shard has a pointer $P$ and the root $`R_{\kappa}(\mathrm{Log}[0,P))`$. Validators keep this pair as it is now, and as it was after each of the last 8 heights below $y$ that are divisible by 8. They keep the log from the least of these pointers on, and call it the *window*. They also keep the log's length after each of the last 192 blocks.

**Facts.** Two facts about a trie can be proved. Both are public and need no zero knowledge.

- $\mathrm{Absent}(rt,nf)$: the path along digits $\kappa,\kappa+1,\ldots$ of $nf$ joins the root $rt$ to a leaf with no key equal to $nf$. This costs 3 calls per level and 2 for the leaf.
- $\mathrm{Update}(rt,rt',kd,n)$: inserting, in order, the $n$ keys hashed in $`kd=H_{\mathrm{kd}}(\text{keys})`$ turns $rt$ into $rt'$. Each step shows its key absent under the running root, and then writes it in the leaf's first free slot or splits the leaf.

There are three circuits for updates: $n=256$ at depth 9, $n=256$ at depth 17, and $n=16$ at depth $85-\kappa$, which is enough for any trie. The depth bounds both the old path and the level of a split. An update proof is a level-1 stamp over its $H_U$ values, without hiding. Its idle slots repeat slot 0. Having no children, it has the constant accumulator $(0,M(0))$, and its own matrix claims are checked like any stamp's. It has about 0.4 MB, so it enters a block only under further levels.

**Rules.** N1 and N2 are the two checks on a new nullifier, and N3 moves the pointer.

- **N1.** The nullifier is not in its shard's window, and is appended to it.
- **N2.** Let $rt_j$ be the root of the shard of $nf_j$ after the anchor block $h$.
  - A cleared leaf with bits $(e_0,e_1)$ has the digest $`d'=H_{\mathrm{cl}}([\kappa]\,\Vert\,d\,\Vert\,nf_0\,\Vert\,e_0rt_0\,\Vert\,nf_1\,\Vert\,e_1rt_1)`$, which the validator computes. Here $e_jrt_j$ is $rt_j$ if $e_j=1$, and zero otherwise.
  - The merge proof that verifies the cell's wallet proof also checks $\mathrm{Absent}$, at depth at most 17, for each nonzero root. It puts $d'$ in its tree (A.8).
  - $nf_j$ passes if $rt_j=Z$, or if an active leaf of the cell has $e_j=1$, or if the block carries a raw path for $\mathrm{Absent}(rt_j,nf_j)$, of at most $85-\kappa$ levels, that verifies outside the circuit.
- **N3.** An *update item* is $(\sigma,n,rt')$, with $`n\in\{16,256\}`$ and $rt'\ne 0$.
  - Whatever $n$ is, the 256 keys from $P$ on were filed at heights at most $y-128$, or at most $y-192$ if $n=16$. So an item with $n=16$ is a fallback: it becomes valid 64 blocks after the same 256 keys are old enough for an item with $n=256$.
  - The validator computes $kd$ over $\mathrm{Log}[P,P+n)$, and $H_U([n+2^{32}\kappa],rt,rt',kd)$ must be an active leaf, where $rt$ is the shard's current root. Then the root becomes $rt'$, and $P$ grows by $n$.
  - Items apply in order, after the block's transactions. A block has at most $\lceil B_c/64\rceil+1024$ of them.
- **N4.** A reorganization rewinds the state.

On the first branch N3 is disabled, and cleared leaves, update items and raw paths are invalid. Every root is then $Z$, and the window is the full set of nullifiers, kept in order.

Theorem 4 (C.7) makes the opening example exact: given witnesses, no value is filed twice. Since the trie holds keys at full width, an unfiled value also always has a path. The theorem rests on collision resistance, and needs it for as long as the chain runs, because each root builds on the one before. The prototype [runs the backend with real proofs](../../code/shared/cell-prototype/exclusion-proofs/tests/chain.rs) on a single shard, and a model checker [finds no double filing](../../code/systems/cell-design/tests.out) in small states (Appendix G).

**Relay.** A wallet never sends a nullifier alone. It hands the whole transaction to an entry node, which checks the proofs and then fetches paths, under the roots at $h$, from any index holder. A holder who answers "spent" must show a membership path. Further relay needs the paths, and a bad one is dropped without condemning the transaction. A path lives as long as its version. A wallet's own node never fetches paths. It passes the version without them along a *stem* of other nodes, whose exact rules we leave open.

**Costs.** A packed path takes [0.6–0.75 kB](../../code/shared/cell-prototype/counts.out) on average, depending on the trie's size, and we compute 7.8 kB at worst, for the 80 levels of $\kappa=5$. Third parties prove [126 to 174 calls](../../code/sets/static-nullifier-exclusion/keyed-data/run.out) per nullifier, for one absence check and one insertion at depth 9 or 17. In the keyed-data mode that is 82 to 114 calls. Appendix E has the times and the totals under load.

**Limits.** Once N3 is on, every spend needs one reachable holder of its shard. If a shard is lost, its cells stall, though blocks go on. Updates are unpaid, and if nobody proves and mines them, the windows grow back toward the full set. So N3 needs a payment rule, which is an open problem.

An attacker can also deepen our tries, by searching for dummy notes whose nullifiers share long prefixes. An update that is forced onto the deepest circuit costs 498 calls per key at $\kappa=5$, or 552 with the absence check, against the usual 126 to 174. We compute that forcing every batch there takes 1.6% of all filed nullifiers, and about $2^{57}$ trials per year at 100 transactions per second or $2^{66}$ at 50,000 (Section 10 of [the page on static nullifiers](../sets/static-nullifier-exclusion.md)). At the larger scale, the updates then exceed N3's cap on items. No rule prevents this.

These counts are classical and ignore memory. Each batch takes four nullifiers that share their first $3(\kappa+17)$ bits. The algorithm of [Liu and Zhandry](https://eprint.iacr.org/2018/1096) finds one such set in about $2^{31}$ or $2^{35}$ quantum queries, the power $7/15$ of the number of prefixes. [We estimate](../../code/systems/cell-design/losses.out) that $j$ sets together cost $j^{8/15}$ times as much. So a year takes about $2^{44}$ or $2^{53}$ queries, given quantum access to a table with as many entries.

### A.12 The keyed-data mode

A keyed compression takes 96 bytes, and in most of the standard mode's calls a third of them are a constant key. The keyed-data mode fills that slot with data, so that one call hashes three digests and trees can be ternary. It also hides secrets by hashing them directly, with no coset commitments and no expander. A cell then takes 634 calls on the first branch, against 826. The wire format, addresses and scanning have the same bytes in both modes.

Its unit is $`h_{\tau}(k;b)`$, one keyed BLAKE3 compression with a 32-byte key slot $k$, a 64-byte block $b$ and a 58-bit tweak $\tau$. It needs three further assumptions (C.2): collision resistance when the attacker chooses the key slot (*free-start* collision resistance), resistance to collisions across keys and tweaks, and PRF security with the key placed in the block.

In the table, a pair of counts is for note paths of 30 and of 36 calls.

| Part | Keyed-data mode | Calls |
|-|-|-|
| Owner; address key | $`H_{\mathrm{ow}}(nk\Vert pol)`$; $`H_{\mathrm{pk}}(ow\Vert bl)`$ | 1 each |
| Commitment | $`H_{\mathrm{cm}}([0,v]\Vert\rho\Vert rcm\Vert pk)`$ | 2 |
| Nullifier | $`H_{\mathrm{nf}}(nk\Vert rcm\Vert\lambda\Vert bl)`$ | 2 |
| Link | $`H_{\mathrm{lk}}`$ of the salt, the state's words and $pol$ | 2 |
| Note tree | Ternary nodes $`h_{\tau}(c_0;c_1\Vert c_2)`$, in tiers of depths $d_B$, 8 and 13 | $d_B+21$ per path |
| Statements and lists of keys | Chains of $`h_{\tau}`$, tweaked by kind and block index | 5 for a cell |
| Trie level | Three ternary parts under one top, tweaked by part and level. The cleared digest omits $\kappa$ | 2 per level, and 1 for the leaf |
| Proofs and folds | Data in the key slot. The tweak names the registry, level, geometry, kind, step and index | 1,023 or 1,029 to verify a wallet proof |
| Signature | $`ak=h_{\tau}(ask;M_0)`$ on a 64-byte block. A signature has 16,712 bytes | 266 |
| Cell, without its signature checks | | 102 or 114 |
| Cell | | 634 or 646 |

The depth $d_B$ is 9 on the first branch, and our costs take 10 at 100 transactions per second and 15 at 50,000, for paths of 30, 31 and 36 calls. A block holds at most $\lfloor(3^{d_B}-16)/2\rfloor$ cells. That is 9,833 on the first branch, which [sustains](../../code/systems/cell-design/traffic.out) about 66 per second, while depth 15 sustains 47,800, a little short of the larger load. Appendix E compares the proofs and times of the two modes.

Different uses must have disjoint sets of inputs to the compression, so the top 4 bits of a tweak name a family of uses. Families 0 to 10 are those of [the registry design](registry-specification.md), and 11 and 12 serve the signature, by rule A4 of [its page](../signing/preimage-proof-signature.md). In family 3 the note tree has subtag 0, and a trie has 6 for its leaves, 8 to 10 for the parts of a level and 11 for their top. A trie leaf has level 0. The level under subtags 8 to 11 is the index $i$ of the digit (A.11), counted from the top of the nullifier. It is not a height, and is not counted from the shard's root. In family 4 statements and $`H_{\mathrm{agg}}`$ have domains 1 and 2, and $H_U$ and $kd$ have 3 and 4. The line signature of Appendix E takes family 13. Each domain has one key. Outside the chains, whose tweaks number the blocks and mark the last, it also has a fixed input length. That length is never 16 bytes, which the registry design reserves for its PRF calls.

## Appendix B. Keys, delivery, the wallet and the device

This appendix specifies everything outside consensus: how keys and addresses derive from the seed, how a note reaches its payee, what a host computes, and what the device checks and shows.

One aim shapes all of it, that [the wallet be stateless](../../goals.md#r39). The device stores only the seed. Every algorithm of the host is a function of its keys and settings, the chain, the request, fresh randomness and a log of approvals, whose entries die 128 blocks after their deadlines (B.7, B.9). A wallet that loses the log can make a retry that links, or pay twice. B.12 lists every piece of state, and B.13 what the rules leave open. Figures are for the standard mode unless they say otherwise.

### B.1 Notation

The hashes are those of A.2. Circuits compute $`H_{\mathrm{dom}}`$, which is keyed BLAKE3 under a public key, and $`\mathrm{KH}_k`$ and $`\mathrm{XOF}_k`$, under a secret one. $\mathrm{Com}$ is the coset commitment, and $\mathrm{Exp}(x)=(\hat{x},\omega_x)$ stretches a secret into a key and a mask.

Outside the circuit, $H_2$ and $G$ are cSHAKE256, $B_2$ is BLAKE2b-256, and $F(k;\mathrm{tag},x)$ is $H_2$ used as a PRF under the key $k$. The only tag with two uses is $\mathrm{bl}$, which serves both for addresses and for the wallet's own outputs. Where two other formulas show the same short name, such as fill or hedge, the full tags differ.

We add two conventions.

- Inside a hash, the *KEM id* is the 32-byte digest of A.3. In an address's $\mathrm{body}$, and so in its fingerprint $fp$ (B.5), it means only the KEM's one-byte identifier.
- The *parameter text* is the fixed texts of the account version, the KEM id and the derivations of this appendix.

The other symbols come from Appendix A.

| Symbols | Meaning |
|-|-|
| $m$; $a=2i+j$ | The number of cells; action $j$ of cell $i$, which shows a nullifier $nf_a$ and a commitment $cm_a$ |
| $N$, $hdr$, $c$, $\mathrm{out}$, $\mathrm{mem}$ | A cell's 24-byte nonce, its two 8-byte value headers, its KEM ciphertext, its 48-byte outgoing record and its 528-byte memo field. Consensus checks only their lengths |
| $h$, $b(h)$, $\phi$ | The anchor's height, the price per action at that height, and the fee |
| $X$, $\mathrm{pub}$, $sh$ | The transparent items, the value that leaves the pool for them, and the sighash |
| $(v,\rho,rcm,pk)$ | A note: its value, the value that makes it unique, its commitment randomness and its address key, which hides the owner under a blind $bl$ |
| $\lambda$ | A note's leaf, which hashes $cm$ with the words $(\mathrm{mode},\mathrm{amt},w_2,w_3)$. A proved leaf has mode 0 and is worth $v-\mathrm{amt}$, where $\mathrm{amt}$ is the fee at action 0 and zero elsewhere |
| $\mu$ | The public amount of a *mint*, a shielded output of the coinbase. Its leaf has mode 1 and $v=0$, and is worth $\mu$ |
| $sc=(lo,hi,D,\mathrm{cap})$ | A scope: a range of actions, a deadline height and a cap on the fee. The device signs $`msg=H_{\mathrm{msg}}(sh\,\Vert\,sc)`$ |

### B.2 Accounts

A device that stores only its seed cannot remember its accounts. So each account is described by one string, its *descriptor*, which lists its members and from which its viewing keys derive. For a *single* account, which has one member, the device derives the descriptor itself. For a shared account the members assemble it once, at *enrollment*, and a host presents it whenever it is needed.

**Table.** Firmware and wallets hold an append-only table of networks, account versions and branch ids. An account version $ver$ is never removed. It fixes forever the signature algorithm $\mathrm{alg}$, the text from which keys are derived, the hash mode and all derivations. On each branch, $\mathrm{alg}$ in turn fixes the signature's parameter set (A.3).

For each branch, the table lists its constants, the account versions that can be paid, the KEM id and a *dust floor*, below which the device does not count an output as kept (B.10). That floor does not follow the price. It is the host that skips notes worth up to $b(h)$ when it builds a transaction, until the price falls.

**Member.** The seed has 256 uniform bits, and enters only $H_2$ and the call that derives transparent keys (A.3). A *path* is $(net,ver,kind,idx)$: a network, an account version, a kind (single or shared) and an index. At each path the seed gives three 32-byte values, which together form a *member*.

- $ak$ is the digest of the spend key in the signature slot. It depends on the seed, the path and the fixed text of $ver$, and never on the firmware build.
- $uw=H_2(\mathrm{seed};\mathrm{uw},\mathrm{path})$ is the member's upgrade word, reserved for a later change of signature scheme.
- $vb=H_2(\mathrm{seed};\mathrm{view},\mathrm{path},\mathrm{roster})$ are the *view bytes*, the member's contribution to the account's viewing keys. The *roster* is empty for a single account. For a shared one, which needs signatures from $t$ of its $n$ members, it is the threshold $t$ and every member's $(ak,uw)$.

**Descriptor.** An account is $Z=(net,ver,kind,idx,t,\mathrm{members})$, in fixed widths, with 96 bytes for each of its $n$ members. It holds no names, dates or roles. It is well formed if $1\le t\le n\le 15$, the $ak$ strictly increase, all the members' values are distinct, and a single account has $t=n=1$.

The *account name* is $acc=H_2(\mathrm{acc};Z)$, and the *view seed* is $vs=H_2(\mathrm{view};Z)$. The name keeps all 256 bits, because a co-member chooses part of $Z$ and could search for a collision.

**Index.** The index has 16 bytes, in the path, in the descriptor and in the *banner* that heads the device's screens (B.10). For a single account it is below 64. A shared account has $n\ge 2$ and

```math
idx=H_2(\mathrm{enrol};t,n,\text{text},\text{sorted nonces}),
```

where the text names the members, and the $n$ nonces have 32 bytes each and include the device's own. So nobody keeps a count of used indices.

**Enrollment.** This is one session of the device, and an abort or any change starts it again.

1. The device draws its own nonce and releases it first. It computes $idx$, and shows the network, the account version, $t$, $n$, the text and the words "view all".
2. When the user approves, it releases $(ak,uw)$ and reads the list of members' keys. The list must be well formed, have $n$ members and hold the device's own pair.
3. After a second approval, it releases the view bytes.

The hashed index guards against a relay attack on our enrollment. Suppose that an attacker opens one enrollment with Alice and another with Bob, at the same index, and shows each of them the other's keys as its own. Both devices then release their view bytes for the same roster. The attacker now holds the descriptor of a third account, whose members are Alice and Bob, and a descriptor is a full viewing key (B.3). With a small index, the attacker could simply name an account that the two already share. Fresh nonces prevent this, since reaching a given index then takes a 16-byte preimage. The attack returns if both devices repeat their old nonces and both users approve the old text again.

What remains is to make two open sessions agree on some new index. They show different texts, so this needs a collision in 16 bytes, which takes $2^{64}$ hashes or $2^{43}$ quantum queries, well below the aims of profile P1. The search can run over the attacker's own nonces, with both texts fixed. A match gives the view of the new account so created, in which Alice and Bob each take the other's keys for the attacker's. A 32-byte index, with a nonce that is hedged against bad randomness, would raise the cost to $2^{128}$ hashes and, we estimate, to more than $2^{80}$ quantum queries. The rules and bounds on this page are for 16 bytes.

Outside enrollment, a shared account's member that is not already in the host's descriptor leaves the device only by an export marked "rebuild: view all". It goes to a host in the user's own hands, which checks the account name.

**Policy.** The members' $(ak,uw)$ and the view seed make the key tree of A.5, whose root $kr$ gives the policy $`pol=H_{\mathrm{pol}}([\mathrm{alg},t]\,\Vert\,kr)`$. Leaf 15 is a hash of $vs$, so the policy binds all of $Z$.

**Account reference.** Every device command names a path $(net,ver,kind,idx)$. For a single account, the device derives $Z$ and reads nothing more. For a shared account, the host supplies $Z$ with every command. The device checks that $Z$ is well formed, matches the path, and lists the device's own $(ak,uw,vb)$ as one whole member.

**Restore.** A restore scans 8 single indices of every account version in one pass, and more when asked, so hosts warn above that number. A shared descriptor cannot be found from seeds alone, since its index came from nonces. It can be rebuilt from all $n$ seeds together with their banners.

### B.3 Keys and the capability chain

A user should be able to hand out part of their view of an account. A shop's till needs to issue addresses and see receipts, while an auditor needs to see spends as well. So we derive a chain of keys, each weaker than its parent, as Sapling and Orchard do, and we borrow their names. None of these keys can approve a spend, and none changes with use. All but the last come from the account's descriptor $Z$, with its view seed $vs$ and policy $pol$ (B.2).

| Key | Definition | Lets its holder |
|-|-|-|
| Full viewing key $fvk$ | $Z$ | Derive every key below except $hk$ |
| Viewing key $vk$ | $(net,ver,pol,nk,vr)$, with $vr=F(vs;\mathrm{vr})$ | Scan and issue addresses as $fvk$ does, but not prove |
| Nullifier key $nk$ | $H_2(F(vs;\mathrm{nk}),pol)$ | Compute the nullifier of a note, given its opening (A.5) |
| Owner $ow$ | $`\mathrm{Com}_{\mathrm{ow}}(H_{\mathrm{ow}}(\widehat{nk}\,\Vert\,pol);\omega_{nk})`$ | Derive an address key $pk$, given its blind |
| Proving key $pak$ | $nk$, $t$ and the key tree | Prove, given openings and signatures |
| Outgoing key $ovk$ | $F(vr;\mathrm{ovk})$ | Make and read records of payments |
| Change key $chg$ | $F(vr;\mathrm{chg})$ | Make and read the account's own outputs, given $ow$ |
| Incoming key $ivk$ | $(net,ver,ow,iv)$, with $iv=F(vr;\mathrm{iv})$ | Issue addresses and read receipts |
| Diversifier key $dk$ | $F(iv;\mathrm{dk},ow)$ | Derive diversifiers and blinds |
| Detection key $dtk$ | $dt=F(iv;\mathrm{dt},ow)$ | Decapsulate, without knowing $pk$ |
| KEM seed $sd$ | $F(dt;\mathrm{kem},\text{KEM id})$ | Derive the KEM's secret key |
| Hedge key $hk$ | $H_2(\mathrm{seed};\mathrm{hedge},acc)$ | Hedge a host's randomness |

The chain runs one way. From $fvk$ come $pak$ and $vk$. From $vk$ come $ovk$, $(chg,ow)$ and $ivk$, and from $ivk$ come $dtk$ and the addresses. B.11 lists what each key opens if it is revealed.

We call $vk$ the *compact* viewing key. Beside the network and the account version it has 96 bytes, however many members the account has. The fingerprint of an address (B.5) depends on all of $vk$, so one fingerprint checks the whole key.

The hedge key is mixed into a host's random bytes, in case they repeat or can be guessed (B.7). [Bellare et al.](https://eprint.iacr.org/2012/220) study such hedging for public-key encryption. The key lies outside $fvk$ and is never needed for recovery. A host that lacks it uses $F(vs;\mathrm{hedge})$, which gives no such protection against other holders of $fvk$.

The values $ow$, $pk$ and $cm$ hide their contents by Lemma C, with $H_2$ as a random oracle. A nullifier also needs keyed BLAKE3 to be a PRF. C.2 states these assumptions, and those that replace them in the keyed-data mode.

### B.4 The KEM slot

A.3 defines three KEMs, and this section compares them as a wallet meets them. One KEM is live on each branch, and all its ciphertexts have one length.

Recall that an address is named by a 16-byte diversifier $\delta_v$ and a 32-byte tag $sg$, from which $\mathrm{Addr}$ derives its encapsulation key $ek$. $\mathrm{Enc}$ deterministically encrypts the sender's seed $\mu_s$ under a 32-byte label $ad$, and $\mathrm{Dec}$ returns $(\delta_v,\mu_s)$ or rejects. $\mathrm{Lab}$ lets anyone who knows the seed read $\delta_v$ from the ciphertext. $\mathrm{Fill}$ makes the filler for a cell with no payee.

A scanning wallet does not know which of its addresses a ciphertext is for, and it keeps no list of those that it has issued. Our diversified KEM therefore works backward. It first decodes $\mu_s$ with the account's one secret, which needs no address. The seed then unmasks the diversifier, which travels in the ciphertext's last field,

```math
x=\delta_v\oplus G(\mathrm{mask};\mu_s,ad).
```

Only now does $\mathrm{Dec}$ derive the address. It encrypts again, and accepts if it gets the same ciphertext.

ML-KEM's interface gives one public key per secret. So our wrapper gives an account eight key pairs, lets $\delta_v$ select one, and tries all eight. Addresses under the same pair form a visible *class*. A request for an address may name its class, though our privacy proofs do not cover that choice when the detection key is revealed (C.9).

**Sizes and speed.** The table gives sizes in bytes. The *stream* is the part of a cell that a wallet needs in order to find its notes: the nullifiers, commitments, nonce, value headers and ciphertext.

| KEM | Ciphertext | Address | Stream per cell | One-cell body | Failure rate $\delta$ |
|-|-|-|-|-|-|
| In general | $\vert c\vert$ | $99+\vert ek\vert$ | $168+\vert c\vert$ | $762+\vert c\vert$ | |
| Our diversified KEM, set L34 | 1,488 | 1,507 | 1,656 | 2,250 | $2^{-278}$ |
| Wrapped ML-KEM-1024 | 1,616 | 1,667 | 1,784 | 2,378 | $2^{-174.8}$ |
| Wrapped ML-KEM-768 | 1,136 | 1,283 | 1,304 | 1,898 | $2^{-164.8}$ |
| Wrapped ML-KEM-512 | 816 | 899 | 984 | 1,578 | $2^{-138.8}$ |
| Our eight-sample KEM, D87 | 2,384 | 2,563 | 2,552 | 3,146 | $2^{-227}$, plus $2^{-128.2}$ per wallet |

The rates for ML-KEM are those of FIPS 203. Ours are computed in floating point for exact Gaussians, and counting [the sampler's error](../delivery/lwe-diversified-addresses.md) raises the two bounds to $2^{-192}$ and $2^{-170}$. Our proofs use the rates as averages over keys, so the bounds can be much weaker against someone who holds the detection key or picks the KEM seed. A.3 and C.10 say where those bounds become vacuous, and stop ruling out a stranded payment or a false proof of delivery.

In the prototype, $\mathrm{Dec}$ [takes](../../code/systems/cell-design/scan.out) 51 µs for L34 with AVX2, or 107 µs with SSE2. The wrapper's time depends on the code beneath it. On a portable implementation of ML-KEM-1024, the same runs take 1.1 to 1.2 ms for the eight decapsulations, with the cheaper test of A.3 in place of a second encapsulation. On AVX-512 code for the standard, eight decapsulations and eight encapsulations [take](../../code/wallets/scan-stateless-wallet/scan/time.out) 67 µs, or 57 and 52 µs for the two smaller sets. [The eight-sample KEM](../delivery/lwe-diversified-addresses.md) has code of its own, which [takes](../../code/delivery/lwe-diversified-addresses/time.out) 0.41 ms with AVX2.

So through the standard's own calls the wrapper is at best about as fast as L34. By stepping outside ML-KEM's standard interface, a scanner can [decrypt under every key and encrypt again only once per cell](../sets/cell-light-clients.md). Such a trial [takes](../../code/sets/cell-light-clients/trial.out) 45 to 65 µs in portable code. In vector code it [takes](../../code/systems/sealed-cell-design/scan.out) 27 µs with AVX2, about half of L34's time. A server that scans for many accounts shares that one encryption among them, so each further account adds only its eight decryptions, which [take](../../code/sets/cell-light-clients/stage_one.out) 3.1 µs per cell in batched AVX-512 code. Under L34, each account costs the server a whole $\mathrm{Dec}$.

The device recomputes each payment's ciphertext, and derives any address that it shows. For L34, checking a whole payment takes 138 Keccak permutations, 100 of them for the ciphertext, and 12 number-theoretic transforms. An address takes 153 permutations, 7 transforms and 1,792 Gaussian samples. On an emulated Cortex-M4, [our kernels](../../code/shared/device-kit/test_shake_ntt.out) take 9,600 cycles for a permutation and about 8,400 for a transform of this length. From these [we estimate](../../code/systems/cell-design/traffic.out) 1.6 million cycles per payee and 2.8 million per address.

**How the requirements are met.** C.2 states DK1 to DK5 exactly.

| Requirement | Our diversified KEM, sets L34 and L35 | Wrapped ML-KEM-1024 |
|-|-|-|
| DK1: decryption rarely fails | A proved bound, evaluated numerically | The standard's rate |
| DK2 and DK2′: addresses show only which share $ek$, and payments look like filler | Reduced to Module-LWE; no two addresses share $ek$ | Reduced to Module-LWE; eight classes |
| DK3: beside one $cm$, a pair $(c,ad)$ names one address | With hashes as random oracles | From collision resistance |
| DK4: the work does not depend on secret or decoded values | [Taint tracking and timing tests](../../bench/ct/README.md) of $\mathrm{Dec}$, on one architecture | Rests on the implementation of ML-KEM, and sampling the matrix is exempt (A.3) |
| DK5: no counter or limit on use | Holds | Holds |

The reductions treat the hashes outside the circuit as random oracles, and their lattice terms grow with the numbers of addresses and payments (C.10). The classical proofs are on the pages for [the diversified KEM](../delivery/lwe-diversified-addresses.md) and [the wrapper](../delivery/cell-labeled-kem.md) (Theorem K there adds the term for the cheaper test). [The quantum proofs](../delivery/delivery-kem-quantum.md) put a lattice term under a square root. When all counts reach $2^{64}$, their bounds also have a constant term, which Theorem 5 doubles. It is $2^{-57}$ for L34, and about $2^{-25}$ for our wrapper after $2^{128}$ trial decryptions.

DK4 needs care, because the sender chooses the diversifier that $\mathrm{Dec}$ decodes. Our $\mathrm{Dec}$ runs every step on every input (A.3), but it still samples an address's secret error at that diversifier. Leakage from that step lies outside our assumptions. Our tests compare running times and trace secrets to branches and memory addresses, and cover neither power nor radiation.

**What a detection key leaves hidden.** A user may hand $dtk$ to a server (B.8), and the worst case is one popular server that holds every account's. It recovers each payment's seed $\mu_s$. So it sees arrivals, links the payments to one address and the addresses of one account, and recognizes the cells with no payee.

But the note key also hashes the address key $pk$, which $dtk$ does not give. Fix in advance a set of addresses whose $pk$ the server lacks, and let each payer, its prover and the prover of the later spend be honest, with fresh randomness or a hidden hedge key as in Lemma H of C.8, and with $ovk$ or $fs$ hidden. Then the values and memos paid to those addresses stay hidden unless someone discloses them. This is Theorem KE of [the delivery proofs](../delivery/cell-labeled-kem.md) in the keyed-data mode, and Theorem 5 with every detection key shown in the standard mode (C.9).

Against a quantum server we have [a sketched proof](../delivery/delivery-kem-quantum.md). In the keyed-data mode, at the counts of C.11, its bound gives 69.2 bits with an ideal compression function. Without one, the corresponding term of Theorem 5 includes a PRF advantage, and taking that advantage at its value for a random function gives 50.5 bits.

### B.5 Addresses

An address is a function of $ivk$ and any 16-byte diversifier $\delta_v$. The diversifier comes back with every payment, so a wallet can issue an address and forget it. It picks $\delta_v$ in one of three ways.

- At random, as $F(dk;\mathrm{rnd},\text{KEM id},\text{fresh bytes})$.
- By number, as $F(dk;\mathrm{num},\text{KEM id},\text{index})$. The request gives the 8-byte index, which is never read from disk.
- By default, as $F(dk;\mathrm{dflt},\text{KEM id})$.

No rule needs the index back from the diversifier. A wallet that numbers its invoices matches a receipt by deriving the diversifiers of the numbers that are open. A number can be issued twice (B.9), so duty U3 of B.10 does not let the user attribute a payment by it. Two of an account's diversifiers that are derived from different inputs agree with probability $2^{-128}$, and Theorem 5 counts such repeats among its small terms (C.9). That term grows with the square of the number of addresses in one account. It [is](../../code/systems/cell-design/losses.out) $2^{-46}$ at the $2^{40}$ of C.9, and it reaches 1 at $2^{63}$.

The diversifier fixes the blind $bl$, the address key $pk$ that notes will name, the tag $sg$, and the address's *body*, which tells a payer how to encrypt:

```math
\begin{aligned}bl&=F\big(F(dk;\mathrm{bk},\text{KEM id},\delta_v);\mathrm{bl},ow\big),\\ pk&=\mathrm{Com}_{\mathrm{pk}}\big(H_{\mathrm{pk}}(ow\,\Vert\,\widehat{bl});\omega_{bl}\big),\\ sg&=F(dt;\mathrm{sg},\text{KEM id},\delta_v),\\ \mathrm{body}&=\big(ver,net,\text{KEM id},\delta_v,sg,\mathrm{Addr}(sd,\delta_v,sg)\big).\end{aligned}
```

The *fingerprint* $fp=G(\mathrm{au};pk,\mathrm{body})$ has 32 bytes, and screens show it in full. Its first 16 bytes are the check value $au$. The address is $(pk,\mathrm{body},au)$, which takes $32+3+16+32+16=99$ bytes plus $ek$, or 1,507 bytes for L34. Its *short form*, which a payer records, is $`adr=pk\,\Vert\,au`$.

An address is *payable* if $au$ checks, the network is ours, and the account version $ver$ and the KEM id are listed for the branch. Under wrapped ML-KEM, $ek$ must also pass the check of FIPS 203. An address has no date, and there is no limit on indices and no directory. Through $ver$ it shows the account's signature algorithm. It does not fit in a memo, so a payment cannot carry a reply address.

A change of KEM, or of the payable account versions, voids old addresses and loses no funds, provided that the new scheme takes a new identifying byte. The proviso matters. An address carries only the byte, so a payer cannot tell two schemes that share it apart. If they differ in a derivation, a wallet under the first issues addresses that stay payable, and the same seed under the second does not find the payments. The formulas of A.3 for the byte do not ensure the proviso, since the three ML-KEM sets share one, and L24 would share that of L34, so the table of B.2 must never list two KEM ids under one byte on a network. The other derivations of this appendix are fixed by the account version.

### B.6 Labels and notes

Every output is made from one 32-byte *note key* $k$. Whoever has $k$ and the address key can read the value and the memo, and recompute the note. So delivery comes down to finding $k$ again from static keys and the chain. A payee gets it through the KEM, and a builder derives it from the output's *label*, a public value that does the work of a counter.

**Labels.** Action $a$, at position $j$ of a cell with nonce $N$, has the label $ad=B_2(0,nf_a,N,j)$, and the note that it makes has $\rho=nf_a$. A mint of amount $\mu$ has

```math
ad=\rho=B_2(1,\text{height},\text{previous block hash},\text{rank},\mu,N).
```

A label occurs at most once on a chain, because its nullifier does, or its height and rank. The nonce separates different builds that spend the same note (Lemma U in C.8).

**Making an output.** For a value $`v<2^{51}`$, written in 51 bits, $\mathrm{Note}(k,pk,v,\rho)$ computes the note's randomness, its commitment and an 8-byte *header* that masks the value:

```math
\begin{aligned}rcm&=F(k;\mathrm{rcm},pk,v,\rho),\\ cm&=\mathrm{Com}_{\mathrm{cm}}\big(H_{\mathrm{cm}}([0,v]\,\Vert\,\rho\,\Vert\,\widehat{rcm}\,\Vert\,pk);\omega_{rcm}\big),\\ hdr&=(v\,\Vert\,0^{13})\oplus F(k;\mathrm{pad},cm).\end{aligned}
```

The memo's text is padded injectively to 512 bytes. The field $\mathrm{mem}$ is its deterministic authenticated encryption (the SIV mode of [Rogaway and Shrimpton](https://eprint.iacr.org/2006/221), with a 16-byte tag) under $F(k;\mathrm{mem})$, with $(ad,cm)$ as associated data.

**Opening an output.** $\mathrm{Open}(k,pk)$ unmasks $hdr$ and requires the 13 zero bits. A mint has no header and takes $v=0$. It then recomputes $cm$, which serves as the authentication tag, and on a proved leaf it requires $\mathrm{amt}\le v$. If all this holds, it credits the leaf's value. Credit never depends on the memo or on the outgoing record $\mathrm{out}$.

**Own outputs.** Output $a$ uses the keys $chg$ and $ovk$ of the account that owns $nf_a$. An *own* output returns to that account, and output 0 of a cell is always own. It takes

```math
k=F(chg;\mathrm{note},ad),\qquad bl=F(k;\mathrm{bl},ow),
```

so it needs no ciphertext, and every change note has a fresh $pk$. If output 1 is own too, then $c=\mathrm{Fill}(F(r;\mathrm{fill},a))$ for the build randomness $r$ of B.7, $\mathrm{out}$ is filler, and the memo's text is empty.

**Payments.** A *pay* output is an output 1 or a mint. For a payee's address with short form $adr$, it takes

```math
\begin{aligned}\mu_s&=F(ovk;\mathrm{seed},\text{KEM id},ad,adr,fs),\\ c&=\mathrm{Enc}(\delta_v,sg,ek,\mu_s,ad),\\ k&=G(\mathrm{note};\mu_s,ad,\delta_v,pk),\\ \mathrm{out}&=adr\oplus F(ovk;\mathrm{out},ad,cm,fs),\end{aligned}
```

with $\mu_s$ cut to the KEM's canonical form. A payer who wants to keep a record sets $fs=0$. The 48 bytes of $\mathrm{out}$ are then enough to reopen the payment from the chain: $ovk$ unmasks $adr$, which gives $\mu_s$, and $\mathrm{Lab}$ supplies the $\delta_v$ that $k$ still needs. For an *unrecorded* payment, $fs$ is 32 fresh secret bytes.

**Dummy inputs.** A dummy is a zero note under the account's own policy, and needs approval like any input. Its leaf has mode 0 and all words zero, and $(\rho,rcm,bl)=F(chg;\mathrm{dum},ow,N,j)$. A wallet can therefore recognize its own dummies' nullifiers on chain.

### B.7 Build, Prove and Joint

A host makes a payment in two steps, with the approval between them. *Build* fixes everything that the device will sign. *Prove* adds the parts that may change from one version to the next, and can run many times. Most of the rules below concern a third matter, which is how to build the same payment again without paying twice. *Joint* lets several payers share a transaction.

#### Build

Build takes the accounts' descriptors and hedge keys, the chain, a request, the log (B.9) and 32 fresh bytes $z$. It fixes all the effecting data, and the draft that goes to the signers is the *plan*. The host then holds a *session*, with the openings, the transaction's bytes and, once they arrive, the signatures. A session lives in RAM or a throw-away file and serves one Build. If it is lost, Build runs again.

Build follows these rules. The log's *entries*, and what it means for one to be *pending* or *seen*, are defined under Retries below.

- **Frame.** The chain has been read without gaps from the *birthday*, where the wallet's scan starts (B.8). The accounts fit one APPROVE command, and each payment is named to the signers of the range that funds it.
- **Anchor.** The branch is that of height $\mathrm{tip}+1$, and $h$ is the greatest multiple of 8 that is at most $\mathrm{tip}-10$. Build waits if rule C2 bars that anchor.
- **Inputs.** Rules Y1 to Y4 come first. Subject to them, Build takes the fewest notes under the root at $h$, and breaks ties by position. It skips notes worth at most $b(h)$, and the inputs of pending entries.
- **Seen inputs.** The inputs of a seen entry are skipped only up to 64 blocks above the greatest anchor read for it, and are ordinary notes after that. An unattended host that waives Y4 by a setting skips none of them.
- **Size.** $m$ is the least value that fits the inputs, one payable payee per cell, the slots for change, at least $t$ actions in each policy's run, and whole cells for co-payers.
- **Deadline.** $D=h+112$, which is 2.3 hours past the anchor. The request may ask for up to $h+1216$, or 25.3 hours. The lock time and expiry height are 0.
- **Cap.** By default the cap is the fee with the price $b$ doubled, whatever $D$ is. That is enough up to $D=h+112$. With a later deadline, a doubling of $b$ forces a wait or a new Build. The request may instead ask for any cap from $\phi$ up. The cap is always below $2^{51}$, and is 0 if $lo>0$.
- **Change.** Output $lo$, the first of the builder's range, takes the change, which must be at least the cap. With several accounts it takes the smaller of two amounts: the change, and the cap plus its own account's input. The rest fills the first own output of each other account, in action order, each up to that account's input. If some is left over, the layout does not fit.
- **Own outputs.** An own output has value only if its account has a real or a transparent input in this transaction. The user's other accounts are paid by address.
- **Transparent inputs.** These are built under the single account of their seed and index, which holds action 0.
- **Foreign keys.** Every builder has an account. The device that signs for action 0 refuses transparent inputs whose keys come from another seed (rule D4). So a builder with such inputs does all its signing on its host, outside Theorem 2, and sets the expiry height to $D$.

**Randomness.** A cloned or rolled-back host may draw the same $z$ twice. So Build hashes $z$ together with everything that distinguishes one plan from another, which we call the *intent* $V$. It is $H_2$ of:

- the branch id, the parameter text, the text of the Build rules and the hash of block $h$;
- all descriptors, the inputs, the scopes, $m$, $X$, the lock time and the expiry height;
- each payment's address, value and text, the bit that says whether to keep a record of it, and the total change;
- the request id that is named, if any, and the cancel and Y3 bits;
- in a joint session, the layout and all parties' nonces.

The *build randomness* is $r=G(\mathrm{hedge};z,\text{every }hk,V)$. The nonces $N$, the filler, $fs$ and the order of the actions are drawn as $F(r;\mathrm{tag},a)$. The order is uniform among the layouts that fit, and the inputs of single accounts need not form one contiguous run. Any change to the effecting data or the scopes means a new Build.

If $hk$ is hidden or $z$ is fresh, different intents get independent randomness, while the same intent with the same $z$ and hedge keys gives the same bytes (Lemma H). So a replayed $z$ links nothing in cells, outside joint sessions and enrollment. This does not cover the randomness of transparent items.

A miner builds its mints in the same way, under its own account. There $V$ is the hash of the branch id, the parameter text, $Z$, the height, the parent block and the mints.

#### Retries

Suppose that a user approves a payment from one note at anchor 1,000, with deadline 1,112, and the transaction then vanishes from the mempool. That settles nothing. Anyone who kept the version can mine it up to block 1,064, and a prover who holds the signatures can make new versions that reach block 1,112.

If the user asks to pay again, the wallet first checks that the payment was not mined after all (rule Y1). It then has three ways to make the retry exclude the first attempt (Y2).

1. If the note is unspent, the retry spends it too. The two share a nullifier, so no chain holds both.
2. If another of the wallet's transactions has spent the note and left change, the retry spends that change. A chain that holds the retry then holds that other transaction, which conflicts with the first attempt.
3. If no such note is left, the retry waits until the first attempt is dead as of the retry's own anchor.

The third way is the weakest, since the first attempt may have been mined on a fork. The retry is protected only because its proof names a root of the note tree that the fork does not have. A *delegate*, or hired prover, would hold the signatures and could prove it again on the fork. So the wallet uses no delegate until the first attempt has been dead for 128 blocks (Y3).

A last rule, Y4, looks for signs that a request has been paid in some other way, as when the user does not say that it is a retry. The exact rules follow. In them, $C$ is the chain that Build reads and $h$ is Build's anchor.

**What the rules read.** The *accounts in view* are this build's and those of the entries that it names. They also include the single accounts that a setting lists as their owner's, unless the build's account is shared, the session is joint or the plan was received from another host.

An action is *own* if, under an account in view, a nullifier of its cell is logged, is that of a held note, or is that of the dummy for $(N,j)$. The rules read only the entries of accounts in view, and the cache (B.9) at own actions and own transparent inputs. They read an own action by the trials Own and Out of B.8.

**Entries.** The log records an approval as an *entry*, which holds:

- a request id, which is $F(r;\mathrm{rq})$ of the request's first build and follows the request whatever its layout;
- five bits: cancel, seen, sent, no record and unread output;
- the accounts, the payees, the real inputs by nullifier in action order, and the transparent inputs;
- the *pairs* $(nf_a,cm_a)$ over the range signed;
- the branch, the height and block hash of its own anchor, the deadline $D$, and the greatest anchor proved or read.

An entry is *empty* if it was built with no input.

**Seen entries.** A host may also meet a payment that a clone made, or that it made itself before it lost its log. When it reads a verified version that has no logged pair, but has an own action under any account of the host, it logs a *seen* entry. Such an entry takes its pairs from the own actions, and is never empty.

The host cannot read the hidden deadline, so it assumes the extremes that rule A1 allows. If $h'$ is the least anchor that it has read for the entry, the entry has height $h'-1152$ and deadline $h'+1216$. Its id is $F(vr;\mathrm{sid},\mathrm{txid})$, with the $vr$ of the host's account at the least action whose nullifier one of its accounts opens. A request that names a seen entry takes that id, and all the entries that it names join one id.

**States.** An entry is *executed* if $C$ holds an action with one of its pairs. Otherwise it is *dead* if $D\le h$, or its branch ends at or below $h$, or one of its nullifiers is filed at or below $h$. Otherwise it is *pending*.

An *heir* of an entry is a held note whose leaf is worth more than 0, made by an own action of a transaction that spent an input or an heir of the entry. An entry is *tied* if the build spends an input or an heir of it. These are the first two ways above.

**Naming.** A *retry* is a request in which the user *names* an entry. A retry, and every rebuild, names all the entries of that request apart from its cancels. A received plan names only entries whose accounts are among the build's. It names an id that is already logged only if the user confirms this, after being shown the payees that differ. Otherwise the plan is refused.

**The rules.**

- **Y1.** Refuse if a named entry is executed. Refuse also if its accounts have been read neither from their birthday nor from the entry's $D-1216$, or for a seen entry from its height.
- **Y2.** Tie each named entry, or wait.
  - *Inputs.* Spend all unspent inputs of the named entries that $C$ holds in this build's accounts, pending or not. A note counts if it lies under the root at $h$.
  - *Fit.* If they do not fit, spend the first of each entry, in action order and then in the order of $X$.
  - *Heirs.* For an entry with no such input, spend its first unspent heir by position in this build's accounts, pending or not. Wait until that heir lies under the root at $h$.
  - *Rivals.* Wait while a note chosen in this way is an input of a live version of an entry that is not named. The user may waive this wait.
  - *Skip.* Once $D\le h$, the user may skip all of the above. The skip counts as a waiver, unless this host built the entry on single accounts.
  - *Rest.* Then add notes as needed. Wait while a named entry is pending, not tied and not empty.
- **Y3.** If a named entry is not tied, not empty and not dead at $h-128$, no host hands a signature or a witness to a delegate. The plan and the sessions hold this condition as a bit, with the hash of block $h$. A later run of the rules fails if it would newly set the bit.
- **Y4.** Look for other payments of the same debt.
  - *Scope.* Y4 runs on every payment request. It looks at pending entries that are not tied, at transactions that spend named inputs (*spenders*), and at recent transactions. A host that reads less than whole bodies (B.8) runs it on entries only.
  - *Recent.* A transaction is recent if it has an own action or an own transparent input, and lies above the smaller of $h-1216$ and the least height of a named entry.
  - *Paid.* Refuse if any of these pays an $adr$ or a transparent script of the request or of a named entry.
  - *Retry.* On a retry, refuse if such an entry or spender, or such a transaction above the least named height, holds an output that is neither read nor in $X$.
  - *Spender.* On a retry, refuse too if a spender has no entry, or only a seen one.
  - *Seen.* Refuse if a seen entry is pending and not tied. Refuse also if a cancel that is not dead has the request's id, or spends a named input or heir.
  - *Waiver.* Every hit is shown, and the user may waive those shown, at the risk of paying twice. An unattended host may waive a class of hits by a setting, and then skips no seen input. A class never covers a hit on a spender.
- **Cancel.** A cancel is a build that pays no one. It has its request's id, and names all the pending entries of that request and no other, also when it is built again. It spends what Y2 finds and never waits. It shows the entries that are not tied, and any that are executed. A prover can hold it off until $D$.

**Logging.** Every signer's host logs the entry before APPROVE, on an act of its user, who is shown $D$ and the inputs. The host first runs the device's checks D1 to D3 (B.10) on the plan itself. It requires that block $h$ is in its chain, $h\le\mathrm{tip}-10$, $h+64\le D\le h+1216$ and $D>\mathrm{tip}$.

In one atomic step with the write, the host runs Y1 to Y4 again on the plan, its own log and its own chain, naming entries afresh. The plan carries the id, and its inputs must be unspent. A failure means a new Build.

Each APPROVE writes its own copy of the entry. A copy leaves the log early only if all of the following hold.

1. The build is neither joint nor made here on a shared account.
2. The device reported a refusal.
3. The session, which is dropped with the copy, holds no signature.
4. This host sent neither the plan nor its digests.
5. This host read no version with the entry's pairs.

**What the rules give.** Lemma Y in C.8 makes the opening argument exact, under the hypotheses given there. If a retry ties the entry that it names, no chain executes both. If it waited instead, no chain that holds its anchor block does. Excluding the other chains as well takes statement V2 of C.8, that a version with another anchor or root needs the signatures, which we have only for wallet proofs in the keyed-data mode. Two retries of one entry also exclude each other when Y2 makes them spend a common input.

**Where they stop.** The lemma says nothing about a request that names no entry, or about an entry that was lost or is kept on another host. It also leaves out other pairs of builds that name one entry, empty entries, transactions with $m=0$, waivers, and hosts that read less than whole bodies. In these cases Y4 recognizes the same payment only by an equal recorded $adr$ or script within the accounts in view. Its other clauses may still refuse the request, as when a seen entry is pending and not tied.

When a repeat does get through, Build's own care works against it. Build skips the inputs of a pending entry, so a repeat that is waived or goes unnoticed uses other notes, and both can be mined. At the default deadline this exposure lasts 112 blocks. A restored host must assume a day, and a seen version does not show when its approval ends.

**What they cost.** Paying the same payee again within a day takes a waiver, and so does paying beside a pending version from another of the user's hosts. A crash before the approval, or a refusal in a joint or shared build, locks the inputs until the entry is named or dies. An entry whose transparent input is spent or gone waits until $D$. Once the anchor has reached the deadlines of the named entries, the user can waive or skip every wait and refusal, provided that those entries are not executed and their accounts have been read as Y1 asks. A plan whose Y3 bit would newly be set must still be built again. Take a host whose accounts are all honest, with the accounts counted as in C.3. Short of theft, a forged transparent signature or a collision, its waits and refusals end by themselves once the last deadline logged or approved for those accounts is old enough, apart from a hit of Y4 on a transaction with $m=0$ (Proposition L of [the specification](cell-specification.md)).

The rules also leak. A retry of dropped versions can raise $m$, and the positions of its repeated nullifiers can show the mempool that several accounts are in use. Whoever drops a version learns $D$ and the cap from the delay. A refused retry shows, also by delay, that a later payment to that $adr$, or a joint or unrecorded one, came from the same seed.

**The signed-anchor variant.** If signatures cover the anchor block and the fee, approvals die after 64 blocks, and a *lock* on one input can replace Y1 to Y4. The host can no longer prove again, and slow signers can no longer take their time unseen. Signing, proving and relay must fit in 24 to 31 blocks, given a relay rule that admits the four newest anchors. So a slow quorum can enroll and receive but not spend, and a path for such signers is an open problem (Appendices D and F).

[A separate page](../zero-knowledge/cell-privacy-standard-mode.md) states the lock rules and treats their privacy. Under its assumptions, it proves that a named retry pays once. It also proves that a lock is dead within 88 blocks of the last write to its group of related locks, and leaves the log within 182. [A model](../../code/zero-knowledge/cell-privacy-standard-mode/) tests the rules on random histories.

#### Prove

Prove takes the session, the signatures, the chain and 32 fresh bytes $z'$. It first makes sure that the session has not been overtaken. Except for the shadow proofs of B.8, it stops in either of two cases.

- The chain holds one of the session's nullifiers, or spends one of its transparent inputs.
- The log holds an entry with the session's id and with other pairs, which is not a seen entry and is later than the session's own newest copy.

Prove tests and writes the log in one step. Logging an entry drops the other sessions that it names. Logging a cancel also drops those that it is tied to, and shows them.

Prove then takes the newest anchor $h$ of the chain. It waits while $h$ is below Build's anchor, or rule C2 bars it, or $\phi>\mathrm{cap}$. Build must run again if its anchor block has left the chain, or $\mathrm{tip}+1$ is not in the branch of $sh$, or $h+64>D$. In a joint session this binds every party. Short of a new Build, a new anchor needs no new approval while $h+64\le D$ and $\phi\le\mathrm{cap}$.

The *proving randomness* is hedged like Build's, and whoever proves at a new anchor draws it afresh:

```math
e=G(\mathrm{prove};z',\text{every }hk,sh,\text{own }N,h,\mathrm{root},\phi,\text{all states},\text{all signatures received},\text{any received carry and salt}).
```

The version's salt is $s=F(e;\mathrm{s})$, and the salts of the links are $F(e;\mathrm{lk},i)$. The 32 random bytes of cell $i$'s proof are $H_2$ of $F(e;\mathrm{coin},i)$ and the prover's own bytes. The values $z$, $z'$, $r$ and $e$, a prover's randomness, and any session with an unrecorded payment live in RAM only.

A delegate gets the witnesses, the salts, and $sh$ as 32 opaque bytes. It never gets $hk$, $N$, $c$ or $\mathrm{mem}$, so on its own it cannot release the transaction before the host does. Afterward it can prove at new anchors, up to $D$ and the cap.

The wallet hands the whole transaction to an entry node, and never sends a nullifier alone. Once pruning is on, its own node never fetches absence paths. Its versions first travel without them along a *stem* of relays, [whose rules we leave open](../sets/static-nullifier-exclusion.md) (A.11).

#### Joint

In a joint transaction each party builds, signs and proves its own cells, and hands the hidden state to the next. A joint session starts only on a user's act.

1. The parties agree on the layout, $X$, the lock time, the expiry height and each party's net payment. By default that is $2b(h)$ per cell, at one agreed anchor $h$, since each pays its own payees by address. Cell 0 bears any rise in the price.
2. They send each other fresh nonces, separate from $z$. They run Build and exchange the digests of their cells.
3. Each checks that $sh$ holds its own draft and the agreed $m$, $X$, lock time and expiry height. It then signs its own range of whole cells.
4. The party of cell 0 picks $h$ and $s$. They prove in order, and at each boundary between ranges they pass on the running balance $u$ and the link's salt. They never pass signatures.
5. A party proves only if $u$ is the agreed running sum, $sh$ holds its draft, and $h$ is one of its two newest anchors and no older than its Build's.
6. Each party takes the root, $\phi$ and $\mathrm{pub}$ from its own chain.

Peers learn the agreed net payments, and see each other's nullifiers before broadcast. A slow session shows on chain by its older anchor, and a second run shows the mempool how the cells are divided. A co-payer can hold up a wallet's inputs until $D$, as can a co-signer or a prover. Each aborted session shows the peer fresh nullifiers, unless the user names its entry, and we have no rule that closes this leak.

### B.8 Scan and Disclose

A wallet finds its notes and its past payments by trying its keys on every cell. Two principles shape the rules. The trials need only static keys and the chain, and take the cells in any order, so a scan can always be redone. And what the wallet asks of the network does not depend on what it finds, with one exception for memos that we note below.

#### Scan

Scan runs four trials on each cell of a validated block. We call a success a *hit*.

| Trial | Finds | Key | Steps |
|-|-|-|-|
| In | Receipts | $ivk$ | Run $\mathrm{Dec}$, derive $pk$ from $\delta_v$, derive $k$ and run $\mathrm{Open}$. Credit only if $\mathrm{Dec}$ accepted too |
| Own | Change | $(chg,ow)$ | Derive $k$ and run $\mathrm{Open}$, at both outputs |
| Out | Payments sent | $ovk$ | Unmask $adr$, derive $\mu_s$, read $\delta_v$ with $\mathrm{Lab}$, derive $k$ and run $\mathrm{Open}$ |
| Spent | Spends | $nk$ | Look for the nullifier of a held note |

In runs under the KEM and the payable account versions of the block's branch. The other three run under every account version, and Out uses that branch's KEM id. No account version or KEM id ever leaves a wallet's table.

Out checks the commitment and not the ciphertext. So it shows a record rather than delivery, and any holder of $ovk$ can write one. A record counts as the account's own only if $nf_0$ or $nf_1$ of the cell belongs to a note that the account holds, or to its dummy for $(N,j)$. A record at a mint never counts.

For a wallet without a full node, "validated" means checked against the proof of work and the header's scan digest (rule C0). Work counts only on checked headers. A forged block can then give false credit, at the cost of its work.

A version in the mempool adds nothing to the cache or to the spendable notes, and can affect only the log, as by becoming a seen entry (B.7). It must first pass rules C1 and C2 at $\mathrm{tip}+1$. Its links must check on the wallet's own chain, and so must either all its cell proofs or a cut stamp.

**Reads.** A wallet reads ranges of blocks, at one of three *levels*:

- whole bodies, which is the default;
- the stream, which leaves out $\mathrm{out}$ and $\mathrm{mem}$;
- the stream with each $c$ replaced by its digest, which is 200 bytes per cell.

The range, time and level of a read depend only on the birthday, the cache's height, the tip and a fixed setting. Reading the mempool is a setting too: either nothing, or all versions with their proofs. Trials take constant work. Neither they nor any work on hits triggers traffic or delays a read, and no limit counts hits. The exception is that a wallet below the first level may fetch a memo after a hit, which tells the server which transaction it was.

With each range the wallet reads every anchor context from 64 blocks below the range's start, because a context fetched after a hit would point to the wallet's own spend. It checks everything against the headers, the scan digest and the txids. It computes paths in the note tree from the stream, the tree's frontier at the start of the range, and the roots of blocks and epochs. Its balance shows separately the notes worth at most the price at the tip.

**The birthday.** A scan starts at genesis, unless the user enters a later *birthday*. This is a height written down with the seed, or with the banner that identifies an account (B.10), and it lies 128 blocks below the tip at the time of seed generation or enrollment. It applies to the single accounts of that seed, or to the account of that banner. No host infers it. It is stored only as a setting, and is shown with the balance.

A birthday that is too late hides notes until a full scan, and can let a retry pay twice. The height to write down comes from a host, which could name a late one, so the user checks it elsewhere.

**Cost.** With L34, the trials of one cell [take](../../code/systems/cell-design/scan.out) 69 µs per account with AVX2 and 128 µs with SSE2, unbatched. At 100 one-cell transactions per second, that is 10 to 18 minutes of one core per day. Wrapped ML-KEM-1024 [takes](../../code/wallets/scan-stateless-wallet/scan/time.out) 78 µs on AVX-512 code, and 0.6 ms on portable code.

The larger cost is the download. With L34, at 100 one-cell transactions per second, [we compute](../../code/systems/cell-design/traffic.out) 19 GB per day for whole bodies, 14 GB for the stream and 2.6 GB with a detection server (Appendix E). This leaves out headers, mints, block proofs and transparent items, and the stream lacks the 48 bytes that Out needs. Trials multiply by the number of accounts, of which a restore tries 8 per account version. Reading the mempool would add 5.3 GB per day at just one transaction per second. So a phone does without it, and sees neither unconfirmed receipts nor a clone's pending versions.

At one transaction per second, whole bodies come to 194 MB per day. At 100, a phone needs a node at home or a detection server. At 50,000, none of [our light ways of reading](../sets/cell-light-clients.md) keeps the reads private.

#### The detection server

Most of the stream is ciphertext, and a server that holds $dtk$ can replace each ciphertext by the seed inside it. The user may place $dtk$ at their own server or a trusted one, over a secret, authenticated link whose messages have a fixed length. This service is optional, stateless and invisible on chain. The server sees exactly which ciphertexts are for the account. The fuzzy message detection of [Beck, Len, Miers and Green](https://eprint.iacr.org/2021/089) and the oblivious message retrieval of [Liu and Tromer](https://eprint.iacr.org/2021/1256) hide that from their servers. [The page on light clients](../sets/cell-light-clients.md) analyzes ours.

- A request names a range of blocks and the hash of the last one. The server refuses if it is on another chain.
- The client reads 200 bytes per cell and checks them against the header. From these it runs Own and Spent and computes paths, with no trust in the server.
- The server runs the whole of $\mathrm{Dec}$ and adds 96 bytes for every cell: $\mu_s$ or zeros, the field $x$ of B.4, and $\mathrm{out}$. So its answer has one size, whatever the account receives.
- The client credits a note if $\mathrm{Enc}$ on that seed matches the digest of $c$ and $\mathrm{Open}$ accepts. It tries zeros like any other seed, and reads mints whole. This work never affects the time of a read or a release.
- The client does not verify $x$, $\mathrm{out}$ or any memo that comes from the server.
- The cache record now depends on the server's answers, and names their hash. The balance is a lower bound, since the server can omit receipts.

The server saves bytes, but not time. The client's fixed time must allow for $\mathrm{Addr}$ and $\mathrm{Enc}$ on every cell. For L34 [the two take](../../code/systems/cell-design/side_figures.out) 53 µs with AVX2 and 126 µs with SSE2, against 51 and 107 for $\mathrm{Dec}$.

The server's key never expires. It learns when payments arrive, links the account's addresses, and reads the notes sent to any $pk$ that it knows (B.4). A passive server sees no spends. An active one can show a restored wallet a single receipt, and so steer which note it spends. If that payment is dropped and retried, the repeat reveals the note's nullifier.

With or without a server, no read carries a nullifier, a position or a txid, apart from the memo fetch. Private lookups by nullifier lie outside these rules. They need [failures that do not depend on the index](../delivery/abort-safe-linear-pir.md), and the page on light clients uses them in an optional level, P-Loc.

#### Disclose

A user may need to show someone else what was paid. The first two kinds of disclosure need no signature. They come from the chain and a key that finds the output, and a payer who proves delivery needs the payee's address too.

**Opening an output.** The pair $(pk,k)$ opens one output. This also rescues a payment whose ciphertext fails to decrypt: a payer who kept a record can hand the payee $(\delta_v,k)$. Scan will never find that note again, so the payee moves its value to a new one. The rescue is not part of the rules.

**Proving delivery.** An address together with $\mu_s$ proves delivery at an output 1 or a mint. The address must be payable in the block's branch, $c$ and $k$ must recompute, and $\mathrm{Open}$ must accept. The whole fingerprint $fp$ must also be one that the payee showed or attested. Without that condition, a payer could keep the payee's $pk$ and $\delta_v$, change $sg$ or $ek$, recompute $au$ and pay the altered address. The key $k$ and the commitment do not depend on $sg$ or $ek$, so the proof would check. But $\mathrm{Dec}$ encrypts again under the payee's own values, so the scan rejects the payment. A record holds only $adr$, so proving delivery, or paying again, needs the whole address once more.

**Shadow proofs.** Proving that one is the payer, or that one owns an address, takes signatures. We reuse the cell circuit for this, on $m'$ *shadow cells* that can never be mined. They have $h=\phi=0$, and in place of a transaction's digest they carry a digest $sh'$ that the device signs with its ATTEST command (B.10). Build and Prove make them with $V=H_2(\text{parameter text},Z,sh',\mathrm{root})$, fresh nonces and own outputs. Apart from the one input described next, their inputs are dummies.

- **A payer proof** spends the input of a mined action $a$ once more, whether that was a real note or a dummy. Its first nullifier is the mined $nf_a$, and $\mathrm{pub}=0$. It shows that a quorum of that action's policy attests, for output $a$ only, and it proves no value. The root is that of Build's anchor on the host's own chain, which must hold the txid. That anchor is visible, but it is not in the attested subject and the verifier does not check it, since a verifier who could choose it could date the note.
- **An address proof** spends a make-believe mint of one unit to the address. The root is that of a single leaf with mode 1, $\mathrm{amt}=1$, both other words equal to $2^{64}-1$, and $(\rho,rcm)=G(sh')$. With $\mathrm{pub}=1$, the balance rule forces a quorum of the address to spend that leaf. The proof covers only $pk$. It does not show that the address's $\delta_v$ and $ek$ belong to the same account.

The verifier supplies a 32-byte nonce $\nu$, and computes $sh'$ and, for an address proof, the root, with $fp$ and $pk$ taken from one address. In every statement it requires its own $sh'$, $m=m'$, $h=\phi=0$, the same root, and the $\mathrm{pub}$ given above for the kind of proof. It checks all $m'$ cells under the branch and the registry of its own tip, and their links by the rule of C3, with zero at both ends. For a payer proof it also checks that $(nf_a,cm_a)$ is action $a$ of the mined txid, and that $nf_a$ is the first nullifier of the shadow cells. It reads nothing else from the shadow cells, though $m'$ bounds the threshold as $m$ does. Refunds and disputes are outside the rules.

### B.9 Cache and advice

Beside keys and settings, a host's disk holds two things, and either may be lost, cloned or rolled back. The *cache* only saves work, since it can be computed again. The log of B.7, which the games of Appendix C call *advice*, cannot be.

**Cache.** The cache has one checksummed record for each combination of account, level of key, birthday, read level, server, and the parameter texts of all branches up to the record's block. A record holds a block hash and a function of the keys and of the chain up to that block, with hashes and undo data for the last 128 blocks.

- A record is written at the end of every range, for the range's last block, once the frontier and the anchor context have been checked against the headers.
- It keeps the paths of spent notes forever. It also keeps every transaction with an input, output or transparent item that the keys alone show to be the account's own: its txid, height, $X$ and pairs (B.7), and what the trials read.
- It keeps the roots of blocks from 64 below its oldest hash.
- One range serves all the host's accounts, starting from the lowest usable record.
- Transparent inputs need whole bodies. Their account-level key, and a count of indices that a setting fixes, enter the record's name.
- A sound record is never overwritten from a chain with less work.
- A record is rewound to its newest block in the current chain. It counts as absent if it is corrupt or has no such block.

**Advice.** The log holds only the entries of B.7. Any subset of them may be lost, and in the security games the adversary chooses which.

- The entries and sessions of a request leave together when the tip reaches their greatest $D+128$. This happens before any other use of the log.
- An entry for an unrecorded payment drops its payees when the anchor reaches $D$.
- The log never affects a read.

Losing the log loses no note. But a clone or a restored wallet can pay twice from disjoint notes, or build on a pending note and show its nullifier again. Since nothing records which addresses were issued, it can also issue one address twice.

### B.10 The device

The device stores only the seed. It cannot read the chain, it remembers no earlier request, and it hears only from a host that may be lying. What it can still do is bound the loss. It recomputes every input and output in the range that it signs for, and it shows any value that it cannot place as gone.

Suppose that an account pays 1,000 out of notes worth 1,200, with change of 200 and a cap of 80 on the fee, and that none of these amounts is dust. The screen shows 1,200 *in* and 1,000 *named* for the payee. It shows a fee of up to 80, and since the fee comes out of the change, 120 *kept*. Nothing is left over. Now let the host lower the change to 150 and collect the other 50 in a cell of its own, outside the signed range. The device sees only digests of that cell. But it now counts 70 kept, and a last line, the *rest*, shows that 50 is missing.

**Firmware.** We trust the firmware, updates included, and assume that it runs without faults. Generating, importing and wiping the seed all start on the device. Until the user acts, the host learns no derived value and no refusal. The one thing that it gets earlier is the nonce that the device draws for an enrollment.

The device computes each of the host's *commands* over exact integers, from a single reading of the request, which streams in cell by cell. It pages no memory out to the host. So the screen and the signature come from the same data. It reads no more of the request after a gesture that releases anything, apart from the first press of ENROL. It refuses a request that does not fit, but $n=15$ members and 8 cells always fit. Text from the host is shown whole, escaped and marked, on the same page as the line that it belongs to.

**Signing.** The default is the preimage-proof signature, which needs no counter, stored nonce or table per key. Its randomness is a hash of the key, the parameter set, the digest of the whole firmware, the message and 256 bits that the device draws (rule SR5 in A.4).

**The press rule.** The host decides when the data for each page arrives. It could stall until an impatient user pushes the button again, and have that push confirm a page that the user never saw. [Our model of the device](../../code/shared/cell-prototype/wallet/src/press.rs) can be tricked in this way unless it keeps the following rule, which applies to APPROVE, ATTEST, EXPORT, ENROL and SHOW alike.

The device runs one session at a time, starting from its idle screen with RAM cleared. A press or gesture counts only if it begins in this session, after the page that it answers has been shown whole for a fixed time with all buttons up.

**The banner.** A command names an account by its reference, $\mathrm{ref}$ (B.2), and every screen that names an account is headed by its *banner*. This shows the network, the account version, the kind, the index, $t$ of $n$, the device's *seat* (its position in the list of keys) and the account name $acc$ in full.

| Command | Shows | Releases on a press |
|-|-|-|
| ENROL (B.2) | Network, account version, $t$, $n$ and the text that names the members; "view all" | Its nonce, before any press; then $(ak,uw)$; after a second press, the view bytes |
| EXPORT($net$, $ver$, $idx$, $t$, $n$), to rebuild a shared account, with $n\ge 2$ and $idx\ge 64$ | These values and $H_2$ of any key list; "rebuild: view all" | $(ak,uw)$, or the view bytes for a key list that it has read and checked as in ENROL |
| EXPORT($\mathrm{ref}$, level) | The banner and the level | One of: $fvk$ with $hk$; $fvk$; $vk$; $ivk$; $ovk$; $(chg,ow)$; $dtk$; $pak$ |
| SHOW($\mathrm{ref}$) | The banner and the descriptor $Z$ in full | Nothing |
| SHOW($\mathrm{ref}$, branch id, $\delta_v$) | The banner and the address's fingerprint $fp$, if the address is payable | Nothing |
| SHOW, with $\delta_v$ drawn by the device | The same, marked as freshly drawn | $\delta_v$ |
| APPROVE | The screen of rule D5 | Signatures |
| ATTEST | "Not a payment", the banner, and the kind, subject and text | One signature |

Spend keys sign only in APPROVE and ATTEST. Outside APPROVE, transparent keys sign only transactions with $m=0$, for which the signing code computes the three empty section digests itself.

**APPROVE(refs, transaction, scope, openings).** The references name either one shared account or up to four single accounts of this seed. The device keeps the sums $\mathrm{in}$ and $\mathrm{kept}$ for each.

- **D1, frame.** The references share a network. The branch id is in the firmware's table for that network, and the key paths and tags are that network's. In the scope, $lo$ is even, $hi$ is odd and $`lo<hi<2m\le 4096`$. Also $`D<2^{32}`$, $`\mathrm{cap}<2^{51}`$, and $\mathrm{cap}=0$ unless $lo=0$.
- **D1, sighash.** The device recomputes $sh$. It reads each cell that meets the range whole and at its index, the other cells as digests, and $X$ in full.
- **D2, inputs.** For each action $a$ in the range, it recomputes $nf_a$ as in rule S1, with that rule's checks on ranges, mode and value. It uses $(nk,pol)$ of a reference $`\mathrm{ref}_a`$ whose algorithm the circuit lists, and adds the leaf's value to that reference's $\mathrm{in}$. It accepts a value of zero only for the dummy of $`\mathrm{ref}_a`$ for $(N,j)$. Every reference must be used.
- **D3, outputs.** Each output in the range is either own or a payment, under the keys of $`\mathrm{ref}_a`$. For an own output, the device recomputes $cm$ and $hdr$. A payment must be output 1 and go to a payable address, and the device recomputes all of $\mu_s$, $c$, $k$, $cm$, $hdr$, $\mathrm{out}$ and $\mathrm{mem}$. It refuses anything else.
- **D3, sums.** The $\mathrm{kept}$ of $`\mathrm{ref}_a`$ counts own values at or above the dust floor. If $lo=0$, output 0 must be own with $v\ge\mathrm{cap}$, and it counts as $v-\mathrm{cap}$. With several references, $\mathrm{kept}\le\mathrm{in}$ must hold for each.
- **D4, transparent items.** If $lo>0$, the device ignores $X$ and signs none of it. If $lo=0$, each transparent output must have an address script, and is named. Transparent inputs are allowed only if $`\mathrm{ref}_0`$ is a single account and each is a single-key input at a path under $net$ and that account's index, with the host giving the rest of the path. They add to the $\mathrm{in}$ of $`\mathrm{ref}_0`$ and are shown apart. The device refuses anything else.
- **D5, screen.** For each reference, the device shows the banner, $\mathrm{in}$, $\mathrm{kept}$ with the number of notes kept, and each named payment. A payment's line has $fp$ or the transparent address in full, the value, the text, and "no sent record" if none is kept.
- **D5, totals.** It then shows "fee up to" the cap, the total $\mathrm{rest}=\mathrm{in}-\mathrm{kept}-\mathrm{named}-\mathrm{cap}$, the branch id, "valid to height $D$" with an estimated date, and the message $msg$ as the approval's id.
- **D6, pages.** The device first reads the references, the scope, $m$, the branch id and the number $K$ of named lines, and shows the banners. It may then page through the named lines as the cells stream by, marking them "$`k`$ of $K$, not signed". Each page is drawn whole, and is replaced only after a press that counts. Transparent outputs count in $K$, which is checked at the end.
- **D6, failures.** Its reads and pauses follow only the types that the host declared. A failed check blanks the later pages, and is reported once, at the end, after a press.
- **D6, signing.** The closing pages repeat the banners, and hold the other lines of D5 and the sum and number of the named payments. Signing takes another gesture. After it, the device draws and fixes its randomness, reads nothing from the host, and runs twice from the seed with the checks of rule SR8 (A.4). If the runs agree, it releases one signature on $msg$ per reference, and one signature per transparent input.

Because rule D3 recomputes the payee's ciphertext, the device checks delivery as well as amounts. The device of [the registry design](registry-specification.md) cannot.

**ATTEST(ref, kind, subject, $m'$, $\nu$, text).** This command signs for the payer and address proofs of B.8, which have $1\le m'\le 8$ cells and a nonce $\nu$ from the verifier. For an address proof, the subject is $fp$, recomputed from $\delta_v$ and a branch id. For a payer proof it is $(\mathrm{txid},a,nf_a,cm_a)$, with $nf_a$ recomputed under the reference and $cm_a$ as read. In that case the device reads the cell, and shows output $a$ as the trial Out reads it, or "no record".

The device computes $sh'=B_2(\mathrm{attest};\text{branch id},\text{kind},\text{subject},m',\nu,\text{text})$, with fixed widths and the text last. As in D6, it then signs $`H_{\mathrm{msg}}(sh'\,\Vert\,sc)`$, with $lo=0$, $hi=2m'-1$, $D=64$ and $\mathrm{cap}=0$.

**What later branches must keep.** The device's checks rely on consensus, so no upgrade may change the following.

- A single-key transparent input, under the hash type that signs all inputs and outputs, needs its key's signature on a digest of the sighash data and that input.
- The sighash binds all effecting data. Only a spend consumes a note, and a spend needs something that only signatures on $msg$ by the policy's keys can give.
- An account version enters the table only after its algorithm is enabled, and the algorithm stays enabled.

**The user's duties.** The user is a party to the protocol, as in the model of hardware wallets by [Arapinis, Gkaniatsou, Karakostas and Kiayias](https://eprint.iacr.org/2019/034). Here the user also has to be the device's memory and its clock.

- **U0, banners.** Compare every banner with the one written down, including $acc$ in full. Before writing down a new account, check an old banner on the device in hand, unless the seed was just generated or typed in.
- **U1, approving.** Approve only if the whole screen is acceptable on its own, and never offset one screen against another. The whole cap may be spent, a positive rest is gone, and many kept notes mean fees later. Co-signers compare the id and the named lines before approving. A move between one's own accounts is a payment to an address seen with SHOW.
- **U1, date.** Refuse a deadline $D$ more than 1,216 blocks, about a day, above a tip read somewhere other than on the host. Assume that an approval may still pay until $D$ lies 128 blocks deep, again in a view other than the host's.
- **U2, shared accounts.** Before first use, all members run SHOW and check that $t$ of $n$ is what they intended. They confirm with each other directly that they have the same $acc$ and $n$ different seats. Each keeps a copy of $Z$ off the host, checked against $acc$ with another tool.
- **U3, paying.** Compare $fp$, or a transparent address, in full with the payee's, and not through the host.
- **U3, being paid.** Attribute a payment by a $\delta_v$ that was marked as freshly drawn, or by a memo from a body checked against its txid. Never attribute one by a server's memo, by channel or from an own output.
- **U3, attesting.** The subject and text come from the verifier. The text names the verifier, what is obtained and for whom.
- **U4, backups.** Keep the seed, the banner (which holds $idx$) and, for a shared account, $Z$. A seed that has run outside a conforming device counts as leaked.
- **U4, rebuilding.** Approve a rebuild only if its network, account version, kind, index, $t$ and $n$ equal, in full, those in this seed's banner for the intended account, taken from its own SHOW. Repeat U2 whenever a banner is written down anew, unless it is the banner of the copy of $Z$ kept under U2.

**What the device does not promise.** It cannot ensure that an approved payment is executed, or recognize that it is paying a second time. It does not retire a seed or an address, recognize transparent change, or keep payments private from the host. Faults are outside the promise too: 256 approvals with one precise fault in each [give the signer's key](../signing/one-call-device-signatures.md) (A.4).

**Cost.** On an emulated Cortex-M4, the signer's two runs [take](../../code/signing/one-call-device-signatures/device/cycles.out) 70 million cycles in constant time and 20 kB of RAM, and the signature has 15,944 bytes (A.4, Appendix E). The checks come on top. In the prototype, recomputing an input and an own output takes 30 calls of BLAKE and 4 Keccak permutations, against about 11,700 hash calls for one run of the signer. Each payee adds the note's hashes and one encapsulation, which we estimate at 1.6 million cycles (B.4). An approval under several references signs once for each.

The KEM's self-test (A.3) outweighs all of these, and it runs in every session that generates a KEM key or encapsulates, since a device cannot remember having passed it. Its vector `bulk.256` runs Key, Addr and Enc 256 times. With the unit costs of B.4 [we estimate](../../code/systems/cell-design/side_figures.out) that at 0.9 to 1.0 billion cycles, or 12 to 15 times the signer's two runs. The steps that try all inputs cost more. [The prototype's test](../../code/shared/cell-prototype/delivery/src/self_test.rs) runs its reduction on nearly all $2^{32}$ words, which is 4.3 billion cycles at one cycle per word. In that form the test takes over 5 billion cycles.

### B.11 What each revealed key opens

A user may give keys from B.3 to a detection server, a hired prover or an auditor. The table says what each holder learns or can do. The privacy game of C.9 counts this as leakage.

| Revealed | What it opens |
|-|-|
| Addresses, whether paid before or not | Nothing. With wrapped ML-KEM-1024, which of them share one of our wrapper's eight keys |
| Detection key $dtk$ | Which outputs pay the account, and their $\delta_v$. It links the account's addresses, and opens the contents of payments to every $pk$ that its holder learns |
| Incoming key $ivk$ | Incoming outputs and their memos; $ow$, which identifies a disclosed own output; how each $\delta_v$ was drawn. It can issue addresses. It shows no spends and no change |
| Outgoing key $ovk$ | Recorded payments, with their $adr$, $\delta_v$, value and memo. It can forge records |
| Change key $chg$ | Own outputs, and so which cells the account built; the outputs of payer and address proofs. It can forge outputs that look like the account's own |
| Hedge key $hk$, when the fresh bytes are known | A build made from those bytes, and its witnesses, if the holder also has the account's $fvk$. For a past prover, the randomness of later proofs. On a host with no hedge key, $fvk$ acts as one |
| Proving key $pak$ alone | $ow$, as above, and the spends of notes whose $rcm$ and $bl$ are known. It shows no addresses and no contents |
| $pak$ with $ivk$ | Also the spends of received notes |
| $pak$ with $chg$ | Also the spends of change and dummies |
| The witness given to a prover | What $pak$ opens, the $pk$ of the payees and the $(pk,bl)$ of the inputs. With $dtk$ or a payer's help, the prover can follow those addresses |
| Compact viewing key $vk$ | What $fvk$ opens, except $idx$, $n$ and the members. These, the threshold and the kind of account show only through runs, $m$, $m'$, reads, delays and, if a host's random bytes repeat, which builds, salts, links and proofs repeat. With $pak$, it can build and prove |
| Full viewing key $fvk$, or the seed | Everything except unrecorded payments to unrevealed payees, if they were made with fresh randomness. Their sum, number and cells still show |

The row for $vk$ is Lemma VK of [the privacy theorem](../zero-knowledge/cell-privacy-theorem.md). It is proved for classical attackers under the hypotheses of Theorem 5, when $pak$ and $idx$ are not shown and no transparent item has a key at the account's path. It takes the six hash calls from key leaf 15 to $pol$ as a PRF keyed through the message, which asks more of BLAKE3 than a PRF under its key (C.2).

A co-signer, or anyone else who receives a plan, learns all of it, including unrecorded payees, the deadline, the cap, and the ids and bits of the retry rules. Even without a key, everyone knows that output 0 is the builder's own, and at $m=1$ the payee knows that it is the only one.

Viewing keys have no forward secrecy and cannot be revoked. Our proofs mark each key as revealed or hidden when it is made, and privacy under adaptive reveals is open (C.9).

### B.12 Every piece of state

To see how nearly stateless the wallet is, we list everything that it holds, and ask what happens when each thing is lost, cloned or rolled back. The first table has the items whose loss can cost money, and the birthday, which can do so if it is set too late. For notes that Scan finds, only its first three must be kept, and none of the three ever changes.

| State | Holder | Kind | If lost, cloned or rolled back |
|-|-|-|-|
| Seed | Device, backup | Root secret | Losing it loses the funds. Cloning it is safe |
| Banner | User | Backup | There is no check against a false account. If $Z$ is lost too, shared funds are lost |
| A shared account's descriptor $Z$ | Each member | Backup | Rebuilt from all $n$ seeds and their banners |
| Transparent keys from another seed (B.7) | Host | Secret | Losing them loses those funds |
| A pair $(\delta_v,k)$ handed over after a failed decryption, until swept (B.8) | Host | Secret | The note is lost unless the pair is handed over again |
| Birthday, the height at which the scan starts | User, host | Optional backup; setting | If it is lost, scan from genesis. If it is set too late, notes are hidden until a full scan, and a retry can pay twice |
| The log, with seen versions (B.7) | Host | Advice (B.9) | The wallet may pay twice from disjoint notes, or show a nullifier twice |

The second table has everything else.

| State | Holder | Kind | If lost, cloned or rolled back |
|-|-|-|-|
| Table of networks, account versions and branches | Firmware, wallet | Public constant | An old table refuses new branches |
| Spend keys, hedge keys, upgrade word | Device | Derived from the seed | Recomputed for each command |
| Viewing and proving keys, $hk$ | Host | Derived | Exported again |
| Own addresses | Host | Derived from $ivk$ and $\delta_v$ | All stay payable, and $\delta_v$ comes back with each receipt |
| Expanded KEM key | Host, server | Cache | Recomputed from $dtk$ |
| Notes, balances, spent marks, memos | Host | Cache | Scanned again |
| Note-tree paths (of spent notes too), scan height, undo data | Host | Cache | Rebuilt from the stream |
| Sent history, own transactions | Host | Cache | Scanned again by Out, if recorded |
| A server's answers | Host | Cache, named by hash | Asked for or scanned again |
| Next address index, names | User | Input to a request | An address may repeat, and the names are gone |
| Payees' addresses | Host | Input to a request | Asked for again. If the payee refuses, there is no proof of delivery |
| Index count, the owner's accounts, waiver class, levels for reading blocks and the mempool | Host | Setting | The defaults apply |
| A server's pinned key | Host | Setting | Pinned again, or the wallet reads without the server |
| Signing randomness, sums, enrollment nonce | Device | Session | The user approves or enrolls again |
| Openings (with $fs$), signatures, the transaction's bytes, the bit and block hash of Y3 | Host | Session, in RAM or a throwaway file; in RAM only for an unrecorded payment | Build runs again. A copy can release versions until $D$ |
| Fresh bytes, build randomness $r$ | Host | Session, in RAM only | Build runs again |
| Proving randomness $e$, salts | Host, prover | Session, with the randomness in RAM only | Drawn afresh |
| Joint nonces, balance and salt | Hosts | Session | The session restarts |
| Absence paths | Entry node | Public, and not the wallet's | Fetched from any index holder |

Recovery needs one archive of transaction bodies, and so does a wallet that has been offline for more than 128 blocks. By design, the payer cannot reopen an unrecorded payment.

### B.13 Tests of the wallet, and its limits

Lemma Y covers only some retries. This section reports how the retry rules behave in two models, and then lists what the wallet's rules leave open.

[Our prototype](../../code/shared/cell-prototype/README.md) implements the keys, addresses and the scan. The cache, Build, Prove, joint sessions, the retry rules, enrollment, the detection server and the device run in its model of the wallet. A fuzzer drives that model on an ideal ledger, and in some runs on the real circuit and delivery code (Appendix G). Lean checks a symbolic model of the keys, the scan, the cache and Build, and has no model of the device or of the retry rules (C.12). Each of these states the rules in a form of its own, which does not match this text clause by clause, and its results hold for that form. None covers joint sessions under the retry rules, or the paging of named lines in rule D6. The proofs cover paging under an assumption on the firmware (C.10).

**Scripted retries.** We run [20 scripted cases](../../code/shared/cell-prototype/wallet/cases.out), with dropped versions, restores, clones and reorganizations, for about 300 trials each. An attacker tries to get two attempts at one payment mined. It holds either the versions that the host released or, as a malicious prover, the means to make new ones. In 18 cases it never succeeds. The other two, in which the host has no entry to name, head the table. The last two rows repeat two of the 18 with the user waiving Y4's warnings about pending entries.

| Case | Paid twice, if the host proves | With a malicious prover |
|-|-|-|
| A restored wallet, which has not read the mempool | 4% | 12% |
| A clone made before the approval | 0.3% | 4% |
| Warnings waived: a restored wallet sees a live version, and repeats the request without naming it | 99% | 99% |
| The same, once that version has expired | 0% | 14% |

The 99% comes from the rule on seen inputs. Build avoids the inputs of a live version, so a repeat that does not name that version spends other notes, and nothing stops both from being mined. Without this skipping the rate is 14%. An unattended host that waives by setting skips no such inputs (B.7).

**Random histories.** The fuzzer also runs [random histories](../../code/shared/cell-prototype/wallet/walks.out) full of clones and forks. Among 32,260 retried requests, it finds no violation of Lemma Y. Outside the lemma, 286 of them could be paid twice, all in the half of the histories in which hosts can lose log entries. Of these, 258 come from the 2,140 retries that had no entry to name, or about one for every eight such retries. The total is small because the model's user is careful. That user seldom retries with nothing to name, and once the payment is in the host's view of the chain, never does so and waives no warning.

[A second model](../../code/systems/cell-design/retries/model.py), written from the text of B.7 independently of the fuzzer, has one account on two hosts and no rule Y4. After each build it searches all the chains made so far for a fork that executes two attempts. In [20,000 runs](../../code/systems/cell-design/retries/runs.out) no clause of Lemma Y fails, apart from the last clause of (b) when V2 is taken away. In half of the runs the logs stay intact and a request is retried only where it is logged, and, with V2 granted, none of these can pay twice under a fork of less than 128 blocks. In the other half, logs are lost, copied or rolled back, and 1,669 runs can. In each case the retry does not name the attempt that it repeats.

The rules ask a lot of the user. In the fuzzer's histories, 45% of the retries of unpaid requests need a waiver, and a quarter of new requests raise a prompt. The fuzzer leaves out joint sessions, the ends of branches, caps, limits on what fits, and statement V2 of C.8.

**Gaps in paying once.**

- *A late birthday.* A host cannot tell a birthday that was entered too late from a true one, so Lemma Y assumes that there is none. With one, the wallet can pay twice with no prompt, as it does in 1 of 3,600 random histories ([300](../../code/shared/cell-prototype/wallet/run.sh) in each of 12 settings) when the model lets late birthdays go unnoticed (the last run of [the same output](../../code/shared/cell-prototype/wallet/walks.out)).
- *Y4 is only a warning.* A user who waives by habit loses it. It does not recognize a retry to another address if the log entry is lost, and it tests the net payments of a joint session only in part. For a wallet that reads less than whole bodies, Y4 sees only log entries, and Lemma Y does not apply.
- *A detection server* can hide sent records. If the log is lost too, it can make a retry pay twice.
- *Two depths.* Build stops treating an entry as pending when the anchor reaches $D$, while duty U1 waits for 128 blocks. In between, Y3 bars delegated provers, and safety under a fork below $h$ rests on V2.
- *A change of KEM.* The rules do not specify a retry across one.

**Gaps around the deadline.**

- *It is hidden.* A clone or a restored wallet cannot read $D$, so it must treat a seen version as live for a day.
- *It can be far off.* The signed message binds $D$ and not the anchor. Only the user's check of the date (U1) stops a host from obtaining a payment that becomes valid much later.
- *Cancels are slow.* A cancel enters the mempool only when the last version expires, 64 blocks above its anchor. It loses to a new version from a prover or a clone.
- *A host that cannot prove for itself* may have to wait 128 blocks under Y3.

**Other gaps.** The remedies mentioned here are ideas, and are not part of the rules.

- *Spam.* A wallet cannot spend before it has read every block, and spam at the minimum price can fill half of each block's cap on cells (A.9). At the first branch's cap of 16,376, that is 21.2 GB per day. A first pass over 200 bytes per cell might help.
- *Memos from a detection server* are not part of the rules. Level D of [our light clients](../sets/cell-light-clients.md) sends four in each reply. A cap on the number of hits would link addresses; compare Corollary 11(b) of [the count leak in message detection](../delivery/keyless-message-detection.md).
- *Several accounts.* The record of a payment from several accounts may fall under any of them. Build could give the payee's action to the account with the greatest input.
- *Filler.* The device does not recompute filler. It could, in rule D3, if filler were derived from $chg$ and the label.
- *Shared accounts.* The viewing key $vk$ has one size, but building needs $Z$, which grows with $n$ and shows $t$ and the members.
- *A short tag.* An address's tag $au$ has 16 bytes, so with $2^{64}$ work, or $2^{43}$ quantum queries, a malicious payee can find two addresses with one short form $adr$. A sent record thus identifies an address only together with the ciphertext $c$. Screens show the full $fp$ and are not affected.

## Appendix C. Security games, theorems and proofs

This appendix says what it would mean to break the cell design, and what we can prove about that. It cites the earlier rules by their labels: S1, S2, O, A1 to A4 and B for the circuit (A.7), C0 to C5 for consensus (A.9), N1 to N4 for the tries (A.11), Y1 to Y4 for retries (B.7), and D1 to D6 for the device (B.10).

We mostly use the notation of the standard mode, but the long proofs are first written for the keyed-data mode (A.12). The end of C.2 says what is proved in the standard mode.

### C.1 The shape of the argument

The argument that funds are safe has two layers. The bottom layer works given witnesses: every accepted cell comes with a witness for the cell relation. From there we prove supply integrity, spend authority, delivery, and that no nullifier is filed twice (Theorems 1 to 4). The reductions are straight-line. They read a collision, a forgery or another failure off the winning chain and its witnesses, with no rewinding.

The top layer supplies the witnesses (Theorem 0). It opens the block proof to find the proofs inside it, opens those in turn, and so on down the tower. Each level taken alone is a theorem in the random-oracle model, given correct circuits and the proof system's error per round (C.4). Chaining the levels needs the recursion heuristic, so no end-to-end claim about funds is stronger than that heuristic.

The top layer covers events I1 to I5 of C.3, the first clause of I6 and the last clause of I8. That clause is spend authority for payer and address proofs, whose verifier relies on level 0 alone. It assumes that all branches use one signature verifier, and it leaves out transparent keys and later cell circuits.

Privacy (Theorem 5) stands mostly apart. It uses soundness only against an adversary who acts while wallets run. The part of the bound that faces all of the adversary's work, which may go on long afterward, extracts nothing from proofs.

The proofs here are short, and companion pages give them at length.

| Page | What it proves |
|-|-|
| [This design's bounds](cell-transfer-bounds.md) | Theorem 0 and the link to the device, extending [the registry design's tower theorem](../recursion/tower-theorem.md) |
| [The standard mode](cell-standard-blake3-mode.md) | The forms of these results for the default way of hashing |
| [Extraction from the wallet proof](../recursion/cell-leaf-extraction.md) | Who can make later versions of a transaction (V1 and V2 of C.8) |
| [The labeled KEM slot](../delivery/cell-labeled-kem.md), with [our diversified KEM](../delivery/lwe-diversified-addresses.md) | Delivery against classical adversaries, apart from the payer and address proofs, which C.8 treats |
| [The privacy theorem](../zero-knowledge/cell-privacy-theorem.md) | Theorem 5 against classical adversaries, with its exact game |
| [The quantum proofs](../delivery/delivery-kem-quantum.md) | The quantum forms of the KEM's theorems and of Theorem 5 |

### C.2 Assumptions

We name each assumption, so that a theorem can say which ones it uses, and we say how each stands to a published claim. When we later give a figure for an assumption on a hash, it is the value that its game takes for a random function.

**BLAKE3.** Circuits evaluate only the domain hashes $`H_{\mathrm{dom}}`$, which are keyed BLAKE3 under public keys, and the keyed hash and its extended output under witnessed keys (A.2).

- $\mathrm{CR}$. Nobody finds a collision of the keyed hash under one fixed public key. This is BLAKE3's published claim, read under a public key.
- $\mathrm{TD}$. Nobody finds a simulation trapdoor, that is, a 64-byte string $`s^{*}`$ with $`H_{\mathrm{td}}(s^{*})=0^{256}`$. Nor does anyone find a preimage of the zero nullifier. This is the published preimage resistance, read under a public key, for two targets.
- $\mathrm{TD}'$. Such an $`s^{*}`$ exists, and one valid cell statement is public together with its witness. The simulator uses both. A random function would have about $2^{256}$ such preimages, but whether BLAKE3 has one cannot be verified here.
- *Mass* $`p_{\mathrm{max}}`$. On a uniform 128-byte input, no output of the five commitment hashes has probability much above $2^{-256}$. We write $`p_{\mathrm{max}}`$ for the largest such probability. The assumption follows from 256-bit preimage resistance at every target, while $\mathrm{CR}$ alone gives only $2^{-128}$. We assume the same of a dummy's nullifier as its blind varies.
- $\mathrm{PRF}$. Under a secret key, the keyed hash and its extended output are a PRF. This is the published claim, which we also assume for many keys, against non-uniform and quantum adversaries, and above 128 bits. It serves for the nullifier's key and mask, for the signature's public key and for expanding randomness.
- $\mathrm{OW}$. Keyed BLAKE3 on a fixed block is one-way in its key, for $2^{30}$ keys at once. A 128-bit level of $\mathrm{PRF}$ for one key implies this at 97 bits, and we use it above 128.

Two further uses of $\mathrm{PRF}$ have the secret in the hash's block, and not in its key. One is a version's 16-byte salt $s$ in the statement digest, which matters only to the corollary on observers of the chain (C.9). The other is the six calls behind the compact viewing key (B.11). The assumptions above cover neither. Both lean on the designers' goal that BLAKE3 be indifferentiable from a random oracle, which we read under a public key.

Soundness and privacy are about different adversaries. The privacy proof is handed $`s^{*}`$, though nobody generates it, and whoever held it could forge proofs. So $\mathrm{TD}$ and $\mathrm{OW}$ are assumed of programs that someone can write down, and $\mathrm{PRF}$ of non-uniform ones, which may have $`s^{*}`$ built in.

Non-uniformity changes what $\mathrm{PRF}$ can claim. Take 64 bytes of extended output on one fixed input. Over the $2^{256}$ keys two outputs agree with probability at least $2^{-256}$, so by Parseval's identity some parity of the 512 bits has a bias of about $2^{-128}$ or more. A program with that parity built in has advantage about $2^{-129}$ after one query, whatever the function. So against all non-uniform programs the advantage is not $T/2^{256}$ after $T$ queries. For a random function and any 64 built-in bytes, [Coretti, Dodis, Guo and Steinberger](https://eprint.iacr.org/2017/937) give a bound of about $\sqrt{2^9T/2^{256}}$, for one key and a classical adversary (Appendix E of [unlinkable re-proofs](../zero-knowledge/unlinkable-reproofs.md)).

The privacy proof builds in no secret but $`s^{*}`$, and the figures of C.11 take it to be no help against the PRF. For a random function it is none. The number of preimages of zero has mean $2^{256}$ and variance at most $2^{256}$. So a random function with a uniform preimage of zero is within $2^{-129}$ of one in which zero is planted at a uniform string, and planting fixes one call and leaves the others independent.

**The other hashes.** These are $B_2$, which is BLAKE2b-256, and $H_2$, $F$ and $G$, which are cSHAKE256 under distinct tags.

- $`\mathrm{CR}_3`$. BLAKE2b, cSHAKE256 and the header hash are collision resistant. For BLAKE2b we read this on the pair of personalization and input, so that two personalizations do not share an output. (The keyed-data mode splits $\mathrm{CR}$ into two properties, CR1 and CR2.) The proofs for events I1 to I6 compare only full 32-byte values, and C.10 comments on the 16-byte index of a shared account. They compare no header hashes, so the collision term of [this design's bounds](cell-transfer-bounds.md) leaves that hash out. It serves where a block hash names a chain, as in the records of the cache (Lemma ML).
- *Native oracles.* $H_2$, $F$, $G$, $B_2$, the header hash, the transparent-key call and the KEM's hashes behave as random oracles. No circuit evaluates them, so this is the ordinary random-oracle model. It serves for key derivation, masks, delivery and privacy.

**The proofs and the signature.**

- $\mathrm{FC}$, *correct circuits.* The circuits implement their relations for the concrete hash. A mechanical check covers cells, clearing, trie updates and merges (C.12). We assume it for the signature's algebra, and for the program against which a merge's verifier and accumulator are checked.
- *Round-by-round extraction.* Every shape of proof has a knowledge error of at most $2^{-132}$ per round (C.4). This is a condition on the registry. For shapes that meet the conditions of Lemma (round errors), cited in C.4, a formula in the shape's parameters decides it (A.8).
- $\mathrm{FOLD}$. A merge proof folds its children's claims about the constraint matrices into one claim (A.8). Nobody exhibits such a fold with a false input and a true output. This is one ordinary use of Fiat–Shamir.
- *Recursion heuristic, level $l$.* An attack on level $l$ has a counterpart of equal running time when the hash calls of level-$`l`$ proofs go to a random oracle (C.5).
- $\mathrm{EUF}$. The scheme in the signature slot is unforgeable for many keys, at $2^{64}$ messages per key, against an adversary who corrupts keys adaptively and learns the randomness of each signing run, or chooses it if each build digest names one program. For ML-DSA-87, this follows from the published claim, with a factor for the number of keys and a PRF term (C.10). For the preimage-proof signature, it comes from $\mathrm{OW}$ and the next heuristic (C.10).
- *Signature heuristic.* An attack that runs beside preimage-proof signers has a counterpart when their transcript hash is a random oracle.

**Delivery, wallets and the transparent pool.**

- *The KEM* meets DK1 to DK5 below.
- *Module-LWE.* Two decision games are hard, one for keys and one for senders. For our diversified KEM they are published games at our parameters (A.3), and for wrapped ML-KEM-1024 they are at that standard's.
- *Branching* and *data flow.* Hosts and devices, including a host's selection of a plan and its writes to the log (C.3), branch only on the tests that [the privacy theorem](../zero-knowledge/cell-privacy-theorem.md) lists, and its symbolic run describes every value that a wallet sends and every place where a hidden value is read. That page calls these SYM and DF. We read both off the written rules, and an implementation must keep to them. If the symbolic run missed a field, a pair of requests could pass the challenger's test and be trivially told apart.
- *The seed* enters only $H_2$ and the transparent-key call. A key $ak$ and its signatures are functions of the key's own secret (which $H_2$ derives from the seed and the path, under a tag of its own), the message, one build of the firmware and the device's randomness, and honest signatures verify.
- *Devices and hosts.* The firmware runs without faults, the screen is honest, the connections among hosts, devices and peers are private, and hosts act on validated data. We also take Assumption (one function) of A.3, and for the link to the device in C.10, Assumption (firmware) of [the page on this design's bounds](cell-transfer-bounds.md).
- *Transparent items.* Their inputs exist and are spent once, and their post-quantum signatures are unforgeable. These are Assumption (transparent layer) and Lemma (transparent side) of A.6.

**What goes beyond BLAKE3's claims.** $\mathrm{TD}'$, the bound on $`p_{\mathrm{max}}`$ and the readings of $\mathrm{CR}$, $\mathrm{TD}$, $\mathrm{PRF}$ and $\mathrm{OW}$ above are ours. Fiat–Shamir, grinding, extraction and the signature's simulator treat BLAKE3 as a random oracle, and we assume that the leaves of the signature's Merkle trees hide their contents.

Two figures from Section 5 of [the page on the standard mode](cell-standard-blake3-mode.md) show how much rests on these readings. With $\mathrm{PRF}$ at just the claimed 128 bits, our bound for hiding nullifiers and the prover's randomness gives 82 classical bits, for the work of the attacker and the honest wallets together, and no quantum figure. With $`p_{\mathrm{max}}=2^{-128}`$, our sketched bound on privacy gives 86 classical bits, in place of 211, and has a constant term of about $2^{-4}$.

**Requirements of the KEM slot.** Encryption is deterministic in the sender's seed $\mu_s$ and a label $ad$, and decryption checks its result by encrypting again. The note key is $k=G(\mathrm{note};\mu_s,ad,\delta_v,pk)$.

- **DK1, correctness.** $\mathrm{Lab}$ returns the diversifier of every honest ciphertext. Decryption of an honest ciphertext fails with a small probability $\delta$, on average over keys. The terms for parties who choose keys depend on the KEM.
- **DK2, privacy.** The pair $(c,k)$ is indistinguishable from a filler and a uniform key. The adversary picks the labels, and has one *crediting oracle*, which runs the scan's trial for all wallets and merges their answers. It answers a challenge under that challenge's own key.
- **DK2, addresses.** In the same game, addresses show only which of them share an encapsulation key. Under the diversified KEM, none do.
- **DK2′.** The same holds beside a decryption oracle. On a challenge pair $(ad,c)$ it answers with a token in place of the seed, and only for the wallet that owns the pair. At most one address accepts a pair. Theorem 5 and detection keys use this form.
- **DK3, one name.** Beside one commitment, each pair $(c,ad)$ is valid for only one diversifier, tag and encapsulation key.
- **DK4, constant work.** Trials take constant work, with no early exit, and $\delta_v$ and $\mu_s$ are zeroed on rejection. No branch, index, loop bound, division or variable-time instruction depends on a secret or decoded value. For wrapped ML-KEM-1024 we exempt the sampling of the matrix, whose time depends on the public key ([Arriaga, Barbosa and Jarecki](https://eprint.iacr.org/2025/1399)).
- **DK5, no state.** There is no counter or limit on use, though some bounds weaken as counts reach $2^{64}$ (C.10). A repeated $\delta_v$ tells only "same address" or "other account".

C.10 gives the bounds for DK1 to DK3, with the hashes as random oracles, and their limits. DK2 and DK2′ reduce to Module-LWE, and ML-KEM's failure rate is taken from FIPS 203. DK4 is a property of code, which we only test (B.4).

**Why coset commitments hide.** With fresh uniform masks, they need no assumption on BLAKE3 to hide. Recall from A.2 that $`\mathrm{Com}_{\mathrm{dom}}(w;\omega)`$ hashes $`(w\oplus T_{\gamma}\omega)\,\Vert\,\omega`$, where the value $w$ has 256 bits and the mask $\omega$ has 768. The linear map is $`(T_{\gamma}\omega)_p=\sum_l\gamma_{p+l}\,\omega_l`$ over $\mathrm{GF}(2^{64})$, and we now think of its 15 constant words $\gamma$ as uniform. For two distributions, put $\chi^2(P,\mathcal{D})=\sum_y(P(y)-\mathcal{D}(y))^2/\mathcal{D}(y)$.

**Lemma C (hiding).** Fix any function $f$ from 1,024 to 256 bits, independent of $\gamma$. Let $\mathcal{D}$ be the distribution of $f$ on a uniform input, and $P_w$ that of $`f(w\oplus T_{\gamma}\omega,\omega)`$ for uniform $\omega$. Then the mean over $\gamma$ of $\sum_w\chi^2(P_w,\mathcal{D})$ is at most $2^{-256}$. Hence commitments to adaptively chosen values, with fresh masks and at most $r$ on any one value, are within statistical distance $`\sqrt{r\,2^{-257}}`$ of independent draws from $\mathcal{D}$, on average over $\gamma$, whatever the adversary's work.

*Proof.* For $\omega\ne 0$ the linear map $`\gamma\mapsto T_{\gamma}\omega`$ is onto: if $\omega_l$ is the last nonzero word, the map is triangular in $`\gamma_l,\ldots,\gamma_{l+3}`$. So for uniform $(w,\gamma)$, the values $`w\oplus T_{\gamma}\omega`$ for the different masks are uniform and pairwise independent. Now $P_w(y)$ is an average of $2^{768}$ pairwise independent indicators, so it has mean $\mathcal{D}(y)$ and variance at most $2^{-768}\mathcal{D}(y)$. Summing over the outputs $y$, the mean of $\chi^2$ is at most $2^{256-768}$, and summing over the $2^{256}$ values of $w$ gives the first claim.

For a fixed $\gamma$, the Kullback–Leibler divergence of all the uses is at most $r\sum_w\chi^2(P_w,\mathcal{D})$, however the values are chosen. Pinsker's and Jensen's inequalities give the second claim. ∎

This last step is the chi-squared method of [Dai, Hoang and Tessaro](https://eprint.iacr.org/2017/537). Section 8 of [unlinkable re-proofs](../zero-knowledge/unlinkable-reproofs.md) relates coset commitments to earlier work, beginning with Halevi and Micali's.

In $cm$, $pk$, $ow$ and nullifiers, the committed value is itself a hash that depends on the secrets behind the mask (A.5). So $r=1$ apart from collisions, and the distance is $2^{-128.5}$ for each. A link commits to a state that may recur, so $r$ is bounded only by the number of cells, and $2^{40}$ cells give $2^{-108.5}$. The protocol fixes one $\gamma$. By Markov's inequality, the sum of $\chi^2$ is at most $2^{40}$ times its bound for each of the five hashes, except with probability $5\cdot 2^{-40}\approx 2^{-37.7}$ over that choice. The distances are then at most $2^{20}$ times larger, or $2^{-88.5}$ for links.

The lemma makes a commitment independent of its value, but not unpredictable, since a constant $f$ satisfies it too. A hidden $pk$ or $ow$ also serves as a key, and that is why privacy needs $`p_{\mathrm{max}}`$ as well. The independence of $\gamma$ comes from taking $H_2$ as a random oracle. So does the uniformity of the masks, as long as their 32-byte secrets are not guessed. A nullifier's mask is an output of keyed BLAKE3 (A.5), so it also needs $\mathrm{PRF}$. A mask used on two values, as a cheating payer might do on its own notes, is outside the lemma.

**Collisions.** In the proofs below, "is equal" and "fixes" mean that this holds or else the reduction outputs a break of $\mathrm{CR}$ or $`\mathrm{CR}_3`$. The familiar fact about Merkle paths is read in the same way.

**Lemma P (paths).** A path to the root of an honest tree opens the honest leaf at that position.

*Proof.* The highest level at which the path leaves the honest tree gives a collision, since the depth is fixed and either position or length tells leaves from nodes. ∎

**The two hash modes.** The keyed-data mode assumes two collision properties of the bare compression function, one of them free-start and across tweaks, and a PRF with its secrets in the message block. All three ask more of BLAKE3 than $\mathrm{CR}$ and $\mathrm{PRF}$ do. That mode needs neither Lemma C nor $`p_{\mathrm{max}}`$, though its privacy bound has like terms for the most likely value of a commitment, an address key and a dummy's nullifier (spr, spk and spn in the privacy theorem).

[The page on the standard mode](cell-standard-blake3-mode.md) carries most results over from the keyed-data mode.

- *The ledger.* Lemmas N, T, U and Y and Theorems 1 to 3 hold given witnesses, with their steps on hashes from $\mathrm{CR}$, $`\mathrm{CR}_3`$ and preimage resistance. The one exception is the last clause of Lemma Y(b), which needs V2. Theorem 4 and Lemma J hold because kinds of node differ in length, every path starts at a fixed digit, and a cleared leaf binds the number of shard digits (A.11).
- *The tower.* Lemmas D, X, F and A and Theorem 0 hold for classical adversaries and for the quantum ones of C.11, given the separate keys and input lengths of A.2, a key for each height and step, and an index word in each leaf. The proofs assume that all these keys are distinct and that every shape keeps to the layout and limits of Section 3 there. They take the oracles under the keys as independent. One input can now name many digests, which changes the constants (C.4, C.11).
- *The signature.* Theorem S there derives unforgeability from $\mathrm{OW}$, under rules SR1 to SR8, with conforming builds, distinct hash keys and no faults (C.10). With $\mathrm{OW}$ at its generic strength, it gives 125.9 classical and 65.4 quantum bits. It takes the calls that derive the signer's masks as one more oracle. ML-DSA-87 has no key digest defined in this mode.
- *Privacy.* Theorem 5 holds for classical adversaries, and so do the rows of B.11, apart from the PRF behind the compact viewing key. Its quantum form is proved for the keyed-data mode only. Neither mode's proof covers the keyed identifier of a seen entry (C.9).
- *Later versions.* V1 holds, and V2 is proved for the keyed-data mode only.

### C.3 Games

We use two kinds of game. The *wallet games* let the adversary restore, clone and roll back honest hosts, and they serve Lemma ML and privacy. The *integrity games* hand it the hosts outright, and ask whether funds are still safe.

**Syntax.** Every wallet algorithm is a function of explicit inputs. Scan takes a key and a chain. Issuing an address and disclosing also take a request and randomness. Build takes keys, a chain, a request, advice and randomness. APPROVE takes the seed, a request and randomness. Prove and the joint steps take a session, messages, a chain, advice and randomness. A host holds keys, sessions and a *disk*, which has the cache and the *advice*, that is, the log of earlier calls (B.9).

**The real game $G^{+}$.** The adversary runs the miners, servers, index holders, aggregators and provers, and every party that it has opened. It creates accounts, makes the calls above on any host or device, and feeds hosts any valid chain, which may be stale or reorganized. It may restore, clone, roll back or crash a host, reuse any address, and replay randomness or sessions. It receives every released version and may drop it. It may reveal any level of key.

**The amnesiac game $G^0$.** This is the same game with no cache. Each call has a fixed list of places at which it may write, atomically. Call each place a *step*, and number it whether or not it writes. For each call, the adversary supplies the settings, a chain, a server's answers, block hashes for each record and the numbers of three earlier steps. The challenger supplies the sessions kept in files as the first step left them and the memory, with the sessions kept there, as the second did, or none, and the log as it stood at the third, less the entries made at any step or version that the adversary names. The call computes each record afresh, from the keys, the chain up to the block named and the answers supplied for it, and then runs as a host whose cache holds these records. Lemma ML in C.9 shows that $G^{+}$ gives the adversary no more than $G^0$ does, short of a collision.

**The log.** The amnesiac game removes the cache and leaves the log, which only helps a host to choose a plan. Split each call of the host in two. A deterministic *selection* maps the keys, chain, request and disk to a plan. A *core* then takes the keys, chain, plan and randomness. We ask that the log change a plan only through skipped inputs, rule Y2, the named identifier and bits, waits and refusals. The split and this demand are conditions M1 and M5 of [the specification](cell-specification.md).

Proposition L of [the specification](cell-specification.md) settles integrity and lock-out. Since the integrity games give the hosts to the adversary, the theorems on events I1 to I8 below hold, up to a collision, for hosts that keep a log. That takes devices that draw their own randomness and, for I6 to I8, hosts that scan as Theorem 3 asks, and it counts a seed that a host holds as leaked. An entry's waits and refusals can be waived or skipped once the anchor has reached the entry's deadline, if the entry is not executed and its accounts have been read as rule Y1 asks. The exception is a plan whose bit of rule Y3 would be newly set, which must be built again. The latest deadline is 1,216 blocks above an anchor that lies at least 10 below the tip, and a request's entries leave together 128 blocks after their greatest deadline, that is, at most 1,334 blocks after the last of them was written (B.7, B.9). An entry seen late can add 1,152 blocks. So take a host whose accounts are all honest, and count among them every account whose transparent key it holds and the other single accounts of the same seeds as its single accounts. Let their transparent keys come from those seeds. Short of theft (I3), a forged transparent signature or a collision, a request that this host builds meets no wait or refusal of rules Y1 to Y4 from 1,280 blocks after the greatest deadline that any host logged for them on its user's act or a quorum approved for them, apart from a hit of rule Y4 on a purely transparent transaction.

For privacy, Theorem 5 lets the adversary give every plan, and reads its leakage on the plans that selection gives. Bounding what selection itself shows is open.

**The integrity games.** Here the challenger runs only the devices. Hosts, viewing keys, hedge keys and sessions all belong to the adversary. The challenger records each *approval*: its message, openings, key and screen, meaning all pages of the session. Transparent signatures are recorded too.

The adversary wins by causing one of the events below. It outputs a set of note openings, and a chain that meets every rule except that its stamps need not verify. The chain may end in a version that is not yet mined, checked only by C1, C2 and its links, or in the cells of a payer or address proof (B.8), checked only by their links. In place of stamps, it gives *evidence* for each item that the event names, where an *item* is a cell, a cleared cell or a trie update. There is one game for each level of evidence, so that Theorem 0 can step down from one to the next.

- In game $G_l$, for $l\ge 0$, evidence is an accepted stamp of level at most $l$, with a path from its root to the item's digest. A cleared cell may instead be *opened* into its absence paths and evidence for the cell, and an update into its insertions.
- In game $`G_{-1}`$, all evidence is opened, and the evidence for a cell is a witness. The simulation trapdoor does not count as one. This is the game meant by "given witnesses".
- Game $G_l[O]$ is $G_l$ with the calls under the level-$`l`$ proof tags going to a random oracle $O$. All relations and all lower stamps keep the concrete hash.

In each game, a break of collision resistance, $\mathrm{TD}$ or $\mathrm{FOLD}$ also wins. Each game fixes a bound $n$ on the number of items, and an output whose event names more does not win. The devices likewise refuse calls beyond fixed counts.

To define theft, we have to say which approvals a transaction ought to have. Call a policy *honest* if it comes from a well-formed descriptor in which fewer than $t$ members are *corrupt*, that is, leaked or made by the adversary. Let $W$ be a set of honest accounts. If $W$ holds a transparent key, it also holds the single accounts of that seed and index. A *cover* of a transaction for $W$ is a set of messages on its sighash $sh$ with three properties.

- Their ranges are disjoint, each holds an action of $W$, and together they hold every action whose nullifier opens under $W$.
- For every policy of $W$ opened in a message's range, that message is approved by $t$ members, less the corrupt ones.
- Each deadline has $h+64\le D\le h+1216$, where $h$ is the anchor's height. The fee $\phi$ is at most the cap in the message with $lo=0$.

| Event | The adversary wins if |
|-|-|
| I1, inflation | Opened note leaves with unfiled nullifiers are worth more than the pool |
| I2, double spend | A value is filed twice, or one note leaf has two openings with different nullifiers |
| I3, theft | An accepted or fully verified version shows a nullifier that opens under $W$, and has no cover |
| I4, loss | A transaction has $m>0$, and for every cover, either $W$ loses more than the $\mathrm{in}-\mathrm{kept}$ of its own references on the cover's screens, or a named output is not made |
| I5, burn or roadblock | A proved version with distinct nullifiers under $W$ fails C4 or C5 for all evidence of absence, though no covered transaction shares a nullifier with it |
| I5′, freeze | The seeds of $t$ members, the descriptor, the chain and an unspent note that the account's scan credits, worth at least the fee of $\lceil t/2\rceil$ cells and under an allowed anchor, do not yield an approved and provable version |
| I6, faerie gold (credit that cannot be spent) | Two credited leaves share a nullifier, or a credited leaf has no opening under S1 |
| I7, stranding | A mined output is missed by a trial that should find it: Own for a kept output, In for one named to an honest address, and also Out if that payment was recorded. What is kept or named is read from the cover of the mined $sh$ |
| I8, false disclosure | Two readings (key, value, text) of one output verify. Or a proof of delivery to an honest address verifies, and the payee rejects. Or a payer or address proof for an honest account verifies, though its digest was not attested, under the account's banner, by $t$ members less the corrupt ones |

In I4, transparent inputs are left out of $\mathrm{in}$ if $W$ has no transparent key. In I5, the chain is any chain of the version's branch that holds its anchor, at a height that C2 allows, and C3's cap on the bytes of raw paths is set aside. I5′ and I6 concern accounts whose algorithm the circuit lists.

The events read only the chain, the openings and the recorded approvals, and never a witness. So an event means the same thing in every game $G_l$, which is what lets it pass through the recursion.

**What an event names.** Extraction takes time for each item, so an event names only the items that its proof needs. Under pruning, the trouble may lie in a trie. Call a shard's root *true* if it is the root of that shard's nullifiers up to its pointer (A.11). A *false fact* is an update from a true root to a wrong one, or a nullifier that was already pruned at its anchor and yet passes N2 under a true root. Anyone who keeps the shards' logs can see one.

I3 always names the $m$ cells of one version, and the last clause of I8 names the cells of its proof. If a false fact occurs, then I1, I2 and I4 to I6 name only the leaf of the statement tree that asserts the first one, or nothing if validators checked it directly. Otherwise I1 names all cells, and I4 the $m$ cells of one version. I5 names those, and either a rival transaction or all cells. I2 and I6 name nothing.

**Lemma J (false facts).** If a value is filed twice, a false fact has occurred. The first false fact either breaks $\mathrm{CR}$ on data hashed outside the circuit, or names one active leaf whose witness does.

*Proof.* Until the first false fact, all roots are true. So a repeated nullifier fails N2 if it was already pruned at its anchor, and otherwise lies in the window and fails N1, as in the proof of Theorem 4. In particular no shard's log has a repeat up to that point, so the true roots are well defined.

The first false fact is an update, which is an active leaf, or a nullifier that passes N2. The latter passes by an empty root or a raw path, which are checked outside the circuit, or by a cleared leaf. In each case, the first step of the proof of Theorem 4 finds a collision. ∎

The last lemma ties these games to the real protocol, in which nodes verify stamps.

**Lemma R (real chains).** An adversary who can test an event, and makes it hold on a chain, version or payer or address proof that a node has verified, wins $G_L$, provided that the run keeps within the game's bounds on items and on calls to devices. For any validator, $L=12$. We have $L=0$ for a node that saw the wallet proofs of the named cells and that, once pruning is on, either keeps the full set of nullifiers and rebuilds the roots, or checks every absence and update itself. For I3 and the last clause of I8, which name their cells whether or not a false fact occurs, the wallet proofs of those cells are enough. The verifier of a payer or address proof checks them itself (B.8), so it has $L=0$.

*Proof.* Stop when the event holds. Rule C3 gives each named leaf a position in the map of a verified stamp (A.8), and its path can be read off that map. For a version that is not mined, the evidence is the proofs with which the node verified it. At $L=0$ the wallet proofs are evidence for the named cells, which is all that I3 and the last clause of I8 ask for. For the other events, a node that rebuilds the roots from all nullifiers accepts no false fact, and one that checked the first false fact itself holds paths that break $\mathrm{CR}$, as in Lemma J. ∎

The lemma does not cover a node that skipped the evidence. The case $L=0$ describes a *monitor*, a node that chooses to check more than consensus asks.

### C.4 One level of the tower

A block proof attests to proofs of a lower level, and those to proofs lower still. We want to follow one cell's path through them until we hold its witness. This section takes one step of that descent. If the hashes of level $l$ are a random oracle, the adversary's queries spell out a witness for each level-$`l`$ proof, and that witness contains the next proof on the path. Lemmas D, X and F prepare the step, and Lemma A takes it. Adversaries in this section and the next are classical unless we say otherwise, and [the page on this design's bounds](cell-transfer-bounds.md) has the quantum forms.

We start from a property of the interactive protocol, *round-by-round extraction*. For each shape of proof and each prefix of a transcript, there is a set of bad challenges of density at most $\varepsilon$. If an accepted transcript has no bad challenge, an extractor turns the committed words into a valid assignment of the circuit. We take $\varepsilon=2^{-132}$ for every shape in the *registry*, the table of circuits of A.8. One level will then lose

```math
\kappa(Q)=Q\varepsilon+Q^2/2^{257}
```

at $Q$ queries. The first term pays for a bad challenge, and the second for a digest that hits an earlier value.

For the [pinned](../recursion/pinned-folding-level.md) and [wide](../short-proofs/wide-aggregation-level.md) shapes that the design uses, the property is Lemma (round errors) of [the page on this design's bounds](cell-transfer-bounds.md). It rests on [a Reed–Solomon bound](../short-proofs/johnson-correlated-agreement.md) and on [the seeded pin](../short-proofs/seeded-polynomial-pin.md), and A.8 has the errors.

The lemmas are written for the keyed-data mode, where each hash call in a proof carries a *tweak* that names its place. We come to the standard mode at the end.

The extractor works from the table of the adversary's queries and answers. Given a Merkle root, it looks up the query that produced it, reads the children's digests from that input, and continues down to the committed words. It finds the transcript behind a challenge in the same way. Three things could spoil this. Two queries for one place might give the same digest. A late query might give a digest that an earlier input already holds, and so fill in a commitment after its challenge. Or a challenge might be bad. The first lemma bounds all three at once.

**Lemma D (database).** Give each oracle input fixed 32-byte *windows*, in which it holds its children's digests. Suppose that a window names at most one child tweak, that different windows of an input name different tweaks, and that the tweaks are ranked with children below their parents. Call a table *bad* if it holds a collision under one tweak, or an entry whose answer lies in a set of density at most $e$, fixed by its input and the entries reachable from it through windows. Then $Q$ queries make the table bad with probability at most $Qe+Q^2/2^{257}$. For $q$ quantum queries followed by a verifier of $v$ calls, the bound is $10Q^2(e+Q/2^{256})+2v/2^{256}$, where $Q=q+2v$.

*Proof.* Add an input with tweak $\tau$ and a uniform answer. Each old entry forbids at most one digest: its own if its tweak is $\tau$, and otherwise the content of its one window that names $\tau$. If the new digest avoids these, no collision appears and no old reachable set changes. The new entry reaches only lower ranks, so its bad set is fixed before the answer. One step therefore makes the table bad with probability at most $e+i/2^{256}$ when it has $i$ entries, and summing gives the classical bound. Likewise, one step makes a bad table good with probability at most $Q/2^{256}$.

For quantum queries, the table is the measured database of [Zhandry's compressed oracle](https://eprint.iacr.org/2018/276), which records queries in superposition. The argument of [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2022/270) uses only these two bounds on a step. ∎

**Lemma X (extraction).** If the table for the level-$`l`$ proof tags is not bad, every accepted level-$`l`$ stamp whose verifier's calls lie in the table yields a valid assignment for its circuit and public words.

*Proof.* The first call of a transcript has the registry digest as its key, and holds the statement, circuit number and level in the clear. So the set of bad challenges is a function of the reachable entries and the fixed matrices, with no union over circuits. The stamp's transcript then has no bad challenge, and round-by-round extraction applies. ∎

To hide its witness, the pinned wallet proof seals each Merkle leaf with a salt, under a key sent with the root in the prover's first message. Lemmas D and X hold for it with the same bounds (Lemma D′ of [the page on this design's bounds](cell-transfer-bounds.md)). The entry that ends the first message has one walk through the seals, fixed by higher ranks, so it forbids one digest per tweak, and the seals' own entries forbid none.

A merge proof does not check its children completely. Their verifiers need a few evaluations of the constraint matrices, which it takes as hints. It *folds* these claims, with those that the children inherited, into one claim, its *accumulator* (A.8). So we also need that a false claim cannot be folded into a true one, which is the game $\mathrm{FOLD}$ of C.2.

**Lemma F (fold).** Let a merge proof have at most 64 children, so that at three claims per child it has $N\le 192$ claims. Let it fold them by one random combination and at most 57 sumcheck rounds over $\mathrm{GF}(2^{192})$. Replace the calls under the fold tags, the transcript tags and $`H_{\mathrm{agg}}`$, the hash of a merge proof's statement, by one random oracle. Then $\mathrm{FOLD}$ is won with probability at most $Qe_f+Q^2/2^{257}$, where $e_f\le 191/2^{192}\approx 2^{-184.4}$ and $Q$ counts all queries, including those that check the fold.

*Proof.* If some claim is false, at most $N-1$ values of the combining challenge cancel it. In each round, two distinct polynomials of degree 2 agree at two points at most. Windows lead from each call of the fold to its predecessor and to each child's last transcript call, and from there to the calls that hash the child's statement. So a complete reachable set fixes every claim and hint before the challenge. Apply Lemma D. ∎

The challenger of this game runs no circuit, so one oracle serves for every level at once. For the real hash, $\mathrm{FOLD}$ is a single ordinary Fiat–Shamir assumption, however tall the tower.

Now we can take the step. Recall from C.3 that in game $G_l$ the adversary backs each item with a stamp of level at most $l$ and a path from the stamp's root to the item. In $G_l[O]$ the level-$`l`$ calls go to an oracle, and in $`G_{-1}`$ the evidence is a witness. A collision, the trapdoor $`s^{*}`$ or a break of $\mathrm{FOLD}$ also wins.

**Lemma A (one level).** Assume correct circuits ($\mathrm{FC}$) and round-by-round extraction, and that devices make no call under the proof tags. For every fixed hash and every adversary in $G_l[O]$, there is an explicit straight-line adversary in $`G_{l-1}`$ whose advantage is lower by at most $\kappa(Q)$. Here $Q$ counts the queries to $O$, including the verifier's.

*Proof.* Simulate $O$ by a table, relay the devices' messages, and pass on all evidence of level below $l$. Run the verifier on each level-$`l`$ stamp. Unless the table is bad, Lemma X and $\mathrm{FC}$ give a witness for it.

*Merge proofs.* The witness and the stamp give two inputs of $`H_{\mathrm{agg}}`$ with one output, so they have the same registry, root and accumulator, or we have a collision. Walk down from the root. At each depth, the adversary's path and the witness's tree likewise give equal inputs to the node. If the path ends early, an item's digest equals a node's digest, which is a collision across domains. Otherwise we reach one child, with the rest of the path. If one of that child's matrix claims is false, the witness holds a break of $\mathrm{FOLD}$, since the stamp's accumulator is true. If not, the child is an accepted stamp of lower level.

*Wallet proofs.* At $l=0$, output $`s^{*}`$ if the witness uses the trapdoor. Otherwise the root is the digest of the witness's own statement. So the path is empty, the item is a cell and the two statements are equal, or we have a collision.

*Cleared cells and updates.* These arise only under pruning (A.11). A cleared leaf is $`H_{\mathrm{cl}}`$ of the cell's digest, both nullifiers and the trie roots that the validator computed. The witness has the same preimage, so it holds the child for that cell and an absence path for each nonzero root. An update leaf fixes its old root, new root, digest of keys, count and starting digit, and the witness holds the insertions. An update's stamp has no children, so its incoming accumulator is a constant of the registry, and its own claims are checked like any stamp's. Cells, cleared cells, updates and inner nodes have different domains, so none is read as another. ∎

Each item keeps one piece of evidence, so nothing multiplies with the number of children. For each item that the event names, we allow extra time of $2^{31}$ compressions for a wallet proof and $2^{34}$ for a merge proof, which is more than [we count](../../code/systems/cell-transfer-bounds/work.py) for the prototype's shapes.

For the standard mode, Appendix A of [the page on that mode](cell-standard-blake3-mode.md) proves the same lemmas with other constants. Read "tweak" as the key for a call's kind, height or step. An input can then name several digests under one key, two for a Merkle node and up to 418 for a root, and the term $Q^2/2^{257}$ grows by that factor. Merkle leaves carry their index in a word, the registry digest moves from the key into the first block, and the fold has its own key.

In that mode the kinds of leaf and node in a statement tree differ by length under one key, and a cleared leaf also holds the number of shard digits. Merkle leaves are hidden by cosets instead of seals. Lemma D covers them because a leaf has no window, and no challenge precedes the step that absorbs the coset map.

### C.5 Theorem 0 and what the recursion heuristic asserts

Lemma A starts in a game where level $l$ is an oracle, and ends in one where every hash is concrete. To apply it again we need level $l-1$ to be an oracle. It cannot have been one all along, because the level-$`l`$ circuit computes it, and [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) show that the random-oracle model has no succinct arguments for computations that call the oracle. So we cross each gap with an assumption.

A *counterpart* of an adversary in $G_l$ is an adversary in $G_l[O]$ that takes no more time and whose advantage is lower by at most $\delta_l$. The recursion heuristic at level $l$, which the pages that we cite write $`\mathrm{IH}_l`$, says that the adversaries we consider have counterparts.

**Theorem 0 (transfer).** Assume $\mathrm{FC}$ and the recursion heuristic at levels 0 to $L$. Let every shape have round error at most $\varepsilon$, let devices make no call under the proof tags, let all branches use the cell relation of A.7 with one signature verifier, and let the honest accounts $W$ hold no transparent key. Take one of the events I1 to I5, the first clause of I6 or the last clause of I8, in games with at most $n$ items. Let $Q$ be the adversary's time, plus the honest work, plus $n$ extractions at each level (C.4). Then

```math
\mathrm{Adv}(G_L)\le\mathrm{Adv}(G_{-1})+\mathrm{CR}+\mathrm{TD}+\mathrm{FOLD}+(L+1)\,\kappa(Q)+\sum_{l=0}^L\delta_l.
```

Here $`\mathrm{Adv}(G_{-1})`$ counts wins by the event alone. For $L=0$ we drop the clause on $\mathrm{FOLD}$ from the games, and the term with it.

*Proof.* For $l=L$ down to 0, take a counterpart and apply Lemma A, which returns to a fully concrete game one level lower. The last adversary wins in one of four ways: by the event itself, with witnesses, or by breaking $\mathrm{CR}$, $\mathrm{TD}$ or $\mathrm{FOLD}$. ∎

Nothing is rewound or programmed, no proof is simulated, and no function is at once an oracle and part of a relation that is being extracted.

By Lemma R, the left side at $L=12$ bounds the event on any chain that a validator has verified. On the right, Theorems 1 to 4 will turn I1, I2 and the first clause of I6 into a collision, and I3 to I5 into a collision, a preimage of zero or a forgery. The last step of Theorem 3's proof does the same for the last clause of I8, with no term for the KEM. With $\delta_l=0$ and each term at its value for a random function, the bound on supply integrity reaches 1 at about $2^{122}$ queries in the standard mode, where one long hash input can name many digests, and at $2^{126.3}$ in the keyed-data mode. C.11 gives the figures in full.

The quantum figure is $2^{62.8}$ in both modes. It holds for the class of adversaries in C.11, and uses Lemma 3 of [the quantum tower theorem](../quantum-proofs/tower-quantum-theorem.md), which has sharper constants than Lemma D and counts honest work and extraction apart, as classical calls. The split is needed. Supply integrity can name all $2^{40}$ cells, so C.4 allows $2^{74}$ compressions for extraction at each merge level, while at $e=2^{-132}$ the term $10Q^2e$ of Lemma D [passes 1](../../code/systems/cell-design/side_figures.out) at $Q=2^{64.3}$.

How much have we assumed? [The tower theorem](../recursion/tower-theorem.md) answers this for the registry design's tower, in its remarks N1 to N3.

- **The heuristic is as strong as the conclusion.** If $`G_{-1}`$ is hard, the heuristic at all levels is equivalent to the hardness of $G_L$, up to the error terms. An adversary that cannot win has an idle counterpart.
- **It is about programs that someone can write down.** If we range over all programs, every game is won with probability 1, since some program prints a collision or holds $`s^{*}`$.
- **Counterparts are not mechanical.** One might hope to get them by rerouting an adversary's hash calls to the oracle. But rerouting two adjacent levels makes even an honest aggregator abort, because its circuit checks the children under the concrete hash.

What the theorem adds is to say where an attack would have to work. An attack that treats the level-$`l`$ hash as a black box is its own counterpart, and so reduces to an attack on level $l-1$, with a loss that only adds from level to level. The new attack need not treat the next hash as a black box. So only at $L=0$ is a whole class of attacks excluded outright.

The condition on devices cannot be dropped. If a device signed an unapproved cell in private and released only a wallet proof of it, the adversary could present a proof whose witness it never had, and the step at level 0 would fail (remark N4 of the tower theorem).

The theorem does not carry the events about completeness (I5′, the second clause of I6 and the byte caps), I7, or the first two clauses of I8, whose proofs read openings and ciphertexts but no witness (C.8). It leaves out later cell circuits, faults and registries chosen by the adversary (remark N5 there). The short block proof of Appendix E needs further heuristic steps (Section F of [the page on it](../recursion/keccak-layer-tower.md)) and also lies outside. For other routes and their costs, see [soundness through recursion](../recursion/soundness-through-recursion.md) and [aggregation with challenges derived outside the circuit](../recursion/native-challenge-aggregation.md).

### C.6 Names, tiling and supply

Theorems 1 to 4 are statements in the bottom game $`G_{-1}`$, where cells come with their witnesses. Supply integrity is then bookkeeping, once we know that each note has exactly one nullifier, and that a transaction's separately proved cells behave as one circuit. As in C.2, one value *fixes* another if two different choices would give a collision, which the reduction outputs.

Recall from A.5 that a note $(v,\rho,rcm,pk)$ has a value, a predecessor, randomness and an address key. The address key hides the owner $ow$ under a blind $bl$, and the owner commits to the nullifier key $nk$ and the policy $pol$. The policy names a signature algorithm, a threshold $t$ and the root $kr$ of a tree of keys. We write $\lambda$ for a note's leaf in the note tree, $\mathrm{val}$ for the value that rule S1 gives that leaf, and $v'$ for an output's committed value. A leaf is either *proved*, the output of an action, or a *mint*, an output of the coinbase.

The proofs name the hashes of the standard mode. For the keyed-data mode, read the formulas of A.12 and that mode's collision properties (C.2), or compare Lemmas 1 and 2 and Theorems 1 and 2 of [the page on joint payments](../wallets/session-memory-joint-payments.md).

**Lemma N (names).** (a) A nullifier fixes $\lambda$, $cm$, $(v,\rho,rcm,pk)$, $(ow,bl)$, $(nk,pol)$, $(\mathrm{alg},t,kr)$ and $\mathrm{val}$. Conversely, $\lambda$ fixes the nullifier. Here $nk$, $bl$ and $rcm$ are read as the circuit sees them, as pairs of a key and a mask. (b) Distinct leaves of a valid chain have distinct $\lambda$.

*Proof.* (a) The nullifier is a commitment to $\lambda$, so it fixes $\lambda$. Now follow S1 downward. The leaf fixes $cm$, its mode and its amount; $cm$ fixes $(v,\rho,rcm,pk)$; $pk$ fixes $(ow,bl)$; $ow$ fixes $(nk,pol)$; and $pol$ fixes $(\mathrm{alg},t,kr)$. So $\lambda$ alone fixes the keys $\widehat{nk}$, $\widehat{rcm}$ and $\widehat{bl}$, and hence $`k_{\lambda}`$, the nullifier's mask and the nullifier. We have used no collision property of a call under a secret key.

(b) A proved leaf holds a commitment from rule O, whose $\rho$ is the nullifier filed beside it. No nullifier is filed twice (rule C4 and Theorem 4), so these commitments differ. Mints differ from proved leaves by mode, and from each other by height and rank. ∎

The next lemma says that approvals cover every action exactly once. Two payers with a cell each, for example, sign the ranges $[0,1]$ and $[2,3]$. If the first spends from two single-key accounts, the range $[0,1]$ splits further into two *runs*, one for each policy.

**Lemma T (tiling).** In an accepted or fully verified version, the actions split into consecutive ranges $[lo,hi]$, each under one scope $sc$ whose deadline has $h+64\le D\le h+1216$. Each range splits into runs. All inputs of a run have one policy $pol$, and the witnesses hold signatures on $`H_{\mathrm{msg}}(sh\,\Vert\,sc)`$ that verify, by the algorithm of $pol$, under the keys at $t$ distinct leaves of its $kr$. For the range that holds action 0, the fee satisfies $`\phi\le\mathrm{cap}\le v'_0`$.

*Proof.* Rule C3 asks for a proof of every cell, and adjacent cells open one link, and so one state. The cells therefore form one execution of the state machine of A.7, which starts and ends with no range open.

A range opens only when none is open, at $a=lo$ (A1). It keeps its scope, and closes only at $a=hi$ (A4). A run starts at a switch of policy with $\mathrm{need}=t\ge 1$, and the next switch or the close requires $\mathrm{need}=0$ (A2, A4). Each decrement uses a leaf of $kr$, which $pol$ fixes, at a strictly rising index (A3). Filler leaves have another length, and never count. Rule A1 gives the bounds on $D$ and the cap, and C3 gives all cells one $h$, $\phi$ and sighash $sh$. ∎

In a well-formed account, distinct leaves hold distinct keys. The first circuit lists one signature algorithm, and if a later one lists several, A3 still uses only the verifier that $pol$ names. The signed message names no policy, so one signature counts for every policy in its range that holds the key. Only the device guards against this, by opening every input of the range before it signs (rule D2).

**Theorem 1 (supply integrity; events I1 and I2).** Let the note tree be empty and the pool's balance be 0 before genesis. After each transaction, the balance equals the sum of the values of the leaves whose nullifiers are unfiled, and each of these values is non-negative. Coinbases claim at most the issuance and the fees.

*Proof.* Value a proved leaf at $v'$, from the witness that created it, less the amount deducted from it. This is non-negative by Lemma T. Value a mint at its public amount, which is what it adds to the pool. Count leaves that nobody can open as unspent.

An input with $\mathrm{val}>0$ is a leaf under the anchor's root (S2 and Lemma P), since empty slots have no opening. By Lemma N it has the value given at its creation, and it files the leaf's only nullifier, which can happen once. An input with $\mathrm{val}=0$ files the nullifier of a leaf of value zero, or of no leaf.

Rule B telescopes along the links, over the integers, from $2^{62}-\mathrm{pub}$ to $2^{62}$, where $\mathrm{pub}$ is the net transparent outflow. So $\sum\mathrm{val}-\sum v'=\mathrm{pub}$. With the fee deducted, the unspent value falls by $\mathrm{pub}+\phi$, and so does the pool by rule C5.

By C2 the anchor lies in the block's own branch, so the price $b(h)$ is at least $`b_{\mathrm{min}}`$. The fee therefore covers the miner's share, and the rest of it, which is burned, is non-negative. ∎

That clause of C2 is needed. Suppose that an upgrade raises the minimum price to 25, and a cell could still use an older anchor with price 10. It would pay a fee of 20 while the miner's share is 25, and the miner would mint the difference. Of the price rule, the proof uses only that $`b_{\mathrm{min}}\le b<2^{36}`$ at every height of a branch (A.9).

### C.7 Theorem 4: the exclusion backend

While pruning is off, validators check each nullifier against the full set, and nothing is filed twice whatever the proofs do. Under pruning, each shard's log of nullifiers is split at a pointer $P$ (A.11). What lies before it is in a trie, where a path shows absence (rule N2), and validators check a window of the rest themselves (N1). Proved updates move the pointer forward (N3).

The danger is a gap between the two checks, because a path refers to the trie as it stood at the anchor. Suppose that the pointer was 256 at the anchor and has since moved to 512. The path says nothing about entries 256 to 511, so the window must still hold them. Validators therefore remember the pointer at each of the last 8 heights divisible by 8, and start the window at the least of these.

Below, $R(\ell)$ is the trie root of a list $\ell$, $Z$ is the root of the empty list, and $\mathrm{Log}$ lists a shard's nullifiers in chain order. As in A.11, $\kappa$ is the number of octal digits that name a shard, and is unrelated to the $\kappa(Q)$ of C.4.

**Theorem 4 (exclusion).** Assume $\mathrm{CR}$. No value is filed twice, whatever index holders, provers and miners do. A nonzero value that is unfiled has an absence path of at most $85-\kappa$ levels under every root of its shard.

*Proof.* An absence path to $R(\ell)$ shows that the value is not in $\ell$, and an update from $R(\ell)$ ends at the root of $\ell$ extended by the update's keys. In both cases, the highest level at which a witness leaves the honest trie is a collision, and inside the honest trie the rule is deterministic. This uses that leaves and nodes differ in length, and that levels run without a gap from $\kappa$, which is a constant of every later registry and which cleared leaves also bind. In the keyed-data mode, the tweaks name the levels instead. The validator computes the digest of an update's keys from its own log (N3). So by induction each root equals $R(\mathrm{Log}[0,P))$.

Let a nullifier sit at index $i$ of the log, and appear again with anchor $h$, where the pointer was $P'$. If $`i<P'`$, it is in the trie and N2 fails. Nothing lets it skip the path: roots are nonzero (N3), and the root is $Z$ only if $P'=0$, since nullifiers are nonzero. If $i\ge P'$, it is in the window, because C2 makes $h$ one of the 8 remembered heights, and N1 fails.

Keys have their full width, so at most two share 85 digits, and those fit in one leaf. Every path therefore ends in a leaf after level 84 at the latest. The rules are functions of the chain's prefix, so all this holds on every fork. ∎

A value could be filed twice if validators remembered only 7 heights, or if a cleared leaf could name any root instead of those that the validator computed. Theorems 1 and 2 of [the page on static nullifiers](../sets/static-nullifier-exclusion.md) treat this backend in full.

### C.8 Theorems 2 and 3: authority and delivery

Supply integrity says nothing about whose notes are spent, or where they go. Still given witnesses, this section shows that an honest account's notes move only as its devices approve, and that an honest payee finds an approved payment unless the KEM fails. It then proves what the retry rules give.

#### Spend authority

Here the adversary runs every host, and only the devices are trusted. Recall from C.3 that $W$ is a set of honest accounts, and that a *cover* of a transaction is a set of approvals, by their quorums, that accounts for all of their actions. The adversary aims for a spend with no cover (I3) or a loss beyond what the screens showed (I4). It also wins by blocking a proved version that has no approved rival (I5), or if a quorum cannot spend its note (I5′).

**Theorem 2 (spend authority).** Take the assumption on the transparent layer in A.6, whose clause on unforgeability is used if $W$ holds transparent keys. For I5′, let honest signatures verify (C.2), and let the firmware's table list the current branch. None of the events I3, I4, I5 and I5′ occurs, short of a collision, a break of $\mathrm{TD}$ or a *forgery*, which is a valid signature under an honest spend key on a message that no device approved or attested under that key.

A device derives its keys and many other values from one seed, while $\mathrm{EUF}$ is about independent keys. Lemma V of [the page on this design's bounds](cell-transfer-bounds.md) reduces a forgery to $\mathrm{EUF}$ at the cost of guessing a seed. It takes $H_2$ and the transparent-key call as random oracles, with the clause on the seed (C.2, C.10). Later results that assume $\mathrm{EUF}$ use it in this way.

*Proof of I3.* A nullifier that opens under an honest policy has that policy in the witness (Lemma N). By Lemma T, signatures under $t$ distinct enrolled keys verify on the message of its range. So the honest keys among them signed it. They do that only in APPROVE, since ATTEST signs digests with another personalization. Each signer opened every nullifier of the range, so it approved this policy. With Lemma T's bounds on the deadline and the fee, the ranges that meet $W$ form a cover, and the version can be mined only up to height $h+64\le D$.

*Proof of I4.* The message fixes $sh$ and $sc$, and $sh$ fixes every nullifier, commitment, ciphertext and transparent item. The device opened every action of its range (rules D2 and D3), and by Lemma N its values are the witness's. Ranges are disjoint, so each input and output is counted once. Output 0 loses $\phi\le\mathrm{cap}$, and the device counted it less the cap.

That leaves transparent inputs. For $m>0$, those of $W$ are signed only in a command with $lo=0$, which opened the first nullifier under the single-key account of that seed and index (D4). Their keys' other signatures cover empty section digests, and are useless here (A.6, B.10). So the executed range with $lo=0$ was approved for the same account, and counts all these inputs. A txid holds its first nullifier, so it executes once (I2).

*Proof of I5 and I5′.* Transactions conflict only over nullifiers and transparent inputs. All the version's nullifiers, dummies included, open under $W$, so filing one needs a cover. Unfiled values have evidence of absence by Theorem 4, a zero nullifier breaks $\mathrm{TD}$, and the pool's rule C5 holds by Theorem 1. For I5′, one checks that Build, with $m=\lceil t/2\rceil$ cells and $\mathrm{cap}=\phi$, meets the device's rules and the cell relation. ∎

The proof asks for no state in the device. Each of its outputs is a function of the seed, the request and fresh randomness, so cloning or restoring it only repeats commands.

Nor does the proof need *simulation extraction*, which is extraction from a prover who has seen simulated proofs. Every input needs $t\ge 1$ signatures on the sighash, so signatures already keep a txid from being malleable. And a foreign cell cannot carry an honest commitment, because rule O needs the matching nullifier beside it. Theorems 1 to 5 all do without it. Only statement V2 below uses it, and through V2 the last clause of Lemma Y(b).

Event I5 sets aside the cap that rule C3 puts on raw paths, the absence paths that a block carries in the clear. If shards have $\kappa\ge 2$ digits, even the longest paths fit for $m\le 4$ in the standard mode, and for $m\le 3$ in the keyed-data mode. But under pruning, someone who learns an account's nullifiers in advance, say from its full viewing key or a dropped version, can jam a large enough transaction of that account in our design. They search for other nullifiers to file, so that the account's paths become too deep for a circuit to check.

A path is that deep if its nullifier and four pruned ones share their first $\kappa+17$ digits. In the keyed-data mode it then has at least 18 levels of four siblings, or 2,400 bytes with the leaf if no sibling is empty, and 28 paths of that length exceed the cap, so this threatens transactions of 14 or more cells. In the standard mode such a path has 1,824 bytes, and it takes 36 of them, or 18 cells. For an attacker who can also compute and vary the account's nullifiers, we estimate that the 28 matches alone take $2^{55}$ trials for $\kappa=5$ and $2^{62}$ for $\kappa=8$ (Section 3 of [the page on this design's bounds](cell-transfer-bounds.md)). The multicollision algorithm of [Liu and Zhandry](https://eprint.iacr.org/2018/1096) takes about $2^{32}$ and $2^{36}$ quantum queries per match.

But a match leaves the siblings on its new levels empty, and a packed path omits those. To make a path long as well as deep, the attacker must also file a few near misses at each level. A search aimed at 28 given nullifiers finds both matches and near misses in about $2^{69}$ classical trials for $\kappa=5$ (Section 10 of [the page on static nullifiers](../sets/static-nullifier-exclusion.md)). A jam files none of the account's nullifiers, so each keeps an absence path by Theorem 4. The payment must be split, as a new request after its deadline, into transactions whose raw paths fit.

#### Later versions

Whoever saw a version at anchor $h$ knows from Theorem 2 that it is dead after height $h+1216$, unless its signers approve again. Before then, the host can prove it again at a new anchor. Could a stranger do the same, from the proofs alone? Theorems V1 and V2 of [the page on extraction from the wallet proof](../recursion/cell-leaf-extraction.md) give conditions under which it takes the signatures.

Say that a party *holds* a signature if it made or obtained the key, issued the device's command, or was handed the signature, or the witness or proving randomness of its cell. A cell's proving randomness is handed over only with its witness, which reveals the salts of its links. The signatures of one command are held together. Both statements concern an honest account. They assume that Prove has fresh randomness or a hidden hedge key (B.3), and that any secret is revealed when it is made, if at all. They also take four hypotheses of Theorem 5 (C.9): Native oracles, branching, data flow, and that the seed enters only $H_2$ and the transparent-key call.

**Statement V1 (later anchors).** Assume Theorem 0 for I3, witness indistinguishability (C.9), $\mathrm{TD}'$ and $\mathrm{PRF}$. Let every account that spends in the range have as many keys made by devices as its threshold, and let no salt of a link inside the range be revealed. Then a party that does not hold $t$ signatures on one message makes no version whose anchor lies above every anchor that the hosts proved. This holds for proofs of any level.

*Proof.* Let the honest hosts prove at each anchor $h$ with fresh signatures on a scope whose deadline is only $h+64$. The statement holds no scope, so witness indistinguishability hides the swap. For a range of several cells the links change too, and we pass through the simulation trapdoor and use that links hide. A later version now needs a cover with a later deadline, which the devices gave only to holders. ∎

**Statement V2 (any new version).** Assume $\mathrm{FC}$, $\mathrm{CR}$, $\mathrm{TD}$, $\mathrm{EUF}$ and the simulation extraction of Theorem T1′ of that page, with a fresh seed for every attempt at a proof. Model the wallet proof's hash calls, and the expansion of its prover's seed, as random oracles. Then at level 0, it takes $t$ held signatures to make a version whose anchor, root, fee or salt differs from those of each cell that the hosts proved, released or not.

Theorem T1′ is for the pinned wallet proof with sealed leaves, at most 63 openings and separate tweaks for each shape. The bounds for V1 and V2 both take a fresh seed for every attempt. The prover of A.3 keeps its 32 bytes when an attempt aborts, so for that prover each bound gains the probability of any abort, about $2^{-24}$ over $2^{40}$ attempts.

V1 is proved in both modes, and V2 in the keyed-data mode only. For merged proofs, V2 is a heuristic.

V2 does not extend to every change. A prover that holds the witnesses of two adjacent cells, neither of which counts a signature, [can change the salt](../../code/shared/cell-prototype/cell/tests/versions.rs) of the link between them and prove both again. The txid, anchor, effect and lifetime stay the same.

What the two statements deny to strangers is only the power that a hired prover has: to keep the txid alive until $D$, to pick a dearer anchor up to the cap, or to hold off a cancel.

#### Labels

An output's keys depend on its action's *label*, which is $B_2$ of the nullifier, the cell's 24-byte nonce $N$ and the action's position $j$ in the cell (B.6). The chain makes nullifiers unique only among mined transactions, and a retry or a clone may broadcast the same one again. So distinct labels have to come from the nonce, with no counter. Build derives the nonce from its randomness $r$, a hash of the secret hedge key, fresh bytes and the request digest, which is the intent $V$ of B.7.

**Lemma H (randomness).** Model that hash as a random oracle. Suppose that the hedge key is hidden, or that the fresh bytes are uniform and hidden. Then builds that differ in hedge key, fresh bytes or request digest have independent randomness, unless the adversary guesses a hidden 256-bit value, and builds that agree in all three give equal bytes. Likewise, with Prove's fresh bytes $z'$ in place of Build's, runs of Prove with different inputs to $e$ have independent $e$, and runs with equal ones have the same salt $s$ and link salts.

*Proof.* Builds that differ in this way query distinct points of the oracle, each of which holds a hidden 256-bit field. ∎

Call an account *closed* if it is honest, the adversary has opened none of its hosts and members, and its devices approve only whole cells built by its own hosts.

**Lemma U (labels).** Assume the hypothesis of Lemma H. (1) Honest builds that differ in hedge key, fresh bytes or request digest have distinct labels, except with probability $u^2/2^{193}$ for each account that builds $u$ cells, short of a collision or the guess of Lemma H. (2) Assume also Theorem 2, and take a version that is accepted, or whose cells and links all verify. If one of its actions has the label of a closed account's build, it carries that build's cell.

*Proof.* (1) The nonce is uniform by Lemma H, and $j$ separates a cell's two labels. (2) The label fixes the nullifier, so Theorem 2 gives an approval of this $sh$, which follows an honest build. By (1), the nonce names that build. ∎

A mint's label has no nullifier. So a rival block can copy a mint's nonce and ciphertext beside another commitment. The payee's scan rejects the copy, though a detection key alone reports a hit.

#### Delivery

Three things could go wrong between payer and payee. A wallet might credit a note that it cannot spend (I6). An approved output might be mined and never found (I7). Or a disclosure might tell a false story about a payment (I8). Against the second, the device recomputes everything that the payee's scan will read.

**Theorem 3 (delivery).** Assume DK1, DK3, $\mathrm{EUF}$ and Theorems 1, 2 and 4, and let wallets scan whole bodies themselves, with no late birthday (B.8). Take Assumption (one function), and let devices and wallets hold the same table, which lists no two KEM ids under one byte on a network (B.5). Short of a collision or a forgery, the events I6, I7 and I8 occur with probability at most the terms of DK1 and DK3, even if the adversary holds every viewing key. The term of DK1 is that of C.10 for the strongest party in play: a holder of the detection key, or a corrupt member who picks the account's KEM seed.

*Proof of I6.* If a scan credits an output, it has recomputed $cm$ from $(v,\rho,rcm,pk)$, with $`v<2^{51}`$ and the deducted amount at most $v$. With the account's $nk$, $pol$ and $bl$, this is an opening under S1. The scan takes $\rho$ to be the nullifier filed beside the output, and nullifiers do not repeat (Theorem 4). So credited proved leaves have distinct commitments, which we see with no witness, and mints differ by mode, height and rank. By Lemma N(a), distinct leaves then have distinct nullifiers. The test reads only one cell and the keys, so order, repeats and reorganizations do not matter.

*Proof of I7.* Rule D3 recomputes every field that the scan's trial of the output reads, and $sh$ fixes them. An own output is recomputed from the change key and the label, just as the scan does. For a payment, the full fingerprint on the screen binds the address, and DK1 lets the payee decode. The payer's scan repeats D3 from the outgoing key, with the diversifier that $\mathrm{Lab}$ returns. At action 0, the cover keeps the fee at most the cap and rule D3 keeps the cap at most $v$, so Open's check passes. Rule C1 ties the branch id to the block's height, so the scan runs the KEM under which the output was built. The trials for own outputs and sent payments run under every account version, and none is ever removed from a wallet's table.

*Proof of I8.* The commitment fixes $(v,rcm,pk)$. In turn $rcm$ fixes the note key $k$, by $`\mathrm{CR}_3`$ and through $\mathrm{Exp}$, and $k$ fixes the memo. So all readings of an output agree. A proof of delivery replays D3 with a canonical KEM seed, for an address whose whole 32-byte fingerprint the payee showed or attested. By DK3, all such proofs for one output name the same diversifier, tag and encapsulation key. The ciphertext is the encryption of the proof's seed to that key, so the payee's trial returns that seed and the same note key, unless decoding fails. The term of DK1 counts every seed that the prover could try.

Payer and address proofs (B.8) are cells of the same circuit, so Lemmas N and T give a quorum on the attested digest. A payer's digest holds the txid, the action, and its nullifier and commitment, which the verifier matches to the chain. That nullifier is also the first one of the proof's cells, so by Lemma N it fixes the policy whose quorum signed. That proof's root is not checked and plays no part. In an address proof, rule B with $\mathrm{pub}=1$ forces a spend of the one leaf under its root. A key may also sign under another descriptor at its path. But ATTEST recomputes $nf_a$ or $fp$ under its reference, and each fixes the policy, and so the descriptor (leaf 15). ∎

Against an outsider, the failure term is the KEM's failure rate $\delta$ times the numbers of queries and of keys. B.8 says how a payer can help after a failure, and what disclosures leave unproved: an outgoing record shows no delivery, and an address proof shows no hold on the diversifier or the encapsulation key.

#### Retries

A retry avoids paying twice by conflicting with the first attempt, or by waiting until that attempt is dead. B.7 has an example and the rules in full, and we recall what the lemma needs.

Before an approval, each signer's host logs an *entry* with the accounts, inputs, branch, anchor and deadline $D$, and the *pairs* of nullifier and commitment in the signed range. An entry is *empty* if it was built with no input. A verified version that has an action of the host's own and no logged pair becomes a *seen* entry, which is never empty. If $h'$ is the least anchor read for it, it gets the height $h'-1152$ and the deadline $h'+1216$. A retry or rebuild *names* all the entries of its request, apart from cancels.

Take a build at anchor $h$ of a chain $C$. An entry is *executed* if $C$ holds one of its pairs. Otherwise it is *dead* if $D\le h$, or its branch ends at or below $h$, or one of its nullifiers is filed at or below $h$. Otherwise it is *pending*. An *heir* of the entry is a held note whose leaf is worth more than 0, made by an own action of a transaction that spent an input or heir of the entry. The entry is *tied* if the build spends an input or heir of it.

- Y1 refuses if a named entry is executed. It also refuses unless the entry's accounts have been read from their *birthday*, where the scan starts, or from height $D-1216$ (for a seen entry, from its height).
- Y2 spends the unspent inputs of named entries that the build's accounts hold, pending or not, or else an heir. This may be skipped once $D\le h$. It waits while a named entry is pending, untied and not empty.
- Y3 bars handing signatures or witnesses to a *delegate*, a hired prover, if a named entry is neither tied, nor empty, nor dead at $h-128$.

The lemma does not use Y4.

**Lemma Y (retries).** Assume Theorems 1, 2 and 4, Lemmas N, T, H and U, and the lemma on the transparent side in A.6. Assume that chains are valid, hosts read whole bodies, no birthday is entered late, the accounts are closed, and no version has two approved ranges on accounts of one host or seed. Let a build $B$, not a cancel, be made under Y1 to Y3 with no waiver, at block $h$ of $C$, and let it name a non-empty entry $A\ne B$. The following holds short of the failures that those results allow.

- (a) If $A$ is tied, no chain executes both.
- (b) Otherwise, no chain that holds block $h$ of $C$ executes both. If a delegate got the signatures of $B$, no chain that holds block $h-128$ does. If the signatures stay with hosts that run Prove, and V2 holds, no chain at all does.
- (c) Two distinct builds that name $A$ exclude each other if both spend all the inputs of $A$ that they hold, and one input is listed, held and unspent in both views.

*Proof.* Let a chain hold one pair of a build. That action is approved (Theorem 2), and D3 recomputes its commitment, which fixes $rcm$, the note key and so the label. By Lemma U(2) the chain holds that build's cell, under a sighash that its devices approved, and so the whole range.

(a) If $B$ spends an input of $A$, they share a nullifier or a transparent input, which a chain uses once. Suppose instead that it spends an heir. The heir has value, so it is a leaf of any chain that executes $B$, and its $\rho$ is the nullifier filed beside it (rule O and Lemma N). As above, that action comes from the build that made the heir, whose whole range and transparent items were then executed. By the hypothesis on two ranges, that range also holds the spend that made this note an heir. By induction we reach a transaction that spent an input of $A$, and by Y1 this is not $A$.

(b) By Y1 and Y2, $A$ is dead at $h$, and by Y3 it is dead at $h-128$ if a delegate proves. Read $D$ here as the smaller of the deadline and the end of the entry's branch. Then $A$ can run only at heights up to $D$. This is Theorem 2, since the request digest holds the scopes, and for a seen version it is the bound $h'+1216$ above. So at the block where $A$ is dead, either its time has run out, or one of its nullifiers is filed beside another commitment. A chain through that block cannot execute it.

For the last clause, the rules of Prove and V2 give each version of $B$ an anchor $h''\ge h$ and the root of a chain $C'$ through block $h$. A chain that accepts the version has that root, which fixes all leaves up to $h''$. Suppose that it also executes $A$. If $D\le h$, a leaf of $A$ lies under the root, so a pair of $A$ is in $C'$ at height at most $D$, and hence in $C$, against Y1. Otherwise the leaf made beside the filed nullifier lies under the root, and by rule O the chain files that nullifier beside that other commitment.

(c) By Y2, both spend the common input. ∎

The hypothesis on two ranges is needed. A peer can relay two joint sessions of one host into a single version, whose first range spends an input of $A$ and whose second makes a note. That note is an heir. If the second session is replayed with the same randomness beside other cells, the same note appears on another chain, where the input of $A$ is unspent, and that chain can execute both $A$ and $B$. The last clause of (b) needs V2. If $A$ died because a nullifier was filed on $C$, then whoever could prove $B$ at an anchor below that block could have both mined on a fork. [Tests on the prototype](../../code/shared/cell-prototype/cell/tests/versions.rs) run the relayed sessions, and a retry that is proved again on a fork. The second model of B.13 tests each clause against forks.

B.7 lists the cases that the lemma leaves out, such as a request that names nothing, and says what Y4 catches. Some of them do allow paying twice, and B.13 gives rates in a model.

### C.9 Statelessness and privacy

A privacy proof for real wallets seems to need a case for every way in which a disk can be restored, cloned or rolled back. We first remove these cases for the cache, and then prove privacy for a host that has none.

#### The cache does not matter

Suppose that a host is rolled back to last week's disk. Its cache says what the keys find in the chain up to a certain block, named by its hash. That is as true today as it was last week. If the block is in the current chain, the record saves the host some scanning, and if not, the host rewinds it or starts again. Either way, the host computes what it would have computed with no cache. So the real game $G^{+}$ of C.3 reduces to the cacheless game $G^0$.

**Lemma ML (statelessness).** $\mathrm{Adv}(G^{+})$ is at most $\mathrm{Adv}(G^0)$ plus a collision term.

*Proof.* The invariant is that each cache record is a function of its name (B.9), the keys, the chain up to its block hash, the list of block hashes that it holds, and any server answers that it names. That function keeps forever the paths of spent notes, and each transaction with an input, output or transparent item that the keys alone mark as own, with its pairs and readings. The invariant names no time, holds for the empty disk and is kept by every write. So it holds for every disk that a restore, clone, rollback or crash can install.

A record is used only if its name matches the call's settings, and then at its newest block in the chain that the host is fed, and its undo data obey the invariant too. So that record equals the one that $G^0$ computes, and each call sends and logs what the cacheless call does on the same randomness and advice. Records are written at the end of every range of blocks, so the adversary can name them itself. It names an image of the log, the sessions or the memory by the number of a step, which writes at most once and atomically. That number needs no key, though the log's content does. Settings, such as the birthday, read level and waivers, are inputs of the call. Devices have no disk. ∎

The lemma removes the cache but leaves the log, and a wallet that has lost its log may pay twice or show a nullifier again. A wallet that kept a counter or stored randomness in its log would satisfy the lemma too, so the lemma alone does not give our goal that [wallets keep no memory that matters](../../goals.md#r39). Theorem 1 of [the scanning wallet](../wallets/scan-stateless-wallet.md) and one theorem of the wallet model in C.12 (`Glue.wallet_memoryless`) let the adversary pick the advice. That is sound only for advice that it can compute without keys, which our log is not. A birthday entered too late also still hides notes, since I7 is proved for a scan of the whole chain (B.8).

#### The privacy game

The adversary sends pairs of requests that leak the same things. The challenger runs either all the left ones or all the right ones, and the adversary guesses which. Among accounts whose keys are all hidden, for example, a one-cell payment of 5 to Bob may be paired with one of 50 to Carol, if both spend fresh notes at the same anchor. A retry of a released payment from the same note may not be paired with a payment from a fresh note, since only one of them repeats a nullifier.

Each key is marked *shown* or *hidden* when it is made, which we call *static opening*. The adversary has $T_1$ queries before the wallets stop, and $T$ in all. Devices of unopened accounts take commands, including EXPORT and SHOW, only from honest hosts, which log no outside plan for them. Enrollment nonces are fresh, and the channels among hosts, devices and peers are private.

[The page on this theorem](../zero-knowledge/cell-privacy-theorem.md) has the exact game. Its challenger runs both requests symbolically, with a name in place of each value derived under a hidden key, and refuses the pair unless both sides show the same pattern of equal values. In plain terms, we take the following to leak.

- For each version: its number of cells, transparent items, anchor height, time, lock time and expiry height. The values of mints.
- Across versions: equal txids, which nullifiers repeat and in what positions, and equal bytes from equal request digests and randomness. If Prove's random bytes $z'$ are repeated, also which salts $s$, links and proofs repeat. These depend on the signatures (B.7), so they can show whether the same members signed.
- The ranges of blocks read, the txids whose memos are fetched, and the addresses issued, with their account version. Under wrapped ML-KEM-1024, also which of these addresses share a key.
- The public fields of payer and address proofs, disclosed outputs with their address key, and the positions of opened outputs.
- To a payee, its output. To a joint peer, the running balance and the nullifiers, and by delay the deadline and cap. To a prover, its cells' witnesses.
- To a co-signer or other receiver of a plan, all of the plan, including unrecorded payees, the deadline, cap, identifiers and bits.
- To the holder of a revealed key, what the table of B.11 lists.

All of this is read on the plans that the host's selection gives (C.3), with the orders of actions that Build drew (Appendix G shows what a position can tell). It includes whether selection waits or refuses, and whether fitting the layout, APPROVE, Prove and each joint step succeed. Short of theft, outsiders can move those bits only by paying, by choosing the chain and its versions, by a server's answers, by a plan that the user loads, or through public transparent data.

We count three more items as leakage:

- which seed and account index each own transparent item belongs to, and so the account of action 0;
- the read level and the mempool setting;
- the anchor height of a payer proof, and its block.

Lemma L+ of that page matches the list to the exact game, and its proof sets these three items aside. Suppose that the two sides agree on them, that only addresses are shown, and that hosts validate what they read. Then a pair passes the challenger's test exactly when its sides agree on the rest of the list (including which salts $s$, links and proofs repeat), on repeats of $sh$ at APPROVE, and on any results that a host tells the adversary.

#### The privacy theorem

From the proof system we need *statistical witness indistinguishability*. For every function in place of the hash, $n$ proving attempts with uniform randomness depend on their statements alone, up to a distance $\sqrt{2n\kappa_0}$. The keyed-data cell has [the constant](../recursion/cell-leaf-extraction.md) $\kappa_0=2^{-237.7}$, so the distance is $2^{-98.3}$ at $n=2^{40}$. The standard mode's cell has $\kappa_0=2^{-238.6}$ (Section 4 of [the page on that mode](cell-standard-blake3-mode.md)).

This is Theorem C.1 of [unlinkable re-proofs for any hash](../zero-knowledge/unlinkable-reproofs.md), with Theorem 4 of [the hiding protocol](../zero-knowledge/hiding-binary-iop.md) for its hypothesis on the protocol. C.12 says which form of it Lean proves. [The page on the pinned prover](../recursion/pinned-folding-level.md) carries these to sealed leaves (step D2 there) and to its shorter protocol.

**Theorem 5 (privacy).** Take the keyed-data mode and static opening. Let transparent keys be shown, and leave out plans with own transparent inputs under keys that do not come from the seed, and the keyed identifiers of seen entries. Assume $\mathrm{TD}'$, Native oracles, DK2′, DK4 and this mode's form of $`p_{\mathrm{max}}`$ (C.2). Assume also branching, data flow and the clause on the seed. Then a classical adversary has

```math
\mathrm{Adv}\le 2(\mathrm{col}+\Delta)+\varepsilon_{\mathrm{int}}(T_1),
```

```math
\Delta=\varepsilon_{\mathrm{key}}+\varepsilon_{\mathrm{coin}}+\sqrt{2n\kappa_0}+\varepsilon_{\mathrm{KEM}}+\mathrm{PRF}+\varepsilon_{\mathrm{circ}}+\mathrm{col}+g,
```

with the terms of the table below. This holds even if the adversary gives every plan, with inputs among the notes credited under the anchor's root. For a quantum adversary the bound holds in the game without such chosen plans, the retry rules Y1 to Y4, enrollment or the compact viewing key.

| Term | Pays for |
|-|-|
| $\mathrm{col}$ | A collision while wallets run |
| $`\varepsilon_{\mathrm{key}}`$ | Guessing a hidden 256-bit key |
| $`\varepsilon_{\mathrm{coin}}`$ | The expansion of the prover's randomness from a seed |
| $\sqrt{2n\kappa_0}$ | Changing the proofs' witnesses |
| $`\varepsilon_{\mathrm{KEM}}`$ | The KEM's privacy, DK2′ |
| $\mathrm{PRF}$ | The hashes that the circuit computes on secrets |
| $`\varepsilon_{\mathrm{circ}}`$ | A hidden $pk$ or $ow$ that also serves as a key, where that occurs. Its leading part is one more PRF term classically, and $`2\sqrt{D_q\,\mathrm{PRF}}`$ for quantum queries in $D_q$ sequential rounds |
| $g$ | Accidental repeats, false acceptances and altered memos. If a shared account's 128-bit index is shown, also matching it in another enrollment |
| $`\varepsilon_{\mathrm{int}}`$ | Theft (I3) from closed accounts, plus $\mathrm{col}$. It is absent if hosts read unvalidated data and the leakage is read on those strings |

The terms from $`\varepsilon_{\mathrm{key}}`$ to $`\varepsilon_{\mathrm{circ}}`$ face all $T$ queries. Extraction and signatures enter only through $`\varepsilon_{\mathrm{int}}`$, which faces $T_1$. So an adversary who records the chain, and learns to forge proofs or signatures only after the wallets have stopped, gains nothing in this bound from forging.

The proof turns on its order. The circuit computes commitments and nullifiers, so we cannot replace them by random strings while honest proofs attest to them. We first treat the keys that no circuit sees, then free the proofs from their witnesses, and only then replace what the circuit computes. [The full proof](../zero-knowledge/cell-privacy-theorem.md) follows these steps. We write step 6 for the standard mode, and in the keyed-data mode PRF steps take the place of Lemma C.

*Proof sketch.*

1. *Forget.* Play $G^0$, by Lemma ML.
2. *Keys outside the circuit.* No hidden key of this kind enters a message, a branch or a witness. Resample the oracles at those keys, so that build randomness, nonces, salts, pads and seeds become uniform (Lemma H).
3. *Trials.* Labels are distinct (Lemma U). So a scan under a hidden change key or outgoing key accepts only outputs that the challenger built, or ones made under a disclosed note key. Answer these trials from a table.
4. *Trapdoor.* Make the provers' randomness uniform, and then prove every statement with $`s^{*}`$ and one fixed witness. Scopes, thresholds, signatures, paths and the choice of dummies now occur in no proof. The proofs are still real proofs, so aggregation runs unchanged.
5. *KEM.* Replace each hidden payment's ciphertext and note key by filler and a uniform key (DK2′). Where the detection key is shown, the note key is hidden by $pk$ instead, if that is hidden.
6. *Keys in the circuit.* Take the hidden secrets in order: link salts, $rcm$, $bl$, $nk$. Their expansions are uniform by step 2, or by step 5 for a payment's $rcm$, and each hidden mask meets one value. So Lemma C replaces the links, $cm$, $pk$ and $ow$ under those masks by draws from its distribution $\mathcal{D}$. For a nullifier, one hidden key makes $`k_{\lambda}`$ uniform, the PRF gives the mask, and Lemma C applies again. With the proving key hidden, six more PRF steps make the policy uniform. A sighash that is sent before its cells is uniform as long as one outgoing record is unsent.
7. *Compare.* Every field is now public, or else a named value that is uniform or drawn from $\mathcal{D}$. Names repeat exactly as the leakage says. Lengths, $\phi$ and $\mathrm{pub}$ depend only on $m$, the transparent items and $h$. A payer proof shows a true root of the chain, and step 4 has hidden its leaf. So the two sides are identical.
8. *Forged spends.* Hosts that validate what they read differ from this game only if valid data shows a closed account's nullifier outside an approved txid. That is I3, against an adversary without $`s^{*}`$. ∎

The resampling uses Lemma BT of the full proof. In [the quantum proof](../delivery/delivery-kem-quantum.md), steps 2 and 5 and the sighash use one-way-to-hiding bounds, which limit how well quantum queries can notice a change at a secret point, along with Lemmas O and P of that page. The other steps are straight-line. Against a classical adversary, a detection server of the wallet's own adds a guess of its key and the failure term of DK1 (Section 3 of the full proof).

In [the standard mode](cell-standard-blake3-mode.md), the term $\mathrm{PRF}$ is two PRF advantages for nullifiers, six for the calls from key leaf 15 to the policy, and the distances of Lemma C. Wherever a commitment must be unguessable, $`p_{\mathrm{max}}`$ replaces $2^{-256}$. Lemma C and $`p_{\mathrm{max}}`$ also remove the PRF from $`\varepsilon_{\mathrm{circ}}`$. The theorem is proved there for classical adversaries.

The adversary of Theorem 5 sees every version that is released. Someone who reads only the final chain sees less. An unmined version is absent from the chain, or, if it was cut from an aggregate, stands behind a salted digest.

**Corollary (an observer of the chain alone; a sketch).** Let relays, index holders, aggregators, provers and miners be honest. An observer of the final chain learns the leakage of the mined versions, the number, level and anchor of the cuts, the shapes of the merge trees with their ids and levels, and which leaves and proofs repeat across stamps, whether cut or mined. It can test a guess at the statement of a cut leaf whose salt it knows, as when a mined version has the same salt. Under pruning it may also learn the nullifiers and trie roots of cut cells, because aggregates do not hide. The bound gains twice the PRF advantage of a version's 16-byte salt $s$ as a key in the block (C.2). For an ideal hash this is a guess of $s$, which faces all $T$ queries.

#### Where the privacy theorem stops

The game concedes some things that a user might hope to hide.

- **Whatever selection shows.** Leakage is read on plans, so it absorbs all that the choice of a plan reveals. The positions of inputs across retries show runs, and with several accounts they show which layouts fit. A dropped version links to its retry forever.
- **Waits and refusals.** A refused retry shows by its delay that a later payment to that address, or a joint or unrecorded one, comes from the same seed. A plan that the user loads can test a guessed address through Y4, and we have no rule against this.
- **What helpers see.** The proof gives whole cells to joint peers, and gives nonces, value headers and whole addresses to provers. A proof whose randomness the adversary knows opens its witness.

Other things lie outside the proof.

- **Adaptive opening,** where the adversary picks the keys to reveal as the game goes on, is open. So is a bound on what selection shows (C.3).
- **Seen entries.** Their identifiers are keyed by $vr$ (B.3, B.7), so that a co-signer cannot link a sibling account's version by its txid. The proof has no step for that key.
- **Chosen classes.** Under wrapped ML-KEM-1024, a request may name an address's class. Neither proof covers this when the detection key is shown, since the game then allows no redraw of a diversifier.
- **The surroundings.** The theorem does not cover timing, transport, screens, memo fetches, relay along a stem, relayed enrollments, replayed nonces, revealed disks, a forged viewing key, upgrades or transparent keys.

C.11 gives the bound in bits for ideal hashes. For concrete BLAKE3 the PRF terms remain advantages with no numerical value, as the Module-LWE terms do.

The bound also has terms that are constant in $T$. At $T_1=2^{64}$ quantum queries, the hash terms of this kind come to about $2^{-45}$. One of them is a repeated diversifier among $2^{40}$ in one account. At depth $2^{40}$, $`\varepsilon_{\mathrm{circ}}`$ adds $2^{-27}$, in the form that needs an ideal compression function (C.11, and Sections 4 and 5 of [the quantum proof](../delivery/delivery-kem-quantum.md)). The corollary's salt adds $2^{-10}$, and the KEM's failure term is in C.10. At that $T_1$ our bound on forged spends is already vacuous, and so is the sketched quantum bound on enrollment when a shared index is shown (C.11).

These figures take a fresh seed for every attempt at a proof, as the prototype does (Appendix G). An attempt aborts with probability about $2^{-64}$, and the prover of A.3 then tries again from the same bytes. Our bound on $`\varepsilon_{\mathrm{coin}}`$ covers that prover only until the first abort, which adds $2^{-23}$ to Theorem 5's bound at $2^{40}$ attempts (Section 1 of [the page on extraction from the wallet proof](../recursion/cell-leaf-extraction.md)).

### C.10 The signature and the KEM in their slots

Theorems 0 to 5 see the signature and the KEM only through the requirements of their slots (A.3). This section shows how each instance meets them, and what it adds to the bounds.

#### The two signatures

A signature meets four requirements. It is unforgeable for many keys at once, with no limit below $2^{64}$ signatures per key. Its key has a binding 32-byte digest. Its verifier is a fixed circuit. And its signer never hashes under a proof tag (A.2), so that replacing one level's hash by an oracle leaves the devices unchanged. The signature's own hash keys are not proof tags.

**The preimage-proof signature.** [The construction](../signing/one-call-device-signatures.md) has [its own security proof](../signing/preimage-proof-signature.md), which derives unforgeability from the one-wayness assumption $\mathrm{OW}$, with the signature's transcript hash as a classical or quantum random oracle. It covers $2^{30}$ keys with $2^{64}$ signing runs each, under adaptive corruption and without faults. Either the device must draw its own randomness, or each build digest must name just one program. A.4 describes the attacks on our signer when these conditions fail.

That theorem is written for the keyed-data mode. It covers the design's set, with 24 queries and a round error of $2^{-132}$, and Theorem S of [the page on the standard mode](cell-standard-blake3-mode.md) is its form in that mode. Our figures take $\mathrm{OW}$ at its generic strength, since a 128-bit PRF claim for one key would give only $127-\log_2U$ bits for $U$ keys.

Two more steps lead from unforgeability to spend authority. The first is the *link to the device*. The theorem speaks of a signing oracle, while the attacker faces a device with screens and buttons. Lemma V of [the page on this design's bounds](cell-transfer-bounds.md) shows that a valid signature on a message that the user never approved, through APPROVE or ATTEST, requires either a break of $\mathrm{EUF}$, for independent keys, or a guessed seed. It takes $H_2$ and the transparent-key call as random oracles. It needs the signer's rules of A.4, in builds that conform as the signature's proof defines, and the press rule of B.10 with its one session at a time.

It also takes Assumption (firmware) of that page. In essence, this says that the firmware reads each request once, shows what it will sign, and uses its secrets only to derive keys and to sign. Under that assumption, Lemma (one reading) there covers paged screens and enrollment. We assume that matching two enrollments' 16-byte indices (B.2) does not help the attacker here.

The second step is heuristic. The cell checks a Fiat–Shamir proof under the concrete hash, so the bounds on theft, on burn, on false payer and address proofs and on privacy while wallets run need the signature heuristic of C.2. They need it even at $L=0$, for someone who checks the wallet proofs directly. Supply integrity does not need it, since its game may publish every signing key.

**ML-DSA-87 checked inside the proof.** Here $\mathrm{EUF}$ is the published claim, with a factor of $2^{30}$ for the number of keys, and neither $\mathrm{OW}$ nor the signature heuristic is needed. Theorem E(c) of [the page on this design's bounds](cell-transfer-bounds.md) gives the whole signature term, with its PRF part. Given witnesses, the result is Theorem 1 of [the page on hidden standard signatures](../signing/hidden-stock-signatures.md), where the faster form with a shared matrix takes a further hypothesis. On this tower we have only a sketch. In particular, ML-DSA brings Keccak into the circuit, while we model cSHAKE256 as an oracle that no circuit evaluates, and no proof of ours covers that combination.

#### Our diversified KEM

Recall from A.3 that a wallet has one short secret $s$. An address expands its diversifier $\delta_v$ and its tag to a matrix $A$, and publishes a rounded $As+e$. The sender derives all its randomness from a seed $\mu_s$, the label and the address, and masks $\delta_v$ under the seed. Decryption decodes the seed, unmasks $\delta_v$, rebuilds the address's public key, and accepts only if encrypting again gives the same ciphertext. Filler is uniform bytes.

Privacy uses Module-LWE twice. All of a wallet's addresses are samples under one secret, so they look uniform if the *key game* is hard. This is decision Module-LWE with Gaussian errors and any number of samples, as in Definition 4.6 of [Langlois and Stehlé](https://eprint.iacr.org/2012/090). A ciphertext to a uniform address is in turn a few samples under the sender's randomness, so it looks uniform if the *sender game* is hard. This is the game that [Bos et al.](https://eprint.iacr.org/2017/634) state for Kyber, taken at our modulus $q=65537$.

We assume that both games are hard at our parameters, and we treat two sets. They share the secret, of rank 3. In L34 the sender's randomness has rank 4 and binomial parameter 2, and in L35 it has rank 5 and parameter 3. [The core-SVP estimate](../../code/delivery/lwe-diversified-addresses/sizes.py) gives block size 937 for the key game, and 624 or 860 for the sender game, against 624 for ML-DSA-65 and 863 for ML-DSA-87. These count the primal attack alone. [With dual and hybrid attacks](../../code/shared/lattice_prices.out), the sender game costs about 5 bits less than ML-DSA-65 in L34, and 6 to 7 less than ML-DSA-87 in L35.

Write $\mathrm{key}$ and $\mathrm{snd}$ for the advantages in the two games, and $\delta$ for the failure rate with exact sampling. There are $n_A$ addresses and $n_C$ payments, with at most $n_1$ payments to one public key, which here means one address. The adversary can pick from $`n^{*}`$ possible addresses. That is the number of wallets times the most addresses per wallet, or just $n_A$ if the owners are fixed in advance. As in C.9, it makes $T_1$ queries while wallets run and $T$ in all, and a quantum adversary makes them in at most $D_q$ sequential rounds.

**Theorem D (DK2′, hence DK2).** Take set L34 or L35, with the hashes as random oracles, and let each wallet be marked as opened or unopened when it is created. The adversary chooses labels, owners and diversifiers adaptively. Put $`S=1.09\,n_An_1\,\mathrm{snd}`$. Leave out guesses and repeats of 247- and 256-bit values, the sampler's statistical distance, and terms that stay below $2^{-240}$ while the counts are at most $2^{64}$ and the queries at most $2^{128}$. Then against classical adversaries

```math
\varepsilon_{\mathrm{KEM}}\le\mathrm{key}+2S+(T_1+n_C)\,n^{*}\delta.
```

Against quantum adversaries, $2S$ becomes $S+2\sqrt{D_qS}$, the last term becomes $`\big(2\sqrt{D_qT_1}+\sqrt{n_H}\big)^2n^{*}\delta`$, where $n_H$ counts the payments, the slots tried and the honest queries, and $`(n^{*})^2\,2^{-441}`$ is added.

*Proof sketch.* The obstacle is the decryption oracle, which uses $s$. Make the derived keys uniform, and reject diversifiers that were never issued. Then answer a decryption query $c$ without $s$, as one does for the Fujisaki–Okamoto transform: look through the queries to the oracle that gives the sender's randomness, for a seed that encrypts to $c$. A ciphertext fixes its randomness, so this answer differs from the real one only if decoding fails, or if $c$ is valid under randomness that nobody has read.

The secret now occurs only in addresses. So the key game makes them all uniform, with one instance for all the unopened wallets. The sender game then makes the challenge ciphertexts uniform, with one hybrid for each. ∎

The full classical proof is Theorem 1 of [the page on diversified addresses](../delivery/lwe-diversified-addresses.md), and the quantum proof is Theorem QD of [the quantum analysis of delivery](../delivery/delivery-kem-quantum.md). The step through the key game is open for wallets that are opened adaptively. DK1 and DK3 also take the hashes as oracles. They are Theorem 2 of the first of these pages, and their quantum forms are in Section 2 of the second.

The classical reductions add one encryption for each oracle query and one lookup for each decryption query. The quantum ones take time $O(T(T+q_D))$ for $q_D$ decryption queries, and quantum memory for more than $T$ entries. Take the design's counts in Section 5 of the quantum analysis, where $q_D=2^{74}$ and $n_An_1\ge n_C=2^{40}$. The classical bound [then says nothing](../../code/systems/cell-design/side_figures.out) unless $`\mathrm{snd}<2^{-41}`$. At $T=D_q=2^{64}$ the quantum bound needs $`\mathrm{snd}<2^{-106}`$ at time about $2^{138}$. If one address may take $2^{40}$ payments, both conditions lose 40 more bits. The block sizes 624 and 860 stand for $2^{165}$ and $2^{228}$ quantum operations. If we model the advantage as time over that cost, as the main text does, it is $2^{-27}$ or $2^{-90}$, and the quantum bound says nothing at that budget.

#### The other two KEMs

**Wrapped ML-KEM-1024.** Our [wrapper](../wallets/scan-stateless-wallet.md) gives an account $g=8$ keys, and addresses under one key show that they share it. The wrapper has a re-encryption of its own, which binds the label, so the proof can answer decryption queries as above. DK2′ then follows from the pseudorandomness of ML-KEM's ciphertexts and shared keys against a passive attacker, and hence from its Module-LWE instance, with a loss proportional to $n_1$ times the number of keys. DK3 needs only collision resistance. The [classical](../delivery/cell-labeled-kem.md) and [quantum](../delivery/delivery-kem-quantum.md) proofs cover all three ML-KEM sets.

The cheaper test of A.3, which compares only the shared keys, adds a term for hash collisions. Theorem K of the classical proofs bounds it, and it moves the point at which their term for pairs of queries reaches 1 from $2^{124.5}$ to $2^{124}$ queries. Theorem QK of the quantum proofs gives it 84.5 quantum bits.

**Our eight-sample KEM.** [This variant](../delivery/lwe-diversified-addresses.md) reduces both games to ML-DSA-87's Module-LWE instance. When all counts reach $2^{64}$, its reductions lose factors of $2^{69}$ for keys and $2^{129}$ for senders. The proof is classical. It is open whether Theorem QD's steps for decryption and for adaptively chosen diversifiers carry over.

#### Decryption failures

A decryption failure matters twice. It depends on the secret, so it enters the bound on privacy. It can also strand a payment, or let a payer prove delivery of a payment that the payee rejects (events I7 and I8).

The rate $\delta$ is only an average over keys. So our bounds add it up over every combination of a key and a ciphertext that the attacker could have tried, and the more of the key the attacker controls, the more combinations there are. For our diversified KEM there are three cases.

- An outsider varies the sender's randomness, against $`n^{*}`$ addresses. This gives the last term of Theorem D.
- A holder of the detection key can also compute the public key of any diversifier. With $T$ queries it has up to $T^2/2$ pairs of an address and a sender's randomness, so the term is $T^2\delta/2$ per wallet.
- A member of a shared account who picks the KEM seed varies the secret as well, and the term is $T^3\delta/3$. This assumes that it publishes the public keys that its seed really gives.

The last two are from Theorem 2 of [the page on diversified addresses](../delivery/lwe-diversified-addresses.md). The cube is why a failure rate as small as $2^{-278}$ yields only 93 bits.

In the wrapper, a diversifier only selects one of $g$ fixed keys, so holding the detection key adds nothing to the bound. With $n_W$ wallets the classical term is $`(T_1+n_C)\,g\,n_W\,\delta`$, and for a member who picks the detection key it is $`g\,T^2\delta/2`$ (Theorems A and C of [the classical proofs](../delivery/cell-labeled-kem.md)). The quantum terms are about $4D_qT_1gn_W\delta$ and $8D_qT\sqrt{128\delta}$, and the second bounds only the rejection of a payment (Sections 3 and 5 of [the quantum proofs](../delivery/delivery-kem-quantum.md)).

The table gives $\log_2$ of the number of queries at which each of these terms in $\delta$ reaches 1, first classical and then [quantum](../../code/delivery/delivery-kem-quantum/bounds.py). These are limits of our union bounds, and not the costs of attacks. The first row is doubled, as in Theorem 5, and there the wrapper's classical term counts four times, since its proof already pays it twice. The other rows are not doubled. For L34 and L35, the first two rows have $`n^{*}=2^{70}`$ and $2^{128}$, and the calculation rounds [their rates](../../code/delivery/lwe-diversified-addresses/failure_gaussian.out) up to $2^{-278.6}$ and $2^{-204.3}$.

| The term in $\delta$ against | L34, with $\delta=2^{-278}$ | L35, with $\delta=2^{-204}$ | Our wrapper on ML-KEM-1024, with $\delta=2^{-174.8}$ |
|-|-|-|-|
| An outsider, with $2^{30}$ wallets and $2^{40}$ payments, as in C.11 | 207.6; 102.8 | 133.3; 65.6 | 139.8; 69.4 |
| An outsider, with all counts at $2^{64}$ | 150.6; 74.3 | 76.3; 37.1 | 107.8; 52.9 |
| The holder of one wallet's detection key | 139; 68.1 | 102; 49.5 | 171.8; 84.9 |
| A member who picks the wallet's secret | 93; 44 | 68; 32 | 86; 40 |

The terms in $\delta$ come on top of the hash terms, which can end a bound sooner. Collision resistance gives out at 128 classical and about 85 quantum bits. The wrapper's failure bound also has a term for pairs of queries, which ends it at 124.5 classical bits, or at 123.5 when it counts four times, as in Theorem 5. Both figures are for the full test of A.3, and the cheaper test takes at most half a bit from each.

The quantum figures 44 and 32 come from [a sketched bound](../delivery/delivery-kem-quantum.md), $`12D_qT\delta^{1/3}`$. The holder's term grows with the number of wallets whose keys it has. For L34 it gives 124 classical and 60.6 quantum bits at $2^{30}$ wallets. At $2^{64}$ wallets it gives 107 classical bits, or 70 for L35.

Our eight-sample KEM has $\delta=2^{-227}$, plus $2^{-128.2}$ per wallet. Our bound for it gives 114 classical bits against the holder of one detection key, or 82 over $2^{64}$ wallets, and 76 against a member who picks the seed. If the quantum proof carries over, one wallet's two figures would be near 55 and 36.

We compute our own KEMs' rates in floating point. The rates of L34 and L35 are also averages over the public rounding offsets, which are drawn once. So the offsets in use give a rate of at most $2^a\delta$ except with probability $2^{-a}$, for any $a$. The same holds for our eight-sample KEM. The other figures of this section take the average. At $a=40$, as for $\gamma$ in C.2, the four classical entries for L34 [fall to](../../code/systems/cell-design/side_figures.out) 167.6, 110.6, 119 and 80, and the quantum ones to 82.8, 54.3, 58.1 and 37. For L35 the first row falls to 93.3 and 45.6, and the second is vacuous. ML-KEM's rate is that of FIPS 203, which is a heuristic estimate ([Barbosa et al.](https://eprint.iacr.org/2025/1562)).

Another way to read the first row is at profile P1's budget of $2^{64}$ quantum queries. There the failure term is $2^{-77}$ for L34, $2^{-3}$ for L35 and $2^{-10}$ for the wrapper. The quantum bounds also have constant terms, which are present before any query is made. With all counts at $2^{64}$, and leaving out Module-LWE, these come to $2^{-57}$ for L34, $2^{-10}$ for L35, and $2^{-25}$ for the wrapper at $2^{128}$ trials. Theorem 5 doubles them, so that the first becomes $2^{-56}$.

#### Detection servers

The worst case for delegated scanning is one server that holds every account's detection key (B.8). It sees payments arrive, learns the diversifier of the address that each is for, and so links all of an account's addresses. It also recognizes filler, so transfers to oneself show. But the note key is a hash of the address key $pk$ as well as the sender's seed $\mu_s$, which the server can decrypt. So values and memos stay hidden for every address, in a set fixed in advance, whose $pk$ the server lacks and whose blind $bl$ is uniform and used only in $pk$ and in the nullifiers of notes paid to it, provided that payers are honest, meet the hypothesis of Lemma H and have $ovk$ or $fs$ hidden, that honest provers make and spend the notes, and that nobody discloses them (B.4). Every payer of an address knows its $pk$.

In the keyed-data mode this is Theorem KE of [the classical proofs](../delivery/cell-labeled-kem.md), and in the standard mode it is Theorem 5 with every detection key shown. Theorem KE's [quantum form](../delivery/delivery-kem-quantum.md), whose proof is sketched, gives 69.2 bits with an ideal compression function. Without one, the like term of Theorem 5 gives 50.5, as C.11 explains. Theorem KE also has a constant term of $2^{-28}$ when all counts are $2^{64}$.

### C.11 The bounds in bits

Here we put numbers on the theorems, for ideal hashes at profile P1. An entry is $\log_2$ of the total number of queries at which a bound reaches 1, rounded down. We count $2^{40}$ cells and $2^{30}$ seeds and keys. Quantum search parallelizes badly, so we also give figures for quantum attackers who are limited to $D_q$ sequential rounds.

#### The ledger

These figures take the hypotheses of Theorem 0 and of Theorem E in [the page on this design's bounds](cell-transfer-bounds.md), and they grant the recursion heuristic with no loss, $\delta_l=0$. Spend authority and burn (event I5) also take $\mathrm{OW}$, the signature heuristic and Assumption (firmware). A validator relies on all 13 levels of the tower. A *monitor* checks the wallet proofs itself, and under the conditions of Lemma R it relies only on level 0.

The standard mode raises a question of accounting. Some of its hash inputs are long, and hold up to 418 digests. We count such an input as one query, so a single query can aim at hundreds of digests, and the classical bound is weaker. Charging the input *by blocks* of 64 bytes avoids that, but asks more of the heuristic, since inputs with a common prefix can share work. The table uses that charge only in the column so named.

| Bound | Classical | Quantum | $D_q=2^{40}$ | $D_q=2^{62}$ | Classical, by blocks | Classical, keyed-data mode |
|-|-|-|-|-|-|-|
| Supply integrity | 122.3 | 62.8 | 82.3 | 63.6 | 125.9 | 126.3 |
| No double filing, under pruning | 122.3 | 62.8 | 85.6 | 63.7 | 125.9 | 126.3 |
| Spend authority | 122.3 | 62.8 | 85.5 | 63.6 | 125.8 | 126.2 |
| No burn | 122.3 | 62.7 | 82.3 | 63.5 | 125.8 | 126.2 |
| Supply integrity, for a monitor | 125.3 | 64.7 | 89.1 | 67.4 | 127.6 | 127.9 |
| Spend authority, for a monitor | 125.0 | 64.4 | 88.9 | 66.9 | 127.2 | 127.6 |

[The keyed-data figures](../../code/systems/cell-transfer-bounds/bits.py) follow that Theorem E, whose quantum form uses [our oracle lemmas](../quantum-proofs/quantum-oracle-kit.md) and [the quantum tower theorem](../quantum-proofs/tower-quantum-theorem.md). [The standard mode's figures](../../code/systems/cell-standard-blake3-mode/figures.py) follow the form of Theorem E on [the page on that mode](cell-standard-blake3-mode.md), with constants from the prototype's shapes. By blocks, supply integrity and burn get 84.8 bits at depth $2^{40}$, and in the keyed-data mode 84.9.

So through the tower our bounds fall short of profile P1's 128 and 64 bits. Classically, the limit is collisions among the proofs' 256-bit digests. Against quantum attackers it is the round error $\varepsilon=2^{-132}$. Each level contributes about $6T^2\varepsilon$ for a search for bad challenges, and 13 of these reach 1 at $T=2^{62.8}$. A round error of $2^{-135}$ would bring the bound on burn to 64.2 in the keyed-data mode. In that mode, the sharper constants of [the analysis of one proof layer](../quantum-proofs/one-layer-fold-quantum.md) add 0.7 to 0.8 to the 62.8.

Read at success 1/2, the weakest row gives 121.8 classical and 62.2 quantum bits. The keyed-data mode then gives 125.7 classical bits for supply integrity and 125.6 for spend authority, and 62.3 quantum bits.

**The class of attackers.** To pass from one level to the next, a reduction has to simulate a quantum oracle and read off what was asked. So the figures are for the attackers of the quantum tower theorem, who come equipped with such recording oracles. The counterpart that the recursion heuristic supplies must keep the attacker's budgets of queries and of depth, which is more than C.5 asks. Such a bound covers attackers measured only by their number of gates, but it takes the heuristic for the larger class. With the heuristic granted only for plain gates or quantum RAM, the reductions give nothing through 13 levels.

**The length of the chain.** The bounds count honest work and the work allowed for extraction, which for supply integrity and burn can cover every cell. This work leaves constant terms in the quantum bounds, of $2^{-46}$ for those two and $2^{-56}$ for the other events, and in the classical ones, of $2^{-50}$ and $2^{-60}$. It also makes the number of cells matter. At 50,000 cells per second, a chain passes $2^{40}$ cells in 255 days. At $2^{48}$ cells and depth $2^{40}$, the bound on burn falls from 82.3 bits to 66.7, or to 74.1 by blocks. Scanning is honest work too, which the table leaves out. In the keyed-data mode, $2^{30}$ wallets that each scan every cell bring the figures at that depth to 77, and in the standard mode to [68.9](../../code/systems/cell-standard-blake3-mode/figures.out), or 76.2 by blocks. Mining is not charged, since the challenger does it, up to $2^{83}$ calls. Charged as honest work, it would bring the keyed-data figures at that depth, without scanning, to [79.5](../../code/systems/cell-transfer-bounds/readings.py).

**Other terms.** The next table gives three terms on their own, in the keyed-data mode. The first takes the compression function as ideal. The third is [computed](../../code/recursion/cell-leaf-extraction/bounds.py) from Theorem T1′ of [the page on extraction](../recursion/cell-leaf-extraction.md), and is used only by statement V2 of C.8.

| Term | Classical | Quantum | $D_q=2^{40}$ | $D_q=2^{62}$ |
|-|-|-|-|-|
| Collisions, given witnesses | 128.4 | 84.8 | 106.2 | 95.2 |
| The device and its signature (C.10) | 128.4 | 65.4 | 90.9 | 68.9 |
| Simulation extraction from a wallet proof | 128.4 | 64.9 | 89.9 | 67.9 |

With ML-DSA-87, our sketch replaces the second of these by the signature term of C.10. Apart from that term, a validator's bound on spend authority then has the figures of double filing, and burn has those of supply integrity.

#### Privacy

The terms of Theorem 5 are of two kinds. Some face all $T$ queries, including those made on a recorded chain many years later. Others face only the $T_1$ queries made while wallets run. The figures are for the keyed-data mode. Except where the list below says otherwise, they come from [a sketched calculation](../../code/zero-knowledge/cell-privacy-theorem/bits.py) with an ideal compression function and ideal proofs (Section 7 of [the privacy theorem](../zero-knowledge/cell-privacy-theorem.md)).

| Term | Classical | Quantum | $D_q=2^{40}$ | $D_q=2^{62}$ |
|-|-|-|-|-|
| Guessing hidden keys, with all $T$ queries | 211.4 | 103.1 | 166.2 | 144.2 |
| Collisions, while wallets run | 127.5 | 84.1 | | |
| Forged spends, while wallets run, read at 1/2 | 125.5 | 62.3 | | |
| Enrollment, while wallets run | 123.0 | 60.0 | | |
| Contents under a hidden $pk$ | | 50.5 to 69.2 | 118 to 127 | |
| Guessing the salt, for an observer of the chain alone | 127.0 | 62.0 | 82 | |

- **Guessing keys.** The KEM has hash terms of this kind too, which alone give 111.0 quantum bits for L34 or L35 and 103.3 for our wrapper on ML-KEM-1024. Adding them lowers the row by at most 0.9 bit, or by 1.8 at either bounded depth. In the standard mode, Lemma C's distance, doubled by Theorem 5, adds a constant term of $2^{-107.5}$, or $2^{-87.5}$ for the one fixed $\gamma$.
- **Collisions.** The wrapper adds its term for pairs of queries, which gives 123.5 classical bits with the full test of A.3. The KEMs' failure terms are in C.10.
- **Forged spends.** This is the bound on spend authority together with five collision terms. In the standard mode its classical figure is [121.8](../../code/systems/cell-standard-blake3-mode/figures.out).
- **Enrollment.** This term arises when a shared account's 16-byte index is shown. The row is for one shared account per seed. With 64 it gives 117.0 and 57.0, and at worst 97 and 47. A 32-byte index would give 211 and 104.
- **A hidden address key.** This is the term $`\varepsilon_{\mathrm{circ}}`$, which also arises where an own output's key is disclosed. Its quantum form has a PRF advantage under a square root. With a random function's advantage in that place, our bound gives 50.5 bits. With an ideal compression function, a sharper form gives 69.2, and at depth $2^{40}$ it gives 127, or 118 for the queries made while wallets run. [A sketched proof in that model](../delivery/delivery-kem-quantum.md) has no such term at all. In the standard mode, Lemma C removes the PRF from the classical form.
- **The salt.** This row belongs to the corollary in C.9, and its 82 takes $T_1=T$. For one-cell transactions its first two figures are tight to 2 bits, since an attacker can search for the 16-byte salt. The row is for one cut version of a transaction at each anchor, and each doubling of that number costs those figures one classical bit and half a quantum bit. A 32-byte salt would raise this row to the level of the table's first, for 16 more bytes and one more hash call.

#### What the figures leave out

A count of oracle queries does not measure the Module-LWE advantages or the forgery advantage against ML-DSA-87, so these remain parameters of the bounds. The block sizes in C.10 estimate the cost of lattice reduction, and do not bound an advantage. Because of its square root, the quantum bound for the KEM becomes vacuous once $D_qS$ nears 1/4. C.10 works out what that asks of the sender game.

We take cSHAKE calls of several blocks, and the header hash, as random oracles. The bounds are for oracles and not for an ideal cipher, and they do not cover attackers with quantum advice.

#### Higher profiles

By analogy with the keyed-data mode's bounds, [the page on this design's bounds](cell-transfer-bounds.md) sketches widths at which a validator's bound on burn passes 128 quantum bits. Widths are in bits.

| This design's set for | Round error | Field | Proofs' digests | Other digests | Signature: round error, digests, keys | Seed |
|-|-|-|-|-|-|-|
| PD, [for depth](../quantum-proofs/depth-bounded-quantum-soundness.md) $D_q=2^{62}$ | $2^{-199}$ | 256 | 360 | 328 | $2^{-195}$, 352, 256 | 256 |
| P2 | $2^{-264}$ | 320 | 400 | 392 | $2^{-262}$, 392, 304 | 296 |

With P2's usual 384-bit digests the bound gives 126.0. Lemma W of [the signature's page](../signing/preimage-proof-signature.md) covers the wider signatures. But [the wide prover](../short-proofs/wide-aggregation-level.md) stops near a round error of $2^{-145}$, and none of the KEM bounds of C.10 reaches profile P2.

Nor can a chain move up later just by changing its prover. Notes have 32-byte digests from genesis on, which hold the bound on collisions at 84 to 85 quantum bits, or 95 at depth $2^{62}$. Likewise a 32-byte key digest gives 109.4 quantum bits, and the seed gives 112, where the term $4T^2\,2^{30-256}$ of Lemma V reaches 1.

### C.12 What Lean checks

Lean checks models of the ledger and the wallet, a checker for the circuits, and parts of the proof system. These pieces are not joined into one theorem. None of them covers extraction through recursion, computational privacy, quantum attacks on the ledger, or the security of any concrete hash or lattice.

**The ledger.** [Two symbolic models](../../lean/wallets/scan-stateless-wallet/README.md) treat hashes as free constructors, so that there are no collisions and no probabilities. They use the keyed-data mode's formula for nullifiers, and they state the rules in forms of their own, which are not matched to Appendices A and B clause by clause.

The first, `ShieldedLedgerModel`, proves Lemma T (`tiling`, `PlanLemmaRuns.plan`), parts of Lemma N (`lam_inj`, `leaf_nf_distinct`), Theorem 1 (`ShieldedLedgerModel.solvency`, `ShieldedLedgerModel.total_supply`) and Theorem 4 for the roots that a valid anchor names, apart from the bound on a path's length (`ShieldedLedgerModel.no_double_filing`, `ShieldedLedgerModel.evidence`). It excludes events I1 to I3, I5 and the first clause of I6 (`opened_le_pool`, `txid_once`, `ShieldedLedgerModel.cover`, `stays_unspent'`, `ShieldedLedgerModel.no_burn`, `ShieldedLedgerModel.block_cases`). It also covers the quorum step of payer and address proofs (`payer_sound`, `addr_sound`), completeness (`Live.complete`), 64-bit arithmetic (`cells_iff_word`) and the composition with pruning (`ShieldedLedgerModel.refine`).

Unforgeability and the existence of transparent inputs are hypotheses, paths in the note tree hold by definition, and most theorems hold within one branch. The model lets a coinbase take up to half of its block's burn, which rule C1 forbids; under pruning that amount is a parameter, which at 0 leaves the coinbase nothing. The model leaves out stamps and extraction, all caps on bytes and counts, the rules on transparent items, the bounds on the price, the mempool and reorganizations.

**The wallet.** The second model, `WalletSymbolic`, is independent of the first. Its KEM is ideal, and can have either one key per address, like the diversified KEM, or shared keys, like the wrapper. It proves Lemma ML for a single-account host whose undo data are full scan states, with the log kept by the game and named by the adversary (`Glue.wallet_refine_shape`), a version without scan ranges for advice that the adversary computes (`Glue.wallet_memoryless`), and the scan's part of I6 to I8 (`complete`, `spent_exact`, `marks_exact`, `credit_unique`, `credited_nf_distinct`, `disclosure_unique`). For single accounts, one per seed, and each set of revealed keys apart from the compact viewing key, it says exactly which other keys follow (`keys_exact`), and whether the value of one recorded payment or one own output does (`pay_exact`, `own_exact`). For the same accounts it gives conditions under which a nullifier is derivable or hidden (`own_exact`, `nf_exact`).

The wallet model also shows that two runs with equal leakage, whose coins and hidden keys stay secret, are *statically equivalent*, meaning that no equality test on what an observer can derive tells them apart (`equal_leakage`, `unlinkable`). In those two theorems the observer is weaker than a real one: it cannot add two masked fields or recover a pad from a masked value and its plaintext, and fees, anchors, proofs, lengths, refusals and timing are outside what it sees. In `unlinkable` the compared addresses have diversifiers derived from the account's key, and the observer gets no KEM key of those accounts and no mint to them, and opens no payment to them with an outgoing key.

These parts are not composed, and the model leaves out Lemma U, proofs, signatures, joint builds, the retry rules, an adaptive decryption oracle and forged caches. It covers single queries on credit, for accounts with hidden keys and outputs that copy no challenge (`credit_in`, `credit_own`). The device has no model, so event I4 with its screens, and the device's part of I7 and I8, are proved only on paper.

**The circuits.** A forgotten constraint would let a prover cheat while every honest proof still passed. So [a checker](../../lean/systems/cell-design/README.md) reads a circuit's constraint matrices and looks up each constraint that the relation needs. Lean proves that if the checker accepts, then every satisfying assignment meets the relation, with the real BLAKE3 compression. The constraints of a hash call enter as Lean's copy of them, which is compared with the prototype's. In both modes this covers the cell, whose relation lists one signature algorithm, includes the trapdoor branch and takes the constraints of the signature check as given (`cell_sound`), clearing (`clearing_sound`), trie updates (`unode_sound`) and merges (`merge_sound`). A step of an update fixes its new root only if no zero precedes a key in the opened leaf, and only short of a collision with an all-empty node. In the standard mode it also covers the hashing in the cell's signature checks (`ap_hash`, `cell_hash_sound`).

In both modes the checkers [accept the prototype's circuits](../../code/systems/cell-design/circuit-checks/) of these kinds. Of 268 circuits that we built with one check deleted they refuse all but three, whose deletions lie in the signature's algebra, which the checker of its hashing does not read. In the standard mode, honest assignments for the cell and for one slot of a merge with clearing [meet the hypotheses](../../code/systems/cell-design/circuit-checks/assignments.out) of the theorems on cells and on clearing, and no assignment is tested against `merge_sound` or `unode_sound`. These are compiled runs, so they trust the compiler and the program that exports the matrices.

Part of this is also done in the kernel. In the standard mode, [the kernel runs the checkers](../../lean/systems/sealed-cell-design/README.md#checks-run-in-the-kernel) on stored constraints of the cells, of the signature check's hashing and of one slot with clearing (`cell_built`, `clearing_built`), and in the keyed-data mode [on those of the cells and of clearing](../../lean/systems/cell-design/keyed-data/README.md). A compiled test shows that the stored constraints are among the exported ones and that each copy of the signature check in a cell has all its constraints. The checker for programs inside `merge_sound` accepts a toy circuit that has a satisfying assignment, for one sumcheck round with a BLAKE3 challenge (`round_instance`). The formal cell relation has one field for each rule of A.7, and Lean gives it witnesses on real digests, for a transaction whose quorum crosses a link and any verifier that accepts its signatures (`Honest.accept`, `Honest.run`).

There are several gaps. We compare the relation's fields with the text only by reading; no theorem says that every witness extends to a satisfying assignment. For a merge, the theorem gives the levels, the children's statements, clearing, and a root over some of the children's leaves. It also gives that a program for the verifiers and the accumulator accepts, and no theorem says that this program is the verifier of A.8. The algebra in the signature check is only tested at random points. The check of ML-DSA-87 and the rules outside the circuit are not covered.

**From assignments to the ledger.** In the standard mode, corollaries in that folder and [in another](../../lean/sets/static-nullifier-exclusion/README.md) start from the witnesses that these theorems give, on real digests. They hold up to a collision under one key or a preimage of zero, such as the simulation trapdoor. Within one branch they give Lemma N(a) (`nf_lam`, `lam_fix`), tiling (`Cell.Run.tile`), solvency (`supply_cr`), and Theorem 1's equality with Lemma N(b) (`exact_cr`).

The result `exact_cr` extends to branches that preserve the cell's rules, the hash keys and the words $\gamma_i$ of the commitments, for a validator that keeps every nullifier (`upgrades`). Under pruning, with witnesses given for the facts about the tries, nothing is filed twice and an unfiled nonzero value has a path under every root held for its shard, across such branches if they also preserve the rules of pruning and the number of shard digits (`paths_upgrades`). The same holds for a validator that reads these facts from stamps, with the steps of the recursion as hypotheses (`built_upgrades`).

The theorems `nf_lam`, `lam_fix` and `Cell.Run.tile` are for one signature algorithm. The results on chains also allow a circuit that lists several, whose soundness becomes a hypothesis that no checker covers, with idle signature checks read as fillers of their actions' algorithms. On one branch of that kind, a nullifier still fixes the leaf and the policy's algorithm, threshold and key root, and an accepted transaction is tiled (`supply_cr`, `auth_cr`, `PerCellCircuits.Run.tile`). The sighash is a free value here, so spend authority is not covered, and no theorem leads from assignments to the symbolic model.

**The proof system.** For the base prover, Lean shows that the constraints of one hash call compute BLAKE3 (`Block.hash_sound`). It proves the proximity bound, given a certificate (`CorrAgreeCount.bad_count`), and two halves of soundness for a classical oracle, without the extractor that joins them (`shape_sound_zk`, for a shape with certificates, and `compile_bound_classical`). Another checker, also run as compiled code, shows that the constraints of the base prover's merge circuits run a given program. Lean proves it sound (`RowChecker.check_sound`), but does not show that the program is the verifier. Section I of [the page on the base prover](../short-proofs/blake3-leaf-proof.md) lists what remains on paper. Its shapes meet the condition on shapes in `shape_sound_zk`. Hiding on good challenges is proved for the same interactive protocol, in the notation of [the page on unlinkable re-proofs](../zero-knowledge/unlinkable-reproofs.md) (`protocol_hides`, in its Section 9). The cell design's shapes are instances of neither theorem. The step from such hiding to witness indistinguishability, Theorem C.1 of that page, is proved in statistical distance, for one proof and for requests from a deterministic classical adversary (`CompileCore.compilation_theorem`, `compilation_adaptive`).

The cell design uses the [pinned](../recursion/pinned-folding-level.md) and [wide](../short-proofs/wide-aggregation-level.md) provers, whose proofs are on paper (A.8). Lean has a hand-written model of the wide prover's hash call, which computes both halves of the output (`wide_sound`, `wide_high`). The round errors and certificates of A.8 come from a script in exact arithmetic, whose test of a certificate is Lean's predicate `CorrAgreeCount.Cert`.

**The code.** For the rest we have tests (Appendix G). [A static check](../../code/shared/cell-prototype/wirecheck) of the merge circuits' wiring finds no error, though over a pinned child it leaves one inverse, and three hint words per opening of the last level, to the written proof. The verifier is tested on corrupted proofs. [A second verifier](../../code/systems/sealed-cell-design/proof-system/README.md) agrees with it on the circuits of the sealed-cell design, which have shapes of their own.

A wallet proof's masks hide 64 columns, of which a proof opens about 40. So they must never meet a second set of challenges, as they would if a fault changed a nonce while the seed repeated. Seven such proofs, or four for an observer who also has the masked vector that our hiding theorems grant it, [tell two witnesses apart](../../code/recursion/cell-leaf-extraction/runs/nonces.out) (Section 4 of [the page on extraction](../recursion/cell-leaf-extraction.md)). Our prover's code also indexes tables by secret bytes, and erases nothing.

### C.13 What each property rests on

This is the main text's table of assumptions again, in the exact terms of C.2.

| Property | Rests on |
|-|-|
| Supply integrity, given witnesses | $\mathrm{CR}$, also for the roots of the note tree and the tries; $`\mathrm{CR}_3`$, apart from the header hash; $\mathrm{TD}$ |
| Supply integrity and spend authority, from wallet proofs | Also $\mathrm{FC}$; shapes with round error $2^{-132}$ (C.4, A.8); the recursion heuristic at level 0 |
| The same, from aggregates | The rows above, read for merge proofs; the recursion heuristic above level 0; $\mathrm{FOLD}$ |
| Spend authority and no burn | The rows above; $\mathrm{OW}$ above 128 bits and the signature heuristic, or else ML-DSA-87; $H_2$ and the transparent-key call as random oracles, for keys derived from one seed; firmware without faults, and Assumption (firmware) (C.10); Assumption (transparent layer) of A.6 |
| Funds are found | Spend authority; collision resistance; DK1 and DK3; Assumption (one function) of A.3; the same table of B.2 on devices and wallets, with no two KEM ids under one byte on a network (B.5); wallets that scan whole bodies themselves, with no late birthday (B.8); one archive |
| Hiding which note is spent, and the change, against all $T$ queries | $\mathrm{PRF}$; Lemma C; $`p_{\mathrm{max}}`$; $\mathrm{TD}'$; the native oracles; witness indistinguishability; the prover's randomness; honest hosts; branching, data flow and the clause on the seed; for change at output 1, also DK2′ |
| Privacy while wallets run | Also spend authority, and hosts that validate |
| Hiding the contents of payments | The two rows above, and the KEM. Against a detection server, $`p_{\mathrm{max}}`$ and the secrecy of the address key, which its payers know (C.10) |
| Hiding who is paid | The same two rows; the KEM, so both Module-LWE games |
| Liveness | An archive and an aggregator; under pruning, one holder per shard and unpaid provers of updates |

The row on which note is spent reads Theorem 5 with every detection key shown, as if all wallets used one detection server, and within the limits of C.9. Step 5 of the proof then does not use DK2′.

Each service in the last row fails in its own way. Without an archive, recovery from the seed stalls. Without an aggregator, a block carries two cells. Under pruning, the cells of a shard that has lost its holders stall, and all cells do if no holder is left, while blocks go on.

## Appendix D. The design against the goals

This appendix holds the design against [our goals](../../goals.md). It takes first those that we read in Tachyon, and then those that we added for wallets. In outline, the design keeps the safety of funds and frees wallets from most of their state. It gives up signing and proving in either order, finding payments without a scan, lasting anchors and unlinkable retries.

Each entry describes the rules, with the preimage-proof signature and our diversified KEM, under the assumptions of Appendix C. These include the recursion heuristic, and "holds" is meant in that sense. Pruning is off unless an entry mentions it. As before, $m$ is a transaction's number of cells, and a policy asks for $t$ of $n$ keys.

### The goals that we read in Tachyon

| Funds and consensus | In the cell design |
|-|-|
| [No value is created](../../goals.md#r1) | Values are summed as integers along the links, and the pool's balance is public (rule C5). |
| [No double spend](../../goals.md#r2) | A note's one static nullifier is checked against the full set. The pruned form is off on the first branch. |
| [A spend needs ownership and approval](../../goals.md#r3) | Every input needs both, dummies included. The signature takes one more heuristic step. |
| [No faerie gold](../../goals.md#r11) | Consensus excludes it: a payee is never credited with two notes that share a nullifier. |
| [Notes stay bound to their owners](../../goals.md#r21) | They are bound by hashes. |
| [A stable transaction id, and a memo that cannot be altered](../../goals.md#r9) | The anchor, the salt and the links lie outside the txid. The wtxid names only one version, and a prover can change it by drawing a new salt. |
| [The core is separate from payments](../../goals.md#r22) | Consensus does not read the contents of a payment. But each branch fixes one format and one KEM, and so does the device. |
| [Block rules, identifiers, fees and the pool's balance](../../goals.md#r36) | These are in A.6 and A.9. The values of mints show. The price's constants are open, and joining from a snapshot is not specified. |
| [No trusted setup, and 128 bits](../../goals.md#r10) | There is no setup. Our bounds on supply integrity and spend authority give about 122 classical and 62.8 quantum bits (C.11). Our bound on delivery gives 93 classical bits against a member who picks the KEM seed (C.10). The relay attack on our enrollment costs $2^{64}$ hashes, or $2^{43}$ quantum queries (B.2). |

| Signing and proving | In the cell design |
|-|-|
| [Proving can be hired out without spend authority](../../goals.md#r4) | A prover gains no authority, and cannot release a transaction by itself before the host does. It then holds the signatures until the deadline, so it can pick the most expensive anchor under the cap, and hold off a cancel. |
| [A small device that never proves](../../goals.md#r5) | The device keeps only its seed, but it proves one hash preimage. Signing takes about 70 million cycles and 20 kB of RAM on an emulated Cortex-M4, and we estimate 1.6 million more per payee, and over 5 billion per session for the KEM's self-test (B.10). Its reply has 16 kB. |
| [Signing and proving in either order](../../goals.md#r6) | Signing comes first, and covers outputs and dummies too. A second proof for the signatures (Appendix F) would still follow the approval. |
| [Proving again without signing again](../../goals.md#r7) | This lasts 48 blocks by default and 1,152 at most. It ends at an upgrade, or if the block that Build read leaves the chain (B.7). |
| [The fee can change after signing](../../goals.md#r8) | The fee follows a public price under a hidden cap, and the payer does not choose it. Padding and older anchors act as bids. For the price's behavior under load we have only a simulation (A.9). |
| [Threshold custody](../../goals.md#r12) | Any $t\le n\le 15$ is allowed, with one session per signer. A transaction needs $m\ge t/2$, so $t>4$ needs an aggregator. |
| [Phones can prove](../../goals.md#r29) | A cell takes 0.07 s and 51 MB on a server's core with AVX-512. Related provers take [two to three times as long](arm-wallet-runs.md) on an Arm server's core. |

| Privacy | In the cell design |
|-|-|
| [Ledger indistinguishability](../../goals.md#r13) | This is Theorem 5, for keys revealed from the start, public transparent keys and hosts that validate. Its quantum form is proved for the keyed-data mode only (C.2), and C.9 gives its other limits. How much the log's choice of a plan shows is open. |
| [Spends and outputs look alike](../../goals.md#r14) | The split between them is hidden, and so is the memo. But output 0 is known to be the builder's, more payees raise $m$, and padding or the choice of anchor shows a bid. |
| [Unrevealed nullifiers look random](../../goals.md#r16) | They do until they are shown. After that, as with any static nullifier, a dropped version links to its retry forever, and a miner can refuse a nullifier that it has seen. |
| [A note's age stays hidden](../../goals.md#r17) | Once the wallet has read every block, notes of all ages cost the same to spend, and Theorem 5 hides the age. |
| [Released proofs are unlinkable](../../goals.md#r18) | A wallet proof is hiding, and is made from no other proofs. Aggregates are not hiding, and under pruning the nullifiers of cut cells show. |
| [Privacy holds retroactively](../../goals.md#r19) | Against an attacker who goes on working afterward, the privacy of spends and change rests on the hash terms of Theorem 5. That of contents, of payees and of change at output 1 rests also on the KEM (C.13). |

| Delivery | In the cell design |
|-|-|
| [Finding payments without trial decryption](../../goals.md#r28) | Every wallet scans, or gives its detection key to a server. A scan reads 19 GB per day at 100 transactions per second, and 9.7 TB at 50,000. At the first rate, we compute 10 to 18 minutes of one core per day. |
| [Fresh addresses and tags](../../goals.md#r20) | Addresses are reusable and unlinkable, and notes carry no tags. |
| [Viewing and disclosure](../../goals.md#r37) | There are full, incoming and outgoing viewing keys, and a detection key. A proof of delivery needs the payee's address, and a host can deny its user a payer proof. |
| [No raw secret out of band](../../goals.md#r38) | This holds for payments. A shared account's viewing data, and a detection key, do travel. |

| Pruning and sync | In the cell design |
|-|-|
| [Validators can prune nullifiers](../../goals.md#r30) | Not on the first branch. Under pruning, someone unpaid proves updates and serves an index, whose keys grow by 0.18 TB per year at 100 transactions per second and by 88 TB at 50,000. A new validator needs an archive. |
| [Sync is blind and keyless](../../goals.md#r15) | There is no service for nullifiers. The optional detection server does hold a key. |
| [Sync can be outsourced and split](../../goals.md#r23) | There are no absence proofs to keep up to date, but every wallet reads every block. Outsourcing the scan gives away a key, and cannot be split among servers. |
| [Anyone can build evidence, in flight](../../goals.md#r24) | Under pruning, trie updates depend on no note and are open to anyone. They come at least 128 blocks late, and at 100 transactions per second the average is about 400, even with no backlog. Nothing pays for them. |
| [A quick spend needs no service](../../goals.md#r25) | An output waits 11–18 blocks, and a version lives 47–54. No spend comes before the wallet has read every block, and under pruning every spend needs an index holder. |
| [A window of two epochs, and a canonical anchor](../../goals.md#r31) | The window is the whole set on the first branch. Under pruning it is about 600 blocks, if updates arrive. Anchors live only 64 blocks. |

| Aggregation and scale | In the cell design |
|-|-|
| [Anyone can lift, merge, unmerge and re-host proofs](../../goals.md#r26) | There is no lift. Merging has ten levels, and a relayed aggregate has one anchor. Unmerging is a visible cut of 32–44 bytes, and a cut block proof cannot be merged again. The relay rule passes almost no aggregate that fits a block. Censorship is open, and so is a bound on the cuts that a miner must make (A.10). |
| [Stripping a proof is free](../../goals.md#r27) | It takes no input and writes nothing. |
| [One proof covers thousands of actions](../../goals.md#r34) | If the miner merges, a block holds up to 16,376 cells on the first branch. Otherwise it holds up to two proofs made by others, each for a cell or an aggregate, within 131 kB. Our timed blocks have 512 cells. |
| [No block-wide accumulator](../../goals.md#r33) | Validators hash every note. We compute that all their work takes 0.15 core-seconds per block at 100 transactions per second, and 73 at 50,000. |
| [Little data on chain](../../goals.md#r35) | A body is 1.7–2.9 times [our count](../../code/shared/tachyon-sizes/tachyon_sizes.out) for a Tachyon payment with two new notes, by its use of a memo, or 1.5–2.3 times with three. In a small block our proof is 3.4 times Tachyon's, or 7 times if the block has two. We estimate that a short block proof (Appendix E) would be a little shorter than Tachyon's. |
| [Scale](../../goals.md#r32) | Under pruning, the cost of showing absence is logarithmic in the history. At 50,000 transactions per second, bodies take 112.5 MB per second, the price's constants are hard to choose (A.9), and none of our light wallets keeps its reads private. |

### Our goals for wallets

We added nine broad goals for wallets that can lose their state, and 33 finer properties. The table puts each property under the goal that it serves. Two conditions recur.

- (a) This needs our diversified KEM's privacy at our parameters, and a privacy proof that takes revealed keys as revealed from the start.
- (b) This holds only for a wallet that downloads every KEM ciphertext, as part of whole bodies or of the stream that omits memos and sent records (B.8).

| Goal or property | In the cell design |
|-|-|
| **[Wallet, host and device are stateless](../../goals.md#r39)** | Given an archive, a wallet that reads whole bodies keeps only a cache, apart from its log. |
| [All keys come from the seed and never evolve](../../goals.md#z1) | Holds. A shared account also needs its descriptor, or else all $n$ seeds and their banners. Rebuilding it from those is safe only if users follow duty U4 (B.10). |
| [Receiving depends only on keys and the ledger](../../goals.md#z18) | Holds, given an unpaid archive and bit-exact KEM implementations. Against a fellow member, our bound gives 93 classical bits (C.10). |
| [Building needs no memory, and clones need no coordination](../../goals.md#z26) | Retries lean on the log. Without it a copy can pay twice for 112 blocks, or for a day if a long deadline was asked, and a restored host must assume a day. A scan that starts too late can also lead to paying twice. Paying one payee again within a day needs the user's waiver. Skipping inputs that a seen version uses can raise $m$, and the rules' delays leak. |
| **[Static keys, with viewing and issuing below the spending key](../../goals.md#r40)** | Holds for single accounts, with the conditions on spending given below. |
| [A one-way chain of static keys](../../goals.md#z2) | The compact viewing key has 96 bytes. Building needs the descriptor, which grows with $n$ and shows $t$ and the members. |
| [A watch-only host issues addresses, and the device verifies any of them](../../goals.md#z5) | Holds, given bit-exact KEM implementations. |
| [The incoming viewing key sees only receipts](../../goals.md#z6) | Holds (b). |
| [The full viewing key sees every spend](../../goals.md#z7) | Holds. |
| [A note that decrypts is spendable](../../goals.md#z15) | The note must be worth more than the price, and the wallet must have read every block. With $m>2$ it needs an aggregator or a miner who merges, and under pruning an unpaid index holder. |
| **[Reusable, unlimited, unlinkable addresses](../../goals.md#r41)** | Our diversified KEM gives these, with one trial decryption per account. |
| [Unlimited unlinkable addresses, found in one scan](../../goals.md#z4) | Holds (a, b). |
| [Stateless payment to a short static address](../../goals.md#z19) | An address has 1,507 bytes, too many to fit in a memo. It lapses at a change of KEM or of account version. |
| [Reusing an address is harmless](../../goals.md#z20) | Holds (a, b). |
| [The payer is anonymous to the payee](../../goals.md#z21) | Holds (a) for a transaction with one range, except that the wallet refuses or delays a repeat payment within a day. |
| **[Consensus makes notes unique, and nobody can burn or block them](../../goals.md#r42)** | Nobody else can burn a note, but several parties can delay its spend. |
| [One nullifier per note is the only conflict](../../goals.md#z11) | Holds. Losing the anchor voids a version, but not its approval. |
| [Consensus prevents faerie gold](../../goals.md#z12) | Holds. |
| [Unique values come from consensus data](../../goals.md#z13) | Holds. |
| [No burn and no roadblock](../../goals.md#z14) | Unless miners merge, an aggregator can censor with no hash power (A.10). A co-payer, co-signer or prover can tie up inputs until the deadline. Under pruning, a spend can be stalled by index holders, or by grinding that deepens the tries. |
| **[Accepting a payment, or reacting to it, tells an attacker nothing](../../goals.md#r43)** | This needs the KEM's privacy game and constant-work code. |
| [The payee recomputes the note, and crediting reveals nothing](../../goals.md#z16) | Holds (a, b). |
| [No visible reaction to decryption](../../goals.md#z25) | Holds (b), given constant-work trials. |
| **[Reads stay safe after a restore or a clone](../../goals.md#r44)** | Holds on the first branch, by a full scan, and is not settled under pruning. Fetching a memo after a hit leaks. |
| [Reads are independent of secrets](../../goals.md#z24) | The same (b). There is no light form at scale. |
| **[Transactions have one shape](../../goals.md#r45)** | Payees, quorums, accounts, co-payers and retries all raise $m$. The anchor, padding and the shape of an aggregate show. |
| [The form of custody is invisible](../../goals.md#z10) | A threshold forces $m\ge t/2$. There are at most 15 keys, and signers have at most a day. A retry can show the mempool that a payment uses several accounts. |
| [Witnesses are caches, and anchors last](../../goals.md#z17) | Anchors last 64 blocks. An output waits 11–18 blocks, and until the wallet has read every block. There is one change note, and no flow for pre-signed transactions. |
| [Uniform actions, with one anonymity set](../../goals.md#z27) | Output 0 is known to be the builder's, and a payee sees how its payment is split. The shape of an aggregate shows the routes by which its cells came. |
| [Defaults depend only on public data](../../goals.md#z31) | An older anchor can save up to about 1/9 of the fee on relay, or 3/7 through a miner (A.9). Transparent padding is a bid. |
| **[Outgoing recovery, and disclosure of one output](../../goals.md#r46)** | A sent record holds a 48-byte name in place of the address, and only a wallet that reads whole bodies sees it. |
| [Outgoing recovery is optional and invisible](../../goals.md#z22) | Paying the payee again needs the address again. |
| [Disclosure from the seed and the chain](../../goals.md#z23) | A proof of delivery needs the address, and a malicious host can deny a later payer proof. |
| **[Joint payments and re-signing need one session's memory](../../goals.md#r47)** | The log is written before each approval, and a refusal in a joint session locks its inputs until a retry names them. Running a session again shows the mempool how its cells were divided, and a payee's cell shows that a payment is joint. Lemma Y does not cover two joint sessions relayed into one. |
| [Spend authority survives many versions, and replays](../../goals.md#z9) | Holds. |
| [One approval has one effect, and the txid is stable](../../goals.md#z28) | A prover picks the anchor, and with it the fee up to the cap, which changes the value of output 0. The property does not extend to mints. |
| [Balance without remembered randomness](../../goals.md#z29) | Holds. |
| [Expiry gives certainty](../../goals.md#z30) | It comes after 112 blocks for a signer with its log. For others, and after a restore, it takes a day, provided that the user checks the deadline at every approval. A cancel loses to a new version, and under pruning the nullifiers of cut cells show. |
| **Other properties** | |
| [An address fixes one spending key and one nullifier key](../../goals.md#z3) | Holds. |
| [Proving and signing are separate, in either order](../../goals.md#z8) | Signing comes first, as above. One approval covers one shared account or up to four single ones. |
| [Value leaves only by public routes, and issuance is public](../../goals.md#z32) | The values of mints are public, and their payees are not. A block has at most 16. |
| [One validity predicate, which ignores ciphertexts](../../goals.md#z33) | The price's constants are open. |

With wrapped ML-KEM-1024, an account's addresses fall into the eight linkable classes of our wrapper's keys. Unlimited unlinkable addresses are then lost, which weakens both goals on addresses.

### The design's own aims

The design has four further aims. A prover cannot void a transaction by spending its dummies. A signing delay of up to a day is invisible on chain. Replayed randomness links nothing in cells, outside joint sessions and enrollment. And fees do not fingerprint a wallet.

We do not claim the third for transparent items. The second and the fourth do not hold when a builder with transparent keys from another seed sets an expiry height (B.7), when a tip goes through a transparent output, and after a spike in the price. Sending a whole balance to transparent outputs shows the cap and the signing delay, and choosing an older anchor for its price shows too.

### Limits of the design and its signed-anchor variant

The faults of the other variant, [delivery with no ciphertext](#delivery-with-no-ciphertext), are listed where it is sketched.

| Design | Fault |
|-|-|
| Cell design | A wallet without its log can pay twice, for 112 blocks to a day. So can one whose user waives the warnings of rule Y4 (B.13). |
| Cell design, and the signed-anchor variant | Aggregators can censor unless miners merge (A.10). |
| Signed-anchor variant | Dead versions stay on chain as mined cuts, when aggregates mix anchors. An unattended host that is rolled back can pay twice. Slow quorums cannot spend. |

## Appendix E. Cost tables

The design's costs are of two kinds. Signing and proving are paid once by the payer, and hardly depend on how busy the chain is. Scanning, relaying, merging and storing grow with everyone's traffic, and we compute them at 100 and at 50,000 transactions per second. The later tables show what other choices of signature, KEM, hash, profile and block proof would cost.

Throughout, a transaction is one cell, the KEM is our diversified KEM at set L34, and a block lasts 75 s. Unless a table says otherwise, proofs are of the whole cell relation (A.7), signature checks included, and are sized for a round error of $2^{-132}$. Times are on one core of a Xeon 8375C, with AVX-512. Measurements come from [our prototype](../../code/shared/cell-prototype/README.md), which prints [its circuit and proof sizes](../../code/shared/cell-prototype/counts.out) and [its times](../../code/shared/cell-prototype/times.out). [A script](../../code/systems/cell-design/traffic.py) computes the figures under load.

### One payment: two inputs, one payee, change

The table follows a payment from the device to the validator, in the standard mode and in [the registry design](registry-specification.md), whose figures are from Section 14 of its page and from [its signature's](../signing/ladder-hypertree-signatures.md). Counts of hash calls are ranges because the note tree must be deeper at 50,000 transactions per second.

| | Cell design | Registry design |
|-|-|-|
| Signing, in millions of cycles | 69–70 | 249–295 |
| The device's reply | 15.9 kB | 38 kB |
| Hash calls in the wallet's circuit | 826–844 | 1,781–1,863 |
| Wallet proof | 59.2–59.3 kB | 89 kB |
| Making it | 74–78 ms | 0.22–0.23 s |
| The prover's memory | [51 MB](../../code/systems/cell-design/slot.out) | |
| Checking it | 0.7 ms | 4.6–4.8 ms |
| Merging in bulk, per payment | 9 ms | 88 ms |
| Merging a lone pair | 0.3 s | 0.4–0.6 s |
| Block proof | 59.6 kB | 67 kB, or 52 kB with a further wrap |
| Making it | 0.7 s | 1.0 s |
| Checking it | 4 ms | 58–59 ms |
| Validating a block of 511 cells | 14 ms | |

Merging is cheap only in bulk. The cell design's figure is for batches of 512 on the *wide prover*, which checks many proofs at once and does not hide them (A.8). A lone pair costs as much as about 30 cells of a large batch. The first block proof that a process makes takes 1.2 s. The timed blocks carry the ciphertexts of wrapped ML-KEM-1024, which are 128 bytes longer.

Signing is [measured](../../code/signing/one-call-device-signatures/device/cycles.out) on an emulated Cortex-M4 with no wait states, at the mean number of tries for the nonces. It takes 70 million cycles in constant time, or 69 million with lookup tables, and 20 kB of RAM. This counts both runs of rule SR8, each with about 11,700 hash calls, and 3 million cycles for hashing the signer's own 71 kB of code. Rule SR5 asks for the whole firmware, and at $2^{20}$ bytes that hash would take 38 million cycles. Recomputing a payee's ciphertext adds an estimated 1.6 million (B.4), and the KEM's self-test over 5 billion per session (B.10).

### What the standard mode costs

Keeping to BLAKE3's public interface adds no bytes to bodies, addresses or the scan. It adds hash calls, for two reasons. A call now takes two digests where it could take three, so trees are binary in place of ternary and their paths are longer. And notes and links are hidden by coset commitments, which hash a long mask (A.2). A cell needs 1.3 times the calls in all.

| Hash calls, on the first branch | Times per cell | Standard mode | Keyed-data mode |
|-|-|-|-|
| Opening a spent note and deriving its nullifier | 2 | 19 | 8 |
| Its path in the note tree | 2 | 48 | 30 |
| The key's path and the signed message | 2 | 6 | 6 |
| Committing to a new note | 2 | 4 | 2 |
| A signature check | 2 | 330 | 266 |
| Both links | 1 | 6 | 4 |
| The statement and the simulation trapdoor | 1 | 6 | 6 |
| **The whole cell** | | **826** | **634** |

At 50,000 transactions per second a path takes 57 calls in the standard mode and 36 in the keyed-data mode, which gives the totals 844 and 646. At 100 per second the standard mode's tree suffices as it is, and the keyed-data mode needs one more level. The proof system's own trees are binary too, so a merge proof spends 1,393 calls on each wallet proof that it verifies, against [1,023](../../code/shared/cell-prototype/counts-keyed.out).

To compare times, [a script](../../code/systems/cell-design/bench/README.md) runs the two modes in turn, and the table gives [its median times](../../code/systems/cell-design/bench/table.out).

| Run in turn | Standard mode | Keyed-data mode | Ratio |
|-|-|-|-|
| Wallet proof | 59.2–59.3 kB | 58.5–58.8 kB | |
| Making it | 78 ms | 77 ms | 1.0 |
| Checking it | 0.74 ms | 0.70 ms | 1.05 |
| Merging in bulk, per cell | 8.8 ms | 7.1 ms | 1.24 |
| Merging a lone pair | 0.29 s | 0.16 s | 1.75 |
| Block proof | 59.6 kB | 53.0 kB | |
| Making it | 0.69 s | 0.51 s | 1.34 |
| Validating a block of 511 cells | 14.5 ms | 13.8 ms | 1.05 |
| Proving an insertion into a trie, at depth 17 | 0.67 ms | 0.52 ms | 1.28 |

So a cell takes no longer to prove in the standard mode, where a shorter code offsets the larger circuit (Section 7 of [the page on that mode](cell-standard-blake3-mode.md)), and merging takes about a quarter longer. The times for a lone pair and for the block proof include long searches for grinding nonces, and vary with their luck. On cells that check the line signature (below), whose 174 calls are the same in both modes, these two ratios are 1.4 and 1.0.

### The body and the scan

A one-cell body takes 2,250 bytes, not counting the transaction's header (A.6). The ledger itself needs only 146 of them: the count of cells, two nullifiers, two commitments, the anchor and a salt. The rest is delivery. The KEM ciphertext takes 1,488 bytes, a nonce and two masked values 40, the sender's record 48, and the encrypted 512-byte memo 528. Each further cell adds 2,264 bytes, so a transaction of $m$ cells costs about $m$ times as much as one, in bytes as in proving.

A wallet can read less than whole bodies (B.8). The *stream* leaves out memos and senders' records, and the table counts it per cell, without the 18 bytes of a transaction's count, anchor and salt. With a detection server, the wallet reads 200 bytes of each cell and a 96-byte answer in place of the ciphertext. We compute these daily downloads.

| The wallet reads | Bytes per cell | At 1 per second | At 100 | At 50,000 |
|-|-|-|-|-|
| Whole bodies, the default | 2,250 | 194 MB | 19 GB | 9.7 TB |
| The stream | 1,656 | 143 MB | 14 GB | 7.2 TB |
| Through a detection server | 296 | 26 MB | 2.6 GB | 1.3 TB |

This is where keeping no state costs most. The registry design's stream of outputs has 100 bytes per payment, or 9 MB, 0.9 GB and 432 GB per day, and its wallets also download the directory, the covers and the block roots, and fetch their own data privately (Section 10 there).

The computation is modest beside the download. Trying a cell as a receipt, as the wallet's own output and as a sent payment [takes](../../code/systems/cell-design/scan.out) 69 µs in all with AVX2 and 128 µs with SSE2, with no batching. At 100 transactions per second that is 10–18 core-minutes per day. The work multiplies by the number of accounts, and a restored wallet tries eight for each account version.

The table leaves out headers, transparent items, mints (up to 39 MB per day) and block proofs (69 MB per day). It also leaves out the mempool, where every cell comes with its 59 kB proof. Following the mempool takes 5.3 GB per day at one transaction per second, so a phone that does without it sees no payment before it is mined.

Spam raises every wallet's reading. The price aims at half the cap on cells per block, so a spammer can fill that half at the minimum price. The first branch allows a cap of 16,376 cells, and half of that in every block is 21.2 GB per day. The keyed-data mode's largest cap, 9,833, gives 12.7 GB. So the choice of cap trades throughput against the worst scan.

### The chain under load

The depth of the note tree limits the cap to 16,376 cells on the first branch, and to 8.39 million at the depth that we take for the larger load. With the price aiming at half, these sustain 109 and 55,900 transactions per second (A.9).

| Transactions per second | 100 | 50,000 |
|-|-|-|
| Bodies per block | 17 MB | 8.4 GB |
| Bodies per second | 0.23 MB | 112.5 MB |
| Wallet proofs relayed per second | 5.9 MB | 3.0 GB |
| Wallet proofs that a relay keeps, for up to 54 blocks | 24 GB | 12 TB |
| Bodies that a validator keeps, for 128 blocks | 2.2 GB | 1.1 TB |
| Growth of an archive per year | 7.1 TB | 3.5 PB |
| Core-seconds to validate a block, beyond checking its proof | 0.15 | 73 |
| Cores that each independent set of aggregators keeps busy | 0.9 | 440 |

Relays carry 26 times as many bytes of proofs as of bodies. A validator spends 19 µs per cell, which is the time to validate a block of 511 cells less the time to check its proof. A node that replays old blocks can skip the delivery fields, and then reads 228 bytes per cell and its share of the block's map (A.10).

The aggregators' row multiplies the load by the time to merge a cell in bulk, and leaves out pruning, which the next table prices. Jobs that run side by side compete for memory, and take more core time each.

On a quiet chain the block proof matters too. At one transaction per second, a year adds 71 GB of bodies and 25 GB of block proofs. The proofs would take 55 GB if every block used all the room allowed for them, and about 6 GB in the short form below.

### Pruning

Pruning is off on the first branch. Once it is on, wallets do no more than before, and the history moves from validators to index holders (A.11).

| Transactions per second | 100 | 50,000 |
|-|-|-|
| Without pruning: growth of a validator's nullifiers per year | 0.2 TB | 101 TB |
| With pruning: nullifiers that a validator keeps, on average | 0.29 GB | 144 GB |
| The same, at our bound on the window | 0.45 GB | 229 GB |
| Growth of the index's keys per year | 0.18 TB | 88 TB |
| Cores that prove absence and insertion | 0.13–0.18 | 63–91 |

The validator's figures assume that updates arrive promptly. At the smaller load its window then holds about 600 blocks of 15,000 nullifiers, at 32 bytes each, including what it needs to undo blocks. They count only the nullifiers. Index holders store 26–28 bytes per nullifier. [A script](../../code/sets/static-nullifier-exclusion/costs.py) computes the first four rows.

The registry design divides the work differently. Its wallets make 7 lookups and prove 232–273 hash calls per input. Its validators keep 5.9 GB and 2.9 TB at the two loads, with a further 0.37 TB and 186 TB in cold storage, and its index grows about as fast as ours.

Here each nullifier is proved absent once and inserted once. The proof of absence takes 54.5 calls for a trie of depth up to 17, and is the only part that a miner must wait for. Insertion takes 71.5 calls at depth 9 and 119.5 at depth 17, which makes 126–174 calls in all. [The measured parts](../../code/systems/cell-design/pruning.out) add up to 0.6–0.9 core-ms per nullifier, with the merging of update proofs included, and a validator spends about 1 µs on a nullifier. The keyed-data mode takes 82–114 calls. An attacker who deepens a shard by grinding its own nullifiers can raise the standard mode's total to 552 calls (A.11).

An absence path takes 0.6–0.75 kB with its empty siblings left out, and 7.8 kB at worst.

### Signature slot

A signature never reaches the chain, so it is judged by what it costs the circuit and the device. We compare four schemes, one of them in two forms, each of which signs from the seed alone. The counts are for the keyed-data mode, in which all four are defined. There a cell takes 102 calls, or 114 at the larger load, plus two signature checks.

| Scheme | Calls per check | Per cell | Signing, millions of cycles | Sent by the device, kB |
|-|-|-|-|-|
| Preimage proof, the default | 266 | 634–646 | 61–63 | 16.7 |
| Line signature | 174 | 450–462 | 72 | 11 |
| ML-DSA-87, shared matrix | 256 | 614–626 | 13–18 | 4.6 |
| ML-DSA-87, standard keys | 958 | 2,018–2,030 | 37–54 | 4.6 |
| Ladder hypertree | 640 | 1,382–1,394 | 249–295 | 38 |

The signers run on an emulated Cortex-M4: [the preimage proof](../../code/signing/one-call-device-signatures/device/cycles.out), [the line signature](../../code/signing/aes-line-signatures/device/run.out), [ML-DSA-87](../../code/shared/mldsa-signer/totals.out) and [the ladder hypertree](../../code/signing/ladder-hypertree-signatures/device/run.out). The two figures for ML-DSA guard against faults by repeating the accepted attempt, or nearly all of the signing. [The page on ML-DSA inside a proof](../signing/hidden-stock-signatures.md) sets all five side by side in one payment circuit, with the sizes of the proofs.

**The preimage proof** rests on the one-wayness of keyed BLAKE3 above 128 bits, on a device without faults and on one more heuristic step (A.4, C.10). We use the parameter set with 24 queries. Against the set with 23, the extra query costs 16 calls per cell and 2 million cycles. In the standard mode it costs [24 calls](../../code/systems/cell-design/slot.out), and saves 6 million cycles, since the signer grinds less.

**[The line signature](../signing/aes-line-signatures.md)** is the cheapest to prove. It too is a proof of a preimage, this time of AES-128 in Even–Mansour form, the one-way function of FAEST-EM-128 (see [Baum et al.](https://eprint.iacr.org/2024/490)). Its signer needs 19 kB of RAM. It is proved unforgeable in the classical and quantum random-oracle models, and checking it in a circuit is again a heuristic step. Its key too [can be recovered](../../code/signing/aes-line-signatures/device/faults_run.out) from 128 approvals with one precisely placed fault in each. Whether the signer aborts leaks one bit per approval (see [Aranha, Orlandi, Takahashi and Zaverucha](https://eprint.iacr.org/2019/956) on faults in Fiat–Shamir signatures).

Its key has 128 bits, where profile P1 takes 256, and our reduction to the one-way function is loose. For $2^{30}$ keys the bound becomes vacuous above about $2^{88}$ signatures in all, short of the $2^{64}$ per key that the slot asks for. Without quantum memory, we estimate that the reduction keeps about 27 quantum bits for one key. These are losses in our proof, and Grover search for the key takes about $2^{64}$ steps. The other three schemes' bounds reach $2^{64}$ signatures per key, or have no term in that count.

**[ML-DSA-87 checked inside the proof](../signing/hidden-stock-signatures.md)** rests on ML-DSA's unforgeability and on the proof system, and we only sketch its theorem on this tower (C.10). The signer needs 15.5 kB of RAM at the speeds shown. Letting all keys share one matrix makes both the signer and the circuit cheaper, under a further hypothesis. The table counts the lattice arithmetic by the number of hash calls whose room it takes. Its 4.6 kB is the signature alone, and in either form the host also needs the 2.6 kB public key. With ML-DSA-65 or ML-DSA-44 the signature would take 3.3 or 2.4 kB (FIPS 204).

Merging costs more too, since the verifier of such a proof makes more hash calls and also evaluates the lanes that hold the lattice arithmetic. On that page's payment circuit and the base prover, one check under a standard key raises the time of merging from 92 to 119 ms per transaction. The 9 ms in the table for one payment are the wide prover's, on cells with the default signature.

**[The ladder hypertree](../signing/ladder-hypertree-signatures.md)** is the registry design's hash-based signature. The device proves nothing and needs only 9 kB of RAM, and the higher count of cycles includes the scheme's rules against faults, apart from recomputing the message in each pass. It rests on a PRF and on three games specific to the scheme, which we assume for BLAKE3. Its labels and roots have 128 bits, and it needs one bit-exact build of the signer forever.

**More checks per cell.** With two signature checks in a cell, a threshold above 2 needs extra cells, and these show. Three or four checks would hide thresholds up to 3 or 4 in a single cell, with no change to the body. Rule A3 (A.7) then runs a fixed number of times in each of the two actions, such as twice in the first and once in the second. Each run has its own witness, and takes the counters $\mathrm{need}$ and $\mathrm{last}$ as the run before left them. Each further run adds a signature check and the 5 calls of its key's path, so a cell with three or four takes 1,161 or 1,496 calls, or 905 or 1,176 in the keyed-data mode. The wallet proof then needs a larger shape, and the room for stamps in a block must grow if two such proofs no longer fit (rule C3). Neither our bit counts nor the Lean proofs cover this option.

### KEM slot

The KEM sets the size of every body and the time of every trial. A.3 describes the three KEMs and their parameters, B.4 has all their sizes, and C.10 has their theorems and failure bounds.

| KEM | Address, bytes | Body, bytes | Decryption | All trials of a cell | An account's addresses |
|-|-|-|-|-|-|
| Our diversified KEM, set L34 | 1,507 | 2,250 | 51–107 µs | 69–128 µs | Unlinkable |
| The same, set L35 | 1,859 | 2,250 | 58–128 µs | 78–148 µs | Unlinkable |
| Wrapped ML-KEM-1024 | 1,667 | 2,378 | 67 µs | 78 µs | In eight linkable classes |
| [Our eight-sample KEM](../delivery/lwe-diversified-addresses.md), D87 | 2,563 | 3,146 | 0.41–0.91 ms | Not timed | Unlinkable |

Each range of [times](../../code/systems/cell-design/scan.out) runs from AVX2 to SSE2. The wrapper's are from [a separate program](../../code/wallets/scan-stateless-wallet/scan/time.out), with AVX-512 on a newer processor, and D87's from [its own](../../code/delivery/lwe-diversified-addresses/time.out), with AVX2 and SSE4.

Set L35 of [our diversified KEM](../delivery/lwe-diversified-addresses.md) keeps L34's secret and its ciphertext length, and gives the sender's randomness rank 5 in place of 4, with wider noise. That raises the block size of the sender's Module-LWE instance from 624 to 860 by [the core-SVP estimate](../../code/delivery/lwe-diversified-addresses/sizes.out), against 863 for ML-DSA-87. With dual and hybrid attacks the instance costs 6 to 7 bits less than ML-DSA-87's (C.10). The price is a longer address and a failure rate, computed for exact sampling, of $2^{-204}$ in place of $2^{-278}$, which weakens the bounds of C.10. The device would spend an estimated 1.8 million cycles per payee in place of 1.6 million.

Our wrapper has eight keys, so each trial makes eight decapsulations, and the full test of A.3 adds eight encapsulations. The table's times include both. On portable code a cell takes 0.6 ms in that program. In the prototype it takes 1.1–1.2 ms with the cheaper test and 2.0–2.2 ms with the full one. [A trial in two stages](../sets/cell-light-clients.md), which steps outside the standard's interface, takes 45–65 µs in portable code and 27 µs with AVX2 (B.4). A detection server runs the first stage for every account, at 3.1 µs per cell, and the second once per cell (B.4). Whether a key passes the first stage, and which one, must stay inside the trial. Under our diversified KEM it runs a whole decryption per account and cell, unless the ciphertext carries the check field of Appendix F.

### Choice of hash

Much of what the prover does is to hash its way up Merkle trees, in the cell and again in every merge. A path in a tree with $2^k$ leaves has to resolve $k$ bits of the leaf's index, and a hash that takes four children at once resolves two bits per call. So the fair measure of a hash is its cost per *index bit*.

[The page on our binary-field prover](../zero-knowledge/hiding-binary-iop.md) measures six hashes side by side at profile P1, each used both in the circuit and for the proof itself. The circuit has about 1,950 calls, and the prover is a simpler form of the base prover. Its time follows the number of words that it commits for each call, which the table gives.

| Hash | Words per call | Index bits per call | Words per index bit | Proof, kB | Calls to verify the proof |
|-|-|-|-|-|-|
| BLAKE3, with data in the key | 196 | 1.5 | 131 | 90 | 1,479 |
| TurboSHAKE256 | 312 | 2 | 156 | 114 | 1,249 |
| BLAKE2s | 266 | 1 | 266 | 91 | 2,266 |
| SHAKE256 | 616 | 2 | 308 | 132 | 1,429 |
| BLAKE2b-256 | 612 | 2 | 306 | 122 | 1,202 |
| SHA-256, bare compression function | 395 | 1 | 395 | 103 | 2,327 |

The four middle rows use their hashes' standard interfaces. BLAKE3 has the cheapest call, and TurboSHAKE256 and SHAKE256 cost 1.6 and 3.1 times as much. But it leads per index bit only with data in the key. In the standard mode a call resolves one bit, for 196 words, and TurboSHAKE256 and SHAKE256 then cost 0.8 and 1.6 times as much per bit.

### Security profiles

The design is sized for profile P1, which aims at $2^{128}$ classical and $2^{64}$ quantum queries. Through the tower our bounds fall a little short of that, at about 122 and 62.8 bits, under the hypotheses listed in C.11. What would it cost to aim at $2^{128}$ quantum queries?

That depends on whether the attacker can make them one after another. Grover search parallelizes badly, so profile PD's attacker, who is [limited in depth](../quantum-proofs/depth-bounded-quantum-soundness.md) to $2^{62}$ rounds of queries, is cheaper to resist than profile P2's, whose depth is unlimited. We only sketch the design at these two profiles, with the widths of C.11.

| This design's set for | P1 | PD | P2 |
|-|-|-|-|
| Round error | $2^{-132}$ | $2^{-199}$ | $2^{-264}$ |
| Weakest bound on the ledger in the keyed-data mode, in quantum bits | 62.8 | 129.1 | 128.6 |
| Wallet proof at the registry design's size | 89 kB | 227–248 kB, estimated | 358–402 kB, estimated |

The estimates use the counts in Section 8 of [the quantum analysis of one proof layer](../quantum-proofs/one-layer-fold-quantum.md), at somewhat smaller widths. It puts PD's block proof at 125–152 kB, against 52–67 kB for the registry design at P1.

A prototype lies a little below the last column, with a round error of $2^{-256}$, a 320-bit binary field and BLAKE2b-384 (Section H of [the page on the proof system](../short-proofs/blake3-leaf-proof.md)). Its simulation trapdoor is a collision in place of a preimage, and no theorem covers it. Sized like the registry design, its wallet proof is 288 kB and its last wrap 216 kB. Against P1 in the keyed-data mode, [it takes](../zero-knowledge/hiding-binary-iop.md) 4.9 times as long to prove and 3.2 times the bytes. Merging in pairs takes 9.9 times as long, with the base prover on both sides. The wide prover's shapes stop near a round error of $2^{-145}$, so this profile cannot use them. At 9.9 times the registry design's 88 ms per payment, we estimate that merging costs nearly 100 times what it does on the wide prover.

Both profiles widen the notes' digests, so they are choices at genesis (C.11). At P2, privacy would also need keys of 306 bits and, with one cut version of a transaction at each anchor, a salt of 261. None of our bounds for the KEMs reaches that profile. Privacy and the KEM are not sized for PD.

### The short block proof

Much of a hash-based proof is Merkle openings, and [the shrinking tower](../recursion/keccak-layer-tower.md) avoids sending most of them. A *hidden layer* proves that an ordinary proof of the block verifies, and sends only its digests. A last, small layer then proves that the hidden layer's openings would pass. On aggregates of the registry design, which has the same base prover, towers with one hidden layer reach about 15 kB, a little below [our count](../../code/shared/tachyon-sizes/tachyon_sizes.out) of 17.7 kB for the proof of a merged Tachyon block. A second hidden layer takes off most of another kilobyte.

The size does not depend on the number of payments, and it grows slowly with the circuit that verifies the ordinary proof: one eleven times as large adds a second hidden layer and less than 1 kB (Section I there). That circuit makes 1,282 BLAKE3 calls for the registry design. The narrow merge proofs of cells take 1,400 to 1,560 calls to verify, so we estimate about 15 kB here too.

The short proof saves storage, and it saves time only on a slow link. On a block of the registry design it [takes](../../code/recursion/keccak-layer-tower/runs/aggregate-d1.out) 12 core-seconds to make and 0.2 s to check, against milliseconds for our ordinary proof. That page gives the times, and the link speed above which the longer check outweighs the bytes saved. A short proof cannot be merged again, which does no harm here, since no rule needs one block's proof inside another's. No rule requires a miner to make it, and wallets are untouched.

It also assumes more. It rests on Keccak and SHA-256 beside BLAKE3, and it adds two levels to the recursion heuristic. Its last layer has a theorem in the random-oracle model. The hidden layer just under the last can avoid its heuristic step, by collision resistance and rewinding, if we accept a much looser bound (Theorem 5 and Proposition 4(c) there). If a second hidden layer were stacked on top, without the deep pin, it would get 55 to 70 classical bits in this way, under two illustrative bounds on collisions. These figures do not cover the layer that verifies the ordinary proof, which is the only hidden layer in a tower with one.

The prototypes also rest on Assumption 1 of [that page](../recursion/keccak-layer-tower.md): that the circuit which verifies the ordinary proof is correct, and that the layers with the deep pin follow the analyzed protocol. The bounds of Appendix C do not cover the short proof.

## Appendix F. Upgrades, alternatives and barriers

### Upgrades

Several of the design's costs can be traded for others. Invoices can spare a payee the search for its receipts, at the price of a message per payment. The recursion heuristic can be avoided, at the price of permanent bytes on chain and much larger uploads. Smaller trades hide quorums, shorten the life of approvals and change how nullifiers are pruned.

Most upgrades need a new branch or a choice at genesis, and a bound for the ledger must cover every one that is switched on. The theorems of Appendix C cover only one, pruning by the tries of A.11. Counts of calls here are for the keyed-data mode, and the linked pages have the times.

#### Finding payments

**The invoice nullifier.** A wallet has to scan because it cannot predict anything that its payments will show. But a payee who hands out an invoice can choose one such value in advance, as this sketch shows. An invoice is a dated address with a secret one-use seed. It adds 53 bytes to an address of B.5: 1 for its kind, 4 for the date, 16 to name the parameters and 32 for the seed. The seed determines a dummy note and the key that spends it, and the payer spends this dummy in the action that makes the payment. Its nullifier then marks the payment on chain. A tag in a free field would not serve, since strangers could copy it from the mempool into any number of their own transactions.

The payee derives its seeds from its incoming viewing key and the height, so it can list the nullifiers to watch for without remembering its invoices. Say that each window of 8 blocks has 16 seeds, whose invoices expire within 384 blocks, and each window of 64 blocks has 4 more, which last up to 8,192 blocks, about a week. Then the list has $768+512=1{,}280$ values. Since consensus never accepts a nullifier twice, an invoice is paid at most once. This needs no new field, hash call or consensus rule. Static addresses also gain the byte that names their kind, the table of branches gains an entry for the parameters, and the device's rules change: it counts the invoice's dummy as an input of value zero, and demands it in any payment to an invoice, with a deadline no later than the invoice's expiry.

The dummy takes one of the cell's two inputs. Every payment makes two notes of value, the payee's and the change. With one cell it now spends only one, and with two cells it can spend three. For notes to be spent as fast as they are made, payments must average at least 1.5 cells, which we estimate at 1.1 kB more each. Each payment also needs a private message from the payee. Whoever holds an invoice's seed can recognize its payment on chain, or void the invoice by spending the dummy first.

The wallet is also no longer stateless, because it must remember which seeds it has issued if it is not to issue one twice. Two copies that remember nothing and pick at random among a window's 16 seeds pick the same one with probability 1/16. A host that has lost its record avoids only what it has issued since, so at most 16 requests get all the other seeds of the window, including any that is already in use. A stale feed of the chain brings back any old window, so a host that does not check the tip against a clock must keep the record for good. Requests for invoices are free, so we have no bound on a flood of them, which can use up a window's seeds.

Only receipts on invoices are found this way. Spends and change still need 200 bytes of every cell (B.8), and every restore needs the full scan. At 1.5 cells that is 300 bytes per payment, against 296 for a one-cell payment to a static address through a detection server. What invoices spare is the KEM's work on every cell and handing over the detection key, though a wallet that fetches its matches in the clear shows the server which cells are its own.

We expect funds to stay safe under a malicious host. A nullifier fixes its note's value and owner, so what the device counts as the invoice's dummy is worth nothing and is not the user's. Spending it takes a signature under the seed's key, so only a holder of the seed, or of a key that derives it, can void the invoice.

Privacy and retries need more care. The dummy is the same in every attempt, so if two clones pay one invoice from different notes, a relay that sees both links those notes. And the log must leave out the pair of the action that spends the dummy. An invoice's payee can record that pair from its own funds, and an entry that holds it then counts as executed (B.7) while the other payees of the transaction have nothing. Whether Lemma Y carries over is open. Two invoices for one debt have different addresses, so rule Y4 does not match them, and both can be paid.

**Looking up invoices from a phone** is a sketch built on this. The wallet fetches the cells that match its list by private retrieval from two servers, one of which must be honest, and the answers must be authenticated. The sketch takes one account, with caps on its notes and on its receipts, and an attacker who burns invoices can overflow the second. The servers see the slice of the index that holds the wallet's cells. They can tie the client to the wallet through payments that they know of or through false matches, and restores and clones can be linked. The retry rule is open. An index lags behind the chain, so declaring an entry dead at its deadline can pay twice, while waiting for all lookups to succeed can leave a payment undecided.

**A check field** helps a server that scans for many accounts. With 24 more bytes in each ciphertext, it can dismiss a wrong key after decoding, and encrypt again only once per cell (Appendix K of [the page on our diversified KEM](../delivery/lwe-diversified-addresses.md)). Each further account then [takes](../../code/delivery/lwe-diversified-addresses/time.out) 0.6–0.7 µs with AVX-512, against 46 µs for a whole trial. Lemma T of that appendix carries the KEM's theorems over to ciphertexts with the check field, for classical attackers. The server's test adds a term for two keys that both pass it on one ciphertext, and whether a key passed must stay secret. A wallet that scans for one account gains nothing, and adding the field means a new KEM id and new addresses.

#### Avoiding the recursion heuristic

**A route with an oracle theorem.** The heuristic is needed because a circuit computes the hash that makes another proof's challenges. In [one alternative](../recursion/keeled-escrow-nodes.md) no circuit does. Each wallet proof leaves a short *stub* on chain, with two digests from which validators derive its challenges themselves. The proof also encrypts its witness under a fresh key, and the stub holds one share too few of that key. An extractor finds the missing share among the prover's queries to the oracle, and decrypts. For classical attackers, correct circuits and a hash that resists collisions and multicollisions, this gives about 100 bits for the proof layer, read at success one half, at any depth of merging.

Its costs are computed for a transaction of the registry design. When merges of 1,024 are full, each transaction leaves 181–195 permanent bytes. Its upload takes 2.5–2.6 MB in place of 88 kB. Wallets would need this second kind of proof, which no longer hides statistically. Anyone who holds the upload and can read the sender's record of the payment can decrypt the witness too. That page leaves open the ledger's own term, which must be added to the proof layer's, and the privacy of the ledger.

**One flat proof for several blocks** leaves wallets as they are. [A single proof without recursion](../recursion/flat-block-seal.md) covers all the wallet proofs of a run of blocks, under a hash that no circuit computes. A node that joins later then has a random-oracle theorem, given a correct circuit for the wallet proof's verifier, which that page builds and tests, and assumes exact. The theorem extracts wallet proofs, and going from those to spends is still a heuristic step. If such proofs are optional, it holds only for the prefix of the chain that they cover without a gap. To cover everything, a body must become valid only once a flat proof covers it or its wallet proof is checked outside the circuit. Those ledger rules are sketched, and the flat proof itself runs only as a toy.

#### Hiding quorums, schemes and co-payers' sums

**Quorums of three or four** fit in one cell if every cell has three or four signature checks (Appendix E). In the wallet, only the prover changes.

**A hidden selector** lets accounts use different signature schemes without showing which on chain. [One wallet proof](../zero-knowledge/hidden-selector-child-proof.md) is valid for any of several circuits, here with equal numbers of signature checks, and hides which one ran. It adds 48 bytes to the proof and two calls to its verifier, and makes checking and merging slower. Again only the wallet's prover changes. The circuits share the bit constraints that compute BLAKE3, which leaves out one that checks ML-DSA with bit constraints of its own.

**Any quorum in one cell.** One of the selector's circuits can verify a hidden child proof that holds the signatures. A single cell then serves any threshold up to 15, and its proof looks like any other. Every cell, with a child or without, takes longer to prove and to check. The prover still learns the quorum, and the time spent on the child can betray to others that one was used. To hide it, every release would have to wait longer than the slowest honest prover takes with a child, which is more than thirteen times as long as an ordinary cell takes to prove. Policies must carry an opt-in bit from genesis on, and we estimate that the limits on a block's stamps and on a wide merge would have to rise (Section J of that page).

The selector and the child are proved for the base prover's wallet proof, given the four facts listed on that page, and the bounds on the child's recursion are heuristic. The proofs do not extend to the pinned prover, and privacy at the level of the ledger is open.

**Masked links** would hide how a joint payment is split, by masks that cancel in the total, as in the blind mode of [our joint payments](../wallets/session-memory-joint-payments.md). A coalition still learns the sum of the others' shares, so two co-payers hide nothing from each other. The masks help three, or up to seven in some layouts. Beyond two parties they need a new graph of links, which changes the circuit and consensus for every transaction: three parties add one link to each transaction of three or more cells, and more parties add further links, and three or six calls to every cell. The session's privacy theorem counts the cells as leaked, and its composition with the privacy of cells is a sketch. The masks run only in [that page's Python model](../../code/wallets/session-memory-joint-payments/README.md), with ideal signatures, KEM and proofs.

#### Shorter-lived approvals

**Signing the anchor and the fee.** In the signed-anchor variant every approval dies 64 blocks after its anchor, at no cost in bytes or calls. A log entry is then dead within 88 blocks of the last write to it or to a related entry, and it leaves the log within 182, in place of 1,334. A restored wallet waits 64–71 blocks, in place of a day. The variant gives up [proving again without signing again](../../goals.md#r7) and [raising the fee after signing](../../goals.md#r8), and it has to be chosen at genesis.

The main price is haste. Signing, proving and relay must fit into 8–15 blocks, or 24–31 if relays admit the four newest anchors. If blocks arrive as a Poisson process with a mean gap of 75 s, a session overruns a window of $L$ blocks when more than $L$ arrive in it. On average over the eight lengths from 24 to 31, [that happens](../../code/systems/cell-design/traffic.out) 23% of the time for a 30-minute session and 74% for a 40-minute one. The anchor's age also shows on chain how long the signers took.

[The variant's page](../zero-knowledge/cell-privacy-standard-mode.md) gives the wallet's rules, in which each pending payment locks its inputs, and marks one that a retry must spend while the first attempt lives. It bounds the life of a lock, and shows with no heuristic about proofs that a retry which names its earlier attempt pays once. That takes the conditions stated there, among them that each transparent coin is spent once (A.6). A repeat that names no attempt is shown to the user and not refused. On a host whose accounts are all honest, the waits and refusals that the locks cause come to an end once approvals and writes to its log stop, short of a theft or a hash collision. The privacy theorem there covers classical attackers, treats transparent keys as public, and assumes branching and data flow (C.2).

Giving slow accounts more time to sign without showing it on chain, as [the sealed-cell design](sealed-cell-design.md) does, would need wallet rules that exclude both paying twice and a lock-out. These are open.

**Signing a recent block's hash.** A device has no clock, so it cannot tell whether the deadline that its host names is near. But even a lying host cannot name a block that does not exist yet. So [an approval can sign a block's hash and die a fixed time after that block](../keys/expiring-approvals.md), with no clock or log. It dies 55–62 blocks after an honest build. Under a lying host it dies at most 72 blocks above the height at which the user approved, counting any privately mined lead that later wins. The exception is an account marked as slow, one of whose members has leaked. This costs 2 calls, and a released payment can no longer be proved again. The core is proved given witnesses, with the step that treats the block hash as an oracle proved for classical attackers. That a version hides the named block is proved for one builder with a hidden key and an honest prover. Behavior can still show it, and so does the public expiry height of a wallet whose transparent keys come from another seed, which these proofs leave out. The rules for slow accounts and relays are sketches, and when a host may delete its entry for a payment is open.

#### Other ways to prune

**Inserting as one spends.** Nobody is paid to update the tries, so it would help if each spend did that work itself. In Section 9 of [the page on static nullifiers](../sets/static-nullifier-exclusion.md), one fact both shows a nullifier absent and inserts it. A circuit of depth 6 takes 34 calls per nullifier, 33 for the step and one to hash the fact, and serves nearly all keys in the tenth year, where the circuits of A.11 take 82–114. The other keys, which an attacker can also grind for itself, need a second circuit of 78 calls or a raw path. The variant is a design on paper, and its costs are computed. In return, 72 more bytes per cell stay on chain forever, and they show when the path was fetched. Theorem 8 there covers this backend for nodes that replay the chain, with whole nullifiers in the tries (if the tries alone truncated them, an attacker could get two of its own queued that collide there, and the second could never be flushed). It still needs someone to flush the 0.2–1.7% of keys that are queued, since a waiting key locks its shard.

**Keyed tags** need no change to consensus. In [this sketch](../../smaller-ideas.md), a node that does not mine keeps an 8-byte keyed tag of each old nullifier in place of its 32 bytes, and asks an archive when a tag matches. Its state still grows linearly, and it can no longer build the tries.

#### Further sketches

- **A two-server scan** might [shorten the record read per cell](../../smaller-ideas.md), for wallets with one KEM key, if one server is honest. How far is open.
- **Routed detection** would make the reading of receipts sublinear, given an honest majority of routers and longer addresses. Crediting a payment safely would still take 200 bytes per cell.
- **Short addresses** would point into a private directory of full ones, at the price of a private lookup for each cell.
- **Two owners in one cell** would spare co-payers an extra cell, at the price of more calls in every cell and an interactive proof, which needs both owners again at each new anchor.
- **A shorter wallet proof** might leave the inner layers of its hashes uncommitted, as [our batch prover for Keccak](../short-proofs/batch-keccak-prover.md) does. Whether such a proof hides is open.

### Registry mechanisms that the cell design omits

[The registry design](registry-specification.md) has the same base prover and tower, yet it puts fewer bytes on chain and offers more features. Most of what we leave out fails one of two tests. Either it goes wrong when a wallet is restored, cloned or rolled back, or it makes transactions look different from one another.

These mechanisms need a wallet that remembers.

- **Channels.** A payer sends one KEM ciphertext to the payee's short, expiring *handle*, in a *carrier* transaction. Later payments use the shared key and take 342 bytes plus any memo text. Under that design's rules, a host or a reorganization can strand a payment. Clones repeat tags on chain, and a first contact is visible as such.
- **Counters** kept by the host allow short tags. After a rollback, the same values appear on chain again.
- **[Routed nullifiers](../sets/routed-nullifiers.md)** allow pruning and also *heal*: a late enough retry shows nullifiers that cannot be linked to the exposed ones. The wallet looks up short labels of its notes in the clear, which is safe only if it remembers the labels that it has shown and asked about. In that design an input takes 232 hash calls at 100 transactions per second and 273 at 50,000, and a note older than 2.45 years may need a further input, which shows on chain.
- **Delegates, hot seeds and dated keys** let another device sign, or let a key sign for a limited time. A *hot seed* is exported from the device under an index. Repeating that index after a restore loses the funds kept under it.
- **Approvals that last an epoch** suit slow signers. But a restored wallet is then unsure for 3.6–7 days whether an old approval may still be used, against one day here.

These tell an observer something about the transaction.

- **Several shapes of transaction, and several lengths of memo,** save bytes. A plain payment then shows its numbers of inputs, outputs and parts, and its memo's length (Section 5 there).
- **The [fee ladder](../recursion/subset-closed-stamps.md).** The device signs the end of a hash chain, and a 33-byte message that reveals an earlier value raises the fee. The level reached is public. In the registry design a viewer can also compute the chain, and so raise a pending fee to its cap.
- **Hidden asset types** conflict with our aim of one shape. Notes here have a single format, which the first word of the commitment names (A.5).

The last two are matters of cost.

- **The [hypertree signature](../signing/ladder-hypertree-signatures.md)** is hash-based and spares the device from making a proof. Checking it takes 640 calls, against 330 for the preimage-proof signature, or 266 in the keyed-data mode.
- **Pruning old block proofs** would leave 2 kB per block. But the proofs add up to 25 GB per year, which is small beside 7.1 TB of bodies at 100 transactions per second (Appendix E). Doing without this frees four levels of the tower.

### Other alternatives

Each of the following could take the place of some part of the design. We say what it would gain and what it would cost.

#### Nullifiers and reading

**Tags that change with the epoch** heal, and need no recursion in the wallet. A spend shows [tags for two adjacent epochs](../sets/flat-evolving-tags.md), and the wallet itself proves that its earlier tags are absent from the epochs that have closed. A recent input takes 97 calls at 100 transactions per second and 121 at 50,000, apart from its signature check and the hashing that binds it to the signed message (Section 8 there). An older note needs extra proofs to catch up. These are visible on chain, and their cost grows linearly with the note's age. The wallet's lookups can also link a clone to a mined spend.

**Streaming a filter for each epoch** avoids those lookups, since every wallet reads the whole filter. [Forward tags](../sets/memoryless-sync-barriers.md) (Part I, Section 3 there) would be stateless and still heal. But the cell must verify a hidden child proof, which makes its circuit about five times as large. The work still grows with age, a cell takes 64 more bytes, and a validator's nullifier state peaks at about 25 times the mean under our pruning.

**Light clients with two servers.** [Our light clients](../sets/cell-light-clients.md) are not part of the rules. To skip the ciphertexts, such a wallet must hand its detection key to a detection server for good (B.8). One level adds two more servers, and the wallet's reads from those two are proved private if one of them is honest. Under replayed randomness, the two servers still see which reads repeat, and the privacy proof also allows them to learn which hosts share a viewing key. The privacy of the wallet's later payments is open. At that level, cheap spam can also crowd out a wallet's receipts.

**Paying for trie updates** needs a rule that excludes both inflation and *fee sniping*, in which a miner mines a recent block again to take its rewards. Such a rule is an open problem (A.11).

#### Signatures

**A second proof for the signatures.** One might hope to start proving before the user signs, by moving the signature checks into [a proof of their own](../signing/hidden-stock-signatures.md). A value proof drops rule A3 and the counting clauses of rules A2 and A4 (A.7), and a proof of spend authority enforces them. Both open one salted digest of the policies, messages and counters. A cell then has two proofs to upload and to merge, and the second still has to wait for the approval, so the split does not give [signing and proving in either order](../../goals.md#r6). [The sealed-cell design](sealed-cell-design.md) develops such a split, in which the value proof can precede the approval and the authority proof looks the same for any quorum.

**Signatures on chain,** as in Tachyon, need keys that cannot be linked to their owner. [A shifted ML-DSA-87 key](../keys/stock-verifier-key-shift.md) can serve, under the standard verifier. Key and signature take 7.2 kB per action, against 96 bytes with curves, so we estimate about 14 kB more for a 2,250-byte payment. The signer must be modified, the circuit must check the shift, and each shifted key is used once. After a restore, privacy holds only for transactions that one host prepared.

**SLH-DSA or FAEST inside the proof** would put a better-known signer on the device, at a high price in the circuit. [Setty](https://eprint.iacr.org/2026/1656) counts about 4,000 compressions to check SLH-DSA-128s in a circuit, and a SHA-256 compression [costs about two calls](../signing/ladder-hypertree-signatures.md) in our prover. For FAEST-EM-128f we estimate over 18,000 calls (Section I of [our signature's construction](../signing/one-call-device-signatures.md)). The preimage-proof signature, which we designed to be checked in a circuit, takes 330.

**Stateful signers, and signers with a budget,** have to count their signatures. Our device holds only its seed.

#### Proofs

**Lattice folding.** Merges can fold wallet proofs on Module-SIS in place of verifying them in a circuit, as in [the lattice-node design](lattice-node-design.md). Supply integrity then rests on a lattice assumption as well, and the proofs that wallets upload and blocks carry are longer than ours ([the conventions](../../conventions.md#our-sizes) compare them).

**Batching with no oracle in the circuit.** If each wallet proof leaves its digests on chain, validators can derive its challenges themselves, and [an aggregator can batch the remaining checks](../recursion/cross-prover-batching.md) cheaply. The proof of a batch [can be shortened](../short-proofs/short-batch-proof.md) to about the length of our block proof. The price is a permanent stub for each wallet proof. A batch's proof, long or short, cannot be merged again, and the bounds on those pages are for classical attackers and one level. For the short proof, with batches of 1,024 and read at success one half, they give about 107 bits under an assumption on multicollisions and 52 from collision resistance alone, and only 45–47 for a statement with 256-bit hashes, such as ours. [The oracle-free variant](end-to-end-theorem.md) builds a ledger of cells in this way, with a theorem from end to end on inflation, double spending and theft, for classical attackers and static corruption in the random-oracle model, given correct circuits and the other hypotheses listed there. Privacy, pruning, upgrades, liveness and the recovery of notes lie outside it.

**Standalone proofs.** A wallet proof that need not be merged can be [much shorter](../short-proofs/standalone-leaf-proof.md). It takes about 15 kB for a payment without signatures, and has a theorem in the random-oracle model. A chain of 873 Keccak calls, about as many calls as a cell makes, takes 29 kB. The theorem takes BLAKE3's compression function as the proof's oracle and needs a relation that does not call it, so it does not cover a cell of this design, which checks its signatures in BLAKE3 calls. Such payments would not be aggregated, and would stand out as a second class of transaction.

**Interaction or one-time material** makes several jobs cheaper. Wallets can [share their challenges in one session](../recursion/shared-challenge-batch-proofs.md), or prove with [a ticket registered in advance](../recursion/stub-batching-barriers.md). Co-payers who distrust one another can [balance their values under one-time masks](../commitments/masked-sum-balance.md). All three depend on something being used only once, which a cloned wallet cannot promise. A second answer under one mask, for example, can reveal a party's value.

**Cyclic recursion,** in which a circuit verifies proofs of itself, would remove the tower's fixed height. Our argument goes level by level, and says nothing at unbounded depth. [The recursive design](recursive-design.md) takes this route.

**A reference string with a trapdoor** could serve the simulator in place of the preimage of zero. That would be a trusted setup, since whoever kept the trapdoor could forge proofs and create value.

**Private proving by one server** would let a weak host hire a prover without showing it the witness. [Our two constructions](../zero-knowledge/private-server-proving.md) need a server that works at the scale of homomorphic encryption.

#### Accounts in place of notes

[A ledger of hidden accounts](thin-ledger.md), each with its own chain of debits, has much smaller records. We compute about 112 bytes per payment with no memo, or 80 after pruning. But an account's next payment has only one place to go. So any two payments that clones have pending at once collide there, which links them.

### What is forced

The design pays three conspicuous prices. Every cell carries a ciphertext, wallets read everything, and retries link. Could a cleverer stateless wallet avoid them? Lower bounds on other pages rule out the natural ways to try. Each holds only within a model, and the models' limits show where a better design might be found. We give the idea of each bound here.

For the first two, a payment is one message to an address that the payer already knows, and what it posts does not depend on the chain. Payees do not register with anyone, and no helper holds a secret. *Key privacy* means that a payment does not show which of two known addresses it went to. Our own ciphertexts carry a label that comes from a nonce and a nullifier. On one branch such a ciphertext is one message in this sense, with a random oracle and fresh randomness, if we set funding aside and count the nullifier among the payer's randomness. The anchor and the proof beside it read the chain, and so does the label of a mint (Section B.1 of the page cited next).

**A ciphertext in every transaction.** A stranger's first payment must carry a secret to the payee with nothing but the address to go on, so it is in effect a KEM ciphertext. A repeat payer could use a remembered key. But if its transaction has to look like a stranger's, it has to be just as long. So a stateless wallet whose transactions have one shape releases a ciphertext's worth of bytes with each of them. This is a sketch, from Proposition 4 and Corollary 3(b) of [the barriers for stateless wallets](../wallets/memoryless-wallet-barriers.md). It gives no number of bytes, and it bounds the released transaction, which may be more than stays on chain.

In that page's class of schemes, and given key privacy, channels save nothing if the payer must be anonymous even to the payee, or if every output must be able to serve a first contact (Theorem 2 there). If only the transaction's shape is to be uniform, there is room for a saving, and Section F there sketches how several payees could share the cost of one ciphertext.

**The scan.** Suppose that each payment carried a tag, so that the payee could look up a short list of tags and skip the rest. A stranger would have to reach one of those tags from the address alone. Then anyone who knows the address can do the same. They make trial payments in private, collect the tags, and recognize the real payments on chain, which breaks key privacy.

Theorem 7 of the same page makes this exact, and extends it to hash tables and public buckets. It needs few false hits, and it counts the table cells that the wallet or its server probes, not the bytes that the wallet downloads. It leaves open schemes with registration, and adaptive readers of tables in which each entry depends on many payments. [A sublinear scan does exist](../delivery/keyless-message-detection.md) in theory, under that page's assumptions and at unusable sizes.

**Reading every nullifier.** A wallet also has to learn whether a clone has spent its notes. It might ask a server in the clear, but asking about a value that some version has shown is a trap. Suppose that one copy of the wallet broadcasts a version that spends notes $n_1$ and $n_2$. Another copy spends $n_1$ without $n_2$, and its transaction is the one mined. Since $n_2$ is still unspent, a wallet with no memory goes on asking about it. A server that saw the first version recognizes the query, and the two versions share $n_1$, so the session is linked to the mined spend.

This is one case of Theorem S of [the barriers for stateless sync](../sets/memoryless-sync-barriers.md). Its model has wallets that look up their unspent notes in the background, in the clear. Lookups made only at the time of spending escape it.

Asking privately also takes a download that is linear in the number of nullifiers, if the servers pool their views and have unlimited computation (Theorem 13 of [the barriers for stateless wallets](../wallets/memoryless-wallet-barriers.md)). Let the nullifiers be independent, let a spent note never be reported as unspent, and let the opposite error be small. Hiding perfectly which nullifier matched then costs each session, on average, at least about 1.44 bits per nullifier, against the 256 of reading it whole. If the wallet's own nullifier is ever shown, and must not be linkable to the session, the bound rises to 40 bits per nullifier when the error and the linking advantage sum to $2^{-40}$. Schemes that rest on an oracle, on a computational assumption or on servers that do not collude lie outside this bound.

**Retries that link.** Suppose that a spend is one message, that what it reveals depends only on the note's key and the height, and that anyone can check it against the history without the wallet's keys. Whoever saw a dropped spend adds it to a private copy of the history and runs that check on every later spend. The retry is the one that fails. So the property that lets anyone prove absence also rules out healing (Theorem 6 of [the page on static nullifiers](../sets/static-nullifier-exclusion.md)).

**A record of every payment.** Even with pruning, our archives keep everything. To see why something must be kept, compare two histories. In the first, each transaction spends two notes and makes two, so the number of unspent notes stays small. In the second, one input of each is a dummy, so unspent notes pile up, and each must be recoverable from its owner's seed. If dummies are hidden, the two histories look alike, and the system has to store as much for the first as for the second.

Theorems 3 and 4 of [the barriers for pruned notes](../sets/pruned-one-time-notes.md) turn this into a bound on all that is stored, helpers' secrets included. They need the size of that state to be visible, and the privacy error to be small when summed over the whole history. The argument also lasts only while there is value left to split into new notes. What they count is mainly the data that shows a note to exist. For the data that shows a note to be spent, they give only about one bit per spend, for tokens that carry no value. So they do not bar the pruning of nullifiers.

**Expiry and fees.** If a version is certain to die at some height, then no stranger can lift it past that height. And a fee that is bid shows its level. These are sketched as F1 and F2 in [the barriers for stateless sync](../sets/memoryless-sync-barriers.md). Our goals would allow the second leak, so the public price is a choice.

Three nearby questions are open.

- In a linear diversified scheme such as ours, can payees gain anything by sharing part of a ciphertext, or is there always an unshared scheme that is as short?
- With only a random oracle, public reads and wallets that keep only a seed, must someone keep, for every spend, the data that shows a note to exist? [The barriers for private witness upkeep](../wallets/private-witness-upkeep.md) give related bounds.
- Suppose that a record on chain lets a wallet pay someone again, and that payers are anonymous or records are secret. Must that record itself be a public key?

### Barriers to replacing what curves provide

Curves also supply short digests that merge, commitments that add and proofs that can be rerandomized. The cell design does without them. The bounds below limit what a replacement can achieve at these jobs and some neighboring ones, mostly when it is built from hashes alone. None rules out a lattice construction, though the bound on value commitments applies to its size. Those in the random-oracle model do not cover hashing inside a circuit. The linked pages give the full hypotheses.

- **Set digests.** A curve gives a 32-byte digest that depends only on the set and can be merged with another. With only a random oracle, and against attackers with unlimited computation and $2^{128}$ queries, [such a digest needs over 2.1 kB](../sets/mergeable-digest-barriers.md) for about 8,200 elements, if the scheme has no setup and honest parties make $2^{14}$ queries. Merges that take hints, as Tachyon's does, are not covered.
- **Value commitments.** Suppose that the verifier reads commitments only through their sum, in a group that is given as a product of cyclic groups, such as the vectors modulo an integer that lattice commitments use. Suppose also that the proof of balance can sign any message. At 128 bits, [a densely encoded commitment of this kind needs](../commitments/value-commitment-barriers.md) over 44 bytes if 4 are summed, and over 165 if 2,048 are. Curve commitments, which take 32 bytes, are not of this form. Also, two strangers who can balance hidden values, over a channel that identifies senders, can agree on a key (Theorem 1 there). So a random oracle alone cannot do the job. [Barak and Mahmoody](https://eprint.iacr.org/2008/032) show that key agreement from one is at best quadratically secure, and [Haitner, Omri and Zarosim](https://eprint.iacr.org/2012/573) extend this limit to other two-party tasks.
- **Rerandomization.** With only a random oracle, and with no interaction or trapdoor, a proof of knowledge for a hard relation [cannot be rerandomized](../zero-knowledge/rerandomising-proof-barriers.md) so that even a malicious maker fails to recognize it, if it is zero-knowledge by a simulator that programs the oracle adaptively. The same holds for witness-indistinguishable proofs of one of two preimages, if the extractor only observes queries.
- **Sync.** If a spend publishes $W$ labels and looks up $K$ in the clear, it can cover at most $\binom{W+K}{K}$ epochs, and faster healing forces more lookups (Theorem 5 of [routed nullifiers](../sets/routed-nullifiers.md), in its model of lookups by label). [Further bounds on healing](../sets/healing-exposed-nullifiers.md) weaken for a helper that serves many notes at once, since the notes share its reads.
- **Hash-based signatures.** For signatures that open nodes of a tree and use the hash as a black box, against attackers with unlimited computation, the calls to check a quorum grow linearly with its size if its key is made without a dealer. For $t\le 8$ that bound is still below the cost of one signature of the ladder hypertree. A stateless signer that detects faults in a black-box way pays a factor of two (Theorem 14 and Proposition 15 of [the hypertree signature](../signing/ladder-hypertree-signatures.md)).
- **Recursion.** Take a proof of a preimage under a one-way function, and hide it inside another proof. If the inner proof hides statistically, no black-box reduction with classical access to the forger bases its soundness on that function or on collisions in the proof's hash (Theorem 3 of [soundness through recursion](../recursion/soundness-through-recursion.md)). The theorem's hypotheses are unfalsifiable, however, and one of them, that the function is onto, is not met with our 256-bit secrets. Deriving the challenges outside the circuit escapes it.
- **Batching.** An aggregator must show that each wallet's long public string was fixed before its challenge, and would like to check only a few of the hash calls that bind it. If a random challenge names the calls, [it must check at least 14](../short-proofs/spot-check-binding-calls.md). If the checks are independent, it needs 19 to 33, for strings of $2^{16}$ to $2^{23}$ bits. These figures are for 84 bits per challenge, to which grinding adds 44, and for honest provers that make fewer than $2^{43}$ calls, with the call as a random oracle on 768 bits and an attacker with unlimited computation. The case in which earlier answers name the calls is open.

Other pages bound [the calls needed to absorb a stranger's hashed object](../recursion/foreign-object-absorption.md), and give [five more barriers for merging](../recursion/merge-barriers.md) and [an account of what any merge has to do](../recursion/release-then-absorb.md).

### The eight conjectures and this design

Those barriers are proved in restricted models. [Chapter 13](../../13-open-problems.md) asks the same questions of every post-quantum assumption, in eight conjectures, all of them open. The cell design depends on none of them, and the table shows how it manages without each object.

| Conjecture | The object that one would like | What the cell design does | What that costs |
|-|-|-|-|
| 1 | Merging hidden proofs with no verifier in the circuit | A merge proof verifies its children | About 9 core-ms per cell in large batches |
| 2 | Rerandomizing a proof without proving again | A wallet proof hides, and contains no other proof | Aggregates do not hide how they were made |
| 3 | Proved soundness at any depth | A fixed tower | The recursion heuristic, once per level |
| 4 | A short digest that depends only on the set | A Merkle tree of statements | The tree's shape and its cuts show |
| 5 | A short value commitment that strangers can add | A running balance, passed through links | Co-payers learn the balance where their ranges meet |
| 6 | Oblivious sync under pruning | Anyone proves absence after broadcast | Someone keeps an index, and retries link |
| 7 | Cheap batching of independent provers | Each wallet proof is verified separately, in the circuit | 1,393 calls per wallet proof |
| 8 | Private delegation to one server | The host proves | A hired prover sees the witnesses of its cells |

## Appendix G. The prototype, its tests and related work

### What is built and tested

[The Rust prototype](../../code/shared/cell-prototype/README.md) proves the cell relation, with the preimage-proof or the line signature checked inside it, merges the proofs up the tower and makes a block proof. It also has the ledger, the tries, delivery under two KEMs, and a model of the wallet and the device. It needs AVX-512 with GFNI. It builds in either hash mode, and the tests below are for the standard mode unless they say otherwise.

**The cell and the ledger.** Seeing an attack fail says little, since the attack may simply be wrong. So the prototype's checks have names and can be deleted, and [each attack runs twice](../../code/shared/cell-prototype/cell/tests/attack/mod.rs). It must fail against the full rules, and succeed once the checks that should stop it are gone. One attack, for example, tries to burn a victim's note by publishing its nullifier on the attacker's own dummy. It is rejected, and it goes through when the circuit stops checking the nullifier.

The suite has [168 such attacks](../../code/systems/cell-design/tests.out). All behave in this way, both with an ideal stand-in for the proof system and with real wallet proofs, which are not merged in this test. Each of the 151 named checks that the suite reaches has an attack. That is a count of names in the code, so it would not reveal a rule that has no check.

Honest flows run on real proofs too, with quorums of 3 of 5 and 15 of 15, co-payers, cuts, new versions and reorganizations. [One test](../../code/shared/cell-prototype/end-to-end/src/lib.rs) joins the signature, the tower, either KEM, the tries and the mempool, with pruning off. For Lemma T, [a search](../../code/shared/cell-prototype/cell/tests/flows.rs) runs the circuit's code, with ideal signatures, over the choices of policy, scope and signer in a transaction of four actions. Among 2.3 million cells it finds no spend that escapes approval.

**The tries.** [A model checker](../../code/shared/cell-prototype/exclusion/tests/model_check.rs) explores the validator's rules on small sets of nullifiers, with reorganizations, and detects each of 21 deliberate changes to its form of those rules. [A full run](../../code/sets/static-nullifier-exclusion/keyed-data/model_check.out), with the tries of the keyed-data mode, covers 4.3 million states and 2,200 random chains, and finds no nullifier filed twice. The circuits are tested by attacks as above, and by [a chain with real proofs](../../code/shared/cell-prototype/exclusion-proofs/tests/chain.rs).

**Delivery.** Our diversified KEM and wrapped ML-KEM-1024 both run. With set L34, [65 attacks on delivery](../../code/shared/cell-prototype/delivery/tests.out) are rejected. Two implementations that differ would strand payments, so we compare three. One in C [agrees with the Rust code](../../code/shared/cell-prototype/delivery/tests/gauss.rs) on 10,000 cases, and [one in Python](../../code/shared/cell-prototype/delivery/c/reference.py), written from the defining text, matches the 20 vectors of A.3 that come before the edge vectors. A few vectors are a weak defense, since some errors change few outputs. A.3 therefore asks for a self-test, and reports how it fares against planted faults.

On three builds for x86-64, [taint tracking](../../bench/ct/README.md) finds in decryption no address that depends on the key or the ciphertext and a single branch, which tests bits that the decoder has cleared. For L35 it also finds masked loads in the AVX-512 builds, which we assume read their whole operand. B.4 says what it misses.

**The wallet and the device.** A fuzzer generates *worlds*, which are random histories with malicious hosts, co-signers, payers, viewers and provers. They include enrollment, the detection server, shadow proofs (B.8), rewinding of the cache and changes of branch. It checks, for example, that no funds are lost, that the device's screens tell the truth and that the cache never changes the result of a scan. It finds no violation in [600 worlds](../../code/shared/cell-prototype/wallet/worlds.out) with ideal proofs, signatures and KEM. Nor does it in [40 worlds](../../code/shared/cell-prototype/wallet/crates.out) that run through the real circuit and wrapped ML-KEM-1024, or in 4 that also use real proofs. B.13 reports the tests of retries, in which some payments are made twice.

To see how much that is worth, we delete in turn each of the 453 checks that six worlds reach. Within 40 worlds the fuzzer [notices 308 of the deletions](../../code/shared/cell-prototype/wallet/mutants.out) and misses 145. [Cases aimed at each](../../code/shared/cell-prototype/wallet/aimed.out) notice 136 of those; another rule covers each of the remaining nine. Because two of the 145 put a visible mark on filler and on sent records, the fuzzer is no evidence for privacy.

**Privacy** has tests of its own. In [114 left-or-right games](../../code/shared/cell-prototype/wallet/games.out), the wallet's model builds one of two requests that should look alike, on the ideal KEM. With 300 samples on each side, statistical tests see no difference, which rules out only gross leaks. The same tests do see something that we do not claim to hide. In the model, a lone payer shuffles its payees among the cells, while each co-payer's cells have fixed positions. So in a two-cell transaction, a payee can tell a joint payment from a lone one by which cell pays it, with advantage one half.

For the proof system, [a test on a small circuit](../../code/shared/cell-prototype/prover/tests/basic.rs) takes a proof and a second witness for the same statement, and solves for masks under which that witness gives the same messages and the same opened columns.

The attacks under repeated randomness, on the signer (A.4) and on the prover (C.12), have one shape. Two runs derive the same masks and then meet different challenges. This suggests a rule for every part of such a system, of which the signature's rule SR5 is one case. A derived secret must be bound to the full parameter set, to the build of the program and to everything that the run sees.

### Where the prototype departs from the rules

- The price moves by at most an eighth every 8 blocks, in place of the rule of A.9. That rule has [scripts of its own](../../code/systems/cell-design/README.md), which check its bounds and simulate it under load.
- Transparent items are stand-ins with an ideal signature, and have no weights. The txid and sighash trees, and the identifiers on the wire, have a byte form of the prototype's own (A.6).
- The depth of a block's subtree is fixed, so older blocks' roots are never padded to a new depth (A.5).
- The signer runs on the host. Its build digest is the hash of the running program, and the caller supplies the randomness that rule SR5 has the device draw. [The same signer as firmware](../../code/signing/one-call-device-signatures/device/) runs on an emulated Cortex-M4, without the commands and screens of B.10.
- In the circuit crates, $H_2$ is SHAKE256 with the tag as a prefix, in place of cSHAKE256.
- The prover makes a new seed for every attempt, by hashing its bytes and the attempt's number with $H_2$, while that of A.3 keeps one key and numbers its attempts under it.
- The number $\mathrm{alg}$ is a parameter of the build. Nothing ties it to the verifier in the circuit, as A.3 does, and keys hash the scheme's name in its place.
- The registry digest hashes a BLAKE3 digest of each circuit's shape and matrices, in place of $M$ in full. There is one registry, and stamps do not carry its number (A.8).
- A node in the tree of a merge or update proof may pass on its left value unhashed, so that idle slots leave no leaf. A.8 has a complete tree. Lemma A′ of [the page on the standard mode](cell-standard-blake3-mode.md) covers both forms.
- The tries have a further rule, which raises $\kappa$ by one digit at a later height, and two of the model checker's 21 changes concern it. The cap on update items takes the keyed-data mode's $B_c$ in both modes (A.11).
- The mempool relays single versions. It has no relay of aggregates, absence paths or side blocks (A.10).
- There is no compact viewing key. The keys $ovk$, $chg$ and $iv$ come straight from $vs$, and not through $vr$ (B.3).
- The test that an account's member values are distinct reads only $ak$ and $vb$, and skips the upgrade words. A shared account's index is a small integer (B.2).
- The model of the wallet has its own form of the retry rules (B.7) and of the root in a payer proof (B.8), and its device shows a request on one screen. The press rule has a model of its own (B.10).

The line signature of Appendix E puts data in BLAKE3's key, so it lies outside the standard mode.

### Open points

Beside the open problems of the main text, some smaller things remain.

- **The models do not meet.** The symbolic model of the ledger treats hashes as free constructors, which is more than we assume. The theorems that start from the circuit's assignments reach supply and pruning on real digests, and stop short of spend authority (C.12). No model covers the paging of named lines, relay, or joint sessions under the retry rules. Enrollment and the detection server run only in the fuzzer's model, under rules that differ in detail from the text (B.13).
- **One implementation.** Only the KEM, the signer and the proof system's verifier have more than one, and the second verifier runs on the sealed-cell design's circuits (C.12). So no test shows that two programs would read every message in the same way, and the tests of relay, delivery and the wallet are of the prototype's own forms of those rules.
- **Faults in the prover.** It is open whether a wallet proof still hides if a fault strikes while the host's random generator is dead.
- **A full note tree** is not covered by any rule. At the depths of A.2, it takes $2^{21}$ epochs to fill.

### Related work

**The ledger.** Notes, commitments and static nullifiers come from Zerocash, by [Ben-Sasson et al.](https://eprint.iacr.org/2014/349) The action, with its output bound to the nullifier beside it, is Orchard's, as given in the Zcash protocol specification. Tachyon also has [a signed maximum for the fee](../../goals.md#r8). Zexe, by [Bowe et al.](https://eprint.iacr.org/2018/962), and Zswap, by [Engelmann, Kerber, Kohlweiss and Volkhov](https://eprint.iacr.org/2022/1002), build on proofs that are simulation-extractable. Here every input is signed, dummies included, and the signatures do most of that work (C.8). [Chalkias et al.](https://eprint.iacr.org/2025/921) hide an account's policy inside a proof, and [Boneh and Komlo](https://eprint.iacr.org/2022/1636) give threshold signatures whose quorum is hidden from everyone but a tracer.

**Absence after broadcast.** The closest design is PlasmaBlind, by [Daix-Moreux and Zhang](https://eprint.iacr.org/2026/634), in which an aggregator proves each nullifier's absence and insertion. The mutator sets of [Szepieniec and Værge](https://eprint.iacr.org/2023/1208) pair a root with a window. [Li et al.](https://eprint.iacr.org/2022/1672) and [Wang et al.](https://eprint.iacr.org/2023/1222) insert a queue of commitments into a tree in batches, and [Light Protocol](https://github.com/Lightprotocol/light-protocol) does so for nullifiers. Vault, by [Leung, Suhl, Gilad and Zeldovich](https://eprint.iacr.org/2018/269), shards a ledger's state. [Christ and Bonneau](https://eprint.iacr.org/2022/1478) show that a small global state forces frequent updates to users' proofs, and discuss servers that would supply them. Our paths are made after broadcast, so wallets have none to update. Bonsai, by [O'Grady, Meier and Policharla](https://eprint.iacr.org/2026/1987), takes another route, with accounts, in which validators store no nullifiers at all.

**Addresses and delivery.** Diversified addresses come from Sapling and Orchard. [Liu and Tromer](https://eprint.iacr.org/2021/1256) issue fresh LWE keys under one secret, as our diversified KEM does. [Grubbs, Maram and Paterson](https://eprint.iacr.org/2021/708) study the anonymity of post-quantum KEMs, and [Choudhuri et al.](https://eprint.iacr.org/2026/015) treat correctness when the sender is malicious. [Pu, Thyagarajan, Döttling and Hanzlik](https://eprint.iacr.org/2023/1148) and [Mikić, Srbakoski and Praška](https://eprint.iacr.org/2025/112) build stealth addresses on lattices. The invoice nullifier has relatives in [Goldberg et al.](https://eprint.iacr.org/2026/474), who find notes at locations derived from a secret, and in Shielded CSV, by [Nick, Eagen and Linus](https://eprint.iacr.org/2025/068), where coins are handed over off chain.

**Wallets that can be reset.** [Yilek](https://eprint.iacr.org/2009/474) makes encryption safe on machines that repeat their randomness, and [Abdolmaleki et al.](https://eprint.iacr.org/2026/1036) study resetting attacks on non-interactive zero-knowledge provers. [Kaptchuk, Miers and Green](https://eprint.iacr.org/2017/201) use a ledger to give state to a stateless device. [Arapinis, Gkaniatsou, Karakostas and Kiayias](https://eprint.iacr.org/2019/034) model hardware wallets, [Hu](https://eprint.iacr.org/2023/062) builds a stateless post-quantum deterministic wallet, and [Cinal](https://eprint.iacr.org/2026/872) asks what privacy survives a revealed viewing key in Zcash, Monero and Firo.

**Other ways to merge.** Several works bear on the alternatives of Appendix F. [Boneh and Chen](https://eprint.iacr.org/2024/257) fold on lattices in LatticeFold and in [LatticeFold+](https://eprint.iacr.org/2025/247). [Bünz, Mishra, Nguyen and Wang](https://eprint.iacr.org/2024/474) and [Bünz, Chiesa, Fenzi and Wang](https://eprint.iacr.org/2025/753) accumulate with hashes alone. In Symphony, [Chen](https://eprint.iacr.org/2025/1905) keeps the Fiat–Shamir hash out of the circuit, and [Aardal et al.](https://eprint.iacr.org/2024/311) keep each signature's salt outside the proof when they aggregate Falcon signatures. [Chiesa, Guan, Samocha and Yogev](https://eprint.iacr.org/2023/1646) and [Campanelli, Fiore and Pancholi](https://eprint.iacr.org/2025/1413) study soundness at depth, and [Fiore and Nitulescu](https://eprint.iacr.org/2016/112) study extraction when other oracles are present.

The sources for this page are [the Lean proofs](../../lean/systems/cell-design/README.md), [the scripts for the price rule and the costs](../../code/systems/cell-design/README.md) and [the prototype](../../code/shared/cell-prototype/README.md).
