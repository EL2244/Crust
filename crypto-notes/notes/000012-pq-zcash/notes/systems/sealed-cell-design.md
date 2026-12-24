# The sealed-cell design: separate proofs for value and spend authority

In Zcash, a spend comes with a proof and a signature, and neither reads the other. They are tied by a *rerandomized key*, a one-time disguise of the owner's public key: the proof shows that this key belongs to the note being spent, and the signature is checked under it. So a wallet can prove and sign in either order, and a threshold signature looks like any other. Our hash-based signature has no such disguise, and [the cell design](cell-design.md), our ledger built from identical cells that each spend two notes and create two, therefore checks it inside the proof. Proving then has to wait for signing, and a quorum of more than two shows on chain.

This page asks how much of the separation hashes can recover. The idea is to put a fresh hash *commitment* where the rerandomized key stood, and to open it in two proofs. A *value proof* opens it and checks notes and amounts. An *authority proof* opens it and checks signatures. Different parties can make the two, in either order, and the authority proof looks the same for one signer as for fifteen. The proofs in a block are then merged into a 60 kB block proof, which this design calls a *seal*.

The split buys separate provers, a value proof that need not wait for the approval, and an argument for the coin supply that reads no signature. The recursion inside the authority proof buys hidden quorums. Neither buys speed. A payment with two inputs takes 114 kB of proofs and 0.21 s to prove, five sixths of it after the user's approval. A variant that keeps the other rules but checks the signatures inside a single proof takes 59 kB and 0.07 s, like the cell design, and hides quorums only up to two. In bytes and in proving time on one core, the split becomes the cheaper of the two at nine inputs.

We prove the ledger safe *given witnesses*, which means that the theorems take each accepted proof's witness as handed over. The step from proofs to witnesses is a heuristic. If it loses nothing, the circuits are correct and the hashes are ideal, our bounds give 121 to 126 classical bits, depending on how the length of hash inputs is charged, and about 62 quantum bits, counted in queries. We also prove privacy up to a stated list of leaks, for the bytes that wallets send, against attackers who can ask for a key only when it is made. The proof covers classical attackers, and quantum ones with two of the four KEMs, though not with our faster decryption for ML-KEM. That proof is under assumptions on the hashes, the KEM, the provers and what a wallet's code reads, and its list for wallets that check every block relies on the heuristic too.

The main text explains the design, its costs and its assumptions, and [Chapter 11](../../11-designs.md) sets it beside the other eleven. The appendices hold the specification, the proofs and the measurements.

## The design

### Cells, policies and devices

As in the cell design, a transaction is a row of identical *cells*. A cell has two *actions*, each of which spends one note and creates one. An action with nothing to spend takes a dummy of value zero. Every cell also carries one KEM ciphertext, which can deliver a note to a payee. Our *reference payment*, with two inputs, a payee and change, is one cell.

Notes follow Zerocash, by [Ben-Sasson et al.](https://eprint.iacr.org/2014/349), and its successors Sapling and Orchard. Spending a note publishes its *nullifier*, which is *static*: a note has one for life. In [Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, nullifiers evolve instead. Actions come from Orchard. So does the way to make notes unique, which is that each new note contains the nullifier published beside it.

Every note belongs to a *policy*, which says that $t$ of $n$ listed keys must sign, with $n\le 15$. A single owner has a 1-of-1 policy. Each key lives on a *device*, which stores only a seed and signs once its user approves. An untrusted computer, the *host*, drives the device and makes the proofs.

The device signs by proving that it knows a BLAKE3 preimage. This [preimage-proof signature](../signing/one-call-device-signatures.md) keeps no count. With the cell design's parameters it takes 16 kB, and a circuit checks it in 330 *hash calls*, or BLAKE3 compressions.

### One commitment, two proofs

Each cell publishes a commitment $\mathrm{rk}$, made with fresh randomness, to the policies of its two inputs.

The value proof, P, covers one cell. It shows that each input of nonzero value is in the tree of notes, that the nullifiers and amounts are right, and that $\mathrm{rk}$ opens to the inputs' policies. It takes 158 hash calls and verifies no other proof. It reads no signature, so it can be made while the user is still looking at the device.

The authority proof, Au, covers the whole transaction. It shows that every cell's $\mathrm{rk}$ opens to policies whose quorums have signed the transaction. It reads no note, so its prover learns the policies and who signed, but no amounts.

![Notes feed the value proof P, and the device's signature feeds the authority proof Au. Both open the commitment rk in the signed body. A tower merges them into a seal, which validators check.](figures/sealed-cell-design-1.svg)

Because the commitment binds, the two proofs speak of the same policies. Because it hides, an observer learns nothing about them from it. This is the kind of split that [Bowe et al.](https://eprint.iacr.org/2018/962) make in Zexe, where commitments tie two halves of a relation. Appendix J has more related work.

The split also separates two security arguments. *Spend authority*, that only approved spends pass, needs both proofs. *Supply integrity*, that no value is created, never uses a witness of Au. It rests on neither the signature nor the logic of quorums, although it does rest on the circuits that verify Au during merging.

### Balance without adding commitments

Hash commitments cannot be added up, so the cells pass a running sum from one to the next. Suppose that the fee is 1, the first cell spends 10 and creates 3, and the second spends 2 and creates 8. The sum starts at $-1$, the first cell takes it to 6, and the second takes it to 0. The transaction publishes a commitment to the 6, called a *link*, and both value proofs open it. The two ends are public, so the transaction balances, and the 6 stays hidden.

### Hiding the quorum

A circuit with room for fifteen signatures would make every single owner pay for fifteen. Instead, Au checks one signature and verifies one hidden *child* proof.

For a single owner, the child is an empty proof. For a 2-of-3 account, the child checks the first signature and reports that this policy needs one more, from a later position in its list of keys. Au checks that one. The child can check up to four signatures, so two proofs serve any quorum up to five. Beyond that the proofs form a chain, one longer for each further signature. Only the last proof is published, and it always takes 71 kB.

So the bytes hide $t$ and $n$, but the proving time grows with $t$. A 2-of-3 payment takes about 0.4 s to prove, and a 15-of-15 payment about 2.1 s.

The child can also hold the signatures of an owner's other accounts, or the proofs of other parties in a *joint transaction*. Up to 16 parties prove their parts in parallel, and one of them joins the parts, in about 0.5 s for two parties and 2.3 s for eight. A joint transaction only batches payments. The parties cannot fund an output together or hold each other to a payment, and they see each other's nullifiers before it is sent.

### One statement for each transaction

In Tachyon, a proof can be *lifted* to a newer *anchor*, the state of the note tree against which its inputs are proved. Here we lift nothing. On a given chain, a transaction's id fixes what its proofs must say, even if the fee changes. Three rules make that workable.

**One signed height.** A transaction names a block height $h$. That block is its anchor, and it can be mined only in blocks $h+11$ to $h+64$. A payment that is sent promptly thus has about an hour, at 75 s per block. It cannot be canceled in that time, and if it expires it must be approved again.

**A pinned block.** A device has no clock and cannot see the chain, so a malicious host could name a height years ahead and hold on to the approval. The signature therefore also covers the hash of block $h-32$, the *pinned block*. Nobody can know that hash before the block exists. So the approval expires at most $32+64=96$ blocks after it was given, whatever the host claims.

A quorum that is spread around the world needs longer. An account can be made *slow* when it is created, and may then pin block $h-1{,}216$ or $h-8{,}192$ instead. It *post-dates* a payment by picking an $h$ in the future, and has about a day or a week to collect its signatures. A shared account can be slow only if its quorum is a majority, and a quorum that cannot sign within its account's window cannot spend.

We call the three choices of pinned block *classes* 0, 1 and 2. A joint transaction always uses class 0. The statement of Au covers all three blocks and hides which one was signed, although the moment at which a payment is sent can hint that it was post-dated (C.8). A transaction with no cells, which moves only public, or *transparent*, coins, has no pinned block.

**Fee gates.** The fee $\varphi$ follows from the size of the transaction and a signed multiplier, a power of two up to 32. By default the first cell also commits to two extra amounts, $\varphi$ and $3\varphi$, and its value proof shows that the change output can afford either. So the wallet must have $3\varphi$ to spare. We call the two commitments *gates*. To raise the fee, the host publishes a 65-byte *token* that opens one. Validators check the opening outside the circuit, give the extra amount to the miner, and write the deduction into the change note's leaf in the tree.

If the fee is 5 and the change is 100, opening the second gate makes them 20 and 85. No proof or signature changes. The two steps up are called *rungs*. The token is the only effect of a transaction that is not signed, and the device shows its user the most that it can cost. Only the host that built the transaction can open a gate, but anyone can strip the token off again.

### The seal

What a proof vouches for is summed up in a short hash, a *fact*, which a validator recomputes from the transaction's body. Anyone can merge proofs in the *tower*, a fixed stack of recursive proofs that gathers their facts into a Merkle tree. Every proof carries a *rank* and verifies only proofs of lower rank, which bounds the depth.

Near the top, the tower puts the wanted facts in order of transaction id, and a zero-knowledge step hides everything below it. The seal is a short proof of that step. So an honestly made seal is *history-free*: it shows the set of transactions, and nothing of how they were merged or which were dropped on the way.

A block holds at most two seals. It may also hold up to 16 reference payments with *bare*, unmerged proofs, so that at low traffic a miner need not prove at all.

### The life of a payment

The host builds the transaction, drawing its randomness from a hash of fresh bytes, a secret key and the whole request. It writes the inputs into a *log* of pending approvals. The device recomputes its cells and shows every outflow. It refuses to sign if more value would leave than the named payments, its share of the fee and the highest rung.

Meanwhile the host makes P, or hands the notes and the nullifier key to a delegate who does. A post-dated or joint payment may first have to wait for its anchor block. After the approval, the host makes Au and sends everything, and a miner seals the payment or carries it bare. Any copy of the payee's wallet finds the note by trying to decrypt every cell. It can spend the note 11 to 18 blocks later, once it has read every block.

The host's files are only a cache, with one exception: the log. A host that has lost its log can *pay twice*, by retrying a payment with other notes while the first try is still valid. That window lasts up to 54 blocks by default, 86 for a post-dated payment and 96 under a malicious host. On a slow account it lasts a day or a week. Losing the log also adds some leaks (C.5). To restore a shared account, its members need its description as well as their seeds.

## Costs

### Proofs

The table sets four provers side by side on the reference payment. The *joined variant* is only a benchmark. It makes P and Au one proof, and so isolates the price of the split. [The hash-node design](hash-node-design.md) follows Tachyon's architecture with hash-based recursion, and the hidden child and the seal come from it.

|  | Sealed-cell | Joined variant | Cell | Hash-node |
| --- | --- | --- | --- | --- |
| Proving | 0.21 s | 0.18 s | 0.07 s | 0.19 s, or 0.59 s for old notes |
| Of that, after approval | 0.17 s | 0.18 s | 0.07 s | 0.19 s |
| Proofs uploaded | 114 kB | 73 kB | 59 kB | 71 kB |
| Each further cell | 43 kB, 0.035 s | – | 59 kB, 0.07 s | No bytes, 0.19 s |
| A relay's check | 2.5 ms | 1.9 ms | 0.73 ms | 2.3 ms |
| Merging, per payment in a block of 512 | 24 ms | 17 ms | 10 ms | 16 ms |
| Making the block proof for one payment | 0.72 s | – | 0.16 s | 0.68 s |
| Block proof | 60 kB | 60 kB | 60 kB | 60 kB |

The sealed-cell design costs about two to three times as much as the cell design to prove, upload and merge, and 3.4 times as much to check. Against the joined variant, which keeps the hidden child, the split accounts for a factor of 1.6 in upload and 1.4 in merging.

The times are for one core of a server processor (G.1). All four designs run on one prover, and series of runs differ by about a tenth (G.2).

The provers, and the verifier that we time, run only on x86 with AVX-512, and merging also needs the instructions for GFNI and wide carry-less multiplication. Without them a payment takes 0.40 s. On an emulated Cortex-M4, signing takes 70 million cycles (G.7).

At 100 payments per second, merging would take about 175 core-seconds per block. Only single transactions are gossiped, so every relay would receive about 1 TB per day. The note tree, at its starting depth, has room for 218 payments per second. At its greatest depth two seals could cover about 3,500, by a dry run that plans the merges without proving them. That is far short of [the goal of tens of thousands](../../goals.md#r32), and the largest block that we have sealed has 1,536 payments. If no miner seals, the chain carries 0.21 payments per second.

### Delivery

An address contains a KEM public key. Two addresses with the same key visibly belong to one wallet, but each further key adds a trial decryption to the wallet's scan. The design leaves a slot for the KEM, with no default, and we fill it in four ways (Appendix D).

Two of them wrap ML-KEM-1024, and our wrapper settles on eight keys per wallet. Two addresses of a wallet then share a key one time in eight, and among any nine addresses some two do. The *plain* form sends the ML-KEM ciphertext as it is. The *padded* form recodes it as a uniform-looking string, 120 bytes longer, so that a cell with no payee can simply carry random bytes.

The other two are parameter sets of [our *diversified* KEM](../delivery/lwe-diversified-addresses.md), in which one secret key serves any number of addresses, unlinkable under Module-LWE. Its eight-sample set, D87, reduces with a large loss to the Module-LWE instance of ML-DSA-87. Its Gaussian set L34 uses parameters of our own. D.3 compares the assumptions.

|  | Plain ML-KEM (MK) | Padded ML-KEM (MKs) | Diversified (D87) | Diversified (L34) |
| --- | --- | --- | --- | --- |
| Two addresses of a wallet link | 1 in 8 | 1 in 8 | No | No |
| Address, in bytes | 1,667 | 1,667 | 2,563 | 1,507 |
| Body of a payment, in bytes | 2,407 | 2,527 | 3,175 | 2,279 |
| Scanning a cell for one account, with AVX2 | 52 µs | 65 µs | 436 µs | 74 µs |

The *body* is the transaction without its proofs, and it stays on chain. Most of it is the ciphertext and a 512-byte memo field. We estimate that a merged Tachyon payment with neither takes [0.77 kB](../../code/shared/tachyon-sizes) on chain. The ML-KEM scans use our own code for its inner encryption scheme. Through the standard's calls they take 2 to 21 times as long, by the library (D.3).

Every wallet that spends must scan everything. At 100 payments per second the bodies come to 20–27 GB per day, and restoring a wallet over one year of chain takes 7–10 TB and 15–127 core-days of scanning, depending on the KEM (G.6). The thinner scans of D.9 and D.10 miss payments, leak or need state. A wallet that only watches can hire a server to scan, but that server sees, links and can omit its payments.

Miners and relays may drop ciphertexts after 1,280 blocks, or 27 hours. So a wallet that is restored from its seed, or has merely been offline for longer than that, may need an *archive* before it can spend. Nobody is paid to keep one, and without one such a wallet's funds are out of reach.

### Pruning

A static nullifier must be checked against all of history, but not every validator has to store that history. Following [Reyzin, Meshkov, Chepurnoy and Ivanov](https://eprint.iacr.org/2016/994), each header commits to the root of a trie over all nullifiers, and the hash paths for a block's nullifiers are served beside it. A validator that neither mines nor relays transactions checks those paths, and keeps no nullifiers at all (Appendix E).

This trades disk for traffic. After ten years at 100 payments per second, a miner keeps 2.2 TB of nullifiers. A pruned validator instead downloads 10 MB of paths per block, or 4.4 TB per year, and checks them in 0.07 core-seconds per block. These figures are scaled from a trie of $2^{26}$ keys held in memory (E.5).

It is weaker than Tachyon's pruning, where miners prune too. A pruned validator also needs an archive to join, and trusts proof of work for the history that it skips. And it must pause while a block is withheld from it. In a toy model, an attacker with 10–33% of the mining power keeps it paused for 11–49% of the time (E.8).

## Which of Tachyon's features return

| Goal | Cell design | Sealed-cell design |
| --- | --- | --- |
| [Signing and proving in either order](../../goals.md#r6) | No | For the value proof |
| [Threshold custody](../../goals.md#r12) | Thresholds above two show | Up to 15-of-15, hidden in bytes |
| [Raising the fee after signing](../../goals.md#r8) | With a new proof | By two rungs, with no new proof |
| [Proving again at a later anchor](../../goals.md#r7) | For up to a day | No |
| [Merging by anyone](../../goals.md#r26) | The block shows a map of the merge | The seal is history-free, but merged proofs are not gossiped |
| [Validators that prune](../../goals.md#r30) | Off at genesis | From genesis, except for miners and relays |
| [Finding payments without a scan](../../goals.md#r28) | No | No |
| [A device that never proves](../../goals.md#r5) | No | No |

Both designs also have a known property of Zerocash-style nullifiers: a payment that is broadcast but never mined links to any later spend of the same notes. And the seal's 60 kB stands against 17.7 kB for Tachyon's block proof.

## What it rests on

### Safety, given witnesses

Suppose that every accepted proof comes with its witness, and that the chain is validated from genesis. Then no value is created in the shielded pool and no note is spent twice, unless someone finds a hash collision or a preimage of zero (Theorem S of B.2).

Now take an account that was set up correctly, with fewer than $t$ leaked keys, fault-free devices, and users who check their screens and keep the other duties of A.8. Unless someone also forges a signature, it spends nothing without an approval, and loses no more than the screens showed (Theorems A and B of B.3). Its approvals expire as promised, if the header hash is a classical random oracle (Theorem H of B.3). The issuance schedule and the transparent pool are parameters of these theorems. Lean proves most of their deterministic core, and its hypotheses hold together on one example chain with real BLAKE3 digests (B.9).

The signature is itself a zero-knowledge proof, in which random masks hide the key, and the same masks under two different challenges reveal it. So the device derives its masks from a hash of everything that could change a challenge, including all the code that runs. A signer that hashes only part of its code can lose its key to a stuck random source and a software update (A.10).

### From proofs to witnesses

A circuit that computes its own challenge hash leaves the random-oracle model, as [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) and [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) show in different ways. So recursive proofs [assume extraction](../../07-recursion.md). The usual assumption is that the argument stays knowledge sound when a hash replaces its oracle, as [Chiesa, Ojha and Spooner](https://eprint.iacr.org/2019/1076), [Bünz, Chiesa, Mishra and Spooner](https://eprint.iacr.org/2020/499) and [Bünz et al.](https://eprint.iacr.org/2020/1618) assume of theirs. For us it would give only asymptotic supply integrity, for a variant of the design with randomly keyed hashes (B.5).

To get numbers we use the *recursion heuristic* of the cell design, with ranks for its levels. It says that, one rank at a time, an attack has a counterpart, nearly as good, that treats that rank's hash as a random oracle. From the counterpart we can extract that rank's witnesses, and move down. This is close to assuming the conclusion, and up to the terms of the bound it is equivalent to it. What Theorem T2 of B.5 adds is the accounting: how many layers an attack must cross, and what is lost at each.

The accounting covers one fixed set of circuits and one parameter set of the signature, and it makes four more assumptions.

- The circuits are correct, so that their constraints express the stated relations.
- The hashes act as random oracles, also where a circuit uses them to fold its children's claims. That includes [BLAKE3 under public keys](hash-modes.md). The signature's key function is one-way at its generic level, which is more than the 128 bits that BLAKE3 claims.
- Nobody knows the *simulation trapdoor*. In the manner of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010), our zero-knowledge circuits also accept a preimage of zero in place of a witness, which [lets a simulator prove anything](../../08-zero-knowledge.md). Nobody generates such a secret, since the target is a public constant, but whoever found one could forge proofs.
- Each round of the proof system errs with probability at most $2^{-132}$, by the formula of B.13. That figure includes *grinding*, a small proof of work before a challenge.

That formula relies on our [seeded-pin theorem](../short-proofs/seeded-polynomial-pin.md) for the last Reed–Solomon test in each proof. Published bounds [give](../../code/short-proofs/reed-solomon-polynomial-multipliers/published_bounds.out) a weaker guarantee for the same protocol, 29 to 42 bits in the weakest round of P and of the seal. Proofs that do without the theorem are 17% larger for a payment and 24% larger for a seal (B.13).

On this page, "125 bits" means that our bound on an attacker's success reaches 1 at $2^{125}$ work, in these ideal models. With no loss in the heuristic, [we compute](../../code/systems/sealed-cell-design/integrity_bits.py) the following.

|  | Uses of the heuristic | Classical bits | Quantum bits |
| --- | --- | --- | --- |
| Supply integrity | 19 layers | 125.6 | 62.5 |
| Spend authority | 40 layers, and one for the signature | 125.0 | 62.0 |

That is a little below the 128 and 64 bits of [profile P1](../../conventions.md#security-bounds), which our 32-byte digests aim at. The table charges a long hash input by its blocks, which is a further heuristic. If each input counts as one query, the classical figures are 122.0 and 121.5. The bounds also shrink slowly as the work falls. For supply integrity on a chain of $2^{40}$ cells, the bound reaches $2^{-20}$ at 107.7 classical and 47.7 quantum bits, and its quantum form keeps a term of $2^{-45}$ at no work.

The quantum figures count queries rather than gates. They need the recursion heuristic for a class of quantum machines that record a query for the price of a call (B.11), and the hypotheses in H.1 of [the standard-parts design](standard-parts-design.md).

The bound on spend authority is for devices that follow the specification and make $2^{66}$ signatures in all. It leaves out transparent signatures. For classical attackers the expiry of approvals has the same bits, again apart from transparent signatures, if the header hash is a random oracle that no circuit evaluates (Theorem T4 of B.11). Taken alone, and with each input counted as one query, the signature has [125.9 classical and 65.4 quantum bits](../../code/systems/sealed-cell-design/signature_bits.py), even at $2^{64}$ signatures per key (B.12).

Can the heuristic be avoided? For supply integrity alone it can, thanks to the split. Appendix K moves the value proofs to [a system with no oracle inside any circuit](end-to-end-theorem.md). Given correct circuits, random oracles outside them, a generic cost for collisions of the hash inside them, and assumptions on the layout of the new proof and its seals and on the cost of rewinding, it proves for one branch, and for nodes that check the chain from genesis, a bound that reaches 1/2 at an estimated 113–123 classical bits (K.4). At the 113-bit end, it adds about 450 bytes per payment at 100 payments per second, and 1,290 at one per second (K.5). It must be chosen at genesis, and it slows proving, gives up the merging of value proofs, and weakens spend authority and privacy.

### Privacy

Theorem P of C.4 says that, to an attacker who can ask for a key only when it is made, the bytes sent by honest wallets show only a stated list of things. The list includes the number of cells, the height, the fee, transparent items, repeated nullifiers and what each shown key or role adds (C.5). Which notes are spent, the payees, the amounts, the policies and the class of the pinned block show only through that list. The theorem covers classical attackers with any of the four KEMs, and quantum ones with L34 or with plain ML-KEM through the standard's calls.

The proof models the hashes outside circuits as random oracles. It assumes that BLAKE3 is a PRF (for our figures, at more than 128 bits), that no commitment value is too likely, and that a preimage of zero exists for the simulator. It also needs provers that are complete and zero knowledge, and wallets that run only the tests and send only the values that it models. Payees and amounts rest on the KEM as well, and so on Module-LWE.

C.2, C.3 and C.10 have the full hypotheses, and C.11 says what the game leaves out. At $2^{40}$ cells the bound has [a work-independent term](../../code/systems/sealed-cell-design/privacy_bits.py) of $2^{-46}$ in part (a), under wrapped ML-KEM with Dec as defined or in form S (A.6). With ideal hashes, that part's terms other than those for the KEM and for spend authority give 127 classical and 84 quantum bits against an attacker who works while the wallets run, and 209 and 101 against one who studies the chain later. With as many wallets on plain ML-KEM, the KEM's terms limit it to 123.5 classical and 64.4 quantum bits, apart from Module-LWE, and to 121.3 classical bits with the faster decryption that our scan times use. On a rough model of the primal lattice attack, the Module-LWE terms give about 167 classical and 67 quantum bits there, also against an attacker who comes later, and 100 and 5 for L34 (C.9).

The list is for wallets that check every block, and it relies on spend authority, and so on the heuristic. In this case, part (b), spend authority limits the bound to 125.0 classical and 62.0 quantum bits against an attacker who works while the wallets run. A light wallet can also be probed for nullifiers that the attacker already knows.

The theorem does not cover *when* a host acts, or how it chooses its notes, and both leak. Counting these, C.5 lists thirteen ways in which the design shows more than we would like to allow. No theorem bounds these two kinds of leak, and we do not show that the thirteen are all.

### Getting mined

The relay rules do not resist paid censorship. In a scaled model (F.10), cheap floods make 0.1–3.5% of promptly sent payments expire. Wallets survive them by offering the payment again, and for 2–11% of payments this shows a spy the *entry node*, at which the payment joined the network. A paid flood stops 9–25% even of higher bids, and paying to fill blocks stops nearly all payments at the default fee. An entry node can also simply swallow what it is given.

### The prototype

[A Rust prototype](../../code/shared/sealed-cells/) mines payments, quorums, joint transactions and fee bumps on real proofs, through reorganizations, with a software model of the device. Its transparent pool is a placeholder, it has no network or fork choice, and it is not constant-time throughout. Separate models run parts of the wallet and relay rules (Appendix F). A.11 lists where the prototype departs from the specification. Appendix I describes its tests.

## Is the split worth its price?

For a small payment, the split takes about twice the bytes of a single proof and 2.9 times as long to prove. It buys separate provers and cheap further cells, and the hidden child buys hidden quorums. The signed height, the pinned block, the fee gates, the nullifier root and the history-free seal use neither, so simpler variants can keep them. The table has two.

| One cell | After approval | Proofs uploaded | A relay's check | Signers hidden |
| --- | --- | --- | --- | --- |
| Single-proof variant | 0.07 s | 59 kB | 0.7 ms | 2 |
| Flat pair, with 4 signature checks | 0.11–0.16 s | 106–111 kB | 1.1–1.2 ms | 4 per transaction |
| Flat pair, with 16 | 0.33 s | 133 kB | 1.3 ms | 16 per transaction |
| Sealed-cell | 0.17 s, rising to 2.1 s at $t=15$ | 114 kB | 2.5 ms | 15 per party |

The *single-proof variant* puts the signature checks back into each cell's proof (G.8). It is a benchmark, with no proof of security. For one cell it is the cheapest, and its user even waits less after approving. On one core, the sealed-cell design gives the shorter wait from three cells on, and it takes fewer bytes and less proving from five. In the variant, one prover sees both the notes and the signers, proving waits for the signature, and quorums above two show in the number of cells. Its supply integrity rests on a circuit of 837 hash calls that includes the signature checks, instead of P's 158. [The one-proof design](one-proof-design.md) develops this direction.

The *flat pair* keeps P, and replaces Au by [a proof with no child](../signing/flat-authority-proof.md) that always checks a fixed number of signatures, and its rows come from [that proof's prototype](../../code/signing/flat-authority-proof/prototype/bench.out), with the seeded pin as in the base design. Its time hardly depends on $t$. For a single owner it is quicker than Au with four checks, and about as quick with eight: 0.16 or 0.22 s by the shape, against 0.18 s for Au in that series of runs. In a joint transaction, one prover learns every party's policy. Under a block proof with a single layer, its spend authority needs three heuristic steps. Au needs 24 there, and 41 under the tower. [The standard-parts design](standard-parts-design.md) takes this route, on ML-DSA-87 and ML-KEM-1024, and its Appendix K measures the same pairs without the pin.

ML-DSA-87 also fits behind Au, which spares the device its proof (A.3, G.4). The authority proof of a single owner then takes 0.6 s, checking Au takes twice as long for everyone, and thresholds stop at 10. The proofs of Appendices B and C do not cover that option.

## Open problems

- **Paying twice.** A host that loses its log can pay twice for as long as an approval lives, which can be a week on a slow account.
- **Upgrades.** The theorems cover no change of circuits or of the signature's parameters. New consensus rules need an entry in every device's firmware and stop default payments for 24 blocks, and a change of KEM invalidates all addresses.
- **Unpaid work.** No rule pays for the archive or for serving paths to pruned validators.
- **Open parameters.** The fee unit, the block weight cap and the transparent pool's rules are parameters, and no byte cap bounds a whole block (A.10).
- **Stronger bounds.** Reaching 128 bits with these bounds needs longer digests, and privacy against quantum attackers is a sketch for padded ML-KEM and open for D87 and for the faster decryption that our scan times use (form S of D.2).

## Appendix A. Specification

This appendix gives the design exactly, from the bottom up: the primitives (A.1), the values in a transaction (A.2), the circuits (A.3), and then the rules for validators, wallets, devices and relays (A.4 to A.9). Sections A.0 to A.10 are normative. A.11 gives the prototype's byte layout, and ends with the places where it departs from them.

### A.0 Conventions

Words have 64 bits. Digests and derived keys have 32 bytes, and are not truncated unless we say so. $Z$ is the zero digest. In a hash input, square brackets list words and $\Vert$ is concatenation.

A *branch* is a set of consensus rules, in force from some height on. To *file* a nullifier is to add it to the set of those spent. A *mint* is a note that a coinbase transaction creates. A *mask* is either the randomness of a commitment or, in "mask of cells", a set of cells that are signed together.

The following symbols are used throughout. Other letters are reused between sections and defined where they are used. For example, $d$ is by turns a fact, a tree depth and a diversifier, and $t$ is a threshold or a block height.

| Symbol | Meaning | Defined in |
| --- | --- | --- |
| $c$ | The number of cells in a transaction, at most 32 | A.2 |
| $X$, $n_X$ | Its transparent inputs and outputs, and their weight | A.2 |
| $h$, $x$ | Its signed height, and its expiry $x=h+64$ | A.2 |
| $k$, $p_k$ | The class of a pinned block, and that block's height | A.2 |
| $m$, $m_k$ | The sighash, and its hash with the pinned block of class $k$ | A.2 |
| $w$, $B_w$ | A transaction's weight, and the cap on a block's weight | A.2, A.4 |
| $\mathrm{be}$, $e$, $\varphi$ | The fee unit, the signed fee exponent and the fee | A.2 |
| $j$, $`\mathrm{rung}_j`$ | The gate that a token opens, or 0 for none, and the extra fee | A.2 |
| $`\mathrm{rk}_i`$, $`\mathrm{lk}_i`$ | The policy commitment and the link of cell $i$ | A.2 |
| $d_i$, $b$ | The facts proved by the P of cell $i$ and by Au | A.3 |
| $\mathrm{reg}$ | The circuit digest | A.1 |

### A.1 Hashes, proofs and signatures

#### Hashes

Apart from the ML-DSA-87 option of A.3, circuits evaluate BLAKE3 and no other hash. The following functions are used only outside circuits.

- $\mathrm{B2}$ is personalized BLAKE2b-256.
- $\mathrm{H2}$, $G$ and $F$ are cSHAKE256, customized by a fixed prefix, the network's byte $\mathrm{net}$, a family letter and a tag. Their inputs are lists of fields. The last field may have any width. Any other field or list of varying width is preceded by its length, and an optional field by a byte that says whether it is present, unless earlier fields fix these.
- $F(\mathrm{key};\mathrm{tag},x)$ takes its key first and is a PRF, truncated or stretched as needed. $\mathrm{H2}(\mathrm{seed};\ldots)$ means $F(\mathrm{seed};\ldots)$.
- The expansion $\mathrm{Ex}$ and the constants $\alpha$, both defined below, use SHAKE256 on a length-prefixed tag.
- SIV is deterministic authenticated encryption.

All of these inputs are encoded injectively. Within a family every use has its own tag, except for the address blind $\mathrm{bl}$, and every call names the network.

BLAKE3 is used only through its public interface. For a key name $g$, let $K_g$ be the output of `derive_key` with the context $\mathrm{prefix}\Vert\mathrm{net}\Vert g$ and empty key material, using the fixed prefix of A.11. Then $`\mathrm{KH}_g`$ is `keyed_hash` under the public key $K_g$. Some calls instead use a key from the witness, and $`\mathrm{XOF}_{\mathrm{key}}(w,j)`$ is the keyed extendable output of words $w$ and one byte $j$ under such a key. Three rules keep the uses apart.

- Kinds of value that may meet at one position share a key, and differ in length or in a fixed word. Elsewhere the position fixes the function.
- The inputs hashed in proofs, folds and signatures are whole words. The inputs of calls under freely witnessed keys never are.
- The counter, length and flags of each compression are circuit constants. The exception is the nonce of the preimage-proof signature, which is checked to be below $2^{32}$.

#### The commitment

A commitment to a 32-byte message $m$ takes a 96-byte mask $s$ of twelve words. It adds a linear function of the mask to the message, and hashes the sum together with the mask:

```math
\mathrm{Com}_g(m;s)=\mathrm{KH}_g\big((m\oplus Ts)\,\Vert\,s\big),\qquad(Ts)_q=\sum_i\alpha_{q+i}\,s_i\ \text{ over }\mathrm{GF}(2^{64}).
```

The field modulus is $x^{64}+x^4+x^3+x+1$, and $\alpha$ consists of 15 words derived from a tag that names $\mathrm{net}$. The hash input determines $m$ and $s$, so the commitment binds by collision resistance. The map $T$ is there for hiding. With a uniform mask, and on average over $\alpha$, the commitment hides statistically for any fixed hash (Lemma CH of C.2).

The expansion $\mathrm{Ex}(\mathrm{tag};x)=(x',s_x)$ turns 32 bytes $x$ into a 32-byte value and a 96-byte mask, under a tag that names $\mathrm{net}$, the hash mode and the length of the mask. Circuits take both parts as free witnesses. Everyone else reads $x$ and applies $\mathrm{Ex}$. A mask serves one message.

#### The proof system and the registry

The proof system is our [hiding interactive oracle proof over a binary field](../zero-knowledge/hiding-binary-iop.md), with the changes D1, D3 and D5 of [the pinned last level](../recursion/pinned-folding-level.md) and, in the tower, steps W0 to W5 of [the wide aggregation level](../short-proofs/wide-aggregation-level.md). Trees and transcripts use [BLAKE3's standard modes](cell-standard-blake3-mode.md). Appendix G of [the standard-parts design](standard-parts-design.md) writes out the rounds in one place. The last level uses the [seeded pin](../short-proofs/seeded-polynomial-pin.md), a form of [the polynomial-multiplier test](../short-proofs/reed-solomon-polynomial-multipliers.md), which has nothing to do with pinned blocks. B.13 says what each round rests on.

The *registry* is the table of circuits. For each circuit id it lists a *shape* (a parameter set of the proof system), a band of allowed ranks, the ids that each child slot accepts, and an *application*, which is the function that the circuit computes on its children's outputs. We compute that every shape in the registry has round-by-round soundness error at most $2^{-132}$, grinding included (B.13).

Write $\mathrm{Mx}$ for the constraint matrices of all circuits, taken as one function. Each branch fixes the circuit digest

```math
\mathrm{reg}=\mathrm{B2}(\mathrm{table},\mathrm{shapes},\mathrm{Mx}).
```

The bytes of circuits and proofs are those of this registry and its branch constants (A.11). At start-up, an implementation compares $\mathrm{reg}$ with the branch's value, tests its tables against the matrices, and tests that the hash keys are distinct across all listed registries.

#### Objects and steps

A circuit that verifies a proof does not evaluate the child's constraint matrices. It takes those evaluations as hints, and *folds* them into one claim about $\mathrm{Mx}$, the *accumulator*, which it passes on. Only the last verifier *decides* the accumulator, by evaluating $\mathrm{Mx}$.

An *object* is a tuple $(\mathrm{id},\mathrm{rank},\mathrm{root},\mathrm{acc},\mathrm{proof})$, whose proof is for the statement

```math
\mathrm{St}=\mathrm{KH}_{\mathrm{agg}}([\mathrm{id},\mathrm{rank}],\mathrm{reg},\mathrm{root},\mathrm{acc}).
```

The *root* is the application's output, a digest of the facts that the object vouches for. It is never sent, since the verifier computes the root that it expects. The accumulator $\mathrm{acc}$ claims one evaluation of the multilinear extension of $\mathrm{Mx}$. It is absent for P. For Au0, the childless circuit that starts a chain of authority proofs (A.3), it is $(0,\mathrm{Mx}(0))$.

*Check* is the deterministic procedure that tests an object's encoding, finds its id and rank in the table, verifies its proof and decides its accumulator.

A *step* makes an object from its children, as follows.

1. For each child, it picks the child's id by a hidden one-hot vector, among ids of one shape and one accumulator format. It tests that the child's rank is below its own, and that it meets the slot's least or exact rank. It recomputes the child's $\mathrm{St}$ under the same $\mathrm{reg}$, and verifies the child's proof, with the two matrix evaluations as hints.
2. It tests that its own rank is in its band, and folds the hints and the children's accumulators by a batched sumcheck. The sumcheck's transcript starts at $\mathrm{reg}$, and absorbs each child's last transcript state, id, rank and hints before any challenge is drawn.
3. It runs the application on the children's roots. The output is its own root.

No selector can switch a child's verifier off. An idle slot repeats a child, except that the idle slot of Au takes the object NULL of A.3. The hash keys of a proof derive from $[\mathrm{tag},\mathrm{shape},\mathrm{rank}]\Vert\mathrm{reg}$, and those of a fold from $[\mathrm{tag},\mathrm{id},\mathrm{rank}]\Vert\mathrm{reg}$. They are distinct for distinct inputs. It is because each rank has its own keys that the recursion heuristic can take one rank at a time.

Whoever writes a circuit has six duties, which serve the assumption of correct circuits (FC in B.11).

- Wire the constant bit and the key of every block.
- Prove that every gadget selector, carry-in and mode input is a bit or a constant.
- Decompose all 64 bits of each squeezed word that is used.
- Commit to every non-linear wire.
- Absorb Merkle roots, and never a carried state. The exception is the children's states in a fold, which the circuit recomputes.
- Keep the sequence of hash calls independent of values.

#### Hiding steps

A zero-knowledge proof alone would not hide a step's children, because the accumulator is public and its point consists of the fold's challenges, which are hashes of the children. So a *hiding step* has a zero-knowledge shape and two more parts. Other steps are called *plain*.

The *padded fold* shifts each challenge by a secret pad, and commits to the pads first so that the prover cannot use them to steer. The step draws pads $p=(p_i)$, a fresh $4\times 8$ Hankel matrix $T'$, a shift $k'$ and a 64-byte salt $s$, and sets

```math
d'=\mathrm{KH}_{\mathrm{fc}}\big((\mathrm{KH}_{\mathrm{fp}}(p)+k'+T's)\,\Vert\,s\big).
```

The fold absorbs $(T',k',d')$ before its batching challenge, and the challenge of each round $i$ is shifted by $p_i$.

The *trapdoor branch* is the simulation trapdoor. The step proves that either its root is the application's output, or $`\mathrm{KH}_{\mathrm{td}}(s^{*})=0`$ for a 64-byte witness $`s^{*}`$.

#### The prover's randomness

A prover draws its randomness from $\mathrm{H2}$ of bytes from the operating system, the caller's hedge (a secret input, A.7), $\mathrm{reg}$, the digest of its own build (of the compiled program and not of its source, for the reason in A.10), the id, the rank, the root, a digest of the witness and children, and the number of the attempt. When grinding it takes the least nonce, and a plain step that aborts takes the next. A failed self-check starts a new attempt, with at most 8 in all. A.3 says which objects a prover must Check.

#### The signature

Like the KEM, the signature scheme fills a slot. The slot asks for four things.

- The signer stores only a seed, and the scheme is multi-user EUF-CMA with no limit on the number of signatures below $2^{64}$.
- A key has a binding 32-byte digest $\mathrm{kd}$.
- The verifier is a fixed circuit, the *signature check*.
- The scheme uses none of the proof and fold keys, nor the keys named fp, fc, fb and agg.

We fill it with the preimage-proof signature, which is algorithm AP. The device proves that it knows a spend key $\mathrm{ask}$ such that $\mathrm{kd}$ is the `keyed_hash` of a fixed block under $\mathrm{ask}$. The block has fifteen 32-bit words, and word $i$ is $2^{31}$ times bit $i$ of a fixed 15-bit constant. The signature check takes 330 hash calls, and an idle check holds a public filler. A.3 also gives a circuit for ML-DSA-87 behind the same Au.

The signer follows rules SR1 to SR8 in A.4 of [the cell design](cell-design.md), the conditions on a build in Section 1 of [the signature's own page](../signing/preimage-proof-signature.md), and Section 3 of [the port to BLAKE3's standard modes](cell-standard-blake3-mode.md). Its keys and its randomness follow the rules below instead.

**Keys.** Keys hash the seed, the account's path and the fixed text of the key version $\mathrm{ver}$ (A.6). They never hash the firmware, so they survive an update. A table in the device's firmware (A.8) holds $\mathrm{tv}=\mathrm{H2}(\mathrm{ver};\text{text of }\mathrm{ver})$, and the text of the first version is a parameter. The spend key and the *randomness key* are

```math
\mathrm{ask}=F(\mathrm{seed};\mathrm{ask},\mathrm{path},\mathrm{tv}),\qquad\mathrm{ck}=F(\mathrm{seed};\mathrm{ck},\mathrm{path},\mathrm{tv}).
```

The seed enters only $\mathrm{H2}$ and $\mathrm{XK}$, the one call that derives the transparent keys.

**The randomness rule.** The same masks must never meet two different challenges, even if the device's random source is stuck. So the masks hash everything that could change a challenge. The signing randomness is the output stream of $F$ under the key $\mathrm{ck}$ and the tag $\mathrm{coin}$, on these fields in order:

1. the key digest $\mathrm{kd}$;
2. the *set id*, which names the signature's parameter set;
3. a digest of the measured firmware, its table and the hardware model, where the firmware is all the code that runs;
4. the message $\mathrm{msg}$;
5. a digest of the request;
6. 256 bits drawn after the approval.

The digests in items 3 and 5 are made with $\mathrm{B2}$. The masks are the first bits of the stream, and the tags that rule SR8 uses to compare two runs are the next. The key $\mathrm{ck}$ keys this one call, and neither it nor the stream enters anything else.

The set id fixes the layout of the masks, the tests, the order $0,1,\ldots$ in which nonces are tried, and the caps on tries. Its fixed text makes the signature a function of $\mathrm{ask}$, $\mathrm{msg}$ and the masks. The prover reads only these, $\mathrm{kd}$ and the set, and $\mathrm{ask}$ keys nothing else. If a signature check is replaced, the new one keeps the text and the function that make keys. It takes an unused set id, which enters every hash key of the signature's proof and all signing randomness.

Transparent signatures derive their randomness from the key and the digest alone.

### A.2 Values and the wire format

A note is tied to its owners by a chain of commitments. The members' keys make a policy, the policy makes an owner, the owner makes an address key, and the address key goes into the note.

#### Policies

A $t$-of-$`n`$ policy has $1\le t\le n\le 15$ and a signature algorithm $\mathrm{alg}$. Its key root $\mathrm{kr}$ is the root of a binary tree of depth 4, whose levels, counted from the leaves, are hashed under the keys pn0 to pn3. The account's view secret $\mathrm{vs}$ is defined in A.6.

- Leaf $`i<n`$ is $`\mathrm{KH}_{\mathrm{pl}}(\mathrm{kd}_i,\mathrm{uw}_i)`$, with the members in increasing order of $\mathrm{kd}$.
- Leaf 15 is $`\mathrm{KH}_{\mathrm{pl}}(\mathrm{H2}(\mathrm{bind};\mathrm{vs}))`$, as in A.5 of [the cell design](cell-design.md). Through $\mathrm{vs}$ it binds the account's description $\mathrm{ZA}$ (A.6).
- Every other leaf $i$ is $`\mathrm{KH}_{\mathrm{pl}}(F(\mathrm{vs};\mathrm{fill},i))`$. These leaves and leaf 15 hash 32 bytes, so none can pass for a member's leaf, which hashes 64.

The 32-byte value $`\mathrm{uw}_i=F(\mathrm{seed};\mathrm{uw},\mathrm{path},\mathrm{tv})`$ is member $i$'s [upgrade word](../../conventions.md#terms), a field reserved for a later change of signature scheme. It keys no call. With $s$ the mask of $\mathrm{Ex}(\mathrm{pol};F(\mathrm{vs};\mathrm{pol}))$, the policy is

```math
\mathrm{pol}=\mathrm{Com}_{\mathrm{pol}}(\mathrm{KH}_{\mathrm{pol}}([\mathrm{alg},t],\mathrm{kr});s).
```

#### Notes and nullifiers

Let $\mathrm{nk}$ be the nullifier key, $\mathrm{bl}$ the blind of an address and $\mathrm{rcm}$ the randomness of a note. $\mathrm{Ex}$ expands each into a primed value and a mask, such as $\mathrm{nk}'$ and $`s_{\mathrm{nk}}`$. The owner $\mathrm{ow}$, the address key $\mathrm{pk}$, and the commitment to a note $(v,\rho,\mathrm{rcm},\mathrm{pk})$ are

```math
\mathrm{ow}=\mathrm{Com}_{\mathrm{ow}}(\mathrm{KH}_{\mathrm{ow}}(\mathrm{nk}',\mathrm{pol});s_{\mathrm{nk}}),\qquad\mathrm{pk}=\mathrm{Com}_{\mathrm{pk}}(\mathrm{KH}_{\mathrm{pk}}(\mathrm{ow},\mathrm{bl}');s_{\mathrm{bl}}),
```

```math
\mathrm{cm}=\mathrm{Com}_{\mathrm{cm}}(\mathrm{KH}_{\mathrm{cm}}([0,v],\rho,\mathrm{rcm}',\mathrm{pk});s_{\mathrm{rcm}}).
```

In a note that an action creates, $\rho$ is that action's nullifier. The note tree holds not $\mathrm{cm}$ itself but a *leaf*, which validators compute outside the circuit:

```math
\lambda=\mathrm{KH}_{\mathrm{leaf}}(\mathrm{cm},[\mathrm{mode},\mathrm{amt},w_2,w_3]).
```

The four public words let validators set or adjust a note's value with no proof.

- A proved output has mode 0 and $w_2=w_3=0$, and is worth $v-\mathrm{amt}$. This is where a fee bump is deducted (rule C4 of A.4).
- A mint of value $\mathrm{vm}$ has mode 1, $v=0$ and $\mathrm{amt}=\mathrm{vm}$, and is worth $\mathrm{vm}$. Its $w_2$ is the block height, and its $w_3$ is its rank, meaning its index among the coinbase's mints.

The nullifier is a commitment to the leaf, with a mask that the note determines:

```math
\mathrm{nf}=\mathrm{Com}_{\mathrm{nf}}(\lambda;\mathrm{XOF}_{\mathrm{kn}}(\lambda,3)).
```

Here $\mathrm{kn}$ is the xor of three outputs of `keyed_hash`, on $\lambda\Vert j$ for $j=0,1,2$, under $\mathrm{nk}'$, $\mathrm{rcm}'$ and $\mathrm{bl}'$ respectively. So by collision resistance alone, a nullifier names one leaf and a leaf has one nullifier (Lemma N of B.2).

#### Policy commitments, links and gates

A cell whose inputs have the policies $`\mathrm{pol}_0`$ and $`\mathrm{pol}_1`$ has the policy commitment

```math
\mathrm{rk}=\mathrm{Com}_{\mathrm{rk}}(\mathrm{KH}_{\mathrm{rk}}(\mathrm{pol}_0,\mathrm{pol}_1);s).
```

A commitment to one word $a$ is $`\mathrm{cv}(a;s)=\mathrm{Com}_{\mathrm{lk}}([a,0,0,0];s)`$. For $`0<i<c`$, the link $`\mathrm{lk}_i=\mathrm{cv}(u_i)`$ commits to the running sum $u_i$ that enters cell $i$, and we set $`\mathrm{lk}_c=Z`$. The sum that enters cell 0 is public, so that cell's link holds the gates instead:

```math
\mathrm{lk}_0=\mathrm{KH}_{\mathrm{fg}}(g_1,g_2),\qquad g_j=\mathrm{cv}(a_j;s_j),
```

where $a_j$ is the amount of gate $j$ and $s_j$ is the mask of $`\mathrm{Ex}(\mathrm{gate};\mathrm{seed}_j)`$.

#### The transaction

Besides its transparent items $X$, a transaction has three sections. The *envelope* delivers the notes, and A.6 defines its fields. Action $a=2i+j$ is action $j$ of cell $i$.

| Section | Fields | Bytes |
| --- | --- | --- |
| Core, signed | $c$, with $0\le c\le 32$; if $c>0$, the fee exponent $e\le 5$; for each cell, $`\mathrm{nf}_0,\mathrm{nf}_1,\mathrm{cm}_0,\mathrm{cm}_1,\mathrm{rk},\mathrm{lk}`$ | $2+192c$ |
| Envelope, signed | For each cell, $`\mathrm{hdr}_0,\mathrm{hdr}_1,\mathrm{ct},\mathrm{out},\mathrm{mem}`$ | $`(592+\vert\mathrm{ct}\vert)\,c`$ |
| Token, unsigned, if $c>0$ | $`j\in\{0,1,2\}`$; if $j>0$, the seed of gate $j$, and the other gate $\mathrm{sib}$ | 1 or 65 |

The signature scheme for transparent items is a parameter, whose unforgeability is the assumption $`\mathrm{EUF}_X`$ of B.3. The *transparent rules* are those of Assumption (transparent layer) in A.6 of [the cell design](cell-design.md), with our $c$ for its $m$. We assume that they carry over to this design.

- The transaction id, txid, and the sighash $m$ are trees of digests, in the manner of ZIP 244. They cover the version field, the branch id, the lock time, the expiry $x$, $e$, three section digests, the mints and $X$. The amounts and scripts of the transparent outputs being spent, the *prevouts*, also enter $m$.
- A section digest is $\mathrm{B2}$ of $c$ and one digest for each cell, in order. A cell's three digests are $`\mathrm{B2}(\mathrm{B2}(\mathrm{nf}_0,\mathrm{nf}_1,\mathrm{cm}_0,\mathrm{cm}_1),\mathrm{rk},\mathrm{lk})`$, $`\mathrm{B2}(\mathrm{hdr}_0,\mathrm{hdr}_1,\mathrm{dx},\mathrm{dc})`$ and $\mathrm{B2}(\mathrm{out},\mathrm{dm})$. Here $\mathrm{dx}$ and $\mathrm{dc}$ stand for $\mathrm{ct}$, and $\mathrm{dm}$ for $\mathrm{mem}$ (A.6).
- The authorization digest covers the token and the authorization of $X$.
- Proofs and paths are in no identifier. Of the envelope, validity reads only the lengths.
- A transaction with $c=0$ is transparent-only. Its inputs are worth at least its outputs, unless it is the coinbase, and it pays its own fee. It has no token, proof or fact, and the values $\mathrm{pub}$ and $w$ below are 0. Its signature digests cover the empty section digests.
- A coinbase has $c=0$ and at most 16 mints. A mint consists of $\mathrm{vm}$, $\mathrm{cm}$, a 32-byte nonce, and an envelope without the $\mathrm{hdr}$ fields.

#### Derived values

For $c>0$, the following values and limits are computed outside the circuit, over the integers.

**Heights.** The height $h$ is a multiple of 8, and $x=h+64$. The lock time is 0. Transparent signatures must have the hash type ALL, which covers all inputs and outputs.

**Weight.** Count each transparent input as 1 if its prevout is single-key, and as 11 otherwise. Divide the total length of the encoded transparent outputs by the length $l_X$ of a single-key output, and round up. Then $n_X$ is the larger of the two results. The constants 11 and $l_X$ are placeholders, since the transparent pool is a parameter. The weight counts 2 for each cell and 3 for Au:

```math
w=2c+3+n_X\le 80.
```

**Fee and balance.** The fee is $\varphi=w\cdot\mathrm{be}\cdot 2^e$, and $`\mathrm{rung}_j=(2^j-1)\varphi`$. Let $\mathrm{pub}$ be the value of the transparent outputs less that of the transparent inputs. Both $\vert\mathrm{pub}\vert$ and $4\varphi$ must be below $2^{51}$. The amount that the cells must give up is $\mathrm{out}=\mathrm{pub}+\varphi$, written in two's complement. It is unrelated to the envelope's field of the same name.

**Pinned blocks.** The pinned blocks of classes 0, 1 and 2 have the heights $p_0=h-32$, $p_1=h-1{,}216$ and $p_2=h-8{,}192$. A signer signs under one of three digests, and the statement of Au covers them all:

```math
m_k=\mathrm{B2}(\mathrm{pin};k,m,\text{hash of block }p_k),\qquad M=\mathrm{KH}_{\mathrm{sc}}(m_0,m_1,m_2).
```

The digest of every transparent signature covers all that $m$ covers, and the hash of block $p_0$.

### A.3 Facts and the circuits that prove them

A circuit's application outputs one digest, its root. This section defines the facts from which roots are made, the circuits that wallets prove, and the tower that merges their proofs.

#### Facts

Facts are hashed under the key st, and so are the trees that collect them, whose node is $`\mathrm{sn}(l,r)=\mathrm{KH}_{\mathrm{st}}(l,r)`$. A node hashes 64 bytes. A fact never does, and it starts with a byte that names its kind. Bracketed words are not padded.

| Fact | Input to $`\mathrm{KH}_{\mathrm{st}}`$ | Bytes | What it says |
| --- | --- | --- | --- |
| $d_i$ | $`[2+2^8f+2^9l,\ f\cdot\mathrm{out}],\mathrm{rt},\mathrm{nf}_0,\mathrm{nf}_1,\mathrm{cm}_0,\mathrm{cm}_1,\mathrm{rk}_i,\mathrm{lk}_i,\mathrm{lk}_{i+1}`$ | 272 | The notes and amounts of cell $i$ are right |
| $\mathrm{PART}(\mathrm{cov},M,R)$ | $[4+2^{32}\mathrm{cov}],M,R$ | 72 | The cells in $\mathrm{cov}$ are authorized |
| $\mathrm{OK}$ | $`[8+2^8\mathrm{need}+2^{16}\mathrm{last}],\mathrm{msg},\mathrm{ak}_1,\ldots,\mathrm{ak}_4`$ | 168 | The count of signatures on $\mathrm{msg}$ has reached this state |
| $\mathrm{au}(y)$ | $[5],y$ | 40 | What the Au root $y$ says |

The bits $f$ and $l$, *first* and *last*, say whether $i=0$ and whether $i=c-1$, and $\mathrm{rt}=\mathrm{root}(h)$ is the root of the note tree (A.4). The digest $`R=\mathrm{KH}_R(\mathrm{rk}_0,\ldots,\mathrm{rk}_{31})`$ lists the policy commitments, with $Z$ for absent cells. A set of cells is written as a word with bit $i$ for cell $i$. A signer signs $`\mathrm{msg}=\mathrm{KH}_{\mathrm{msg}}(m_k,[\mathrm{mask}])`$, for its mask of cells. The authority fact of a whole transaction is $b=\mathrm{PART}(2^c-1,M,R)$. B.1 gives each fact's exact meaning, which depends on no context beyond its own words.

In circuits, sums and differences are taken modulo $2^{64}$, and comparisons are unsigned. Every selector is proved to be a bit, and the fields of a packed word are range-checked both where it is made and where it is read. Whatever a circuit does not compute is a free witness, and this includes every output of $\mathrm{Ex}$. A commitment shares its key with its inner hash, and the two differ in length: 128 bytes, against 64 for ow, pk and rk, 48 for pol and 112 for cm. Hiding circuits add the trapdoor branch, whose one hash call is in our counts.

#### The value proof P

P is hiding, with a shape of its own, no child and rank 0. Its root is $d_i$. It takes 156 hash calls when the note tree has 48 levels ($d=15$ in A.4), and 2 more for $\mathrm{St}$.

P carries the running sum $u$ across one cell, with an offset of $2^{62}$ that keeps it from going negative. Let $`v'_0`$ and $`v'_1`$ be the values of the cell's outputs. P starts by committing to two words, as $g_1=\mathrm{cv}(e_1)$ and $g_2=\mathrm{cv}(e_2)$.

- In the first cell these are the gates. P tests that $`\mathrm{lk}_i=\mathrm{KH}_{\mathrm{fg}}(g_1,g_2)`$ and $`e_1,e_2\le v'_0`$, and sets $u=2^{62}-\mathrm{out}$.
- In any other cell, P tests that $`\mathrm{lk}_i=g_1`$ and that the fact's second word is 0, and sets $u=e_1$.

In both cases it tests that $`u<2^{63}`$. Then it runs four clauses for each action $j=0,1$, with a free digest $`\mathrm{pol}_j`$ as the input's policy.

- **S1 (the spent note).** Compute $\mathrm{ow}$, $\mathrm{pk}$, the note's commitment, its leaf $\lambda$, $\mathrm{kn}$ and $`\mathrm{nf}_j`$, as in A.2. Test that $`v,\mathrm{amt}<2^{51}`$ and that the mode is a bit. In mode 1, test that $v=0$ and set $\mathrm{val}=\mathrm{amt}$. In mode 0, test that $\mathrm{amt}\le v$ and set $\mathrm{val}=v-\mathrm{amt}$.
- **S2 (membership).** If $\mathrm{val}\ne 0$, a path through all the levels of the tree leads from $\lambda$ to $\mathrm{rt}$.
- **O (the new note).** The commitment $`\mathrm{cm}_j`$ opens to a note with value $`v'_j<2^{51}`$ and $`\rho=\mathrm{nf}_j`$, whose randomness and address key are free.
- **B (balance).** Set $`u:=u+\mathrm{val}-v'_j`$, and test that $`u<2^{63}`$.

Finally, $`\mathrm{rk}_i`$ must open to $`(\mathrm{pol}_0,\mathrm{pol}_1)`$. The last cell must have $u=2^{62}$ and $`\mathrm{lk}_{i+1}=Z`$. Any other must have $`\mathrm{lk}_{i+1}=\mathrm{cv}(u)`$.

#### The Signer gadget

A Signer counts one signature toward a quorum. Its state is $`(\mathrm{need},\mathrm{last},\mathrm{ak}_1,\ldots,\mathrm{ak}_4)`$. The policy $`\mathrm{ak}_1`$ still needs $\mathrm{need}$ signatures, from members at index $\mathrm{last}$ or above, and the other three digests, unless they are $Z$, remember policies that are already satisfied.

Suppose that members 0 and 2 of a 2-of-3 policy sign. The first Signer leaves $(\mathrm{need},\mathrm{last})=(1,1)$, and the second leaves $(0,3)$. Member 0 could not have been counted twice, because its index had fallen below $\mathrm{last}$.

A Signer takes 8 hash calls, beside the 330 of its signature check. It computes a policy $`\mathrm{ak}^{*}`$ from $(\mathrm{alg},t,\mathrm{kr})$ as in A.2, with $`t<16`$. It also hashes a member's leaf $`\mathrm{KH}_{\mathrm{pl}}(\mathrm{kd},\mathrm{uw})`$ up four levels, by the bits of an index $\mathrm{idx}$. Its signature check must always hold. If the bit $\mathrm{act}$ is clear, the Signer is idle: the check holds the public filler, and the state is unchanged. Otherwise it does the following.

1. It tests that the leaf's path ends at $\mathrm{kr}$, and that the signature check is for $\mathrm{kd}$, $\mathrm{msg}$ and $\mathrm{alg}$.
2. If the bit $\mathrm{nw}$ announces a new policy, it tests that $\mathrm{need}=0$, and sets $\mathrm{need}:=t$, $\mathrm{last}:=0$ and $`\mathrm{ak}:=(\mathrm{ak}^{*},\mathrm{ak}_1,\mathrm{ak}_2,\mathrm{ak}_3)`$. Otherwise it tests that $`\mathrm{ak}^{*}=\mathrm{ak}_1`$.
3. It tests that $\mathrm{need}\ge 1$ and $\mathrm{last}\le\mathrm{idx}$, lowers $\mathrm{need}$ by 1, and sets $\mathrm{last}:=\mathrm{idx}+1$.

#### The authority proof: Au0, Au, J and Arr

The root of an authority proof has two halves. The left is a PART, for the cells that are finished, and the right is an OK, for a count in progress. Either may be $Z$. When its quorums are complete, a step can *close* a mask of cells, which adds it to the left half.

**Au0** starts a chain. It has the hiding shape of Au and no child, and its application takes 1,357 hash calls. It runs four Signers from the zero state on one free $\mathrm{msg}$, with the signature checks laid out as parallel copies. Its root is $\mathrm{sn}(Z,\mathrm{OK})$ if a bit $\mathrm{keep}$ is set, and $Z$ otherwise. The empty proof NULL is the Au0 with idle Signers and root $Z$.

**Au** has one child, an Au0, Au or Arr, and its application takes 466 hash calls. It computes $R$ and $M$ from their inputs, and then does four things.

1. *Read the child.* If either of two bits $`\mathrm{on}_p`$ and $`\mathrm{on}_o`$ is set, the child's root must be $\mathrm{sn}(p,o)$. With $`\mathrm{on}_p`$ set, $p=\mathrm{PART}(\mathrm{cov},M,R)$, and otherwise $\mathrm{cov}=0$. With $`\mathrm{on}_o`$ set, $o$ is the OK of the starting state and $\mathrm{msg}$, and otherwise that state is zero. In all cases $`\mathrm{cov}<2^{32}`$ and $`\mathrm{need},\mathrm{last}<256`$.
2. *Count.* One Signer runs.
3. *Close, or not.* At most one of three bits is set, and setting one closes a 32-bit $\mathrm{mask}$ under that class $k$. A step that does not close has $\mathrm{mask}=0$. Let $\mathrm{ak}'$ be $\mathrm{ak}$, except that a bit for each of the last three digests may replace it by $`\mathrm{ak}_1`$. Closing requires $\mathrm{need}=0$, $`\mathrm{msg}=\mathrm{KH}_{\mathrm{msg}}(m_k,[\mathrm{mask}])`$, and no $Z$ in $\mathrm{ak}'$. For each cell $i$ of the mask, $`\mathrm{rk}_i`$ must open to two policies, each picked from $\mathrm{ak}'$ by two bits.
4. *Output.* The mask must be disjoint from $\mathrm{cov}$. The root is $\mathrm{sn}(\mathrm{PART}(\mathrm{cov}\cup\mathrm{mask},M,R),o')$, where $o'$ is the OK of the new state if a bit $\mathrm{keep}$ is set, and $Z$ otherwise.

**J** joins two parts of a joint transaction. It is plain, and each of its two children is an Au or an Arr. It tests that their roots are $`\mathrm{sn}(\mathrm{PART}(\mathrm{cov}_i,M,R),o_i)`$, for one free pair $(M,R)$, free $o_i$, and disjoint sets $`\mathrm{cov}_i<2^{32}`$. Its own root is $`\mathrm{sn}(\mathrm{PART}(\mathrm{cov}_1\cup\mathrm{cov}_2,M,R),Z)`$.

**Arr** wraps a J in the hiding shape of Au, so that it can be a child in turn, and passes its root on. The applications of J and Arr take 9 hash calls and 1.

**Chains.** If the first mask has $s\ge 2$ signatures, Au0 takes $\min(4,s-1)$ of them. Every other signature takes one Au step, and the last of a mask closes it. So $t=15$ takes 11 Au steps. A lone wallet has room for 21, and a party to a joint transaction for 12. Joining $\mathrm{np}$ parts takes $\mathrm{np}-1$ steps each of J and Arr and one idle Au, at depth $2\lceil\log_2\mathrm{np}\rceil+1$. Sixteen parties thus fill the nine ranks from 13 to 21.

**What leaves a wallet.** A rank would give away the length of a chain, so released proofs have fixed ranks, which are tested by equality. P leaves at rank 0, and Au at rank 21 with root $\mathrm{sn}(b,Z)$. A party to a joint transaction sends Au at rank 12, with the PART of its own mask in place of $b$, and the joiner tests its id, rank and root and runs Check. Unreleased steps take the least rank possible. Within an account, members exchange raw signatures.

Wallets and joiners put every child and every output of their own through two tests: Check, and the in-circuit verifier, run outside the circuit. Provers in the tower apply both to what they receive and to the child of `rel` and `top`, and they Check what they release.

**The ML-DSA-87 option** is not in the default registry. It adds a plain step Ml, with a geometry of its own, whose child is any child that Au takes or a wrapped Ml. It reads the child as Au does, and runs one Signer with an ML-DSA-87 check. Its root is $\mathrm{sn}(p,\mathrm{OK})$, with $Z$ for $p$ unless $`\mathrm{on}_p`$ is set. A wrapper in the shape of Au passes the root on, and an idle Au, with its application unchanged, closes the mask. This takes $2t+1$ steps, so $t\le 10$ for a lone wallet and $t\le 5$ for a party.

**The joined variant**, our benchmark for $c=1$, runs P and then Au in one step. Its root is $\mathrm{sn}(d_0,\mathrm{au}(y))$ for the Au root $y$, and its application takes 623 hash calls.

#### The tower

A validator knows a block's transactions, but not the order in which their proofs arrived or were merged. So the tower must turn any history of merges into the one root that the validator computes. That root has two halves: the *value lane*, a tree of the facts $d$, and the *authority lane*, a tree of $\mathrm{au}$ facts.

In a circuit, a *tree* is a binary tree of $\mathrm{sn}$ nodes, each with a bit that can pass its left value up unhashed. A slot for a P child yields the child's root, and so does a slot for a tower child. A slot for an Au child yields $\mathrm{au}$ of its root. An idle slot repeats a real child, which is verified and folded again. There are four kinds of step.

- A *first-level* step makes the value lane from its P slots and the authority lane from its Au slots. With no Au slot, the authority lane is $Z$.
- A *Zip* step opens each child's root as $\mathrm{sn}(l,r)$. Its value lane is the tree of the left halves, and its authority lane is the tree of the right halves.
- A *Canon* step forgets the history. It computes the tree $u$ of its children's roots, and fills a row of positions with any values that lie under $u$, in any order. Each value climbs a fixed number of $\mathrm{sn}$ nodes, and a one-hot vector names the point at which the climb reaches $u$. The root is the tree $t$ of these values or, by a bit, $\mathrm{sn}(t,Z)$.
- The other steps pass their child's root on. Of these, `rel` and `top` are hiding, and `seal` is a public, deterministic wrapper of `top`.

The tower's inner steps have a large shape W or a small shape D, the hiding steps have the shape A, and the seal has the shape S. Inner objects stay with their prover. To share its work, a prover releases a `rel`, with at most 1,024 positions in each lane, which others may fetch and merge again. Off chain, anyone can *cut* a `rel` with no proving, by listing only the position and digest of what is dropped.

The registry has these 17 circuits. A Canon step is listed with its number of values and the length of their climbs. Hash calls are [counted](../../code/systems/sealed-cell-design/tower/counts.out) on the prototype's circuits at $d=15$. Each further level adds one call to P for each input. At $d=19$, the greatest depth that A.4 allows, P takes 166, within the 167 that its shape holds (G.4), so no other count changes. At the test depth $d=24$ it takes 176 and needs a larger shape, and `wx` takes 89,903.

| Id | Name | Kind | Shape | Children | Ranks | Hash calls |
| --- | --- | --- | --- | --- | --- | --- |
| 1 | Au0 | Wallet | Au | None | 0 | 1,376 |
| 2 | Au | Wallet | Au | 1 Au0, Au or Arr | 1–21 | 2,214 |
| 3 | Arr | Wallet | Au | 1 J | 14–20 | 2,135 |
| 4 | J | Wallet | J | 2 Au or Arr | 13–19 | 3,359 |
| 8 | P | Wallet | P | None | 0 | 158 |
| 9 | `wx` | First level | W | 32 P and 32 Au | 22–37 | 89,167 |
| 10 | `ws` | First level | W | 8 P and 8 Au | 22–37 | 22,390 |
| 11 | `wp` | First level | W | 64 P | 22–37 | 70,367 |
| 12 | `wm` | Zip | W | 8 W | 22–37 | 61,063 |
| 13 | `wc` | Canon, 2,048 climbs of 22 | W | 4 W | 22–37 | 77,693 |
| 14 | `wa` | Canon, 2,048 climbs of 14 | W | 8 `rel` | 22–37 | 43,743 |
| 15 | `dr` | First level | D | 2 P and 2 Au | 22–37 | 5,696 |
| 16 | `da` | Canon, 128 climbs of 10 | D | 4 `rel` | 22–37 | 7,985 |
| 17 | `dn` | Passes the root | D | 1 W | 22–37 | 7,746 |
| 18 | `rel` | Passes the root | A | 1 D | 26–30 | 2,873 |
| 32 | `top` | Passes the root | A | 1 D | 38 | 2,873 |
| 64 | `seal` | Passes the root | S | 1 `top` | $\mathrm{TOP}=39$ | 1,746 |

A parent tests in its circuit that each child's rank is below its own. A P slot takes only P at rank 0, an Au slot only Au at rank 21, and the seal's slot only `top` at rank 38. A child of shape W or D must have rank at least 22, and a `rel` at least 26. The parent's accumulator format (B.11) also limits its children to ids below 8, 32 or 64. So no wallet circuit can take P, only the seal can take `top`, and nothing can take the seal. Since P has no accumulator, its statement is $`\mathrm{KH}_{\mathrm{agg}}([\mathrm{id},0],\mathrm{reg},\mathrm{root})`$, and its parent folds only its two matrix claims.

The wrapping in $\mathrm{au}$ is what keeps the witnesses of Au out of the argument for supply integrity. An Au root enters the tower's trees only through the 40-byte input of $\mathrm{au}$, which is the input of neither a node nor a fact $d$. So whatever root an Au has, the tower cannot open it to find a value fact inside, short of a collision. Given witnesses that do not take the trapdoor branch, and barring a collision or an output $Z$, Lemma I and Variant F′ of B.1 show that the facts under a root hold, and Lemma Q of B.4 follows a value fact down to the P that made it.

**Bind.** The claims of Au and P children also meet in the fold. We want to stop one from canceling another, without relying on the transcript of Au. So an Au slot hashes, under the key fb, the child's $\mathrm{St}$ and all 150 field elements that define its two matrix claims. It tests that one of them, $\mathrm{s6}$, is nonzero, which fixes the 64 quotients in those claims. The fold absorbs this digest before its batching challenge.

If fb, agg and the fold keys are random oracles, this fixes all three of the child's claims before that challenge: the two matrix claims, and the accumulator, which $\mathrm{St}$ binds. Collision resistance alone would not give this. A false claim from a P child then survives the fold as it would in a step with only P children. Lemmas Bd and Fo of B.11 make this precise, for correct circuits and without the further claims of an ML-DSA check.

**Shapes.** The shape strings follow Appendix G of [the standard-parts design](standard-parts-design.md), and end in the domain byte. A capacity counts blocks of one hash call, including those that a hiding shape spends on masks. The wide shapes W and D take their weights and carry block from Sections 2 and 3 of [the wide aggregation level](../short-proofs/wide-aggregation-level.md).

| Shape | String | Capacity | Object, in bytes |
| --- | --- | --- | --- |
| W | `17,106,1,0,0,1,704,7,11,198,17,4,10,82,14,4,9,30,12/77,956,5@60` | 90,112 | 354,787 |
| D | `13,106,1,0,0,1,512,7,12,59,18,5,11,20,17/83,759,4@61` | 8,192 | 130,579 |
| A | `12,52,1,1,8,1,376,6,14,39,21,5,13,15,18/85,629,3@62` | 3,008 | 70,739 |
| S | `11,52,1,0,0,1,448,6,14,36,18,4,13,16,14/93,781,4@63` | 1,792 | 60,019 |

The wallet shapes are these.

- P at $15\le d\le 19$: `8,25,1,1,8,1,200,5,12,35,19,3,11,17,18/38,325,3@70`
- P at the test depth $d=24$ (A.11): `8,25,1,1,8,1,112,5,12,36,18,4,11,16,13/26,188,3@70`
- Au: `12,52,1,1,8,1,288,6,13,43,20,5,12,16,19/60,475,4@71`
- J: `12,52,1,0,0,1,432,6,11,68,19,5,12,17,19/82,690,4@72`

By the formula of B.13, all eight have at least 132.1 bits of round-by-round soundness. The last lemma of C.2 gives the hiding shapes the two properties on which zero knowledge rests.

**Set-up and start-up.** Set-up asserts the registry table and its slots exactly, and that the shapes differ. It asserts that wallet ranks stop at 21, that P is the only circuit without an accumulator and is no wallet circuit's child, and that P, Au, `rel` and `top` are hiding. It also asserts that all proof, fold, signature and named keys are distinct, over ranks 0 to 39. Every role repeats that test among the start-up tests of A.1. No switch outside $\mathrm{reg}$ may alter Check.

**The planner** chooses which steps to prove. It discards any `top`, seal or repeated object, and any `rel` whose rank is too high, and restores the cut leaves that it wants. Then it makes three dry runs: on all its objects, on all but the `rel` objects, and on single wallet proofs alone. It proves the cheapest plan that fits.

**Ranks.** The bands come from [such dry runs](../../code/systems/sealed-cell-design/tower/plans.out). For 1,024 cells, merging single proofs reaches shape D at rank 25, so a `rel` of *grade* 1 is released at rank 26. Gathering the same 1,024 cells from sixteen releases of grade 1 reaches rank 29, so one of grade 2 is released at rank 30. The grade shows only that its prover merged other releases, or chose the higher rank.

For $2^{18}$ leaves, with $c=1$, 2 or 32, the planner reaches shape D at rank 27 or 28 from sorted single proofs, at 31 from proofs in order of arrival, and at 37 from grade 2. So at that size 39 is the least rank for the seal under this planner, and with no `rel` it would be 33. The argument for supply integrity crosses the 18 tower ranks and P.

### A.4 Consensus

A validator checks a block by six rules, C0 to C5. Only C3 verifies proofs.

**Branches.** The chain runs from genesis, and coins are issued by coinbase transactions. Branches have distinct ids and start at multiples of 64. A branch id fixes $\mathrm{reg}$, the fee unit $\mathrm{be}\ge 1$, the depth $d$ below, the KEM and the signature algorithms. It fixes the key versions that are *payable*, each of which must have a signature check in $\mathrm{reg}$, and a schedule $B_w(t)\ge 80$ of caps on the weight of block $t$. It also fixes everything else in A.2 to A.5 that is not fixed for the chain.

**Finality.** Block $y$ is $n$ *deep* when the tip is at height $y+n$ or more. No reorganization replaces a block that is $\mathrm{fin}=128$ deep under the greatest tip that the node has adopted, except at a rejoin (A.5). Undoing a block restores all state, and a refused block or range seal (C3) changes none.

**The note tree** is binary, under $`\mathrm{KH}_{\mathrm{nt}}`$. It has $d$ levels for the position in a block, 12 for the height modulo 4,096, and 21 for the epoch. The root of one block's $d$ levels is its *block root*. The empty value is $`\mathrm{KH}_{\mathrm{leaf}}`$ of the empty string. The depth $d$ starts at 15 and may only rise, up to 19. When it rises, each earlier block root becomes the leftmost node of a deeper and otherwise empty tree, so every validator, pruned or not, keeps the block roots. We write $\mathrm{root}(h)$ for the root after block $h$, at the depth of that block's branch.

**C0 (header).** Beside a root of the chain's history, header $t$ commits separately to each of the following:

- the branch id;
- the txids, which are distinct, and the wtxids, which add the authorization digests;
- the seals with the stamp bytes of C3, and the bare objects;
- $\mathrm{root}(t-1)$, the nullifier root $\mathrm{nr}(t)$ of A.5, and the shielded pool's value $\mathrm{pool}(t)$;
- the stream digest $\mathrm{cs}$ of A.6.

Lists commit to their lengths. At genesis the roots are empty, with $\mathrm{nr}=Z$, and the pool is 0. A section that fails to match its commitment does not condemn the block hash, and neither does a bad range seal. A node caches only passes of Check, under the recomputed $\mathrm{St}$ and the proof's bytes. It caches the authorization of $X$ under the wtxid and the hash of block $p_0$, or by the transparent rules if $c=0$.

A node marks a block hash as *found invalid* only if a rule fails on data that the hash fixes: the header, its ancestors, sections that match their commitments, and a witness that matches $\mathrm{nr}(t-1)$ (A.5). A rule that reads the clock or finality marks nothing. The mark covers every chain that holds the block, and it lasts until the software release changes. No other failure is remembered.

**C1 (form and caps).** Encodings are canonical, the limits of A.2 hold, and each transaction has the branch id of block $t$. Only a coinbase has mints, each with $`0<\mathrm{vm}<2^{51}`$.

The transparent rules hold on $X$, except that when $c>0$ its inputs need not cover its outputs. Cells and mints count toward making a transaction nonempty. When $c>0$, the authorization of a transparent input has a byte cap, which is smaller for a single-key input. Both sizes are parameters.

The coinbase's outputs and mints add up to exactly the scheduled issuance plus the fees. The fee is $`\varphi+\mathrm{rung}_j`$ for a transaction with cells, and inputs less outputs for any other transaction but the coinbase.

A block has weight at most $B_w$, at most $(2^d-16)/2$ cells and at most 2 seals. Its bare transactions have total weight at most 80, the *bare allowance*. The *transparent block limits* count the header, the transactions with $c=0$ less their mints, and every $X$.

**C2 (window).** A transaction with cells needs $h+11\le t\le h+64$. Its height $h$ must be at least $A$, the first height of the branch of block $t$. It must also be at least 8,192, so that all three pinned blocks exist.

**C3 (stamps).** The proofs that cover a transaction are its *stamp*. One byte for each transaction with cells, in block order, names the stamp, and every object must pass Check under the registry of block $t$.

- Stamp 0 is *bare*. It consists of P at rank 0 with root $d_i$, for each cell, and then Au at rank 21 with root $\mathrm{sn}(b,Z)$. The block lists exactly these objects, in block order.
- Stamp $n>0$ is the $`n`$th seal, at rank TOP. Its root is $\mathrm{sn}$ of two trees, over all the $d_i$ and over all the $\mathrm{au}(\mathrm{sn}(b,Z))$ of its transactions. Transactions are sorted bytewise by txid, as the hash outputs it, and cells by index. The trees are packed to the left, and an odd value moves up a level. Seals are numbered by first use, and none is empty or has cuts.

Bare proofs are large, so old ones may be replaced by a *range seal*. Once the last block of an aligned 64-block range is 128 deep, a node may serve one seal in place of all the bare objects in the range, if there are any. The seal is under that branch's registry, sorts the transactions by height and then txid, and is named by the last block's hash. It is in no header, and its reader recomputes every fact on its own chain.

A range has at most 2,368 bare cells, or 1,024 bare payments, which take 20 core-seconds to seal (G.5). A node that reads a range seal relies on all 19 layers for supply integrity, where a bare P uses no recursion (B.5).

**C4 (effects).** A token with $j>0$ must open its gate. The validator computes $`g_j=\mathrm{cv}(\mathrm{rung}_j;s_j)`$ from the token's seed, and $g_j$ and $\mathrm{sib}$ must hash to $`\mathrm{lk}_0`$. Each nullifier in turn must be nonzero and new, and is then filed. The new leaves are appended, with $`\mathrm{amt}=\mathrm{rung}_j`$ at action 0 and $\mathrm{amt}=0$ at other actions, and the mints come last. A repeated $\mathrm{cm}$, $\mathrm{rk}$ or $\mathrm{lk}$ is no error.

**C5 (pool counter).** The pool falls by $`\mathrm{out}+\mathrm{rung}_j`$ for each transaction with cells, and last of all rises by the mints. It is never negative.

#### What is fixed for the chain

Old notes and old approvals must keep their meaning under later rules. So no branch may change any of the following.

- *Hashes.* Those named pl, pn, pol, ow, pk, cm, leaf and nf, the note tree's empty value and its nodes within a block, and their keys. Also $\mathrm{H2}$, $F$, $G$, the hash mode, $\mathrm{Com}$, $\alpha$, $\mathrm{Ex}$, $`K_{\mathrm{msg}}`$, and the tags pin and attest. No tag is ever reassigned.
- *Derivations.* Those of $\mathrm{rcm}$, $\mathrm{bl}$, $\mathrm{kn}$, $\mathrm{nk}$, $\mathrm{uw}$, the policy's mask, leaf 15, and each algorithm's $\mathrm{kd}$.
- *Rules.* That $\mathrm{alg}$ selects one signature check, that $m$ binds all effects, that $\rho=\mathrm{nf}$ and that $t\ge 1$. Also the rule for a leaf's value, the formulas for $w$ and the rungs, and the set of filed nullifiers with its trie.
- *Timing.* The numbers 8, 11, 64 and $\mathrm{fin}$, the offsets of the pinned blocks, and the block spacing.

A later circuit must keep every note spendable by its algorithm, at its value and under its one nullifier, although it may replace the signature check (A.1). No later kind of transaction may spend without $t$ signatures on $\mathrm{msg}$. The branch and the algorithm determine the signature's parameter set, and every branch lists every key version that was ever payable. Our theorems cover neither a change of parameter set nor a rule that uses the upgrade word to admit another signer.

A new branch invalidates pending transactions and needs an entry in each device's firmware table. It holds no cell for its first 11 blocks, and wallets on default settings stop building for 24. A change of KEM also invalidates addresses. A soft fork may tighten a branch's rules from some height on, and needs a software release with a checkpoint at or above that height, on a chain that keeps the tighter rules. The release must be out before that height is 1,151 deep, when joining nodes start to trust it unchecked (A.5).

### A.5 The nullifier root and pruning

Rule C4 asks that each nullifier be new. Here a *pruned node* checks that without storing any, with help from a *holder*, which stores them all. Appendix E has the proofs (E.4) and the reasons for the node rules (E.7, E.8).

**The trie.** Read a nullifier as a little-endian integer, and number its bits from the top. For a set $S$ of such keys at depth $d$, let $S_b$ hold those whose bit $d$ is $b$. Define

```math
R_d(\emptyset)=Z,\qquad R_d(\{k\})=\mathrm{KH}_{\mathrm{nr}}(k),\qquad R_d(S)=\mathrm{KH}_{\mathrm{nr}}\big(R_{d+1}(S_0),R_{d+1}(S_1)\big)\text{ otherwise}.
```

A leaf hashes 32 bytes and an inner node 64. The root $\mathrm{nr}(t)$ is $R_0$ of all nullifiers filed through block $t$.

For example, suppose that three filed keys begin with 00, 01 and 10, and a new one begins with 11. Its path goes right at the root and ends at the leaf of the third key, which shows that it is not in the set. That key and the hash of the left half are also enough to compute the new root.

**The witness** of block $t$ is the union of these paths for its nullifiers, in the trie under $\mathrm{nr}(t-1)$, with the hashes beside them. Each path ends in an empty node, or in a leaf with its key. The witness is unique and takes at most 8.3 kB per nullifier. It is no part of any block or identifier, and counts toward no cap or fee. A block with no nullifier has no witness, and needs $\mathrm{nr}(t)=\mathrm{nr}(t-1)$.

The witness comes in pieces, so that junk is caught early. First comes the *top*, in which each node below the root that lies over at most 64 of the block's nullifiers is cut off and given by its hash. Then come the *parts* under those nodes, in order of key. A block with at most 64 nullifiers has no top, and its one part is checked against $\mathrm{nr}(t-1)$.

Nodes are encoded in preorder. On a path, `1` is an inner node, `00` an empty node and `01` a leaf with its key. Beside a path or at a cut, `0` is $Z$ and `1` a nonzero hash. A cut $Z$ on a path still has a part, `00`. The top, if any, and each part have their own frame of a bit count, the zero-padded bits and the 32-byte values, with nothing left over.

**A pruned node** keeps no mempool and builds no block template. It first checks that a block's body and openings match the headers, that its nullifiers are distinct, and that all rules pass except their newness and $\mathrm{nr}(t)$. Only then does it ask for the witness, by block hash and first missing part.

It checks the top against $\mathrm{nr}(t-1)$, and each part against its hash before taking the next. A leaf's key must lie on its path, and a hash that is marked nonzero must not be $Z$. It keeps whatever has passed, and recomputes the root. It refuses unread a frame with more bits than a true piece can have, which is $12n$ for the top of a block with $n$ nullifiers and 32,896 for a part. It also refuses an inner node at depth 256. A nullifier that is already present, or a different root, makes the block invalid. Wrong bytes, or 10 s of silence, end the connection and say nothing about the block.

To choose between forks, let $K$ be the header chain with the most work that has the software release's checkpoints and branch ids, and is neither found invalid nor ruled out by finality. In a tie the node prefers its own chain, and next one on which it has a verdict, but it fetches them all. It moves only to a checked prefix of $K$ with more work than its tip. While its tip is not that of $K$, its wallets do not credit, build or release payments.

Those wallets read no mempool and cannot test other people's nullifiers. They offer their payments to a node with a mempool, which learns the origin. A pruned node may check a bought template as it would a block. No rule can stop it from mining on an unchecked parent, which weakens the trust that joining needs.

**A holder** is any node that keeps a mempool or builds templates. It keeps every nullifier, tests new ones against its own set, and takes no trie node from others. Nobody asks another node about a nullifier. A holder starts by replaying the chain, or joins at a block $s$ as below, with a list of distinct keys whose root is $\mathrm{nr}(s)$. No rule makes anyone serve that list (E.6).

By default it keeps all bodies from its start. For its last 1,280 blocks, and for blocks undone within the last 128, it keeps the bodies, the openings of the headers' commitments, nullifier lists, witnesses and *evidence*, meaning the stamp bytes, seals and bare objects. It serves these and the block roots unpaid, under one cap on uploads. A holder that joined has them only from its own $s$, which covers the shielded data of any node that joins 64 blocks later.

A holder also helps pruned nodes to reject a bad chain that has at least as much work as its own. It keeps the first block that it refused there with its evidence and openings, and the blocks since the fork with their evidence, openings and witnesses. If only C4 or the nullifier root failed, it makes that block's witness. It does this once for each chain, and keeps the data while that chain has that much work, for up to 1,280 blocks.

**Joining without replay.** A node takes the headers of $K$, which must exceed a minimum of work set by the release. It picks a block $s$, from 1,152 to 1,216 deep, such that 64 divides $s+1$. From the headers up to $s+1$, it fetches the openings of $\mathrm{nr}(s)$, $\mathrm{pool}(s)$ and $\mathrm{root}(s-63),\ldots,\mathrm{root}(s)$. It fetches all block roots and checks them against $\mathrm{root}(s)$, and then follows the blocks with their witnesses. The transparent state is in no header, so the node replays all transparent items, from genesis or from a snapshot whose hash is in the release.

Joining trusts that no invalid block lies at or below $s+1$, and following needs one holder that serves. A node that falls more than 1,280 blocks behind joins again, or replays as a holder. If no chain qualifies as $K$, the node forgets finality and joins again, which we call a *rejoin*.

### A.6 Keys, delivery and scanning

A wallet must be able to find all its notes from its keys and the chain alone. So every key is static, and whatever a wallet needs to open a note is either derived from a key or carried in the note's cell.

#### Keys and accounts

A key version $\mathrm{ver}$ names one fixed text, which gives the signature algorithm, the tree, the hash mode, the tags and the derivations. The KEM is called DK, and its *DK id*, written $\mathrm{id}$ in formulas, also names a fixed text. These two texts and that of this section form the *parameter text*.

An account has the description $\mathrm{ZA}=(\mathrm{net},\mathrm{ver},\mathrm{kind},\mathrm{idx},t,\mathrm{members})$, whose first four fields are its $\mathrm{path}$. The index $\mathrm{idx}$ has 32 bytes. The kind is single or shared, and it also encodes $\mathrm{kmax}$, the largest class of pinned block that the account may use.

- A *single* account has $t=n=1$ and $`\mathrm{idx}<64`$. Index 7 is a slow account, with $\mathrm{kmax}=1$, and the others have $\mathrm{kmax}=0$.
- A *shared* account has $n\ge 2$, $\mathrm{idx}\ge 64$ and $\mathrm{kmax}\le 2$. If it is slow, it needs $2t>n$.

Each member is a triple $(\mathrm{kd},\mathrm{uw},\mathrm{vb})$, and all these values must be distinct. The first two fields are a member's *keys*. The third is the member's contribution to the view secret, $\mathrm{vb}=F(\mathrm{seed};\mathrm{view},\mathrm{path},\mathrm{tv})$. In a shared account, that call also takes $t$ and all members' keys. The other secrets follow from $\mathrm{ZA}$.

| Value | Definition |
| --- | --- |
| The account's name $\mathrm{acc}$ | $\mathrm{H2}(\mathrm{acc};\mathrm{ZA})$ |
| View secret $\mathrm{vs}$ | $\mathrm{H2}(\mathrm{view};\mathrm{ZA})$ |
| Nullifier key $\mathrm{nk}$ | $\mathrm{H2}(\mathrm{nk};F(\mathrm{vs};\mathrm{nk}),\mathrm{pol})$ |
| Root of the viewing keys $\mathrm{vr}$ | $F(\mathrm{vs};\mathrm{vr})$ |
| Incoming, change and outgoing keys $\mathrm{iv}$, $\mathrm{chg}$, $\mathrm{ovk}$ | $F(\mathrm{vr};\mathrm{tag})$, each under its own tag |
| Address secret $\mathrm{dk}$; detection key $\mathrm{dt}$, exported as $\mathrm{dtk}$ | $F(\mathrm{iv};\mathrm{tag},\mathrm{ow})$, likewise |
| KEM seed $\mathrm{sd}$ | $F(\mathrm{dt};\mathrm{kem},\mathrm{id})$ |

The keys that can be handed out, the *key levels*, form a one-way chain. Below the seed is the account key $\mathrm{sak}=\mathrm{ZA}$, and below that the full viewing key $\mathrm{fvk}=(\mathrm{net},\mathrm{ver},\mathrm{pol},\mathrm{nk},\mathrm{vr})$. This gives $\mathrm{ovk}$, the pair $(\mathrm{chg},\mathrm{ow})$, the proving key $\mathrm{pak}=(\mathrm{pol},\mathrm{nk})$ and the incoming viewing key $\mathrm{ivk}=(\mathrm{net},\mathrm{ver},\mathrm{ow},\mathrm{iv})$. The last gives $\mathrm{dtk}$ and the addresses.

Proving P takes $\mathrm{pak}$ and the openings of the cell. Proving Au takes the signatures, the openings of $\mathrm{rk}$, and a key $\mathrm{aak}$ that consists of $\mathrm{alg}$, $t$, the policy's mask and the signers' leaves and paths.

A host mixes a *hedge key* $\mathrm{hk}=\mathrm{H2}(\mathrm{seed};\mathrm{hedge},\mathrm{acc})$ into its randomness. Recovery never needs it. A host without it uses $F(\mathrm{vs};\mathrm{vs.hedge})$, or failing that $F(\mathrm{vr};\mathrm{vr.hedge})$.

**ENROL** creates a shared account. The index is a hash of fresh nonces, so nobody has to remember which indices are in use. The parameters $\mathrm{pe}$ are $(\mathrm{net},\mathrm{ver},\mathrm{kind},t,n)$ and a text that names the members, with its length. Each member contributes a 32-byte nonce, and $\mathrm{idx}=\mathrm{H2}(\mathrm{enrol};\mathrm{pe},\text{the }n\text{ sorted nonces})$. A device runs three steps in one session, and starts again after any abort or change.

1. It reads $\mathrm{pe}$, tests it as it would test $\mathrm{ZA}$, and reads fresh randomness $\mathrm{coin}$ from the host, which is never kept or sent on. It shows $\mathrm{pe}$ with the words "view all" and "1 of 2".
2. On approval it draws $z$ and sends the nonce $F(\mathrm{seed};\mathrm{en},\mathrm{tv},z,\mathrm{coin},\mathrm{pe})$. It reads the set of nonces, which must be $n$ distinct values that include its own. It releases its keys, or reports one failure.
3. It reads the list of members, and shows $\mathrm{pe}$ with "view all" and "2 of 2". After a second approval it releases $\mathrm{vb}$.

The seeds alone do not determine a shared account. With the *banners* that the devices showed (A.8), all $n$ seeds can rebuild $\mathrm{ZA}$. They use the call EXPORT "rebuild", to a host in the user's hands, which checks $\mathrm{acc}$. For single accounts, a restore scans 8 indices of every version, or more if the user asks, and hosts warn above that. They open index 7 only on request, and show how long its unseen approvals may run (duty U5 of A.7).

**Addresses.** An address comes from $\mathrm{ivk}$ and any 16-byte *diversifier* $d$. A random one is $F(\mathrm{dk};\mathrm{rnd},\mathrm{id},\text{fresh bytes})$, and the default is $F(\mathrm{dk};\mathrm{dflt},\mathrm{id})$. A numbered one is $F(\mathrm{dk};\mathrm{num},\mathrm{id},\text{index})$, for an 8-byte index that comes with the request and is never read from disk. The diversifier gives the blind $\mathrm{bl}$, and so $\mathrm{pk}$ (A.2). It also gives a tag $\mathrm{sg}$, which marks $d$ as issued (D.1), and the KEM public key:

```math
\mathrm{bl}=F(F(\mathrm{dk};\mathrm{bk},\mathrm{id},d);\mathrm{bl},\mathrm{ow}),\qquad\mathrm{sg}=F(\mathrm{dt};\mathrm{sg},\mathrm{id},d),\qquad\mathrm{ek}=\mathrm{Addr}(\mathrm{sd},d,\mathrm{sg}).
```

The address's $\mathrm{body}$ consists of $\mathrm{ver}$, $\mathrm{net}$, the KEM's byte, $d$, $\mathrm{sg}$ and $\mathrm{ek}$. Its *fingerprint* is $\mathrm{fp}=G(\mathrm{au};\mathrm{pk},\mathrm{tv},\mathrm{id},\mathrm{body})$, and its short form $\mathrm{adr}$ is $\mathrm{pk}$ followed by the first 16 bytes of $\mathrm{fp}$. The address is $(\mathrm{adr},\mathrm{body})$. It has no date or limit on its index, and needs no directory.

An address is *payable* if its fingerprint checks, its network is ours, the branch lists its version as payable and uses its KEM, and that KEM accepts $\mathrm{ek}$. If the fingerprint did not cover $\mathrm{tv}$ and $\mathrm{id}$, an edit to either text would leave issued addresses payable but never credited.

#### The KEM slot

DK is a *diversified labeled KEM*, and each branch has one instance. Besides Addr it has four functions. In them $\mu$ is a seed, in canonical form, and $\mathrm{ad}$ is a label. D.1 gives the security games.

- $\mathrm{Enc}(d,\mathrm{sg},\mathrm{ek},\mu,\mathrm{ad})$ makes a ciphertext $\mathrm{ct}$ of fixed length, with no randomness but $\mu$.
- $\mathrm{Dec}(\mathrm{dt},\mathrm{ct},\mathrm{ad})$ recovers $(d,\mu)$ and checks them by encrypting again. If it rejects, it zeroes both, with no early exit.
- $\mathrm{Lab}(\mu,\mathrm{ct},\mathrm{ad})$ recovers $d$ for a party that knows $\mu$, such as the payer.
- Fill turns randomness into a filler ciphertext, for a cell with no payee.

An instance has no counter or limit on its use. It must do *constant work*: no branch, index, loop bound, division or class of operand may depend on a secret or decoded value. These values are the secret and shared keys, the seeds, $d$ and $\mathrm{sg}$, the vector $t$ in $\mathrm{ek}$, the hash of $\mathrm{ek}$, the randomness of encryption and of Lift, the ciphertext and its decryptions, the state of the code and the candidates. Sampling a matrix from its seed is exempt, although its time can depend on the public key. D.2 explains the list and this leak.

An implementation refuses key generation, Addr, the test of an address's key, Fill and Enc until its self-test passes.

We give four instances, and no default. The first two wrap ML-KEM-1024 and are defined below. The others are sets of our diversified KEM: [D87, on the Module-LWE instance of ML-DSA-87](../delivery/lwe-diversified-addresses.md), and [L34, on our own parameters](../delivery/lwe-diversified-addresses.md), whose defining text is in A.3 of [the cell design](cell-design.md).

| Instance | Ciphertext, in bytes | Address, in bytes |
| --- | --- | --- |
| Padded ML-KEM (MKs) | 1,736 | 1,667 |
| Plain ML-KEM (MK) | 1,616 | 1,667 |
| Diversified, D87 | 2,384 | 2,563 |
| Diversified, L34 | 1,488 | 1,507 |

Each instance has a byte of its own, a defining text and perhaps sampler tables, all of them branch constants (A.11). Its DK id is the 32-byte value $\mathrm{H2}(\mathrm{dk.id};\text{byte},\mathrm{H2}(\mathrm{dk.tab};\text{tables}),\text{text})$, without the middle field for wrapped ML-KEM.

#### Wrapped ML-KEM

Our wrapper gives a wallet $g=8$ ML-KEM keys, its *scopes*, and each diversifier picks one. So two random addresses share a key with probability 1/8. The payer derives ML-KEM's randomness from the seed $\mu$, and sends the seed wrapped under the shared key. The payee tries all eight keys.

Letters in this subsection are local, and $c$ is the whole ciphertext, of which $\mathrm{ct}$ is ML-KEM's part. Integers and bit strings are little-endian. The values $d$ and $x$ have 16 bytes, and $\mu$, $\mathrm{sd}$, $\mathrm{sg}$, $\mathrm{ad}$, $m'$ and $w$ have 32. Decaps, `KeyGen_internal` and `Encaps_internal` are those of FIPS 203.

**Keys.** The pair $`(\mathrm{ek}_j,\mathrm{dk}_j)`$ is `KeyGen_internal` on 64 bytes of $F(\mathrm{sd};\mathrm{mk.key},j)$, with $j$ as one byte, read as the standard's seeds $d$ and $z$ in that order. Let $\mathrm{scope}(d)$ be the first byte of $F(\mathrm{sd};\mathrm{mk.scope},d)$, modulo $g$. Addr returns the key of that scope. A payable key must pass the check of FIPS 203, and $h_j$ is the SHA3-256 hash of $`\mathrm{ek}_j`$.

**The plain form.** Enc sets $m'=G(\mathrm{mk.coin};\mu,\mathrm{ad},d,\mathrm{sg})$, and runs `Encaps_internal` on $(\mathrm{ek},m')$ to get $(K,\mathrm{ct})$. It outputs $c=(\mathrm{ct},w,x)$, where

```math
w=\mu\oplus G(\mathrm{mk.wrap};K,\mathrm{ad}),\qquad x=d\oplus G(\mathrm{mk.mask};\mu,\mathrm{ad}).
```

Lab removes the mask from $x$. For every $j$, Dec computes $`K=\mathrm{Decaps}(\mathrm{dk}_j,\mathrm{ct})`$, and from it $\mu$, $d$ and $\mathrm{sg}$. It accepts the least $j$ with $\mathrm{scope}(d)=j$ and $`\mathrm{Enc}(d,\mathrm{sg},\mathrm{ek}_j,\mu,\mathrm{ad})=c`$, and rejects if there is none.

On randomness $r$, Fill makes the key $`\mathrm{ek}_0`$ of the seed $F(r;\mathrm{fill.key})$, and runs `Encaps_internal` on it and $F(r;\mathrm{fill.m})$. It outputs that ciphertext, followed by 48 bytes of $F(r;\mathrm{fill.wx})$.

**The padding code.** Random bytes cannot serve as the plain form's filler, because an ML-KEM ciphertext is biased. As FIPS 203 packs it, $\mathrm{ct}$ consists of $`u_0,\ldots,u_{1023}`$, of 11 bits each, and $`v_0,\ldots,v_{255}`$, of 5 bits each. Each $u_i$ is a residue $l$ modulo $q=3329$, compressed to

```math
\mathrm{Cp}(l)=\lfloor(4096\,l+q)/(2q)\rfloor.
```

With 3,329 residues and only 2,048 values, some values have two preimages and the rest have one. Call the former *heavy*, and let $\mathrm{lo}(u)$ be the least preimage of $u$. Likewise $v$ has $f(v)$ preimages, where $f(0)=105$ and otherwise $f(v)=104$. We give $v$ the interval of that length that starts at $s(v)$, where $s(0)=0$ and otherwise $s(v)=104v+1$.

The code removes the bias by choosing random preimages, and packing them into a string of bits in the manner of an arithmetic code. It is simplest to define by its decoder. Unc reads a string $X$ of 1,688 bytes as a 24-byte state $z$, followed by 52-bit fields $`t_0,\ldots,t_{255}`$. For $i=0,\ldots,255$ it takes three steps, and then it outputs $(l,v,z)$.

1. Divide $2^{52}z+t_i$ by $q^5$, with quotient $a$ and remainder $e$.
2. Write $e$ in base $q$, with digits $`y,l_{4i},\ldots,l_{4i+3}`$, least significant first.
3. Let $v_i$ be the value with $`s(v_i)\le y<s(v_i)+f(v_i)`$. Return the unused part of $y$ to the state, by $`z:=f(v_i)\,a+y-s(v_i)`$.

In the other direction, $\mathrm{Lift}(\mathrm{ct},\beta,\tau)$ chooses a triple $(l,v,z)$ by 1,024 random bits $\beta$ and a random 448-bit integer $\tau$. It sets $l_i=\mathrm{lo}(u_i)$, plus bit $i$ of $\beta$ if $u_i$ is heavy. It starts from $B=2^{192}$, sets $B:=f(v_i)\lfloor 2^{52}B/q^5\rfloor$ for $i=0,\ldots,255$, and takes $z=\lfloor\tau B/2^{448}\rfloor$. By Lemma 1 of D.2, every such triple has exactly one preimage $X$ under Unc. That string is close to uniform if $\mathrm{ct}$ is the compression of uniform residues.

**The padded form** sends $c=(X,w,x)$, where $X$ is that preimage for $(\beta,\tau)=G(\mathrm{ms.lift};\mathrm{id},\mu,\mathrm{ad},d,\mathrm{sg})$, read as 184 bytes with $\beta$ first. Dec starts by running Unc and setting $\mathrm{ct}=(\mathrm{Cp}(l),v)$. Fill is simply 1,736 bytes of $F(r;\mathrm{fill.bytes})$. Everything else is as in the plain form.

**Evaluating Dec.** We allow two other ways to compute Dec, which D.2 compares with the definition. Neither is a validated use of FIPS 203.

- *Form K* uses only standard calls. In place of the test $\mathrm{Enc}=c$, it tests that $K$ is the first half of the SHA3-512 hash of $m'\Vert h_j$, and that $(l,v,z)$ is the output of Lift.
- *Form S* runs ML-KEM's inner decryption under all $g$ keys, which gives messages $m_j$. Without branching, it picks the least $j$ with $m'=m_j$ and $\mathrm{scope}(d)=j$. If there is none, it goes on with scope 0 and rejects. It encrypts once, and tests that Lift of the result is $(l,v,z)$.

For plain ML-KEM, form K omits the test of Lift, and form S compares its result with $\mathrm{ct}$.

#### Notes on the wire

Each note is opened by one *note key* $k$, which is bound to its place by a label. Action $a$, if it is action $j$ of its cell, has the label $`\mathrm{ad}=\mathrm{B2}(0,\mathrm{nf}_a,\mathrm{rk},j)`$ and $`\rho=\mathrm{nf}_a`$. For a mint, $\mathrm{ad}=\rho=\mathrm{B2}(1,\text{height},\text{previous hash},\text{rank},\mathrm{vm},\text{nonce})$.

The note's randomness is $\mathrm{rcm}=F(k;\mathrm{rcm},\mathrm{pk},v,\rho)$, which gives $\mathrm{cm}$. The field $\mathrm{hdr}$ holds $v$ in 51 bits and 13 zero bits, xored with $F(k;\mathrm{pad},\mathrm{cm})$. The field $\mathrm{mem}$ is the SIV encryption under $F(k;\mathrm{mem})$ of the memo's text, padded injectively, with $(\mathrm{ad},\mathrm{cm})$ as associated data.

*Open* reverses this. It unmasks $\mathrm{hdr}$ and tests the zero bits, or takes $v=0$ for a mint. It recomputes $\mathrm{cm}$, tests $\mathrm{amt}\le v$ in mode 0, and credits the leaf's value. Credit ignores the fields $\mathrm{out}$ and $\mathrm{mem}$, and a memo that fails its tag shows no text.

A payment uses the $\mathrm{ovk}$ of the account that spends in the same action. Own outputs and dummies use the $\mathrm{chg}$ of one account of the mask, its *home*.

- *An own output* needs no KEM. It has $k=F(\mathrm{chg};\mathrm{note},\mathrm{ad})$, $\mathrm{bl}=F(k;\mathrm{bl},\mathrm{ow})$ and an empty text. If it is output 1, the cell's $\mathrm{ct}$ and $\mathrm{out}$ are filler.
- *A payment* is output 1 or a mint. Its seed is $\mu_s=F(\mathrm{ovk};\mathrm{seed},\mathrm{id},\mathrm{ad},\mathrm{adr},\mathrm{fs})$, cut to canonical form, and Enc makes $\mathrm{ct}$ from it. Its note key is $k=G(\mathrm{note};\mu_s,\mathrm{ad},d,\mathrm{pk})$. The payer's record is $\mathrm{out}=\mathrm{adr}\oplus F(\mathrm{ovk};\mathrm{out},\mathrm{ad},\mathrm{cm},\mathrm{fs})$. Here $\mathrm{fs}$ is 32 zero bytes, or 32 fresh secret bytes if the payer wants to keep no record.
- *A dummy input* has mode 0, $v=\mathrm{amt}=w_2=w_3=0$ and $(\rho,\mathrm{rcm},\mathrm{bl})=F(\mathrm{chg};\mathrm{dum},\mathrm{ow},\mathrm{rk},j)$.

#### Scanning

A wallet runs four trials on every cell of the validated blocks, in any order.

- **In**, with $\mathrm{ivk}$, finds receipts. It runs Dec, derives $\mathrm{pk}$ from $d$, and runs Open. Credit needs both to pass.
- **Own**, with $(\mathrm{chg},\mathrm{ow})$, finds change. It runs Open at both outputs.
- **Spent**, with $\mathrm{nk}$, looks for the nullifiers of held notes.
- **Out**, with $\mathrm{ovk}$, finds records of payments. It recovers $\mathrm{adr}$, $\mu_s$, $d$ (by Lab) and $k$, and runs Open. A hit does not show delivery. It is the account's own only if the cell has the nullifier of a held note or of the account's dummy, and never at a mint.

The trials In and Out use the KEM of the block's branch. The trial In keeps to that branch's payable versions, and the others try every version. A wallet never removes a version, a DK id or a fee unit from its table. A wallet without a full node checks the proof of work and the stream digest, in place of validating. Reading the mempool is a setting, either all or none. A wallet scans a transaction there only after it has passed every check, and treats a hit only as a hint.

**The stream.** A ciphertext splits into its *bulk* and its last 16 bytes $\mathrm{dx}$, which are all that Lab reads. Put $\mathrm{dc}=\mathrm{B2}(\mathrm{bulk})$ and $\mathrm{dm}=\mathrm{B2}(\mathrm{mem})$, for cells and mints alike. The *stream digest* $\mathrm{cs}$ is $\mathrm{B2}$ of the digests of two columns, each over all transactions in block order.

- *Column T* starts each transaction with $c$, $n_X$, $e$ and $j$, one byte each, and $x$ in 4 bytes. If $c=0$, the number of mints replaces $n_X$, and $e=j=0$. For each cell it holds both nullifiers, both $\mathrm{cm}$, $\mathrm{rk}$, both $\mathrm{hdr}$, $\mathrm{dx}$ and $\mathrm{dc}$. For each mint it holds the value, $\mathrm{cm}$, the nonce, $\mathrm{dx}$ and $\mathrm{dc}$.
- *Column O* holds the $\mathrm{out}$ fields of cells and mints.

The bulk and the memo belong to the body at any depth, and every validating node tests their lengths and computes their digests. Holders keep them for at least 1,280 blocks, and by default from their start. Pruned nodes keep them for 128. A node may choose to skip them, or the evidence, under 1,152 blocks of work, and it then trusts that work. Recovery, replay, joining and any read more than 1,280 deep need an *archive* of bodies, nullifier lists and evidence, which nobody is paid or forced to keep.

**Reads.** A wallet's requests should not depend on what it finds. It reads ranges of blocks, with the headers from 8,256 below and all block roots, and computes its Merkle paths from the stream and these roots. The range, time and level of a read depend only on the birthday, the cache's height, the tip and a fixed setting, and a range closes at a time fixed by its size and the setting. Trials do constant work. A hit causes no traffic, delays no read and counts toward no cap.

A part that is missing, or that fails a digest bound by the header, voids its range and all later ones. No test that uses a key can void a range. No read carries a nullifier, position or txid, with one exception: fetching a memo below level B takes the whole body and checks it against the txid, which leaks that txid.

The *birthday*, where scanning starts, is genesis unless the user enters one that was written down with the seed or banner. No host infers it. A late birthday hides notes, so the user checks the height against a source other than the host. It applies only to that seed or banner, and is shown with the balance. An account that has just been enrolled starts empty at the cache's height, and its members may write down a birthday 128 blocks earlier.

**Levels.** The user sets one of three levels of reading.

| Level | What the wallet reads |
| --- | --- |
| B, the default | Bodies, with the leading bytes of column T |
| S | The columns with each bulk in place of $\mathrm{dc}$, the txids and the block roots |
| D, an option | The columns, txids and block roots, and a server's 32-byte answer $\mu$ for each cell and mint |

At level D the user gives a server the detection key of one account. The server learns when payments arrive, links addresses, and opens notes to addresses that it knows. It can also omit payments, and so identify a nullifier. Each account has its own secret, authenticated connection, with messages of fixed length. A request must name its last block hash. The server runs the whole of Dec, and answers 0 if it rejects.

The wallet runs *Credit* on every answer, including 0, under the branch's KEM and payable versions. Credit tests that $\mu$ is canonical, computes $d$ by Lab and then $k$, and runs Open. It also runs Enc to the wallet's own address at $d$, and tests that the bulk hashes to $\mathrm{dc}$. Failures are ignored, so the balance is only a lower bound. A missing cache record is rebuilt at level S or B.

**The cache.** A *record* consists of a block hash and a function of the keys and the chain, and at level D of the answers too. It is checked against the headers, has a checksum, and carries undo data for $\mathrm{fin}$ blocks. A host keeps one for each combination of account, key level, birthday, read level, server, transparent key and index count, and the parameter texts of all branches up to the record's block.

Records are written at the end of every range, for its last block. One range serves all of a host's accounts, starting from the lowest usable record. A record is rewound to its newest block that is in the chain, and counts as missing if there is none or if it is corrupt. It is never overwritten from a chain with less work, counted on checked headers.

The record keeps the openings and in-block paths of spent notes. For every cell with an Own or Spent hit it keeps the height, the txid, $n_X$ and both nullifiers, for the tests of A.7. An Out hit in such a cell that is not the account's own shows as "sent, unconfirmed". Below level B, $n_X>0$ shows as "X unread". Transparent inputs need level B, and so does naming a log entry (A.7) that has one, from that entry's height $h$ on.

#### Disclosure

The pair $(\mathrm{pk},k)$ opens one output. An address and $\mu_s$ prove delivery at output 1 or a mint. The verifier checks that the address is payable in that branch and has a fingerprint that the payee showed, that $\mathrm{ct}$ and $k$ recompute, and that Open accepts.

A wallet can also prove that it made a payment (PAYER) or holds an address (ADDR), with no new circuit. It proves a *shadow cell*, which is signed as an attestation and so cannot be mined. This is a Build (A.7) with $a_1=a_2=0$, dummies for other inputs, and own outputs. Its digest $V$ is $\mathrm{H2}$, under the tag attest, of the branch, the parameter text, the text of Build, the account, the kind of proof, its subject, the verifier's 32-byte nonce $\nu$, a text, and the root of the note tree.

From the cell's one commitment $\mathrm{rk}'$, the verifier computes the signed digest $m'$ of A.8, the fact $d'$ of a cell that is first and last, and $`R'=\mathrm{KH}_R(\mathrm{rk}',Z,\ldots,Z)`$. It computes $M'$ with $m_0=m_1=m_2=m'$. Under its tip's registry and depth, it Checks P at rank 0 with root $d'$, and Au at rank 21 with root $\mathrm{sn}(\mathrm{PART}(1,M',R'),Z)$.

- **PAYER** spends the input of a mined action $a$ again, with $`\mathrm{nf}_0=\mathrm{nf}_a`$ and $\mathrm{out}=0$. The subject is $`(\mathrm{txid},a,\mathrm{nf}_a,\mathrm{cm}_a)`$ and the three digests of the mined cell. The root is $\mathrm{root}(h_0)$ (A.7), with $h_0\ge A$, on the host's chain, which must hold the txid. The verifier does not check that root. It tests that $`(\mathrm{nf}_a,\mathrm{cm}_a)`$ is action $a$ of the transaction, and reads nothing else. The proof speaks for output $a$ only, and says nothing of its value.
- **ADDR** spends an imaginary note to the address, and $\mathrm{out}=1$ forces the prover to use it. The subject is $\mathrm{fp}$, and $\mathrm{pk}$ comes from the address with that full fingerprint. The tree has one leaf, at position 0, with $v=0$, mode 1, $\mathrm{amt}=1$, $w_2=w_3=2^{64}-1$ and $(\rho,\mathrm{rcm})=G(\nu,\text{subject},\text{text})$. The proof does not show that $d$ or $\mathrm{ek}$ is the prover's.

### A.7 Wallet rules

Most of these rules guard against paying twice. Suppose that a payment was approved but has not appeared, and its user tries again. Someone may hold the first try and still mine it. So the retry spends one of the same notes, and then at most one of the two can be mined. If no such note is free, the host refuses until the first try is ruled out by a part of the chain that the retry pins, or that is final. And if the first try was already sent, a retry on its notes waits until that try expires or loses an input. Appendix F states what this achieves (F.2) and what each clause prevents (F.4).

The host reads a chain $C$ at level B or S, without gaps from the birthday to its tip $T$. At level D a host only watches and receives, and it builds, signs and releases nothing. The default signed height is $h_0=8\lfloor(T-10)/8\rfloor$. The rules are for transactions with cells. A build with $c=0$ only skips locked prevouts, and names and logs nothing.

Let $\mathrm{ks}$ be the hedge keys of all accounts in a request, and $z$ the host's fresh randomness. The *text of Build* includes the digest of the host's program wherever it is hashed. A *delay* is a time uniform in $[0, 600)$ seconds. It is derived by $G$, under the tag wait, from $z$, $\mathrm{ks}$, the parameter text, the text of Build, the tip's hash, the request and, once it exists, $m$.

#### The log

A *plan* is a payment laid out for approval. Its input set $S$ holds the nullifiers of the inputs with nonzero value in the signer's mask and, if the mask has cell 0, all prevouts. No rule compares any other input with the log. A plan *meets* an entry if their input sets intersect.

An *entry* of the log is $(\mathrm{id},\mathrm{txid},S,x,\mathrm{pays},\mathrm{sent},\mathrm{label})$. Its id stands for one request and all its retries, and $\mathrm{pays}$ says that the mask names a payee or a transparent output. It stores $x$ as on the wire, but the rules read the lesser of $x$ and the last height of its branch.

A request is either new, with the id $\mathrm{H2}(\mathrm{id};\mathrm{txid})$, or *redoes* one id that its user picks. It then *names* all entries with that id. A redo may have any payees, and one with none is a *cancel*. A txid that is already logged redoes its own id, and is refused if the user picks another.

- While $x\ge T$ and $C$ spends no member of an entry's set $S$, those inputs are *locked* for other ids. An input is *free* if it is held at or below $h_0$, unspent and not locked.
- With $q=\max(p_k,T-128)$ for the plan's pinned block $p_k$, an entry is *live* if $x>q$ and $C$ spends none of its inputs at or below $q$. Up to $q$, the pinned block or finality fixes the chain.

**W1 (inputs).** Inputs *fit* if they keep $c$ and $w$ within their limits. Go through the named entries that the plan does not yet meet, oldest first. For each live one, and for each other one if it fits, take the free note of least position in its input set that the plan can spend. Take a transparent input only if the request lists it.

The *need* is the payments and the signer's share of the fee, less the transparent inputs. A mask with cell 0 adds a *reserve* of $`\mathrm{rung}_2`$. Take the fewest free notes that reach this sum, breaking ties by position. If no set that fits does, refuse as if for lack of funds, unless the request waives the reserve. In that case take the need alone, with $a_1=a_2=0$.

**W2 (before signing).** The builder's host runs this rule before the plan leaves it, and then every signer's host does. It runs once for each host, session and mask, and in a joint transaction at the step Part. It starts on an act of the user, and is one durable step that comes before any signature.

1. Run device rules A1 to A5 of A.8. Open the $\mathrm{rk}$ of each cell in the mask on the policies of the signing accounts. Open the links of the mask's cells, and of the next cell, on the running sums.
2. Require that $x>T$, that the pinned block is block $p_k\le T-10$ of $C$, and that $S$ is nonempty and free. A redone id must have an entry, and a cancel must meet one. Then run the *sent test* on every sent entry of another txid that the plan meets and of which $C$ spends no input: its expiry must be below $\max(T,h+10)$. In this rule, an entry of a shared account counts as sent once $T$ reaches that entry's $h+10$.
3. If the mask pays anyone, take each named entry that pays. Refuse unless $C$ has been read from that entry's height and lacks its txid. Refuse if it is live, differs from the plan in txid or input set, and is not met. Then run the *show test*: show any unnamed txid that spends one of its inputs, whether in $C$ or in an entry with $x\ge T$. If there is one, an unattended host refuses.
4. Show each named entry as mined, live until $x$ or ruled out at $q$, and whether the plan meets it.
5. Once the user passes this, write the new entry, which inherits $\mathrm{sent}$ from its txid, and drop the id's other unsent sessions.

Finding an entry mined ends the request, and so does an unattended refusal.

**W3 (upkeep).** A host checks the whole mempool, against the rules for the next block, or none of it. A checked transaction there that spends the host's own inputs sets $\mathrm{sent}$. If it has no entry, it gets a paying one on those inputs, with the id $\mathrm{H2}(\mathrm{id};\mathrm{txid})$. The flag $\mathrm{sent}$ is never cleared. The entries of an id are one checksummed item, and a corrupt item is shown as a loss. They are lost together, or leave together once all have $x\le T-128$. No rule starts a read.

#### Building and releasing

**Build** takes the keys, the chain $C$, the request, the log and the randomness $z$.

- *Heights and fee.* The height $h$ is $h_0$, or later if the request says so, and at least 8,192. Its branch is the transaction's, and must also hold height $h+30$. The class $k$ is the least with $p_k\le T-10$. The exponent $e$ is 0 unless the user asks, and $`a_j=\mathrm{rung}_j`$ unless W1's waiver applies.
- *Inputs* follow W1, which skips notes worth at most $\mathrm{be}\cdot 2^e$, except for named entries. The number of cells is the least that fits the inputs and payees, with one payee for each cell, at output 1.
- *Outputs.* The home account is that of the transparent inputs if there are any, and otherwise that of the input of least position. The change is output 0 of the mask's first cell. The user's other accounts, and mints, are paid at an address with a fresh diversifier.

A Build draws its masks and fillers from $r=G(\mathrm{hedge};z,\mathrm{ks},V)$. The digest $V$ covers the Build's choices, so that Builds which differ in any of them get different masks even if the random source is stuck. It is $\mathrm{H2}$ of:

- the branch, the parameter text, the text of Build, the tip's hash, $h$, $k$, $e$ and the pinned block's hash;
- the accounts, the account of each item, and the home, where an account is $\mathrm{ZA}$, or $(\mathrm{net},\mathrm{ver},\mathrm{pol})$ for a host without it;
- the inputs as $(\lambda,\mathrm{val})$, the own mask, which holds every cell unless the transaction is joint, and $c$;
- the payments, each with its address, value, text and whether it keeps a record;
- the change, the $a_j$ and $X$, and in a joint transaction the layout and nonces.

Values $F(r;\mathrm{tag},\mathrm{index})$ give the order of the items, which is uniform among the orders that fit, the fillers and $\mathrm{fs}$. They also give the seeds of masks and gates, by the cell's index in the whole transaction. A link's seed comes from the owner of its cell.

Any edit is a new Build. Every Build is an act of a user or a calling program, and one that is unattended or repeats a refused request first waits a delay.

The openings, signatures and seeds form a *session*, which serves one Build and one $m$, and may be lost. It stores the root or $\mathrm{msg}$ with each object and signature, sends these only on its own connections, and compares them before Check. Gate seeds never leave the builder. The values $z$ and $r$, provers' randomness, and the sessions and payees of payments with no record stay in RAM.

**Release** sends the payment, once $T\ge h+10$. A post-dated payment first waits a delay, drawn at that moment. The host proves P on $\mathrm{root}(h)$, at any time after block $h$, and checks all the rules that it can for height $T+1$ on $C$. It drops an unsent session if that fails, or if $`x<T+4`$. It also drops it if the plan meets a sent entry of another txid that has $x\ge T$ and of which $C$ spends no input. Otherwise it sets $\mathrm{sent}$, in one step with these tests, and sends everything.

Release may start unattended only from RAM and while $T\le h+18$, a condition that is tested before the delay. Any other release is an act of the user, with the log's entries shown. So are proving again, bumping the fee, and any offer beyond those of relay rule R6 (A.9).

**Joint transactions** have class $k=0$ and $\mathrm{np}\le 16$ parties. Each party's mask is an interval of cells, and each nets exactly its own share of the fee, so the running sums at the borders are public. There are four steps.

1. *Agree.* With their users present, the parties fix $X$, $e$ and the *layout*, the list of their masks, in which the proposer holds cell 0. The height is $h_0+16$, and a party accepts one within 8 of its own. Each contributes a nonce, which is $G$, under the tag nonce, of $z$, $\mathrm{ks}$, the branch, the parameter text, the text of Build, the tip's hash, its own mask and all that was agreed.
2. *Draft.* Each party runs Build. It sends each $\mathrm{rk}$ and the digests of its cells, and the opening of its first link unless that is $`\mathrm{lk}_0`$. It refuses unless $c$, $X$, $e$ and $h$ are as agreed, $m$ holds its own cells, and the border links open to the public sums. It sees other cells only as digests, so a peer is bound to no payment.
3. *Part.* Each party runs W2, has its devices approve, and sends Au at rank 12. A joiner, by default the proposer, hands out Au at rank 21 and keeps the J and Arr objects.
4. *Send.* At block $h+10$, each party verifies $b$ on the $M$ of its own chain, and makes the tests of Release on its own part. It then sets $\mathrm{sent}$, and hands its peers its cells, their proofs P and the authorization of $X$. The proposer goes first, and a peer checks the proposer's against $m$, $\mathrm{root}(h)$ and $C$ before it sets $\mathrm{sent}$ and follows. The proposer draws a delay as it starts the handover. Once both have ended, it alone sends the transaction, if the tests pass again.

The handover has no delay. It and the proposer's delay start unattended only under the condition for Release. If a peer sends the transaction, that is an act of its user.

**Provers.** The hedge of A.1 is $G(\mathrm{prove};\text{fresh bytes},\text{hedge keys},m)$, and provers and aggregators add a secret of their own. A delegate gets one witness, on a private connection: $\mathrm{pak}$ and the openings for P, or $\mathrm{aak}$, the openings of $\mathrm{rk}$, the signatures and the three $m_k$ for Au. It never gets $\mathrm{hk}$, $r$, the hedge, seeds, ciphertexts or memos. Wallets never seal their own transactions.

Every builder has an account. The device that signs for cell 0 refuses transparent inputs whose keys come from another seed (device rule A4). So a builder with such inputs does all its signing on its host, without the protection of A.8.

Mints are built under the miner's account, with $\mathrm{fs}=0$ and nonces from $r$. Their $V$ is $\mathrm{H2}$ of the branch, the parameter text, the text of Build, the account, the height, the parent, and each mint's value, address and text.

**Duty U5.** The user reads the history and the log before paying. A retry or correction redoes its id, even after a refusal or a cancel. Hosts show that approvals which they have not seen may run for another 96, 1,280 or 8,256 blocks above $T$, according to $\mathrm{kmax}$. A host without $\mathrm{ZA}$ shows the last figure.

#### What is not claimed

The rules have these limits, beside those in Appendix F.

- Members who each rebuild when their wait ends refuse each other's plans, until one of them acts on the live plan.
- A cancel on a cloned host is not covered while another host holds the session.
- After entries are lost, a retry may be dropped and lock its notes until $x$. A shared plan that nobody signed locks its builder's notes for as long.
- After a rejoin (A.5), a wallet can pay twice on entries that left its log when they were 128 deep.
- If signing runs past $h+18$, or the host restarts while a payment waits, the release needs a user, and without one the payment expires. A waiting payment also expires if a redo of it passes W2, which drops the payment's session, and is then declined.
- RAM is taken never to be copied or restored. A host that resumes from a snapshot of its RAM can release a payment that was canceled since.
- A host signs only one mask for each txid.
- The account at index 7 can be slow only when it pays alone and without transparent inputs.

### A.8 The device

The device must protect its user from a host that may lie about everything. It cannot see the chain, but it can recompute every nullifier and output of the cells that it signs. So it knows how much value goes in, how much comes back as change, and how much goes to payees that it can name on its screen. Whatever is left over must fit within its share of the fee, or it refuses.

Take a reference payment with a fee of 5, and so a highest rung of 15. It spends 135, pays 30 and has change of 100. The screen shows 135 in, 30 to the payee, 85 kept, and a fee of 5 with "up to 15 more". If the host lowered the change to 99, then 6 would be left over, and the device would refuse. Theorem B of B.3 turns this check into a bound on what an account can lose.

#### What the device stores and trusts

The device stores a seed of 256 uniform bits, and nothing else. Generating, importing and wiping a seed all start on the device. We trust its firmware, with its start and its updates, and assume that it runs without faults, since one fault on a pointer can reveal the seed. It has an unpredictable random source. It reads a request once, as a stream, computes over exact integers and pages out no RAM. Accounts with $n=15$ and transactions with $c=32$ must fit (G.7). The device handles one cell at a time, so what it holds between cells does not grow with $c$: the refs, with a description $\mathrm{ZA}$ of at most 1.5 kB, the running sums, the running digests of the three sections, and the key paths and outpoints of at most 75 transparent inputs.

Text from the host is shown whole, escaped and marked, on the same page as the line that it belongs to. The device refuses what does not fit. No derived value and no refusal leaves it before the user acts. After a gesture that releases anything, it reads no more of the request, except at the first button press of ENROL (A.6).

The firmware includes a *table*, which no request can write. The table lists the networks and, for each branch id, the fee unit $\mathrm{be}$, the payable key versions and the DK id, which names the KEM. For each branch and key version it has an *entry*, the set id under which to sign. An update may append entries. It may also *strike* a set, after which the device signs under none of that set's entries. It never changes the key versions, their algorithms, their $\mathrm{tv}$ on each network, the DK ids or the fee units.

#### Showing and exporting

A *ref* names an account to the device. For a single account, nothing more is read. For a shared one, the host supplies the description $\mathrm{ZA}$, which fixes the key path. It must pass the tests of A.2 and A.6 and list the device as a member.

Every screen that names an account is headed by its *banner*. This shows the network, the key version, the kind of account, $t$ of $n$, the largest class $\mathrm{kmax}$, the device's *seat* (its position in the list of keys), and the account's name $\mathrm{acc}$ in full. It also shows the index $\mathrm{idx}$, always for a single account and in SHOW and EXPORT for a shared one.

- SHOW, given a ref, shows the banner and $\mathrm{ZA}$.
- SHOW, given a ref, a branch id and a diversifier $d$, shows the branch and the address's fingerprint $\mathrm{fp}$, if the branch is of the ref's network, the address is payable on it and its key version's entry there is not struck. The device can also draw $d$ itself. It then marks $d$ as new, and releases it on a press.
- EXPORT, given a ref and a key level, shows the level and releases its keys on a press. The levels are $\mathrm{sak}$ with $\mathrm{hk}$, $\mathrm{sak}$ alone, $\mathrm{fvk}$, $\mathrm{pak}$, $\mathrm{ivk}$, $\mathrm{ovk}$, $(\mathrm{chg},\mathrm{ow})$ and $\mathrm{dtk}$ (A.6).
- EXPORT "rebuild: view all" helps to rebuild the description of a shared account, with $n\ge 2$ and $\mathrm{idx}\ge 64$. It shows $\mathrm{idx}$, the numbers in the enrollment parameters $\mathrm{pe}$, and $\mathrm{H2}$ of any list of members. It releases the member's $\mathrm{kd}$ and $\mathrm{uw}$, or its $\mathrm{vb}$ for a list that it read beforehand.

A list of members, here or in ENROL, must pass the tests of A.2 and A.6, have the $n$ of $\mathrm{pe}$ and contain the device's own keys.

#### Approving a payment

Spend keys sign only in the calls APPROVE and ATTEST. Transparent keys sign elsewhere only when $c=0$, and the signing code then computes the empty section digests itself.

APPROVE takes refs, a transaction, a mask of cells, a class $k$, the hash of the pinned block, and openings. The refs are one shared account, or up to four single accounts of this seed, with $`\mathrm{idx}<8`$ if there are several. One of them is the *home* account, which receives the change and owns the dummies. Bit 0 of the mask is special, because whoever signs cell 0 also answers for the gates and the transparent items.

**Device rule A1 (form).** The device checks the following.

- The refs share a network and a key version, and the branch, the transparent key paths and the tags are that network's.
- The table has an unstruck entry for this branch and key version. That entry alone fixes the signature's parameter set.
- $1\le c\le 32$ and $`0<\mathrm{mask}<2^c`$, and $k\le\mathrm{kmax}$ for every ref.
- The fee exponent, which it reads in the clear, is $e\le 5$. The expiry $x$ is a multiple of 8, and the lock time is 0.
- If bit 0 is set, $w\le 80$.

It recomputes $m$ and $m_k$. For this it reads the cells of the mask whole and at their index, the other cells as digests, and the transparent items in full. It allows no mint.

**Device rule A2 (inputs).** For each action $a$ of the mask, the device recomputes the nullifier as in clause S1 of A.3, under the $(\mathrm{nk},\mathrm{pol})$ of a ref whose algorithm the branch lists. Call that ref $`\mathrm{ref}_a`$. The input's value is added to the sum $`\mathrm{in}[\mathrm{ref}_a]`$. A value of zero is allowed only for the home account's dummy for this $(\mathrm{rk},j)$, where $j$ is the action's index in its cell. Every ref must occur.

**Device rule A3 (outputs).** Each output is one of two kinds (A.6).

- For an *own* output, the device recomputes $\mathrm{cm}$ and $\mathrm{hdr}$ under the home account. Its value is added to the sum $\mathrm{kept}$.
- A *payment* has $j=1$ and a payable address, whose key version has an unstruck entry for this branch. The device recomputes $\mu_s$, $\mathrm{ct}$, the note key, $\mathrm{cm}$, $\mathrm{hdr}$, $\mathrm{out}$ and $\mathrm{mem}$ under $`\mathrm{ref}_a`$. The payment is *named*: it gets a line on the screen, and its value is added to the sum $\mathrm{named}$.

With several refs, $\mathrm{kept}>0$ is allowed only if $\mathrm{in}[\mathrm{home}]>0$.

**Device rule A4 (first cell).** The value $\mathrm{cap}$ is the most that a fee bump can cost. If bit 0 is not set, $\mathrm{cap}=0$, and the device neither counts the transparent items nor signs for their inputs. If it is set, the following must hold.

- Output 0 is an own output, of some value $v$. The device recomputes $`\mathrm{lk}_0`$ from the gates' openings $(a_j,s_j)$, with $`a_j\in\{0,\mathrm{rung}_j\}`$ for $j=1,2$. It sets $\mathrm{cap}=\max_j a_j$, requires $\mathrm{cap}\le v$, and counts only $v-\mathrm{cap}$ as kept.
- Every transparent output has an address script, and is named.
- If there are transparent inputs, then $k=0$, and $`\mathrm{ref}_0`$ is a single account and the home account. Each is a single-key input, whose key path consists of the network, that account's index, and a change flag and an index from the host. Their values are added to $`\mathrm{in}[\mathrm{ref}_0]`$ and shown separately.

**Device rule A5 (the remainder and the screen).** Let $\vert\mathrm{mask}\vert$ be the number of cells in the mask, and let $[\text{bit }0]$ be 1 if it has cell 0 and 0 otherwise. The device refuses unless

```math
\mathrm{rest}=\mathrm{in}-\mathrm{kept}-\mathrm{named}-\mathrm{cap}\ \le\ \big(2\vert\mathrm{mask}\vert+[\text{bit }0]\,(3+n_X)\big)\cdot\mathrm{be}\cdot 2^e.
```

The right side is the mask's *share* of the fee. The screen shows these lines.

- For each ref: the banner, $\mathrm{in}$, $\mathrm{kept}$, the number of kept notes, and how much is kept in notes worth at most $\mathrm{be}$.
- For each named output: its fingerprint or transparent address in full, its value and its text, and "no sent record" if $\mathrm{fs}\ne 0$.
- For the whole request: $\mathrm{rest}$ as the fee, "up to $\mathrm{cap}$ more", $c$, the mask, the branch, "blocks $x-53$ to $x$", $k$ and $\mathrm{msg}$.

If $e>0$, then $\mathrm{rest}+\mathrm{cap}$ and "times $2^e$" also get a page and a press of their own.

**Device rule A6 (the approval).** The user must have seen what they approve. A host could otherwise stall the display, so that an impatient second press confirms a page that nobody read.

- A press or gesture counts only if it begins in this session, after its page has been shown whole for a fixed *dwell* time with the buttons up. Sessions run one at a time, from idle and with RAM cleared. This holds for every call.
- The device first reads the refs, the mask, $c$, the branch and the number $K$ of named lines. Transparent outputs count toward $K$, which is checked at the end.
- Lines may be paged. Each page is drawn whole, marked "$`i`$ of $K$, not signed", and replaced only after a press that counts. Reads and pauses depend only on the types that the host declared.
- A failed check blanks the later pages. It is reported once, at the end, after a press.
- The closing pages repeat the banners. They show the sum and number of the named lines, all other lines of rule A5, and the *horizon* of class $k$, which is how long the approval can stay valid. Signing takes one more gesture.
- The device then draws and fixes its random bits, and reads nothing more from the host. It runs twice from the seed, with the checks of signature rule SR8 (A.1). If the runs agree, it releases a signature on $\mathrm{msg}$ for each ref, and one signature for each transparent input.

#### Attesting

ATTEST signs for the payer and address proofs of A.6, PAYER and ADDR. It takes a ref, the kind of proof, its subject, the verifier's nonce $\nu$, a policy commitment $\mathrm{rk}'$ and a text, and computes

```math
m'=\mathrm{B2}(\mathrm{attest};\text{branch id},\text{kind},\text{subject},\nu,\mathrm{rk}',\text{text}).
```

The branch and its entry are checked as in rule A1. From openings that the host supplies, the device recomputes the subject's $`\mathrm{nf}_a`$ or $\mathrm{fp}$ under the ref. It shows "not a payment", the banner, the branch, the kind, the subject and the text. For a payer proof, it shows output $a$ as the scan Out reads it, or else "no record". Then it signs $`\mathrm{KH}_{\mathrm{msg}}(m',[1])`$ as in rule A6.

#### The user's duties

The theorems compare what happens on chain with what the screens showed. Only the user can compare the screens with what was meant. Thanks to the pinned block, that involves no dates.

**Duty U0 (the account).** Check that each banner, with $\mathrm{acc}$ in full, equals the one written down for the intended account. Before writing down a new account, check an old banner with the device in hand.

**Duty U1 (the screen).** Approve only if the whole screen is acceptable on its own, and never net two screens against each other. Each approval may pay, with its fee and $\mathrm{cap}$, until block $x$ is 128 deep in a view of the chain other than the host's. The host picks $c$ and $e$, so the fee needs checking too. A move between one's own accounts pays a fingerprint seen in SHOW. Co-signers compare $\mathrm{msg}$ and the named lines.

**Duty U2 (a new shared account).** Before its first use, all members run SHOW and check that $t$ of $n$ and $\mathrm{kmax}$ are as intended. A $\mathrm{kmax}$ of 0, 1 or 2 leaves them at most 82, 1,266 or 8,242 blocks in which to sign, and can never change. They confirm directly with each other that they see one $\mathrm{acc}$ and $n$ different seats. Each keeps $\mathrm{ZA}$ off the host, checked against $\mathrm{acc}$ with another tool.

**Duty U3 (the other party).** Compare fingerprints and transparent addresses in full with the payee's, and not through the host. The host names the branch in SHOW, so a payee checks that it is the present one, in a view of the chain other than the host's. An address that passes on another branch may be unpayable on this one, or its version's entry here may be struck. A payee attributes a payment by a diversifier marked as new, or by a memo from a checked body, and never by the channel or by an own output. The subject and text of an ATTEST come from the verifier, and name the verifier, what is obtained and for whom.

**Duty U4 (backups).** Keep the seed, the banner with the $\mathrm{idx}$ from one's own SHOW, and the $\mathrm{ZA}$ of a shared account. Allow a rebuild only if the network, key version, kind, $\mathrm{idx}$, $t$ and $n$ all equal, in full, those of this seed's own banner for the intended account. Writing a banner down anew repeats U2. A seed that has run outside a conforming device counts as leaked.

The device promises nothing under faults, or about signatures on transactions with $c=0$, which have no pinned block and no entry in the table. Its seed also does not recover transparent keys from elsewhere, or a note whose address key and note key were simply handed over. Those are state that the user must keep.

### A.9 Relay rules

A payment has 54 blocks in which to be mined, so whoever can delay it for about an hour makes it expire. The relay rules aim to make that expensive. The first transaction seen on a nullifier holds it for as long as it stays in the mempool. No rival replaces it, and a fee bump travels as a token. Where a node must choose what to fetch or evict, or break a tie, it draws at random and in private.

These rules are each node's policy, and are not part of consensus. F.6 says what they achieve, F.9 where they stop, and F.10 runs the wallet's re-offers in a scaled model.

Only single transactions are gossiped, among nodes that hold the whole nullifier set. The *keys* of a transaction are its nullifiers and its transparent inputs. Its last height and its *priority*, with a token for gate $j$, are

```math
x^{*}=\min(x,\text{last height of the branch}),\qquad p=2^{\min(e+j,\,2)}/w.
```

The numerator is the fee per unit of weight, capped at four times the default. So above 2, $e$ does not help a transaction to enter and $e+j$ does not help it to stay. They buy only a place nearer the front of a miner's template. No rule reads the mempool or the blocks to choose $e$.

By default the mempool holds a weight of $N=16B_w$, the fetch budget is $\rho=2B_w$, and a node chooses 8 peers. Transactions with $c=0$ have a mempool, fetch queues and a policy of their own, and spend no unmined output of a transaction with $c>0$.

**Relay rule R1 (entry).** A transaction arrives in *stages*, all from one peer: an offer, the body, Au and the value proofs. The offer is $(\mathrm{txid},h,\text{hash of block }h,c,n_X,e,\mathrm{token})$. At each stage the node drops the transaction in any of these cases. A drop is not held against the peer, whose connection stays open.

- The branch is unknown, $`h<8{,}192`$, block $h$ is not on the node's chain, or the offer's $c$ and $n_X$ are outside the limits of A.2.
- It is too early or too late: $`\mathrm{tip}<h+10`$ or $`x^{*}-\mathrm{tip}<4`$.
- The transparent items fail the relay's policy, which for $c>0$ admits only single-key inputs.
- A key is spent, a prevout is unmined, or a bar of rule R2 applies.
- A key belongs to a transaction in either mempool. This is tested after the authorization of the transparent inputs.

The $c$, $n_X$ and $e$ of an offer serve only to order offers and fetch queues. After the last stage the node tests that the next block could hold the transaction, under rules C1 to C4. A body that differs from its offer, or any other failure, ends the connection. No state changes before the last check, and no failure is remembered by txid.

**Relay rule R2 (eviction).** While the mempool would exceed weight $N$, the node evicts a transaction other than the newcomer, drawn privately with probability proportional to $1/p$. Two *bars* keep it from coming straight back.

- Its txid is barred for 8 tips, that is until the tip has risen by 8, or until a token raises its priority.
- If it has cells, its keys are barred for 8 tips, and only while $`\mathrm{tip}<x^{*}`$. This bar applies to other txids whose $\min(e,2)$ is at most the evicted transaction's $\min(e+j,2)$, where $j$ is its best token.

The node keeps its txid, $`\mathrm{lk}_0`$, $\varphi$ and best token until $`x^{*}`$.

**Relay rule R3 (new tips).** At each tip, whatever is invalid at the next height leaves the mempool, including any transaction whose block $h$ is gone. Transactions that a block mined or killed by a conflict are kept with their bare objects for 10 blocks, up to weight $N$. After a reorganization they enter again in turn, if they are valid at the next height and share no key with either mempool.

**Relay rule R4 (tokens).** A token is tested only against the $`\mathrm{lk}_0`$ and $\varphi$ of a checked body. A node keeps the highest valid token of any offer, even one that is still waiting, and announces a rise as rule R6 announces an entry.

**Relay rule R5 (fetching).** Chosen peers and inbound peers have separate budgets of $\rho$ per 75 s. A budget pays for what is fetched, whoever is at fault. A transaction that enters or fails costs $w$, and so does one that is dropped after an object was fetched. A drop after the body alone costs $n_X+\lceil c/8\rceil$, since eight cells take about as many bytes as one unit of weight stands for (F.5). A drop at the offer costs nothing. A peer may have at most $N/5$ offers waiting. Offers, tokens, lists and uploads have budgets of their own.

The rule requires that no set of connections, even if renewed at will, can starve another connection's drawn offer, or hold it up by staying silent for more than a bounded wait. Here is one schedule for it.

- Each peer's next offer is drawn with probability proportional to $p$, and stays drawn. While the budget is positive, the node draws a peer with probability proportional to $1/w$ of that offer, and asks it for the body. It takes $w$ from the budget at once, even if the budget goes negative, and gives back what the fetch turns out not to cost. It does not wait for one fetch to end before it draws again, and the budget refills with time whatever is still open. So a peer that stalls holds up the next draw no longer than one that answers.
- If $m$ older open stages share a stage's txid or one of its keys, it waits for them at most $2\lceil\log_2(m+1)\rceil$ seconds, or 2 s more for an inbound peer. The wait is fixed on arrival. When one of them enters, the rest are canceled.
- Each stage has a deadline. "Busy" and "not found" are legal answers, and cost nothing from the budget.

**Relay rule R6 (serving and re-offers).** A node announces a new transaction after a random delay. Until then it does not serve it, list it to suppliers of seals or admit to having it. It lists older transactions when a peer connects, and, to peers that chose it, at tips that are 3 modulo 8.

A wallet offers an unmined transaction again 9 tips after its last offer, from RAM, while its own tip is at most $h+34$ and the tests of Release pass (A.7). It offers only to the node that it first gave the transaction to, which is its own node if that keeps a mempool, and only if that node then took all the objects. It reads no list. The period is one tip longer than the bars of rule R2, so a re-offer gets past the bar of an eviction that came within a tip of the last offer, and otherwise only the next re-offer can, if one remains. If the transaction enters again, a spy learns which node that is. Any other offer needs an act of the user.

**Relay rule R7 (templates).** A miner orders its mempool by $e+j$. It breaks ties by $w$ times a private exponential variable of mean 1, drawn at entry and at tips that are 0 modulo 8. Its *list* takes, in this order, whatever fits every cap of rule C1 other than the bare allowance. The transparent block limits are shared with transactions of $c=0$ by fee per byte.

The miner seals the list itself, or sends it to all its *suppliers*, outside block provers, at once. It makes the list anew at each tip. Among the seals in hand that cover only members of the list that are still in its mempool, it uses the one that pays most. Then it walks what is left of the list, followed by the rest of the order, and adds bare whatever fits. For this walk the ties are drawn afresh at each tip. Merged proofs are only a block prover's cache, and change no mempool or order.

### A.10 Parameters, limits and the reuse of masks

The specification takes these values as parameters: $\mathrm{be}$, $B_w$, the KEM, the text of the first key version, the transparent pool with its signature scheme and its constants in the weight, the byte caps of rule C1, the least work that a joining node accepts, the closing times of a scan's ranges, the dwell time, and the relay's deadlines, announcement delay and budgets for offers, tokens, lists and uploads. Two limits cut across its sections.

- **Blocks.** There is no rule for relaying blocks, and a block's bytes are bounded only through the caps of rule C1. A block of reference payments holds $B_w/5$ cells, but a transaction of 32 cells weighs 67, so the weight cap admits about $B_w/2.1$ (G.6).
- **Changing the signature.** No theorem covers a change of parameter set (A.4, B.12). A new signature check keeps the old keys, so it does not stop theft with keys that a faulty one leaks, perhaps through signatures that are already out.

#### Why the device measures all its code

Like a Schnorr signature, ours reveals its key if the same masks answer two different challenges (Proposition 2 of [the page on one-call signatures](../signing/one-call-device-signatures.md)). [Groot Bruinderink and Pessl](https://eprint.iacr.org/2018/355) bring about such reuse in deterministic lattice signatures by injecting a fault. With a stuck random source, a software update can do the same.

The text of a set makes the signature a function of $\mathrm{ask}$, $\mathrm{msg}$ and the masks (A.1), so two builds that keep to it give equal signatures on equal masks. But the signature check cannot tell whether a build keeps to it, since it accepts any nonce that passes the tests. Take an update that tries nonces in another fixed order, through a bug, say, and a signer whose digest leaves that code out. On one request and with a stuck source, the old and the new build hash the same six fields, and so draw the same masks. Once they accept different nonces, their later challenges differ, and two such signatures almost always open enough columns to give up the spend key. [A test](../../code/shared/sealed-cells/values/tests/signature.rs) recovers it in each of ten trials, and in none when the digests differ or the source works ([its run](../../code/systems/sealed-cell-design/wallet-proofs/tests.out)).

So the firmware's digest covers all the code that runs, and a build that departs from the set's text in such a way still draws masks of its own (hypothesis H0 of B.10). The digest is taken over the bytes as loaded. A digest of source files, or of files found by their path names, lets whoever controls the program's start give two builds one digest. No digest helps a build whose choice of nonce varies from run to run, as in a parallel search that takes the first to finish. A.8 trusts the random source and the firmware, with its start and its updates, so under its assumptions these attacks do not arise.

### A.11 The prototype's byte layout

This section gives [the prototype](../../code/shared/sealed-cells/)'s tags, framing and order of fields, and then its departures from A.0 to A.10, which prevail. The bytes of circuits and proofs are fixed by the branch constants below, and by the rounds in Appendix G of [the standard-parts design](standard-parts-design.md).

#### Branch constants

The specification takes four kinds of byte string as parameters, which a network fixes when it fixes a branch.

1. For each KEM instance, a byte of its own, its text and any sampler tables.
2. For each circuit, its *block* matrices, which constrain one hash call, and its *glue* matrices, which hold the rest.
3. The encodings under $\mathrm{reg}$ of the shapes, the matrices and each circuit's own digest.
4. Every byte layout of proofs, folds and signatures that neither this appendix nor that Appendix G gives.

The DK id and $\mathrm{reg}$ are digests of the first three kinds. Our counts, sizes and times are for the prototype's choice, and Appendices B to F allow any choice that meets the following.

**Assumption (branch constants).**

- (i) The strings are public, the same for all honest parties of a branch, and never edited. Apart from the constants that this appendix derives by fixed rules, they are chosen independently of the values of every hash that a theorem treats as an oracle.
- (ii) Distinct KEM instances have distinct bytes. An instance's text and tables determine its Addr, Enc, Dec, Lab and Fill as functions, and these are the functions defined in A.6 or, for D87 and L34, in Section B of [the page on our diversified KEM](../delivery/lwe-diversified-addresses.md).
- (iii) The encoding under $\mathrm{reg}$ determines the table, the shapes and $\mathrm{Mx}$, unless the digests inside it collide.
- (iv) The matrices, with the out-of-circuit verifier and decider, meet clauses FC0 to FC7 of B.11 and the completeness assumptions of B.3 and C.2, each where a theorem names it. In hiding circuits, they have no glue entry in the zone of masks and pads (C.2).

By (i) and (ii), DK ids differ unless $\mathrm{H2}$ collides. D87 and L34 derive their rounding constants $T$ from the DK id. So each set's constants are one draw of an oracle at a point fixed in advance, as that page's failure bounds take them to be. By (iii), $\mathrm{reg}$ fixes the table, shapes and matrices up to a collision.

#### Notation and the test network

The layouts below are in pseudocode. Integers are little-endian, and counts on the wire are compact sizes. Both `||` and a comma between fields mean concatenation, and a number in parentheses is a length in bytes. The bracket `[a, b, 0, 0]` is a 32-byte slot of four words, but under `KH` a bracket is just its listed words, unpadded. `STUB` marks a placeholder format.

Tags and strings are given by name. A network fixes their spelling at set-up, along with the bytes `net` and `ver`, the fee unit, the prefix of the signature's key names, and the string `pers` below.

The test network's first branch has a nonzero id and a fee unit $`\mathrm{be}<2^{36}`$. It has $B_w=2^{40}$, $d=15$ and a test schedule of issuance. Its chain starts with 8,192 stub headers, which hold the previous hash and zero fields, so that every pinned block exists.

#### Registry bytes

```text
reg    = BLAKE2b-256(pers; gen, hooks, 0, K_agg, digest of the wide block,
             then for each id, rising: id, least rank, greatest rank,
             number of slots, id bits, digest of its circuit)
keys   = derive_key("pq shielded test proof keys", tag word || reg) (64)
object = id (1) || rank (2) || acc || proof
```

In `reg`, `pers` is the personalization, and every field is a word or a digest. The first three are the registry's number `gen`, which is 1 on the test network, a flag that is 0 in a build with test hooks and 1 in one without, and a flag 0 that forbids a child at its parent's rank. The wide block holds the constraints of one hash call in the wide steps (B.13), and the ids are those of A.3. A circuit's digest covers its shape and its matrices, and the rules of its slots are constants in those matrices.

The second line gives the proof and fold keys. For proof keys, the tag word also holds `gen`, which A.1 does not list. [As whole objects](../../code/systems/sealed-cell-design/tower/counts.out), P has 42,883 bytes at $d=15$ and 44,411 at $d=24$, Au has 71,443, `rel` has 70,739 and the seal has 60,019.

#### Hash framing

```text
K_g               = derive_key("pq shielded test" || g, "")
SH(tag; x, n)     = SHAKE256(len(tag) (1) || tag || x) (n)
Ex(tag; x)        = SH("pq shielded test std X 96 " || tag; x, 128)
T                 = SH("pq shielded test std T"; empty, 120)
L(tag; d_1..d_n)  = B2(tag; n (4) || d_1..d_n)
Bl(tag; b_1..b_n) = L(tag; B2(SCBlob; b_1)..B2(SCBlob; b_n))
```

- `KH_g` runs on whole words, with its inputs in the order of A.2 and A.3. The key names are `st`, `agg`, `fp`, `fc`, `fb`, `td`, `pol`, `pl`, `pn0` to `pn3`, `ow`, `pk`, `cm`, `leaf`, `nf`, `nt`, `nr`, `rk`, `lk`, `fg`, `sc`, `R` and `msg`. The signature's names are their prefix followed by `kind.n`.
- The terms of $\mathrm{kn}$ and the nullifier's mask are the keyed XOF of 33 bytes, $\lambda$ and one more. A token puts $g_j$ at position $j$ of $`\mathrm{KH}_{\mathrm{fg}}`$.
- The tags of `Ex` are `ow` for $\mathrm{nk}$, `pk` for $\mathrm{bl}$, `cm` for $\mathrm{rcm}$, and `pol`, `rk`, `lk` and `gate`.
- `T` gives the commitment's matrix, and is in $\mathrm{reg}$. Bit $i$ of a field element is the coefficient of $x^i$.
- `H2`, `G` and `F` are cSHAKE256 with an empty name and the customization `"pq shielded test/" || letter || "/" || tag`, where the letter is H, G or F. Their fields are concatenated, with the key of `F` first.
- `B2(tag; x)` is BLAKE2b-256, personalized by the tag, padded with zeros to 15 bytes, and then `net`.

#### Key bytes

Here `id` is the DK id. The algorithm AP has `alg` 1, and `kd` is as in A.1. A single account's `idx` is a little-endian integer, and a shared account's is at least 64.

```text
path   = net, ver, kind, idx       kind is 0 if single, 1 + kmax if shared
tv     = H2(ver; text of the key version)
ask, ck, uw = F(seed; ask, path, tv), F(seed; ck, path, tv), F(seed; uw, path, tv)
roster = t (1) || (kd, uw) for each member
vb     = F(seed; view, path, tv, roster or empty)
ZA     = path || alg, t, n, kmax (1 each)
              || (kd, uw, vb) for each member, kd rising as bytes
acc    = H2(acc; ZA)
vs     = H2(view; ZA)
nk     = H2(nk; F(vs; nk), pol)
vr     = F(vs; vr)
iv, chg, ovk = F(vr; iv), F(vr; chg), F(vr; ovk)
dk, dt = F(iv; dk, ow), F(iv; dt, ow)
sd     = F(dt; kem, id)
hk     = F(seed; hedge, acc), or else F(vs; vs.hedge)
fvk    = net, ver, pol, nk, vr

Policy
  input of leaf 15 = H2(bind; vs)
  filler i         = F(vs; fill, i (1))
  mask of pol      = the mask of Ex(pol; F(vs; pol))

ENROL
  pe    = net, ver, kind, t, n || length (4) || text
  nonce = F(seed; en, tv, z, coin, pe)
  idx   = H2(enrol; pe, nonces rising as bytes)

Addresses
  id      = H2(dk.id; id byte || text)                         MKs and MK
            H2(dk.id; id byte || H2(dk.tab; tables) || text)   L34 and D87
  address = pk || ver, net, id byte || d (16) || sg || ek || first 16 bytes of fp
  fp      = G(au; pk, tv, id, body)
  d       = F(dk; rnd, id, z), F(dk; dflt, id) or F(dk; num, id, index (8)) (16)
  bl      = F(F(dk; bk, id, d); bl, ow)
  sg      = F(dt; sg, id, d)

Signing randomness
  masks || tag (32) = F(ck; coin, kd, set id, firmware digest, msg,
                        request digest, draw)
```

The text, tables and id of L34 are in A.3 of [the cell design](cell-design.md).

#### Delivery bytes

```text
ad    = B2(SClabel; 0 (1), nf, rk, j (1))                     for an action
        B2(SClabel; 1 (1), height (8), previous hash,
                    rank (8), vm (8), nonce)                  for a mint
rcm   = F(k; rcm, pk, v (8), rho)
hdr   = v xor F(k; pad, cm) (8)

Memo
  padded = text || 0x80 || zeros, 512 bytes in all
  km     = F(k; mem)
  tag    = F(km; mem.mac, ad, cm, padded) (16)
  mem    = tag || (padded xor F(km; mem.pad, tag))

Own output
  k    = F(chg; note, ad)
  bl   = F(k; bl, ow)

Payment (fs = Z keeps a record)
  mu_s = F(ovk; seed, id, ad, adr, fs)
  k    = G(note; mu_s, ad, d, pk)
  out  = adr xor F(ovk; out, ad, cm, fs) (48)

Dummy
  rho, rcm, bl = F(chg; dummy, ow, rk, j (1)) (96)

Attestation (kind is 0 for PAYER and 1 for ADDR)
  m'      = B2(SCAttest; branch (4), kind (1), B2(SCSubject; subject),
               nu, rk', text)
  subject = txid, [a, 0, 0, 0], nf, cm, L(SCSubjCell; 3 cell digests)   PAYER
            fp                                                          ADDR
  the ADDR leaf has rho = G(shd.rho; m'') and rcm = G(shd.rcm; m''),
  where m'' is m' at branch 0 and rk' = Z

id of a log entry = H2(row.id; txid)
```

The values $r$ and $V$ of Build, and the tags under $r$, are local to a wallet.

#### Transaction bytes

The fields come in this order, and encoding a decoded transaction must give the same bytes.

```text
version (4), branch (4), X, c (compact size), and if c > 0, e (1)
all (nf_0, nf_1, cm_0, cm_1, rk, lk), all (hdr_0, hdr_1, ct), all (out, mem)
if c = 0, a count and the mints (vm (8), cm, nonce, ct, out, mem)
if c > 0, the token, which is j or (j, seed, sib)
the authorization of X

STUB  X = lock (4), x (4), inputs (kind (1), outpoint),
          outputs (kind, script digest, amount (8))
STUB  authorization = type (1) and 32 bytes for each input, with no count
```

A `kind` is either single-key, whose length $l_X$ in the weight is a constant of the stub, or another script, which counts as 9 plus the first byte. The `type` ALL is 1. The identifiers and signed digests are as follows.

```text
dx           = the last 16 bytes of ct
dc, dm       = B2(SCdc; the rest of ct), B2(SCdm; mem)
cell digests = B2(SCCellCore; B2(SCCellActs; nf, nf, cm, cm), rk, lk),
               B2(SCCellCompact; hdr, hdr, dx, dc), B2(SCCellRest; out, dm)
sections     = L(SCCore; ..), L(SCCompact; ..), L(SCRest; ..)
mint digest  = B2(SCMint; vm, cm, nonce, dx, dc, out, dm)
STUB  txid   = L(SCTxId; [version, e, 0, 0], [branch, 0, 0, 0], sections,
                 B2(SCX; X), L(SCMints; ..), Z)
m            = the same under SCSigHash, with
               B2(SCPrev; count, prevouts as outputs) in place of Z
m_k          = L(SCPin; [k, 0, 0, 0], m, hash of the pinned block)
auth         = B2(SCAuth; token, authorization of X)
outpoint     = L(SCXOut; txid, [i, 0, 0, 0])
X message    = L(SCXMsg; m_0 or, if c = 0, m, outpoint, [i, type, 0, 0])
               types other than ALL, at c = 0, sign
               L(SCXOther; [branch, version, 0, 0], L(SCXSect; sections))
```

#### Block bytes

```text
STUB  header hash = L(SCHeader; previous, [count, nonce, pool, branch], nr,
                      txids, wtxids, evidence, bare, root(t - 1), cs)
txids    = L(SCTxIds; ..)
wtxids   = L(SCWtxIds; txid and auth of each transaction, as 2n digests)
evidence = L(SCEvid; B2(SCOf; stamp bytes), Bl(SCSeals; ..))
bare     = Bl(SCBare; ..)
cs       = Bl(SCCs; column T, column O)
column T = for each transaction: c, n_X, e, j (1 each), x (4)
           for each cell: nf, nf, cm, cm, rk, hdr, hdr, dx, dc (224 in all)
           for each mint: vm, cm, nonce, dx, dc
column O = the fields out
frame    = number of bits (4) || bits, least first, zero padded || 32-byte words
```

- The stamp bytes cover the transactions with $c>0$, in block order, and seal $n$ is entry $n-1$. The bare list holds the whole objects of those with stamp 0, in block order: the $c$ value proofs, then Au, and nothing else.
- In column T, the number of mints stands for $n_X$ when $c=0$.
- A block's leaves are both outputs of each cell, in block order, and then the mints. Its tree has depth $d$, and 12 and then 21 levels lie above it.
- The witness for a block's nullifiers (A.5) is a frame for the top and then one for each part, in the order of A.5. The top is absent for at most 64 nullifiers, since the root is never cut. A cut node that is $Z$ still has a part, `00`.

#### Where the prototype departs from the specification

1. The hash customizations, key contexts and the personalization of $\mathrm{reg}$ are fixed strings, with no byte for the network. The texts of D87 and L34 give Fill only as uniform bytes, so they do not fix it as a function, as clause (ii) of the assumption on branch constants asks. The code derives it by $F$ from the filler's randomness, under the tag `fill.bytes`, as for the padded form in A.6. The text of L34 also leaves the prefix `net` of its oracles' customization as a parameter, which the code sets to `pq shielded test`.
2. The tags `dummy` and `row.id` are the prototype's own, as are the inputs of the ADDR leaf and the order of an address. $\mathrm{ZA}$ also holds $\mathrm{alg}$, $n$ and $\mathrm{kmax}$.
3. A run has one KEM and one signature algorithm, and a branch has one cap $B_w$ in place of a schedule. The test depth $d=24$ is above the 19 that A.4 allows.
4. The header, $X$, the roots of the identifiers and outpoints are stubs. There is no chain history root, no proof of work and none of the digest trees of A.2. The txids are a flat list, transparent signatures are ideal, and a prevout made in the same block is refused. The transparent block limit counts only $X$ and its authorization. The digest for a type other than ALL fixes neither the type nor the prevout, which falls short of the transparent rules of A.2. A coinbase carries its height in $x$, and its outputs can be spent at once.
5. In place of the parameter text and the text of Build, $V$ and the joint nonces hash the DK id, the $\mathrm{tv}$ of each key version and a digest of the running program.
6. The $V$ of a mint holds neither the branch nor the mints' texts.
7. The provers' hedge hashes the build's seed $r$ in place of $m$. A block prover adds no secret of its own, so its hiding steps rest on the operating system's bytes alone. A plain step that aborts starts attempt $i$ at the nonce $i\cdot 2^{40}$.
8. The set id names only the signature's number of queries, where B.12 asks it to change with the grinding, the network and `gen` as well.
9. Every host holds $\mathrm{ZA}$, so the third hedge key of A.6, $F(\mathrm{vr};\mathrm{vr.hedge})$, is never used.
10. The device model's firmware digest covers the program's file, the table and a fixed name for the model, and no library that the program loads. So the model meets H0 of B.10 only while those libraries leave the signer's output unchanged: with a stuck source, a library update that changed it could give up the spend key (A.10). It compares its two runs whole, without the tags of rule SR8, and it stops reading at the first failed check and returns that check's name. In ATTEST, its digest of the request covers only $m'$. The random sources of the host and the device are seeded generators, which a test can make stick.
11. Check runs the code of the in-circuit verifier outside the circuit, so the two tests that A.3 asks of a child are one.
12. For PAYER, the host tests neither that $h_0\ge A$ nor that its chain holds the txid.
13. With the stub's fields, a one-cell transaction is 14 bytes longer than the body counted in G.6, for the version, the branch, the lock time and two counts: 2,293 bytes against 2,279 under L34.
14. The start-up test that keys differ (E4(c) of B.0) takes one registry at a time, so it does not compare the keys of two listed registries.

## Appendix B. Integrity

Can anyone create value, or spend what is not theirs? We answer in two stages. First we suppose that every accepted proof comes with its witness. Then each fact has a meaning that every step preserves, and the ledger's safety comes down to the hashes and the signatures (B.1 to B.3). Then we ask where the witnesses come from. We extract them from the proofs one rank at a time, and that takes the recursion heuristic (B.4 and B.5).

### B.0 Results and conventions

Given witnesses, supply integrity needs only the value facts $d_i$, the rule that no nullifier is filed twice, and the absence of collisions and preimages of zero (Theorem S of B.2). The theorems of B.3 add spend authority, a bound on loss, the expiry of approvals and a guarantee against burned notes. They also use the authority fact $b$, the hash $\mathrm{B2}$, the header hash and unforgeable signatures, including those on transparent inputs. None of them needs simulation extractability. A PRF or a random oracle enters only in Theorems H(c), M(c) and M(d), and in the bound on forgery itself.

For the proofs themselves, we have no theorem from standard assumptions. The bits of B.5 rest on the assumptions listed in the main text. Among them are three heuristics of our own, shared with [the bounds for the cell design](cell-transfer-bounds.md): the recursion heuristic IH, its last step IM (B.5), and an oracle model of the fold (B.4). The formula for round errors is also ours (B.13).

Supply integrity extracts from no Au, and so crosses only 19 of the 40 layers. The table sets this design beside the cell design, with figures from [the port to BLAKE3's standard modes](cell-standard-blake3-mode.md), and beside [the hash-node design](hash-node-design.md). It takes no loss in the heuristic, and charges long hash inputs by their blocks.

| Design | Layers for supply integrity | Supply integrity, classical / quantum bits | Spend authority, classical / quantum bits |
| --- | --- | --- | --- |
| Cell | 13 | 125.9 / 62.8 | 125.8 / 62.8 |
| Sealed-cell | 19 | 125.6 / 62.5 | 125.0 / 62.0 |
| Hash-node | 256 | 123.3 / 60.2 | 123.3 / 60.7 |

#### Conventions

Unless we say otherwise, the theorems cover one registry, one parameter set of the signature, and transactions with $c>0$. A transaction with no cells touches the shielded pool only by its mints.

The notation is that of Appendix A. In particular, C0 to C5 are the consensus rules, A1 to A6 are the device rules, and S1 (opening a note), S2 (membership), O (output) and B (balance) are the clauses of P. An input is worth $\mathrm{val}$ and an output $v'$. The sums $\mathrm{in}$, $\mathrm{kept}$, $\mathrm{named}$, $\mathrm{rest}$ and $\mathrm{cap}$ are those on the device's screen. We write $`\mathrm{dl}_k=h-p_k`$ for the offset of the pinned block of class $k$, and CR for collision resistance.

The ways to attack a ledger are the *integrity events* in Section 8 of [the cell design's games](cell-specification.md). They begin with inflation (I1), a double spend (I2), theft (I3), a loss beyond what the screens showed (I4), burning a note or blocking a transaction (I5), and freezing funds (I5′). The remaining events are that two credited notes share a nullifier (I6a), that a credited note has no opening (I6b), that a scan misses an approved and mined output to an honest address (I7), and that a false disclosure verifies (I8). I6a and I6b are the two clauses of I6, and I8a is I8 without its clause on shadow cells, which serve the payer and address proofs.

#### The rules that the proofs use

The proofs cite six groups of rules from the specification as E1 to E6. These labels are unrelated to those of C.10.

**E1 (transparent inputs).** At bit 0 of a mask, transparent inputs need class $k=0$ and $w\le 80$, and $`\mathrm{ref}_0`$, the account of action 0, must be a single account and the home account. Their values are added to $`\mathrm{in}[\mathrm{ref}_0]`$.

**E2 (the chain).** (a) The numbers 8, 11 and 64, the offsets $`\mathrm{dl}_k`$ of 32, 1,216 and 8,192, and the block spacing are the same on every branch, since Theorem H counts blocks. A branch id fixes $\mathrm{be}$, $\mathrm{reg}$, the depth of the note tree and the signature algorithms. (b) Proof and fold keys derive from a tag and $\mathrm{reg}$. Every branch starts at a multiple of 64. A range seal is under its branch's $\mathrm{reg}$, with its last block 128 deep, and a range with no bare object has none. (c) Only a coinbase has mints. Its outputs and mints add up to the scheduled issuance, plus the fees of the other transactions with $c=0$, plus $`\sum(\varphi+\mathrm{rung}_j)`$ over those with cells.

**E3 (attestations).** (a) The verifier of an attestation checks $(\mathrm{P},0,d')$ and $(\mathrm{Au},21,\mathrm{sn}(b',Z))$. It computes $d'$ itself, with $\mathrm{first}=\mathrm{last}=1$ and its own $\mathrm{out}$. It computes $b'$ from $\mathrm{cov}=1$, from $M'$ on $m_0=m_1=m_2=m'$, and from $`R'=\mathrm{KH}_R(\mathrm{rk}',Z,\ldots)`$, with the $\mathrm{rk}'$ of $d'$. (b) In a payer proof, $`\mathrm{nf}_0=\mathrm{nf}_a`$. In an address proof, the tree root $\mathrm{rt}$ comes from the $\mathrm{pk}$ of the address whose fingerprint is the subject. The device recomputes $`\mathrm{nf}_a`$ or $\mathrm{fp}$ under its ref.

**E4 (slots and keys).** (a) In the tower, a P slot takes only the id P, an Au slot only the id Au, and the other slots only tower ids of rank at least 22. The parent tests all of this. No tower circuit opens an Au root unwrapped, as Au and J do, and no other id has the shape of P. (b) The hash keys of distinct triples $(\mathrm{reg},\mathrm{shape},\mathrm{rank})$ with rank at most 39, of distinct triples $(\mathrm{reg},\mathrm{id},\mathrm{rank})$, of the signature's parameter sets and of the applications all differ. (c) This is tested at start-up across all listed registries.

**E5 (classes).** The largest class $\mathrm{kmax}$ is a field of the key path and of $\mathrm{ZA}$, and so is bound by the view secret $\mathrm{vs}$. The device's closing page shows $k$.

**E6 (what is signed).** (a) The sighash $m$ fixes $c$, and every field of the core and the envelope at its index. The digests of transparent signatures cover all that $m$ covers. (b) At $c=0$ the device computes the empty digests itself. The key $`K_{\mathrm{msg}}`$ and the tags $\mathrm{pin}$ and $\mathrm{attest}$ are never reassigned.

### B.1 What a fact means

A validator computes a root from the facts that it wants, and sees a proof for that root. Why should each of those facts hold? We give every fact a *meaning*, call a digest *true* if all the facts under it hold, and show that every step turns true roots into a true root. This works because a digest can be read in only one way. Tree nodes and the four kinds of fact hash inputs of different lengths, so to read one as another is to find a collision.

#### Collisions and exclusion

**The event Col.** Consider all the hash inputs that are evaluated by validators, by devices, by steps, or in the openings that an integrity event supplies. Col occurs in any of three cases.

- Two of them have the same output under one public key.
- One of them has the output $Z$ under the key st or nf.
- Two of them collide under $\mathrm{B2}$, $\mathrm{H2}$, $F$, $G$ or the header hash. Tags count as input, and outputs are compared on each piece that is used, of at least 32 bytes.

In this appendix, "equal" means equal unless Col occurs. The public keys in question are fg, R, sc, msg, pn0 to pn3, nt and those in this table.

| Key | Input lengths in bytes |
| --- | --- |
| st | 64 for $\mathrm{sn}$, 40 for $\mathrm{au}$, 72 for PART, 168 for OK, 272 for $d$ |
| rk, pol, ow, pk, cm | 48–112 for the inner hash, 128 for the commitment |
| lk, nf | 128 |
| pl | 64 for a member, 32 for a filler |
| leaf | 64, or 0 for an empty leaf |

The input that $\mathrm{Com}$ hashes determines its message and mask, so commitments bind unless Col occurs. In Col, and in Theorem M(b) and (c) of B.3, $\mathrm{H2}$ includes the SHAKE256 of the expansion $\mathrm{Ex}$. Nothing is assumed of $\mathrm{kn}$ and the nullifier's mask, which may be arbitrary functions of $(\mathrm{nk}',\mathrm{rcm}',\mathrm{bl}',\lambda)$.

**Exclusion (XB).** We take two properties of the nullifier set from Appendix E, which accounts for the trie's key nr. No value is filed twice (XB1), and every unfiled value has evidence that it is unfiled (XB2). This is checked outside the circuit. A node that joins from a snapshot trusts proof of work for the nullifier root, the note root and the value of the shielded pool.

#### Meanings

A *derivation* is a finite tree of steps, with their witnesses, in which none takes the trapdoor branch. Let $D$ be the finite list of its hash inputs and signatures. All the notions below are relative to $D$, so that *opens*, *verify* and *witness* mean "by entries of $D$". The restriction matters, since collisions and forgeries exist even if nobody can find them.

A policy digest $\mathrm{ak}$ is *Met* on $\mathrm{msg}$ if it opens to $(\mathrm{alg},t,\mathrm{kr})$, where $t\ge 1$ and $\mathrm{alg}$ is that of the signature check, and the keys at $t$ distinct leaves of the tree $\mathrm{kr}$ verify signatures on $\mathrm{msg}$. The four facts of A.3 have these meanings.

- A value fact $d$ means that P has a witness on its words.
- OK is a count of signatures in progress. It means that each of $`\mathrm{ak}_2,\mathrm{ak}_3,\mathrm{ak}_4`$ is $Z$ or is Met on $\mathrm{msg}$. Moreover, either $`\mathrm{ak}_1=Z`$ and $\mathrm{need}=0$, or $`\mathrm{ak}_1`$ opens as in the definition of Met, and the keys at $t-\mathrm{need}\ge 1$ of its leaves, at increasing indices below $\mathrm{last}$, verify signatures on $\mathrm{msg}$.
- PART says which cells are authorized. It means that $\mathrm{cov}$ is a disjoint union of masks of cells, each with a class $k$. For every cell $i$ of a mask, $`\mathrm{rk}_i`$ opens to two nonzero digests that are Met on $`\mathrm{KH}_{\mathrm{msg}}(m_k,[\mathrm{mask}])`$. Here $m_k$ comes from the opening of $M$, and $`\mathrm{rk}_i`$ is slot $i$ in the opening of $R$.
- The wrapper $\mathrm{au}(y)$ means that $y$ is true.

A value is *true* if it is $Z$, or the hash of an input in $D$ that is either a fact whose meaning holds or a tree node $\mathrm{sn}(l,r)$ with $l$ and $r$ true.

**Lemma I (roots are true).** Unless Col occurs, the root of a derivation is true. Moreover, if a true value is evaluated as $\mathrm{sn}(l,r)$, then $l$ and $r$ are true, and if it is evaluated as a fact, then that fact's meaning holds on the same words.

*Proof.* We take the second part first. The value is an output under the key st, so it is not $Z$, and it is true by way of some input in $D$, a tree node or a fact. If that input differed from the one now evaluated, in length or in its words, the two would collide.

The first part is by induction on the tree. For P it holds by definition.

The Signer gadget preserves the meaning of OK. If its bit $\mathrm{act}$ is off, nothing changes. To start a new policy it needs $\mathrm{need}=0$, so a nonzero $`\mathrm{ak}_1`$ is Met before it is shifted down the list. Then $\mathrm{need}$ becomes $t\ge 1$ and $\mathrm{last}$ becomes 0. If it continues a policy, the one that it opens equals $`\mathrm{ak}_1`$, so $\mathrm{alg}$, $t$ and $\mathrm{kr}$ are the same as before. In both cases $\mathrm{need}$ must be at least 1, and falls by 1. The signer's index is at least $\mathrm{last}$, which then becomes that index plus 1. The leaf is a member's, since a filler has another length, and the signature check holds on $\mathrm{msg}$ and that member's key digest. Au0 runs the gadget from the empty state, so its root is true.

In Au, a set selector bit ties the child's root, which is true, to $\mathrm{sn}(p,o)$, and recomputes $p$ as a PART or $o$ as an OK. By the second part, its meaning holds on this step's $M$, $R$ and $\mathrm{msg}$, which fix the $m_k$ and the list of the $`\mathrm{rk}_i`$. When the step closes a mask, $\mathrm{need}=0$ makes every nonzero $\mathrm{ak}$ Met on $\mathrm{msg}$, and the mask is disjoint from $\mathrm{cov}$. So the new PART is true.

J takes a disjoint union under one pair $(M,R)$, and Arr passes its child's root on. In the tower, each slot yields a child's root or $\mathrm{au}$ of one. The new root is an $\mathrm{sn}$ tree over these values, their descendants under $\mathrm{sn}$ and $Z$, all of which are true. ∎

A transaction's *stamp* is its bare objects, the seal that it names, or the range seal that later stands in for its bare objects (rule C3). An object's root is never sent, and the validator computes it. The object *has a derivation* if some derivation ends in a step with the object's id and that root.

**Theorem F (accepted facts hold).** Suppose that every object of every accepted stamp has a derivation. Then, unless Col occurs, all the facts $d_i$ and $b$ of every accepted transaction hold, on the words that the validator computed.

*Proof.* By Lemma I, the root that the validator computed for each object of the stamp is true. The validator's own inputs count toward Col, so we can follow its computation down, with the second part of Lemma I at each hash.

*Bare objects.* The root of the P of cell $i$ is evaluated as the fact $d_i$, which therefore holds. The root of Au is evaluated as $\mathrm{sn}(b,Z)$, so $b$ is true, and it is evaluated as a PART.

*A seal.* The root is evaluated as $\mathrm{sn}$ of two trees. A value that moves up a level is unchanged, and every other node is evaluated as $\mathrm{sn}$ of the two below it. So by induction from the top, all the values at the bottom are true. Those of the first tree are evaluated as the facts $d_i$. Those of the second are evaluated as $\mathrm{au}(y)$, so each $y$ is true, and $y$ is evaluated as $\mathrm{sn}(b,Z)$ as in the bare case.

*A range seal.* Its root has the same form, over another list of transactions, and the argument uses neither the order of the list nor who else is on it. The meaning of a fact depends only on its words, which do not include the height at which the transaction was mined. The reader computes them from the body, the branch's fee unit, $\mathrm{root}(h)$ and the hashes of the blocks $p_k$ on its own chain, as it would for the bare objects. A branch starts at a multiple of 64 (E2), so the range lies in one branch, and the seal and the objects that it replaces are under one registry.

In each case $b$ holds on the validator's words $(2^c-1,M,R)$, and the openings of $M$ and $R$ in its meaning are the validator's $m_k$ and $`\mathrm{rk}_i`$. ∎

Supply integrity uses only the $d_i$, and for them we can do with less.

**Variant F′ (value facts alone).** For the facts $d_i$, Theorem F needs only derivations of the tower objects and the P objects, with the Au objects left unopened.

*Proof.* Let a derivation stop at each Au slot of the tower, with an arbitrary digest $y$ as the child's root, and call every evaluated output of $\mathrm{au}$ true. By E4, its steps are then tower steps and, in P slots, steps P, and an Au root enters a tower step only as the input of $\mathrm{au}$. So the proof of Lemma I goes through for these steps. An output of $\mathrm{au}$ is neither an output of $\mathrm{sn}$ nor a value fact, so its new meaning does not touch the second part of the lemma for those two. The path from a root to a $d_i$ uses no other. ∎

A node that reads a range seal relies on the tower, even if no block holds a seal. It does not see the bare objects, so it may accept a block in which these fail Check although the facts have other proofs. A node that was online refused that block. The two can thus disagree, but only on a chain with 128 blocks of work over such a block. What B.2 and B.3 say of mined transactions uses rule C3 only through Theorem F, and so holds on the reader's chain all the same.

### B.2 Supply integrity

Value could be created by spending a note twice, by a transaction that does not balance, or by spending a note that nobody made. Lemma N deals with the first, Lemma L with the second, and the note tree with the third. The arguments assume only that the value facts $d_i$ hold (Variant F′ of B.1), that no value is filed twice (XB1), and that the collision event Col does not occur. They use nothing about Au, signatures, pinned blocks or devices.

An *opening* of a nullifier is a note, with its leaf and keys, from which clause S1 of P (A.3) recomputes that nullifier. We write $\mathrm{val}$ for the value of an input and $v'$ for that of an output.

**Lemma N (a nullifier names one leaf).**

(a) A nullifier $\mathrm{nf}$ fixes its leaf $\lambda$, and with it $\mathrm{cm}$, $(v,\rho,\mathrm{rcm},\mathrm{pk})$, $(\mathrm{ow},\mathrm{bl})$, $(\mathrm{nk},\mathrm{pol})$, the mode, $\mathrm{amt}$ and $\mathrm{val}$. Conversely, $\lambda$ fixes $\mathrm{nf}$.

(b) The leaves of a valid chain are distinct.

Each of $\mathrm{rcm}$, $\mathrm{bl}$ and $\mathrm{nk}$ stands here for its primed value and its mask. This is Lemma N in Section 9 of [the cell design's specification](cell-specification.md), with $\mathrm{pol}$ read as a free digest.

*Proof.* (a) Follow the hashes of A.2 down from $\mathrm{nf}$. The first step at which two openings differ is a collision of one $\mathrm{KH}$. Going up, $\lambda$ fixes $\mathrm{nk}'$, $\mathrm{rcm}'$ and $\mathrm{bl}'$, and hence $\mathrm{kn}$, the mask and $\mathrm{nf}$. So we need no collision property of the calls under secret keys.

(b) In a proved output, $\rho$ is the nullifier filed beside it (clause O), and none is filed twice. A mint differs from a proved output in its mode, and from another mint in its height or rank. ∎

**Lemma L (links and gates).** In an accepted transaction, $\sum\mathrm{val}-\sum v'=\mathrm{out}$ over the integers. Also $`\mathrm{rung}_j\le v'_0`$, the value of its first output.

*Proof.* Each value fact says whether its cell is first or last, and the validator fixes which cells are adjacent. For $`0<i<c`$, the proofs of cells $i-1$ and $i$ open the same link $`\mathrm{lk}_i`$, and so open it to the same running sum. The circuit offsets that sum by $2^{62}$. It starts at $2^{62}-\mathrm{out}$, which does not wrap since $`\vert\mathrm{out}\vert<2^{52}`$. Every step is exact in $[0,2^{63})$, and the sum ends at $2^{62}$.

If $j>0$, the validator and the P of cell 0 both compute $`\mathrm{lk}_0`$ from its two gates. So they have the same gate $g_j$, and its amount is $`a_j=\mathrm{rung}_j<2^{51}`$. That P also shows $`a_j\le v'_0`$. ∎

**Theorem S (supply integrity: I1, I2, I6a).** After each transaction of a valid chain, the shielded pool equals the total value of the leaves whose nullifiers are unfiled, and none of these values is negative. A leaf has one nullifier, and the leaves that wallets credit have distinct nullifiers. Given the coinbase rule of C1, the pool adds nothing to the scheduled issuance.

The theorem speaks of witnesses, which nobody sees on a real chain. To carry it through the proofs, we restate it in terms of what an attacker can exhibit.

*Event form S′.* Take a valid chain, with openings of distinct leaves of its note tree, whose nullifiers are unfiled and whose values sum to more than the pool. This gives Col. So do two nullifiers for one leaf, and one nullifier for two leaves.

*Proof.* Value a proved leaf at $v'-\mathrm{amt}$, using the witness that created it. This is not negative, by Lemma L. Value a mint at its public amount, and count a leaf that cannot be opened as unspent.

An input with $\mathrm{val}>0$ has a path of fixed depth to $\mathrm{root}(h)$, the root of an earlier block. It is therefore an earlier leaf, since empty positions hash an input of another length. Lemma N gives its value and its only nullifier, which is filed once. An input with $\mathrm{val}=0$ files the nullifier of a leaf worth zero, or of no leaf. A deeper note tree keeps every leaf at the bottom level, so this survives a rise in depth.

By Lemma L, a transaction thus lowers the unspent value by $`\mathrm{out}+\mathrm{rung}_j`$, and a mint raises it by its amount. That is how rule C5 moves the pool. The transparent pool gains $\mathrm{pub}$ and the coinbase gains $`\varphi+\mathrm{rung}_j`$ (E2 of B.0), which together are exactly what left. For S′, Lemma N says that an opening has the value that we gave to its leaf. ∎

### B.3 Spend authority

Here we follow a spent nullifier back to a screen that its owners approved, and show that the screen told them the truth about the cost and the deadline. Throughout, we assume that all facts hold (Theorem F of B.1), that no value is filed twice, and that Col does not occur.

#### The setting

Hosts, provers, viewers, co-payers and miners all belong to the attacker. It holds every derived value except the seed, the spend key $\mathrm{ask}$, the randomness key $\mathrm{ck}$, the transparent keys and the signing randomness of A.1. It may know the bits that a device draws. An *approval* is a call of APPROVE (A.8), which the game records with its key, message, request and screen. When an event names a nullifier, the attacker supplies its opening.

A member's key counts as *leaked* if the attacker has learned it or made it. A policy is *honest* if fewer than $t$ of its keys are leaked, and it comes from the account description $\mathrm{ZA}$ as enrolled. That description includes $\mathrm{kmax}$, the account's largest class of pinned block, and another $\mathrm{kmax}$ would give other keys (E5 of B.0). We say that an *account* approves a message if $t$ of its members do, less the leaked ones.

Let $W$ be a set of honest accounts. If it holds transparent keys, it also holds the single accounts of their seed and index, under every key version. We assume that each seed is its device's own and that each recorded screen was seen whole. These hypotheses, and honesty itself, rest on enrollment (A.6), on device rule A6 and on the user's duties U0 to U4 (A.8).

*Forge* is the event that a signature in a witness verifies under an honest key, on a message for which that key has no recorded call of APPROVE or ATTEST. In the cell design, Lemma V of [its transfer bounds](cell-transfer-bounds.md) bounds this event. Here Theorem A-ck of B.10 takes its place, for a signature whose hash calls each carry a tweak, and B.12 carries the bound to this design's layout, which has no tweaks. Both need an oracle model, a one-way key function and conforming firmware. Conforming includes the hypotheses h1 to h4 of B.10, which the randomness rule of A.1 is meant to ensure. The key $\mathrm{ck}$ must stay hidden, because with it one signature gives up the spend key.

If $W$ holds transparent keys, we also assume $`\mathrm{EUF}_X`$, that transparent signatures are not forged. Our bit counts do not include this term.

#### Only approved spends pass

**Theorem A (authority: I3).** The cells of an accepted transaction split into masks. Unless Forge occurs, if the nullifier $`\mathrm{nf}_a`$ of an action opens under an honest policy, then that policy's account approved the message $\mathrm{msg}$ of the mask that holds the action's cell. Its members did so under that account, on this sighash $m$, this mask, a class $k\le\mathrm{kmax}$, and the hash of this chain's block $p_k$.

*Proof.* The authority fact $b$ gives the split. Let the action lie in cell $i$, and let its policy be $\mathrm{pol}$. By Lemma N, the witness of $d_i$ has the same policy. Now the two proofs meet: $d_i$ and $b$ open the same commitment $`\mathrm{rk}_i`$, and so open it alike. Hence $\mathrm{pol}$ is Met on $\mathrm{msg}$ (B.1), and the hashes inside $\mathrm{pol}$ fix $t$ and the members' keys.

An honest key signs only values of $`\mathrm{KH}_{\mathrm{msg}}`$, in APPROVE or ATTEST. The message fixes $m_k$ and the mask of cells. In turn $m_k$ fixes $k$, $m$, the block hash and its own tag, which rules out ATTEST. By device rule A2, the device recomputed every nullifier of the mask under an account named to it, and by Lemma N it recomputed $`\mathrm{nf}_a`$ under $\mathrm{pol}$. So listing a key in a second policy gains nothing. Finally, the commitment mask of $\mathrm{pol}$ fixes $\mathrm{vs}$, and hence $\mathrm{ZA}$ and $\mathrm{kmax}$. ∎

The masks that hold a nullifier of $W$ are the transaction's *cover*. In the *event form* of Theorems A, B, H, R(a) and T, the attacker wins if no family of disjoint masks can serve as one. Such a family must hold every cell with an opened honest nullifier and meet the theorem's bounds, and each of its masks must be approved, on one message, by every honest account opened in it.

#### What an approval can cost

An account named to the device is called a *ref*, and the refs of one approval are a shared account or some single accounts of one seed. The screen shows the inputs $\mathrm{in}$, the value $\mathrm{kept}$ that is sure to come back, the payments $\mathrm{named}$, the largest fee bump $\mathrm{cap}$, and the remainder

```math
\mathrm{rest}=\mathrm{in}-\mathrm{kept}-\mathrm{named}-\mathrm{cap}.
```

In the example of A.8, this is $135-85-30-15=5$. The theorem says that this approval costs its user at most 50.

**Theorem B (loss: I4).** Assume $`\mathrm{EUF}_X`$ and no Forge, and let the fee unit and signature algorithms in the device's table equal the branch's. Choose any one approval for each mask of the cover.

- Each account of $W$ loses at most the sum, over the cover, of $\mathrm{in}-\mathrm{kept}$ for its ref.
- Inside each approval's mask, its refs together lose at most $\mathrm{named}+\mathrm{rest}+\mathrm{cap}$ as shown, and value moves among them as their lines show.
- We have $\mathrm{cap}\le 3\varphi$, and $\mathrm{rest}$ is at most the mask's *share* of the fee. The share is $2\vert\mathrm{mask}\vert\cdot\mathrm{be}\cdot 2^e$, plus $(3+n_X)\cdot\mathrm{be}\cdot 2^e$ if the mask holds cell 0.
- Every named output is made.

*Proof.* The sighash fixes every $\mathrm{nf}$, $\mathrm{cm}$, $\mathrm{rk}$, $\mathrm{lk}$, envelope, transparent item and prevout. The device opened each action of its mask, and by Lemma N it saw the witness's values. Masks are disjoint, so each input and output counts once. Only output 0 loses value to a bump. The device computed $`\mathrm{lk}_0`$ itself, so as in Lemma L a bump is one of the device's gate amounts, and at most $\mathrm{cap}$.

When $c>0$ (E6 of B.0), a device signs transparent inputs of $W$ only for a mask that holds cell 0, after opening $`\mathrm{nf}_0`$ under that seed's single account. By Theorem A, the executed mask that holds cell 0 was approved under the same ref, and that approval counts all of those inputs (device rule A4, and E1). Device rule A5 gives the sums. Finally, the txid covers $`\mathrm{nf}_0`$, so the transaction runs only once. ∎

Could a co-payer pocket the remainder, instead of passing it to the miner? It cannot.

**Corollary G (no gain in foreign cells).** Under the hypotheses of Theorem B, take the cells outside the honest masks, with the transparent items if these cells include cell 0. Their inputs exceed their outputs by at least their own share. In the event form, the attacker shows openings of their nullifiers and commitments that give less.

*Proof.* For a foreign mask, let $\mathrm{rest}$ be its inputs less its outputs. An honest approval opened its whole mask, so by Lemma L and E1 the remainders of all masks sum to $\varphi$. So do the shares, and no honest mask pays more than its share. ∎

Thus $\mathrm{rest}$ goes to the fee, and no value crosses between honest masks. In particular, a shared account and a single account cannot fund one output together.

A malicious host keeps some freedom within these bounds, and if it also mines, the fee is its gain. It can raise $\mathrm{cap}$ by adding foreign cells, and it picks the exponent $e$, which above 0 is guarded only by the user's extra confirmation. In all, $\mathrm{rest}+\mathrm{cap}\le 4\varphi\le 320\cdot\mathrm{be}\cdot 2^e$, or 10,240 fee units at $e=5$, and all of it is on the screen. The host can also steer all the change to any ref of the approval, or return value in notes too small for Build to pick, at most two per cell. Build skips notes worth at most $\mathrm{be}\cdot 2^e$, and the screen shows how much is kept in those worth at most $\mathrm{be}$. And if it obtains two approvals for disjoint masks of one transaction, both run. An honest host asks for only one.

#### Approvals expire

A block's hash cannot be signed before the block exists. So an approval is younger than its pinned block, and consensus allows only so many blocks after that one. Write $`\mathrm{dl}_k=h-p_k`$ for the offset of class $k$. In this theorem $t$ is a height.

**Theorem H (horizon).** Let a chain $C$ accept at height $t$ a transaction that has $c>0$ and either an approval as in Theorem A or a transparent input signed by $W$, in which case $k=0$. Assume no Forge, and $`\mathrm{EUF}_X`$ for transparent inputs. Let there be $n_p$ approvals, $n_b$ honest blocks and $q$ hash queries.

(a) We have $h+11\le t\le x$. Both bounds are on the screen, and anyone can read them from the transaction, whose txid covers $x$. Only new approvals can move them.

(b) The chain holds, at height $p_k$, the block whose hash was approved. So up to $p_k$ it equals every chain that holds that block.

(c) Let the header hash be a classical random oracle. Except with probability $`(n_pq+q^2/2)\,2^{-256}`$, that header and all below it were hashed before the approval. So under any host, at most $`64+\mathrm{dl}_k`$ headers of $C$ up to $t$ are younger than the approval. For classes 0, 1 and 2 that is 96, 1,280 and 8,256.

(d) Suppose instead only that the header hash is collision resistant, and that each honest block holds $\kappa$ fresh bits. Let $\eta$ be the probability, in time $T$ and apart from the terms of Theorem A, that $C$ has an honest block at or below $p_k$ that is younger than the approval. With $\mathrm{CR}(2T)$ the probability of finding a collision in time $2T$,

```math
(\eta/n_p)^2\le\mathrm{CR}(2T)+n_b\,2^{-\kappa}.
```

*Proof.* (a) This is rule C2, and the sighash covers $x$. (b) For an approval as in Theorem A, that theorem names the block. For a transparent input, $`\mathrm{EUF}_X`$ makes its signature a device's. Since $c>0$, the device signed in APPROVE with $k=0$ (device rule A4), and the digest covers the hash of block $p_0$ (A.2). In both cases each header fixes its parent.

(c) Exclude two equal answers among the $q$ queries, at a cost of $q^22^{-257}$. At the time of the approval, follow parent links down from the approved hash, through the headers queried so far. If the walk stops early, it stops at one fixed value, which each later query hits with probability $2^{-256}$. The count follows from $`t-p_k\le 64+\mathrm{dl}_k`$.

(d) Guess the approval, and run twice from that point with fresh randomness for the miners. Both runs succeed with probability at least $(\eta/n_p)^2$. Their chains then have the same hash at the same height, and differ at the fresh block unless its bits repeat. ∎

In (c), $q$ counts all queries, the miners' included. In (d), the reduction runs the devices and the honest miners, so $T$ counts their work too, and that makes (d) weak. B.11 gives its bits, after Theorem T4. Part (d) says nothing unless $\kappa>2\log_2n_p+\log_2n_b$, which is [156 bits](../../code/systems/sealed-cell-design/bound_ranges.py) for $2^{66}$ approvals and $2^{24}$ blocks.

For quantum attackers we have a sketch, which we call H(e). Parts (a) and (b) add a collision term to Theorem A's, of 85 bits by the generic search of [Brassard, Høyer and Tapp](https://arxiv.org/abs/quant-ph/9705002). Part (c) should follow by the online extraction of [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2021/280) (Corollaries 4.7 and 4.8). Part (d) would use *collapsing*, the quantum strengthening of collision resistance that [Unruh](https://eprint.iacr.org/2015/361) introduced and later [achieved without random oracles](https://eprint.iacr.org/2016/508). Whether collapsing survives the calls to devices and miners between commitment and opening is open.

Every honest approval in the cover gives its own horizon. The horizon is in blocks and not in time, a withheld block counts as existing, and signatures on transparent-only transactions have no pinned block. A change in the spacing of blocks would falsify either the screen or the figures of (c), which is why the offsets and the spacing are the same on every branch (E2).

A wallet that retries a payment needs to know that the two tries cannot both run (Appendix F). The pinned block lets it reason about the chain that it saw.

**Corollary P (retries).** Assume no Forge, and for transparent inputs $`\mathrm{EUF}_X`$ and the transparent rules of A.2. Let $\alpha\ne\beta$ be transactions with honest approvals. If they share a nullifier or a transparent input, no chain runs both.

Now fix one approval of $\beta$, which pins the block at height $p$ of a chain $C'$. Suppose that $\alpha$ expires at or below $p$, or that another txid spends an input of $\alpha$ in $C'$ at or below $p$. Then a chain that holds this block and runs $\beta$ also runs $\alpha$ only if $\alpha$ is in $C'$ at or below $p$.

*Proof.* The first claim is XB1, or the transparent rules. For the second, the chain equals $C'$ up to $p$ by Theorem H(b), so we must exclude $\alpha$ above $p$. If $\alpha$ has expired, Theorem H(a) does this, and if its input is spent, XB1 or the transparent rules do. ∎

One sighash can be approved on several pinned blocks, so the corollary must be applied to every approval made. When $k>0$, the height $p$ can lie $`\mathrm{dl}_k`$ blocks back, and a retry that shares no input with the first try rests on finality instead.

A fee bump changes the leaf of the change note, and so its nullifier. Approved spends of two such leaves still exclude each other. The leaves are never on one chain, since a txid runs once, and device rule A2 allows $\mathrm{val}=0$ only for dummies, so a spent leaf must be in the tree.

#### What others can change

The token is the only effect of a transaction that is not signed, so others can alter very little. Let $r$ be the builder's randomness (A.7), and let $`\mathrm{seed}_j`$ and $s_j$ be the seed and mask of gate $j$. In parts (c) and (d) a classical attacker has $n$ targets, and $q$ counts its queries, the calls of honest parties and the validator's test. So the bounds also pay for two honest secrets that happen to be equal, and for a final guess. Both parts take $\mathrm{Ex}$ as a random oracle too, and $r$ as uniform.

**Theorem M (non-malleability).**

(a) Assume no Forge, and $`\mathrm{EUF}_X`$ for transparent inputs. An accepted transaction that shows an honest nullifier has exactly the approved sighash, and its effect is a function of the txid and $j$.

(b) A txid has at most three valid tokens.

(c) Let $\mathrm{H2}$ and $F$ be random oracles, the builder honest and $r$ hidden. Whoever lacks $`\mathrm{seed}_j`$, even knowing $(a_j,s_j)$, opens gate $j$ with probability at most $`n\,q\,2^{-256}`$. Anyone can strip a token, or use a lower one that they have seen, and the loss stays at most $\mathrm{cap}$.

(d) Let the hashes outside circuits be random oracles, and the builder honest. Suppose that the provers of P and Au and the payee lack $\mathrm{ovk}$, $\mathrm{chg}$ and $r$ for some honest cell $i$, which excludes a co-signer. They complete the body before it is sent with probability at most $`n\,q\,2^{-L}`$. Here $L$ is the bit length of the KEM's message, 256 for wrapped ML-KEM and 247 for L34 and D87.

(e) On a chain that runs an honest action, no other action carries its $\mathrm{cm}$. A mint may copy it, at the miner's cost.

*Proof.* (a) This is Theorem A. The leaves, nullifiers, pool and fee depend only on the body and $j$. (b) The link $`\mathrm{lk}_0`$ fixes $g_j$, its sibling and $s_j$, and the mask that $\mathrm{Ex}$ outputs fixes its seed. (c) An opening is a preimage of $s_j$. (d) The sighash fixes the memo of cell $i$. The memo's note key comes from $\mathrm{chg}$, or from a KEM message derived under $\mathrm{ovk}$. The prover of P sees $\mathrm{rcm}$, but that is a value of $F$ under the note key, and hides it. (e) Clause O sets $\rho=\mathrm{nf}$, and XB1 applies. ∎

Against quantum queries we use the closed-points lemma of B.10, with one pass for each hidden value on the way to the target and $q$ counted as above. If a query meets a closed input with probability at most $e$, each pass adds $2q\sqrt e$ in amplitude, and the final guess and equal secrets add at most $q\sqrt e$. So $s$ passes give $`(2s+1)^2q^2e`$. Part (c) takes two, for $r$ and for the seeds, with $`e=n\,2^{-256}`$. The call of $\mathrm{Ex}$ names no gate, so the factor $n$ stays, and at $n=2^{41}$ gates the bound [reaches 1](../../code/systems/sealed-cell-design/bound_ranges.py) at $2^{105}$ queries. For part (d) we only estimate. We count at most ten passes from a device's seed to a digest of the memo, and with $n=2^{40}$ and $L=247$ the bound reaches 1 at $2^{99}$.

Proofs are in no identifier, and no theorem reads their bytes. So we need no statement about further versions of a sent transaction, such as V1 and V2 of [the cell design's extraction results](../recursion/cell-leaf-extraction.md) or Theorem V of [the hash-node design](hash-node-design.md). Part (d) does not stop everyone, though. Whoever holds the viewing key $\mathrm{fvk}$, the request, the session's masks and the signatures can send the transaction within its window. So can the last party to a joint transaction, once the cells have been handed over.

#### Burning and freezing

An attacker who cannot steal a note might still *burn* it by filing its nullifier, block a transaction that is ready, or freeze an account. To rule out the last two we need honest parties to succeed, and so assume the following.

- The provers are complete, and honest signatures verify.
- **Condition (C).** The in-circuit verifier accepts whatever Check accepts. Appendix B of [the hash-node design](hash-node-design.md) proves this for circuits compiled gate by gate from the verifier and the applications, each a fixed sequence of gates that get inputs in their domains, given that one byte-level verifier serves every role (its Assumption BV). That the code is such a compilation is its Assumption IMP.
- An unfiled value has evidence that it is unfiled (XB2 of B.1).
- The branch has an unstruck entry in the device's table (A.8), lists the account's algorithm, and has not had its rules tightened.
- The height $h$ is at least the branch's first height and the largest offset $`\mathrm{dl}_k`$ (rule C2).

**Theorem R (no burning, blocking or freezing: I5, I5′).** Assume no Forge. For (b) and (c) assume the list above, Condition (C) included, and for (b) also $`\mathrm{EUF}_X`$.

(a) No nullifier of an honest policy, real or dummy, is filed without a cover.

(b) Take a transaction made by Build (A.7), and a chain, such that:

- the transaction has at most 16 masks and all its approvals, its nullifiers are distinct, its commitments $\mathrm{rk}$ and $\mathrm{lk}$ open, and its remainders sum to $\varphi$;
- its co-payers have handed over their proofs of PART, their cells and their P, for this chain's $M$ and $\mathrm{root}(h)$;
- its transparent items are valid under rule C1 and the transparent rules, and are signed on this chain's block $p_0$;
- the chain is on its branch and at a height in its window, holds the approved pinned blocks, has its inputs of nonzero value under $\mathrm{root}(h)$, and has spent none of its nullifiers or prevouts.

Then no further approval is needed. Whoever holds $\mathrm{pak}$ (A.6) and the session can make the P objects. Whoever holds $\mathrm{aak}$, the openings of $\mathrm{rk}$ and the signatures can make Au, once block $p_0$ exists. The transaction is valid, apart from the caps on a block. While the other hypotheses last, it is invalidated only by a covered transaction, a signed spend elsewhere of one of its transparent inputs, a co-payer's spend of its own input, or a co-payer's silence after a change of $\mathrm{root}(h)$ or of any pinned block.

(c) Take at most 64 unspent notes that the account's scan credits (A.6) at or below the default height $h_0\le h$ (A.7), each worth more than the fee unit and together worth at least their fee $\varphi$ at $e=0$. Then a transaction as in (b) can be made from these notes, $t$ seeds, $\mathrm{ZA}$ and the chain, provided that there is time: the approvals follow block $p_k$ for a class $k\le\mathrm{kmax}$, the proofs follow blocks $p_0$ and $h$, all are done before height $x$ and before the last height of the branch, and the branch still holds height $h+30$. For $\varphi$ to suffice, the request must waive the wallet's reserve for a bump (wallet rule W1 of A.7).

*Proof.* (a) This is Theorem A.

(b) The ranks leave room for 15 signers. Au0 takes 4, and 11 steps of Au take the rest, the last at rank 21. With several masks the last is at rank 12, and four levels of J and Arr and one more Au then join up to 16 of them. Neither P nor Au tests that a transaction's own nullifiers are distinct, which is why we assume it. Transactions conflict only in nullifiers and transparent inputs, since equal $\mathrm{cm}$, $\mathrm{rk}$ or $\mathrm{lk}$ are no error. A nullifier equal to $Z$ is Col, XB2 gives evidence for the others, and rule C5 holds by Theorem S. A new $\mathrm{root}(h)$ changes the value facts, and a new pinned block of another class changes $b$. Neither changes $\mathrm{msg}$.

(c) A credited note opens from the account's keys and the chain, as the device requires. On an empty log these notes are free, Build skips only notes worth at most the fee unit, and distinct notes have distinct nullifiers by Lemma N of B.2. ∎

The last clause of (b) promises little, because its hypotheses exclude the ordinary mishaps. Approvals are lost in a reorganization through block $p_k$, when a parent transaction is mined again at another rung, and when a new branch starts after $h$ and no later than the block that would hold them. Whether a valid transaction gets mined is a matter for the relay rules (Appendix F). And Theorem H has a price: a quorum that needs more than $`64+\mathrm{dl}_{\mathrm{kmax}}`$ blocks cannot spend at all. Honest wallets leave it at most [82, 1,266 or 8,242](../../code/systems/sealed-cell-design/wallet_relay.out), since they pin a block at least 10 deep and release nothing in the last 4 blocks before the expiry (A.7).

#### Disclosure and delivery

A *shadow* is a cell that is proved but never mined (A.6). It lets an account speak as the payer of an action (PAYER) or for an address (ADDR). The same keys sign it, in the device's call ATTEST, so it must not be confused with a payment.

**Theorem T (disclosure by shadow cells: I8).** Assume no Forge. If a shadow verifies on an honest nullifier $`\mathrm{nf}_a`$ or an honest address, and its two objects have derivations, then $t$ members, less the leaked ones, confirmed ATTEST on its digest $m'$ (A.8) under the account. No call of ATTEST and no shadow's Au serves for a transaction, nor the reverse.

*Proof.* Apply Lemma I of B.1 to the shadow's two objects, which are tied by $\mathrm{rk}'$ (E3). For PAYER, $`\mathrm{nf}_0=\mathrm{nf}_a`$. For ADDR, $\mathrm{out}=1$ forces an input with $\mathrm{val}>0$. That input is the only leaf under the shadow's root, and its $\mathrm{cm}$ fixes $\mathrm{pk}$ and $\mathrm{pol}$.

As in Theorem A, $\mathrm{pol}$ is then Met on $`\mathrm{KH}_{\mathrm{msg}}(m',[1])`$, and the tag of $m'$ names ATTEST. The device recomputed the subject under its ref, and $`\mathrm{nf}_a`$ or the address's fingerprint fixes $\mathrm{pol}$. A shadow's value fact is an ordinary true fact. But either it concerns a root that no chain has (ADDR), or a transaction could use it only with an authority fact on some $m_k$, which has the tag pin. ∎

Three events remain: a credited note cannot be opened (I6b), an approved output to an honest address is mined but not found (I7), or a false disclosure of an output verifies (I8a). Theorem 3 in Section 9 of [the cell design's specification](cell-specification.md) bounds them, given witnesses, by the terms of DK1 and DK3. The term of DK1 is taken against the strongest party in play, who may know the detection key or, as a corrupt member of a shared account, pick it. It assumes the KEM's properties DK1 and DK3 (D.1), unforgeability and the transparent rules, that all parties compute the same KEM and hold the same tables, and that wallets scan whole bodies themselves, from a birthday (A.6) no later than their first note. Its proof uses that a scan which accepts a note holds an opening of it, in any order and across reorganizations, and that the device recomputes every field of an output that the sighash fixes (device rule A3). It carries over with $\mathrm{rk}$ as the nonce in each label (D.4), and D.2 adds terms for the ways of evaluating padded ML-KEM.

### B.4 From proofs to witnesses, one rank at a time

A real chain holds seals, and no witnesses. To apply the theorems, we would like to open a seal, take out the proof inside it, open that, and so on down to the wallets' proofs. In the random-oracle model one such step is routine, since an extractor reads the witness off the attacker's queries. But that witness holds a child proof, which the circuit verified with the concrete hash, and for the child there are no queries to read.

So we define one game for each rank, and reduce each game to the next on the supposition that its own rank's hash is an oracle. The heuristic of B.5 then grants that supposition. The method is that of [the tower theorem](../recursion/tower-theorem.md), as used for [the cell design](cell-transfer-bounds.md) and [the hash-node design](hash-node-design.md), with levels read as ranks.

#### The games

An object is *accepted* (Acc) if its id and rank are in the registry, its proof verifies with the true matrix evaluations, and its accumulator is true. Acc leaves out the tests of an id's band of ranks, which follow from the first of our two assumptions.

- **FC (correct circuits).** A linear-time decoder maps every valid assignment of a circuit to a witness of its relation, for the concrete hash. This covers the embedding of the three accumulator formats in one another.
- **RBR.** Every shape is round-by-round sound, with error $\varepsilon$ per round.

We need not open every proof, but only those on the way to the facts that an event needs. An *item* is such a fact $y$, with the words that it hashes. *Evidence* $`\mathrm{Ev}_l(y)`$ is either an accepted object of rank at most $l$, with a path of $\mathrm{sn}$ and $\mathrm{au}$ hashes from its root to $y$, or it is *opened*. Opened evidence consists of the words of the step that made $y$, with $`\mathrm{Ev}_l`$ for each premise that the step imported. At $l=-1$ no object is left, and evidence is a witness that does not use the trapdoor. For a value fact, only P objects and tower objects of rank at least 22 count, and only paths of $\mathrm{sn}$ hashes.

A *break*, $\mathrm{brk}$, is one of three events. The first is Col, which now includes the key agg of the statements $\mathrm{St}$. The second, TD, is a preimage of zero for the simulation trapdoor, which the six hiding circuits accept. The third, FOLD, is an opened fold whose output claim is true although an input claim is false.

In the game $G_l$, the attacker wins by outputting a chain without its proofs that passes the rules checked outside circuits, shows the event, and has $`\mathrm{Ev}_l`$ for each item. It also wins by outputting a break, and for that reason we say that the games are in *plus form*. The games share two *caps*. They refuse an output with more than a fixed number of items, and their devices refuse calls beyond the counts at which Forge is bounded. They also refuse evidence that has more unopened objects than its form allows, which is one for a value fact and at most 32 for an authority fact (B.11). So the cap on items gives a cap $n$ on the unopened objects, which holds for every attacker in every game. Where the items are all the value facts of a chain, it is a cap on the chain's cells, which B.5 takes as $2^{40}$. The game $G_l[O]$ differs only in the test of Acc at rank $l$, which reads the hashes of whole words under that rank's proof keys from a random oracle $O$. All else keeps the concrete hash, including the test of a break. A real attack within the caps wins $`G_{\mathrm{TOP}}`$, where $\mathrm{TOP}=39$ is the rank of the seal.

Events read the chain, the openings and the recorded approvals, and never a witness. Devices call no proof or fold key, and none of the keys agg, fp, fc and fb that steps use (A.1, A.3). The next lemma shows that replacing a rank's hashes leaves the relations of that rank and below as they were.

**Lemma K (each rank has its own keys).** Fix one registry, assume E2, E4 and FC, and exclude collisions under agg. Then recursion has depth at most $\mathrm{TOP}$. No relation hashes whole words under the proof keys, meaning those of Merkle trees and transcripts, of its own rank or a higher one. P and Au0 do so under no proof key at all. A step does evaluate its own fold keys, and Au0 and Au evaluate the signature's keys.

*Proof.* A child's rank is below its parent's. Its keys derive from $\mathrm{reg}$, its shape and its rank, and its $\mathrm{St}$ makes $\mathrm{reg}$ the parent's. By E4 these keys differ from one another and from the signature's. A prover might choose a freely witnessed key to equal one of them, but inputs under such keys have 33 or 60 bytes. Inputs under a child's keys, which come by `derive_key` from a witnessed rank and $\mathrm{reg}$, are whole words. So the two kinds of call never coincide. ∎

The signature's keys must be separate too. A device that emitted a proof under a rank's keys would falsify either the heuristic or Lemma X below (Section 6 of the tower theorem).

#### Aiming at the facts

To *aim* the authority fact $b$ at a set of cells is to open, inside Au, only the steps that account for those cells. Each event has the following items.

| Event | Items |
| --- | --- |
| Supply integrity | Every value fact of the chain |
| The second clause of Theorem A; Theorems M(a) and T | $d_i$, and $b$ aimed at cell $i$ |
| Theorem M(e) | The value facts of both cells |
| The first clause of Theorem A; Theorems B and H; Corollary G | Every $d_i$ of the transaction, and $b$ aimed at all its cells |
| Theorem R | The same, with either a rival transaction's items or those of supply integrity |

**Lemma Q (aims).** Assume E2, E4 and FC.

(a) Unless it gives a break, opening an object keeps the evidence for a value fact among P objects and tower objects of rank at least 22. So for supply integrity, $`G_{21}=G_0`$.

(b) Aimed at one cell, the premises of $b$ lie on one chain of at most 22 objects.

(c) For each event but that of Theorem H, evidence at $l=-1$ for its items gives a break, Forge or, under the other hypotheses of its result in B.2 or B.3, that result's conclusion.

For an aim at all cells, (c) needs the form of B.11, which restates the items and (b) as one tree of goals. Theorem T4 there treats Theorem H, by way of Theorem A.

*Proof.* (a) Open a tower object. Either TD occurs, or its root is its application's output. The path then runs down that output to the value of one child slot. In a Canon step, which reselects values (A.3), it first climbs to the tree of the children's roots, and in a Zip step it passes through an opened half of a child's root.

For a value fact the slot cannot be an Au slot, whose value is an output of $\mathrm{au}$. A P slot gives an object of id P and rank 0 (E4). Once opened, its root is a value fact, so the remaining path is empty. Any other slot gives an object of rank at least 22, by the parent's test. For a target $\mathrm{au}(y)$, the path ends at an Au slot, or else at a P object, which gives a break at rank 0. Bare proofs start below the tower.

(b) Au reads PART and OK from its one child. At J, follow the child that covers the cell. Disjointness is read off the opened steps.

(c) This is Lemma I of B.1, read backwards on the opened steps. ∎

Part (a) is what the split gains: supply integrity skips ranks 21 to 1. Without the parent's test, a tower id could sit at a low rank, and all 40 ranks would have to be opened.

#### One layer

**Lemma X (one layer).** Fix one registry. Assume E2, E4, FC, RBR and the *naming rule*, by which the entries of a Merkle tree name their children (the paragraph *Names* in Section 5, item 1, of [the port to BLAKE3's standard modes](cell-standard-blake3-mode.md)). For classical attackers, a straight-line reduction $`\mathrm{Red}_l`$ takes $G_l[O]$ to the game of the next lower rank in use. It takes time $t_X$ per object, and with $Q$ queries in all, the verifier's included, it loses

```math
\kappa_l=Q\varepsilon+m\,Q^2/2^{257}.
```

Here $m$ is not the sighash, but the number of digests of one kind that a query can name. It is 2 if a long hash input is charged by its blocks, and at most 396 if the input counts as one query. The tower theorem has $m=1$.

The reduction extracts the witnesses of rank $l$, and moves each item down to a child as in Lemma Q. It then evaluates that child's claims. Either one is false, which is FOLD, or the child is accepted. B.11 has the proof, and a quantum form under the further hypotheses of H.1 of [the standard-parts design](standard-parts-design.md).

It remains to bound FOLD. A step computes its own fold's challenges, so ranks do not help here. We use *FOLD's model*, in which the fold keys, the keys agg, fc, fp and fb, and the children's transcript keys are one random oracle, although circuits evaluate them (Lemma Fo of B.11). These two lemmas adapt Lemmas A′ and F′ of [the cell design's bounds](cell-transfer-bounds.md), and A″ and F″ of [the hash-node design](hash-node-design.md).

A tower step folds the claims of P and Au children together, so a malicious Au might choose its claims to cancel a false claim of P. The rule *Bind* (A.3) prevents this. It hashes everything that fixes Au's claims into the fold, before the batching challenge (Lemma Bd of B.11). For supply integrity we can therefore use the event $`\mathrm{FOLD}_S`$, in which the false claim is in a P or tower slot and the Au slots hold arbitrary words. Its bound reads no key of rank 21.

That bound still needs FC for the tower circuits with Au slots, to ensure Bind, the hash $\mathrm{au}$ and the separation of wires. It does not cover the extra claims of an ML-DSA signature check. Without Bind, supply integrity would cross the same ranks, but $`\mathrm{FOLD}_S`$ would also depend on Au's transcript keys at rank 21 and on FC for Au's shape.

### B.5 The recursion heuristic and the bits

We cannot simply make every rank's hash a random oracle at once. [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) show that the random-oracle model has no succinct arguments for computations that call the same oracle. [Hall-Andersen and Nielsen](https://eprint.iacr.org/2022/542) rule out incremental proofs from a random oracle alone, under mild conditions. And [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118), followed by [Fenzi](https://eprint.iacr.org/2026/1838), give natural protocols for which Fiat–Shamir fails with any concrete hash. We hash $\mathrm{reg}$ first and commit to every non-linear wire (A.1), but these are precautions (N4 and N5 of [the tower theorem](../recursion/tower-theorem.md)), and some heuristic is still needed.

#### The usual heuristic

[Chiesa, Ojha and Spooner](https://eprint.iacr.org/2019/1076), [Bünz, Chiesa, Mishra and Spooner](https://eprint.iacr.org/2020/499) and [Bünz et al.](https://eprint.iacr.org/2020/1618) assume that some concrete hash keeps their schemes secure. [Chen, Chiesa and Spooner](https://eprint.iacr.org/2022/383) and [Chen et al.](https://eprint.iacr.org/2023/587) call this the "heuristic step". We write RH for its analogue for our proof system and fold, with $\mathrm{reg}$ read as one index. RH says that the instantiated accumulation is sound, and that the instantiated argument is knowledge sound in the standard model, for many instances and with auxiliary input and output (Section 3 of Bünz, Chiesa, Mishra and Spooner).

**Theorem T1 (asymptotic supply integrity; a sketch).** Take a family of designs in which a random $K$ keys every hash, and widths grow with the security parameter. Assume RH at the index $`\mathrm{reg}_K`$, FC, and that attackers of polynomial size cause neither Col nor TD. Then S′ holds asymptotically.

*Proof sketch.* Give the attacker all seeds, so that no oracle is left. Walk down as in Lemmas Q and X. Following Theorem 5.2 of Bünz, Chiesa, Mishra and Spooner, apply the extractor once for each pair of rank and shape, to all of its items together. There are at most 46 pairs: 16 ranks each for the shapes W and D, the ranks 26 to 36 that parents admit for `rel`, and one each for `top`, the seal and P. ∎

Nested extraction to constant depth, with extractors of any polynomial size, goes back to [Bitansky, Canetti, Chiesa and Tromer](https://eprint.iacr.org/2012/095), after [Valiant](https://doi.org/10.1007/978-3-540-78524-8_1)'s incrementally verifiable computation. It gives no bits. If a prover of size $n$ has an extractor of size $n^c$, the last extractor has size $n^{c^{46}}$ (Remark 5.3 of Bünz, Chiesa, Mishra and Spooner). Our hash also has no random key, so carrying the theorem to this design is the usual leap from a family to a fixed function.

Spend authority would need this nested extraction beside all the devices' calls, and unforgeability of the concrete signature. We have no such proof, and [Fiore and Nitulescu](https://eprint.iacr.org/2016/112) show that for some signature schemes extraction beside a signing oracle is impossible. [Chiesa, Guan, Samocha and Yogev](https://eprint.iacr.org/2023/1646) (Section 1.1.2) reach concrete bounds for hash-based recursion in another way, through an ideal system whose proofs carry their lists of queries. In it the error has no factor for the depth of recursion (their Theorem 1), where the bound below pays once for each layer. That system has other circuits than ours, and its lists would reveal the spend key.

#### The recursion heuristic

**IH (the recursion heuristic).** For each rank $l$ in turn, whoever can exhibit an attack on $G_l$ can exhibit a *counterpart*: an attack on $G_l[O]$ that takes no more time, and whose probability of success is lower by at most $\delta_l$.

This is the random-oracle heuristic, taken one rank at a time as in Sections 5 and 6 of the tower theorem. To count bits we also use **IM**, which is the same step from the bottom game to a model in which all hashes are random oracles.

**Theorem T2 (integrity through proofs).** Fix one registry, and one event in the table of B.4 other than that of Theorem H. Let $L$ ranks be in use, and let $n$ be the games' cap on unopened objects. Assume the hypotheses of Lemma X, and IH at each of these ranks for times up to $T+Lnt_X$. Then a classical attacker of time $T$ causes the event, within the caps of B.4, with probability

```math
\mathrm{Adv}\le\mathrm{Adv}(G_{-1})+\mathrm{brk}+\sum_l(\kappa_l+\delta_l),
```

where the sum is over the ranks in use, and each $\kappa_l$ is taken at that longer time. The first two terms are the probabilities that the attacker left at the bottom shows the event with witnesses, and that it outputs a break.

*Proof.* This is the tower theorem, with Lemmas Q and X. Stop the attack when the event holds, and read each item's path off its stamp. From the top rank down, pass to the counterpart and apply $`\mathrm{Red}_l`$. The reduction keeps the items and relays the calls to devices, so its output is within the caps, and it adds at most $nt_X$ to the time. A win in the bottom game is the event or a break. ∎

For S′, the term $`\mathrm{Adv}(G_{-1})`$ is at most the probability of Col, in the game where the devices' keys are public. The game itself tests rule C4, so XB1 holds in it, and a pruned node adds a collision under the key nr (E.4). For the events of B.3, add Forge and any term that the theorem itself names, such as $`\mathrm{EUF}_X`$. As in Theorem E(b) of [the cell design's bounds](cell-transfer-bounds.md), bounding Forge takes one more use of IH, since the signature is itself a proof that a circuit verifies. It also takes one-wayness at its generic level, and $\mathrm{H2}$, $F$ and $\mathrm{XK}$ as oracles (B.10, B.12). We bound FOLD in FOLD's model. B.11 completes the proof for events that concern every cell (Theorem T3), extends it to Theorem H (Theorem T4), and gives its quantum form (Theorem TQ).

If the bottom game is hard, IH is equivalent to the conclusion, up to that sum. Counterparts make the top game hard. Conversely, evidence at a lower rank is also evidence at a higher one. So if the top game is hard for the time that the last reduction takes, every $G_l$ is, and an attacker that does nothing is a good enough counterpart. So the theorem is evidence rather than a reduction. What it adds is the accounting: which circuits each event depends on, how many layers an attack must cross, and what is lost at each.

#### The bits

We take $\delta_l=0$ and $\varepsilon=2^{-132}$, which every shape meets by the formula of B.13 and the seeded-pin theorem, and ask at what time $T$ the bound reaches 1. The leading terms are easy to follow. Classically, each layer adds $T\varepsilon+2T^2/2^{257}$, and Col and FOLD add about $T^2/2^{257}$ each. With 19 layers the sum reaches 1 at $2^{125.6}$, and the limit is the length of the digests. In the quantum bound of B.11 each layer adds about $6T^2\varepsilon$. So 19 layers give $2^{62.5}$, and there the limit is the round error.

The figures are for a chain of $2^{40}$ cells, with an estimated $t_X=2^{34}$ ($2^{31}$ for P). They charge a long hash input by its blocks, for which IH must also cover inputs that share blocks. Spend authority includes the signature's term from B.12, at $2^{31}$ keys and $2^{66}$ signatures in all. [A script](../../code/systems/sealed-cell-design/integrity_bits.py) evaluates the whole bound, with the constants of B.11, and rounds bits down. It takes IM and FOLD's model to lose nothing as well.

Times add from rank to rank because we use the cost model of [the tower theorem](../recursion/tower-theorem.md), where memory is free and simulating a query costs no more than making it. The quantum figures cover attackers with plain gates, but they take IH for the class X of B.11, whose machines record a query for the price of a call. Under IH for machines with only quantum RAM or plain gates, the reductions that we have leave no bound through two ranks. B.11 prices both points.

| What is bounded | Layers | Classical bits | Quantum bits |
| --- | --- | --- | --- |
| Supply integrity | 19: ranks 39 to 22, and 0 | 125.6 | 62.5 |
| Spend authority | 40, and the signature | 125.0 | 62.0 |
| One transaction's balance, from its bare proofs (level 0) | 1 | 127.6 | 64.7 |
| One transaction's spend authority, from its bare proofs | 22, and the signature | 125.4 | 62.4 |
| Supply integrity in the joined variant | 40 to 49 | 125.0–124.8 | 62.0–61.8 |

Doubling the number of layers costs only about half a bit, so against the joined variant the split buys just 0.6–0.8 classical bits. Its real gain is in what the bound on supply integrity leaves out: Au's relations, J, the signature, ranks 1 to 21 and, without ML-DSA, Au's round error.

A node that has checked a transaction's own P objects, bare in a block or in the mempool, is at *level 0* for that transaction. The event there is that openings of its nullifiers and commitments do not balance, or that an input of nonzero value is not under $\mathrm{root}(h)$. The bound assumes FC and RBR for P, no TD and no collision. It also assumes that the hashes under P's proof keys act as an oracle beside the concrete hash under other keys, which is IH at rank 0. There is no fold, and no circuit in the game evaluates those keys. But level 0 says nothing of earlier leaves. One transaction that is seen only under a seal puts the pool as a whole back on 19 layers.

The next table changes one condition at a time. Entries are classical / quantum, with a dash where the change concerns only quantum attackers.

| Change | Supply integrity | Spend authority |
| --- | --- | --- |
| None | 125.6 / 62.5 | 125.0 / 62.0 |
| The bound reaches $1/2$ | 125.0 / 62.0 | 124.4 / 61.5 |
| The bound reaches $2^{-20}$ | 107.7 / 47.7 | 106.6 / 52.0 |
| A long hash input counts as one query (*price 1*) | 122.0 / 62.5 | 121.5 / 62.0 |
| IH is not in plus form, so that Col and FOLD are paid at every rank | 125.2 / 62.5 | 124.6 / 62.0 |
| $\varepsilon=2^{-136}$ | 125.8 / 64.5 | 125.2 / 63.9 |
| $2^{48}$ cells | 125.6 / 62.2 | 125.0 / 62.0 |
| Quantum depth at most $2^{40}$ | – / 84.1 | – / 84.0 |
| Quantum depth at most $2^{62}$ | – / 63.1 | – / 62.0 |

The classical and the quantum bound also count the work of honest parties and of the extractor, as classical queries. So each has a work-independent term. In the classical bound [it is](../../code/systems/sealed-cell-design/bound_ranges.py) about $2^{-49.6}$ for supply integrity and $2^{-58.6}$ for spend authority, and in the quantum bound $2^{-45}$ and $2^{-54.5}$. At $2^{48}$ cells the terms for supply integrity become $2^{-41.6}$ and $2^{-37}$, and supply integrity at depth $2^{40}$ falls from 84.1 bits to 71.9, or about 64 at price 1. The same work weighs most at small probabilities of success. The 47.7 bits become 40.4 at price 1, 42.0 if $t_X=2^{37}$, and 34.4 with both.

Burning or blocking (Theorem R) has the layers of spend authority and the many items of supply integrity, so its figures are a little lower still. It has 106.6 / 45.8 bits at success $2^{-20}$. At $2^{48}$ cells and price 1 it has 60.3 quantum bits, against 61.3 for supply integrity.

[Profile P2](../../conventions.md#security-bounds), with 128 quantum bits, would need a wider hash than BLAKE3 from genesis, since generic quantum collision search on 32-byte values takes about $2^{85}$ queries. Carrying the same bounds over by analogy, we estimate 129.1 quantum bits for supply integrity and 128.6 for spend authority at $\varepsilon=2^{-266}$. That takes proof digests of 400 bits and other digests of 392, spend keys of 304 bits, a seed of 296 and a randomness key of 272 (B.10). The estimate takes the signature's term from B.10, for hash calls that each carry a tweak, and the script lists its other inputs.

#### What we assume of the hashes

Section 5 of [the port to BLAKE3's standard modes](cell-standard-blake3-mode.md) numbers twelve assumptions that go beyond our hashes' stated properties. We call them *readings*, and use all but numbers 3 and 4.

| Reading | What it assumes | Used for |
| --- | --- | --- |
| 1 | The keyed hash and its extendable output are random oracles for Fiat–Shamir, grinding and straight-line extraction, one rank at a time, and distinct public keys give independent oracles | Integrity, including the folds |
| 12 | The hash resists collisions and preimages under a public key | Integrity |
| 6 | The signature's key function is one-way above 128 bits, and its leaves hide | Spend authority |
| 7 | The PRF is secure for many users, and against non-uniform and quantum attackers | Spend authority |
| 11 | The signature's simulator may program the oracle | Spend authority |
| 2 | A preimage of zero exists, for the simulator | Privacy |
| 5 | An honest mask serves one message, since Lemma CH of C.2 does not cover a mask used on two | Privacy |
| 8 | No commitment value is too likely | Privacy |
| 9 | $\mathrm{Ex}$ and the commitment's constants come from a random oracle, and masks from 256 bits | Privacy |
| 10 | The PRF is secure above 128 bits | Privacy |

Spend authority also treats $\mathrm{H2}$, $F$, $G$ and $\mathrm{XK}$ as random oracles, and Lemma K relies on `derive_key` to separate keys. The header hash must resist collisions, and is an oracle only in Theorem H(c).

### B.6 The oracle-free variant

[The oracle-free variant](end-to-end-theorem.md) is a form of the cell design in which no circuit evaluates a random oracle, so that its ledger theorem needs no recursion heuristic (K.1). That theorem is for classical attackers in the random-oracle model, leaves out pruning, and cannot cover this design as it stands. The relation of Au evaluates oracles, and so does every step of the tower. Admitting oracle-free proofs beside the tower would prove nothing, since Theorem S needs every cell, and the weakest kind of proof that validators accept bounds the pool. Nor can the proofs be swapped later, because the variant extracts by rewinding and so needs wider digests in notes and in the note tree from genesis. The split does permit a middle course. Theorem S reads only the value facts, so P alone can move to the oracle-free system while Au stays in the tower. Appendix K prices this option, and bounds its supply integrity and spend authority under further assumptions (K.4). Spend authority still rests on the heuristic, and is weaker than here (K.2).

### B.7 What is not covered

No rule detects an accepted proof that has no witness, so the ledger relies wholly on the assumptions of B.4 and B.5. For RBR, B.13 gives the formula, and Appendix H of [the standard-parts design](standard-parts-design.md) treats the compilation of one level. Even granting the assumptions, the theorems leave out the following.

- **Expiry, against quantum attackers.** For the age of a header we have only the sketch H(e) of B.3.
- **Upgrades.** We treat one registry and one signature check. It is open whether one use of IH per rank serves for several registries, and whether what A.4 fixes for the chain suffices when circuits are replaced.
- **The device's surroundings.** Setup, enrollment, paging and the user's duties enter only as hypotheses.
- **Faults.** Devices are fault-free. With a replayed draw, a fault can change the challenges and leave the masks alone. If that signature and a clean one are both released, they give up the key (A.10). This is a differential fault attack, of the kind that [Groot Bruinderink and Pessl](https://eprint.iacr.org/2018/355) mount on deterministic signatures. A.4 of [the cell design](cell-design.md) says which faults the second run of rule SR8 stops.
- **Sessions and side channels.** The games of B.3, B.10 and B.12 take a session as one atomic call, and show the host neither its duration nor any other side channel. Lemma (one reading) of [the cell design's bounds](cell-transfer-bounds.md) reduces sessions to such calls, durations again apart, under an assumption on the firmware. We make that assumption for the device of A.8, with $\mathrm{ck}$ and the stream that it keys among its secrets.
- **The code.** The theorems are about the specification, under the assumption on branch constants of A.11. They cover neither its implementation nor caches of verdicts.
- **Other signatures and transactions.** $`\mathrm{EUF}_X`$ and the transparent rules are assumed, and transparent-only transactions and ML-DSA signature checks are not treated. For our own signature, the bound's work-independent term is not proved for the real hash (B.12).
- **Getting mined.** Block caps and inclusion are outside these theorems, and exclusion (XB) is the subject of Appendix E.

### B.8 The hypotheses of each result

| Result | Hypotheses, beyond the absence of Col |
| --- | --- |
| Lemma I; Theorem F and Variant F′ | Accepted objects have derivations; for F′, only tower and P objects |
| Lemmas N and L; Theorem S and S′ | The value facts and XB1; for issuance, the coinbase rule of C1 |
| Theorems A, T, H(a), H(b), M(a) and R(a); Corollary P | All facts, XB1, an honest account, device rule A6, the user's duties and no Forge. T adds derivations of the shadow's objects. For transparent inputs, H, M(a) and P add $`\mathrm{EUF}_X`$, and P adds the transparent rules |
| Theorem B; Corollary G | Those of Theorem A, $`\mathrm{EUF}_X`$, and a device table that agrees with the branch |
| Theorem H(c) and H(d) | Those of H(b). For (c), the header hash is a classical oracle; for (d), it resists collisions and honest blocks hold fresh bits |
| Theorem M(b) to M(e) | For (b), none. For (c) and (d), an honest builder and oracles outside circuits. For (e), the value facts and XB1 |
| Theorem R(b) and R(c) | Those of Theorem A, and the list before Theorem R, with Condition (C); for (b), $`\mathrm{EUF}_X`$ |
| Delivery (I6b, I7, I8a) | Witnesses, DK1, DK3, unforgeability, the transparent rules, the same KEM and tables at every party, and a scan of whole bodies from before the first note |
| The bound on Forge (B.10, B.12) | Oracles, a one-way key function, conforming firmware (h1 to h4 among the conditions), atomic sessions (B.7), and a hidden $\mathrm{ck}$ |
| Lemmas K and Q | One registry, E2, E4 and FC |
| Lemma X; the bounds on FOLD and $`\mathrm{FOLD}_S`$ (B.11) | Also RBR and the naming rule, and FOLD's model for the fold. The quantum forms add the hypotheses of H.1 of the standard-parts design |
| Theorem T1 (a sketch) | A keyed family, RH, FC and no TD |
| Theorems T2 and T3 | Those of Lemma X, and IH. In T3, Theorems B and R(b) and Corollary G keep their further hypotheses. The bits add IM, FOLD's model and, for spend authority, the bound on Forge |
| Theorem T4 | Those of Theorem T3, $`\mathrm{EUF}_X`$, and the model of the header hash in H(c) or H(d) |
| Theorem TQ | The quantum form of Lemma X, and IH for the class of quantum machines in B.11 |

### B.9 What Lean covers

The arguments of B.1 to B.3 are long chains of small equalities, which a proof assistant checks well. [Our Lean development](../../lean/systems/sealed-cell-design) models the ledger and the device of A.2 to A.4 and A.8, with 64-bit words and the real layout of the inputs to $\mathrm{KH}$. The hash itself, the commitment's linear map, the nullifier's mask, the signature check, the sighash, $m_k$, the expansion of a gate's seed and the issuance schedule are arbitrary functions. The proofs use only Lean's standard axioms.

Every statement is deterministic, and concerns one run in which each accepted proof comes with its witness. The main hypothesis, `Inj`, says that no two inputs evaluated under one key share a digest, and that none hashes to zero under the keys st or td.

Every message has some valid signature, so under the full signature check a statement that valid signatures exist holds whether or not anyone signed. We therefore read such statements under the *cut check*, the check cut down to the signatures that occur in the run. A run under the cut check is a run under the full one (`Reach.mono`).

From `Inj`, `SealedCell.main` proves that the leaves are distinct, that each has one value, and that the shielded pool equals the value of the unspent ones. It also proves that each accepted transaction splits into masks of cells, and that every input's policy has valid signatures at $t$ distinct leaves of its key tree, on the message made from the mask that holds its cell and some $m_k$. That no nullifier is filed twice and that a transaction lies in its window are rules of the model, which the theorem carries along. The table matches our other results to theorems in the same namespace. A chain has one set of rules, and so one depth of the note tree, except in the last row.

| Result | In Lean | Scope |
| --- | --- | --- |
| Lemma I, Theorem F, Variant F′ | `Tx.OK.facts`, `cover` | Bare proofs, seals and range seals |
| Lemmas N(a) and L | `nullifier_names_leaf`, `tx_loc` | Balance is over the integers |
| Theorem S and S′ | `supply`, `inflation`, `cap` | Whatever is accepted as an authority proof, and without the test of rule C5. `cap` assumes that the transparent balance is not negative |
| Theorems A, H(a), H(b) and R(a) | `authority`, `pressed`, `no_theft`, with `main` | The signers have distinct keys if the listed keys are distinct. The class is at most $\mathrm{kmax}$ if the policy's mask binds $\mathrm{kmax}$ |
| Theorem B and Corollary G | `cost`, `spent_shown`, `no_gain` | `cost` gives the last three clauses of Theorem B in values on the chain, summed over the accounts of an approval and with the share in place of $\mathrm{rest}$. Of the first clause, `spent_shown` gives the inputs of each account |
| Theorem M(b) and (e) | `token`, `cm_bound` | A rung has one sibling, amount and expanded seed. An output is bound to the nullifier beside it |
| Theorem R(b) and (c) | `can_spend`, `join` | One cell, and the joining of disjoint parts. The prover is written out, and the ledger accepts its transaction on the hash inputs that it lists. That the nullifiers are new is assumed, and it is not shown that the steps fit the ranks |
| Theorem T | `attest` | Only that the policies of a verified shadow cell have $t$ valid signatures |
| Changes of branch | `supplyB`, `coverB`, `no_theftB`, `costB` | Supply, signatures, theft and the cost of an approval, with the hash, the linear map and the nullifier's mask fixed. Not `inflation`, `cap`, `can_spend` or `Reach.mono` |

The results on approvals assume more. No signature that occurs in the run is a forgery. The inputs that devices and the validator give to $\mathrm{B2}$ do not collide, and no other digest that a device signs equals an $m_k$. The device uses the branch's fee unit and follows device rules A1 to A5, from which the model omits envelopes, address fingerprints, transparent signatures and the rule on dummies.

The hypotheses hold together on a chain with real BLAKE3 digests under the keys of A.11, a tree of 48 levels and the three pinned blocks: two mints, 8,202 further blocks and a sealed joint transaction with a fee bump (`Chain.ex`, `ex_theft`, `ex_cost`, `ex_attest`, `ex_spend`, and `exB` and `ex_theftB` across a rise in depth, with the other rules unchanged). For signatures the chain uses Merkle's one-time scheme over BLAKE3, and keyed BLAKE3 stands for $\mathrm{B2}$ and $\mathrm{Ex}$. On that chain, the ledger provably loses, with no collision, if it drops clause S2, the range in clause O, clause B, the test that a nullifier is new, or P's opening of $\mathrm{rk}$ (`Chain.needs`, `needs_tie`). The first four variants accept any authority proof, as `supply` does. The payment's authority proof has no witness under a check that lacks one account's signatures, and has one if no signature is read (`needs_sig`).

The model has no probability, and so nothing on the proof system, unforgeability or privacy. Because a branch of the model has one signature algorithm, the results on signatures and approvals do not cover a branch that lists several; those on supply admit any authority proof. The model also leaves out ranks, encodings, delivery, the nullifier trie, and the wallet and relay rules. Its transparent pool is a running sum of free numbers. So the statement that the two pools together stay within the issuance is bookkeeping, and it caps the shielded pool only if the transparent balance is not negative.

#### The constraint checker

The theorems above speak of relations, and the prototype proves constraints. [Checkers written in Lean](../../lean/systems/sealed-cell-design/CircuitCheck/Soundness.lean) compare the two. A checker looks up the constraints that it expects in the matrices that the prototype exports, and Lean proves what its acceptance implies for every assignment that meets them, on values read off that assignment. The constraints of a hash call enter as Lean's copy of them (C.12 of [the cell design](cell-design.md)).

For every circuit, the public words are $\mathrm{St}$ of A.1, the ranks and the children's ids fit the registry, and the root is the application's output unless the simulation trapdoor is used. That output is the fact of a cell that meets the relation of P (`value_sound`), an authority object of the model if the children's roots are (`au0_sound`, `au_sound`, `join_sound`, `arr_sound`), or a root whose facts all have witnesses in the model's sense (`Tw`) if those under the children's roots do (`tower_sound`). The authority objects are given under every signature check that accepts those signatures on the assignment that meet the constraints, and so under the cut check. A program for the children's verifiers, Bind, the pads and the fold also accepts. That program is written in Lean after the prototype's code, and no theorem says that it is the verifier or the fold of this page. The deciding of accumulators, outside the circuits, is not covered.

The checkers [accept all 17 circuits](../../code/systems/sealed-cell-design/circuit-checks/circuits.out), and P at both depths of the note tree, and they read every constraint outside the hash calls. They [refuse all 121 circuits](../../code/systems/sealed-cell-design/circuit-checks/deleted.out) that we built with one check deleted. These are compiled runs, which trust the compiler and the exporter.

For P, Au0 and the hashing of the signature check, the checkers [run in the kernel](../../lean/systems/sealed-cell-design/README.md#checks-run-in-the-kernel) on stored constraints (`value_built`, `au0_built`, `signature_hash`). A compiled test shows that these constraints are among those exported and, for Au0, that each copy of the signature check has all its constraints. In the kernel, the checker for P also accepts [a toy circuit](../../lean/systems/sealed-cell-design/CircuitCheck/ValueInstance.lean), with a note tree of depth 1 and 64 BLAKE3 calls, and an assignment that spends a note satisfies this circuit (`Toy.value_met`). An assignment built on the prototype's inputs to the hash calls satisfies the exported P at depth 48 (`Built.value_met`). No satisfying assignment is shown for a step with children or with a signature check.

The signature check is compared only with itself, so the theorems show no more than that its constraints hold on $(\mathrm{kd},\mathrm{msg})$. Its hashing is the subject of [the theorem `ap_hash`](../../lean/systems/cell-design/CellSpec/FreshWordAlgebra.lean), whose checker accepts this prototype's signature check and reads 3,343 of its 6,130 constraints on words. The signature's algebra is tested against its specification at random points.

### B.10 The signature bound under the randomness rule

The theorems of B.3 exclude the event Forge, a valid signature under an honest key on a message that nobody approved. How likely is it? Theorem A of [the preimage-proof signature's analysis](../signing/preimage-proof-signature.md), which we call the *base theorem*, answers this for a signer that differs from ours in two ways. It derives its masks by another rule. And it gives every position of a hash call its own tweak (the *tweak layout*), where this design separates calls only by their keys. This section deals with the first difference, for classical and quantum attackers, and B.12 deals with the second. Symbols are local to the two sections.

The signature is a zero-knowledge proof, and all that it asks of its masks is that they be uniform, secret and used once. Our masks are the output of a hash under the randomness key $\mathrm{ck}$, so they look uniform to anyone who has guessed neither that key nor the seed. They are used once if everything that could alter the signature is also in the hash input. So the bound gains terms for the two guesses and for secrets that happen to be equal, and the rest of the base theorem's proof stands. The key $\mathrm{ck}$ must be as secret as the spend key, since whoever knows the masks can read the spend key from one signature.

To hash a secret, the message and a draw into the signing randomness is to *hedge*. [Bellare and Tackmann](https://eprint.iacr.org/2016/290) do it under a key apart from the signing key, as we do with $\mathrm{ck}$, and need that key to be secret or the draw to be unpredictable. We show the attacker the draw, so our masks are secret through $\mathrm{ck}$ alone. [Aranha, Orlandi, Takahashi and Zaverucha](https://eprint.iacr.org/2019/956) analyze hedged Fiat–Shamir signatures, Picnic2 among them, in a game where the attacker chooses the draw, as under H0 below. Our game adds builds of the firmware, many users with corruption, and quantum queries, and it leaves out their faults.

We treat two forms of the rule. *Form S+* is the rule of A.1. *Form S* leaves the key digest $\mathrm{kd}$ out of the hash input, and shows what that field is for.

#### The game

There are $U_s$ seeds of $s$ bits. A *user* $u$ is a pair of a seed and a path, and there are $U$ users. Each has a spend key $\mathrm{ask}$ and a randomness key $`\mathrm{ck}_u`$ of $\kappa'$ bits. A signature's randomness is the stream $`\mathrm{H2}(\mathrm{ck}_u;y)`$, where $y$ lists the set id, the firmware's digest, $\mathrm{msg}$, the request's digest and the random draw $z$. In form S+ it also lists $\mathrm{kd}$.

The attacker sees $y$ and every derived value except the seeds, $\mathrm{ask}$, $\mathrm{ck}$ and the streams. It may have the transparent keys. It is a machine of class X, as in the base theorem, of time $T$ and depth $D$, and may also ask the challenger for *free calls*, which are classical queries that do not count toward its depth. It has two more requests.

- $\mathrm{Sign}(u,\mathrm{build},\mathrm{request},z)$ is a function of its arguments. So a clone or a replay is a repeated request, and a rollback is another build of the firmware. An interrupted signature is a prefix, which the challenger finishes in private. A *run* is a distinct triple $(u,\mathrm{build},y)$. There are at most $q$ runs per key, $q_m$ per pair $(u,\mathrm{msg})$, and $N_r$ in all.
- $\mathrm{Corrupt}(\mathrm{seed})$ reveals a seed, and $\mathrm{Corrupt}(u)$ reveals $\mathrm{ask}$ and $`\mathrm{ck}_u`$. A leaked $`\mathrm{ck}_u`$ or stream, or more than $q$ runs, counts as $\mathrm{Corrupt}(u)$. From then on, the attacker signs for $u$ by free calls.

Forge occurs if the verifier accepts a message under the $\mathrm{kd}$ of an uncorrupted user who did not sign it. Let $T_c$ count the free calls and the verifier's calls, and put $T_b=T+T_c$. Let $R$ count the free calls under the tags that take a seed or a randomness key.

The signature's hash calls are a random oracle, and so are $\mathrm{H2}$, $F$ and $\mathrm{XK}$. We treat a stream as one oracle value, or as one per block, and do not model the sponge. The map $f$ from $\mathrm{ask}$ to $\mathrm{kd}$ stays concrete, since the signature proves a statement about its code. $\mathrm{OW}(\mathcal B)$ is the probability that $\mathcal B$ wins the base theorem's game of inverting $f$ on one of $U$ keys. Devices are classical and fault-free, and software signers on a host are outside the game.

A build *conforms* if it meets the base theorem's conditions on a build and the signer's rules SR1 to SR4 and SR6 to SR8 (A.1), with the following in place of rule SR5 on randomness.

- **h1 (separate keys).** The key $\mathrm{ck}$ is used only as the key under the randomness tags, which differ from the seed's tags. The seed enters only $\mathrm{H2}$ (as $F$) and $\mathrm{XK}$. In form S+, every call keyed by $\mathrm{ck}$ names $\mathrm{kd}$.
- **h2 (uniform masks).** The bits of the stream map bijectively to masks, auxiliary bits and unused bits. The auxiliary bits, such as the tags that compare two runs, are disjoint from the masks or come from another tag. Nothing else hashes mask bits.
- **h3 (public control).** The tests that skip a nonce are those of the base theorem: they are listed at the start, and read only transcript states, squeezes and two values that are sent. The order of nonces and the caps on tries read only transcript values, $\mathrm{kd}$ and fields of $y$.
- **h4 (freshness).** Except with a probability $\mathrm{fr}$, no two different runs of one user read the same stream. The bound charges separately for users whose keys are equal.

Freshness can come from either of two hypotheses.

- **H0 (stuck source).** The pair $(u,y)$ fixes the key, the parameter set and the bytes of the signature. The attacker may choose $z$. We then count a run as a pair $(u,y)$, so different runs of one user have different inputs and $\mathrm{fr}=0$. Builds meet H0 if their digests under $\mathrm{B2}$ differ, or if they compute one function of $\mathrm{ask}$, $\mathrm{msg}$ and the masks.
- **H1 (good source).** The device draws $z$ without reading any secret, with min-entropy $e_r$ given the past, by a program that the inverter can run within its time for a run, as in the base theorem. One approval makes one run per user. Then $\mathrm{fr}=N_rq_m2^{-(e_r+1)}$.

#### The bound

Let $p=2^{-256}$, and let $\varepsilon$ be the signature's round error. One query guesses a seed with probability at most $e_1=U_s2^{-s}$. It guesses a randomness key with probability at most $e_c=U2^{-\kappa'}$ in form S. In form S+ the query has to name its victim, so $e_c=2^{-\kappa'}$.

The other terms come from the base theorem. There $N\ge N_r$ counts *names*, which label the possible runs by a user, a kind of build and an index $i\le q$. At the tighter set of that page, a signature has $`N_{\mathrm{pos}}=5{,}568`$ hash positions in $h_c=103$ classes. The extraction error is $\mathrm{ks}$, and $d_Q$ is the error of that page's Lemma Q. Put

```math
e_z=N_r2^{-384},\qquad\sqrt P=\sqrt p\,(1+h_c2^{-57}),\qquad\mu=N_{\mathrm{pos}}N^2p/2,
```

```math
\mathrm{tail}=N_r^2(N_{\mathrm{pos}}2^{-512}+h_c\,p\,2^{-115})+d_Q+40N_re^{-2^{51}}+e^{-256}.
```

**Theorem A-ck (forgery under the randomness key).** In the game above, in the tweak layout and with conforming builds of form S or S+, there is a straight-line inverter $\mathcal B$ of $f$, in class X and of depth $7D+1$, such that

```math
\sqrt{\mathrm{Forge}}\le 2\sqrt{DT}\,(\sqrt{e_1}+\sqrt{e_c}+\sqrt{e_z})+2\sqrt{TN_rP}+\sqrt{\mathrm{OW}(\mathcal B)+e^{\mu}\,\mathrm{ks}+(2\sqrt{DT}+\sqrt{T_c})^2Np+3T_bNp+2T_cp+\mathrm{bad}},
```

```math
\mathrm{bad}=\mathrm{fr}+R(e_1+e_c)+U_s^22^{-(s+1)}+\iota\,U^22^{-(\kappa'+1)}+T_c(e_z+N_rp)+N_rq_mp/2+\mathrm{tail},
```

where $\iota$ is 1 in form S and 0 in form S+. For a classical attacker,

```math
\mathrm{Forge}\le\mathrm{OW}(\mathcal B)+e^{\mu}(T_b\varepsilon+T_b^2p/2)+4T_bNp+T(e_1+e_c+e_z+N_rp)+\mathrm{bad}.
```

This bound takes the place of the base theorem together with Lemma V of [the cell design's bounds](cell-transfer-bounds.md). It does so in Theorem T2 of B.5, in Theorem E(b) of those bounds, and in Corollary C of the signature's page. We estimate that $\mathcal B$ multiplies the attacker's time $T$ by about 3, within the factor of 4 that Theorem E(b) allows. As in the base theorem, it also does classical work, in which we allow $2^{17}$ units to simulate each of the $N_r$ runs.

The tool for the proof is the closed-points lemma, K3 of [our oracle lemmas](../quantum-proofs/quantum-oracle-kit.md). The challenger may *close* some inputs of an oracle, call them itself, and later *release* them. All other calls are *open*. In an ideal run, the closed calls go to an independent table, which the attacker can read only at released inputs. Suppose that the inputs are closed at the start, and that given the attacker's view, any query meets a closed, unreleased input with probability at most $e$. Then the real and ideal runs differ by at most $2\sqrt{DTe}$ in amplitude, or $Te$ in probability for a classical attacker. To this we add the probability of any bad event on which the ideal run halts.

*Proof.* We apply K3 in two passes, first to the seeds and then to the randomness keys, chained as in Section 2 of [the device bound](../signing/device-authority-quantum.md). The challenger halts if two key digests are equal, in which case $\mathcal B$ wins. It also halts if h4 is violated, which it can tell from the public values $y$.

*Pass 1: the seeds.* Close the inputs of $\mathrm{H2}$ and $\mathrm{XK}$ that are keyed by a seed. This is pass 1 of the device bound. Its modular form, in Section 3 there, allows the signer to call $\mathrm{H2}$, provided that it avoids $\mathrm{XK}$ and the tags of seeds and of that page's wide keys. Hypothesis h1 gives this, and the oracle under the randomness tags is purified and placed inside the attacker.

In the ideal run, the first use of a user, for any purpose, takes a pair $(\mathrm{ask},\mathrm{ck})$ that was drawn at the start. The values handed to the attacker are independent and uniform. The term per query is $e_1$. The bad events are two equal seeds, and a free call on a closed input.

*Pass c: the randomness keys.* This pass replaces the base theorem's two passes on its masks. For each $u$, close all inputs keyed by $`\mathrm{ck}_u`$, or in form S+ those that also name the $\mathrm{kd}$ of $u$. Corruption releases them. Place all signers inside the attacker, and give them $\mathrm{ask}$ and the streams. By h1 and h3, they do not need $\mathrm{ck}$.

Condition on all spend keys and on the table of streams, indexed by $(u,y)$. Then $`\mathrm{ck}_u`$ occurs in no message, open query or released input, so it is uniform given the view. A query can hit any of $U$ keys in form S, and only one in form S+, since the key digests are distinct. K3 does not depend on the length of an oracle value, so the term per query is $e_c$. The bad events are a free call on a closed, unreleased input and, in form S, two equal randomness keys.

By h4, a run's stream is unread until that run or the user's corruption. So by h2, the $i$-th new run of $u$ on a kind of build can take uniform masks that were drawn in advance for its name. The auxiliary bits are independent, and may go to the attacker. Under H0, repeating $(u,y)$ returns a prefix of the same bytes. In both forms, $y$ is only an index, so we use no collision resistance of the digests of the request or the message.

*Zero knowledge, removal of the witness and extraction.* These three stages are those of the base theorem, and they use only three facts. The masks are uniform and independent of the oracle's answers. The tests, the order of nonces and the output read no unopened digest, and read masks only through the messages sent (h3). And the table of answers drawn in advance fixes the challenges of each try. Different parameter sets use disjoint hash keys (SR4), so one $\mathrm{kd}$ may serve them all.

*Corruption.* When a user is corrupted, $\mathcal B$ asks its own game for that user's spend key. It releases the unopened hash chains, and samples each run's masks uniformly among those that explain the signature. It then fills in the tables. The seed's values are $(\mathrm{ask},\mathrm{ck})$, and each run's stream comes from inverting the map of h2, keeping the auxiliary bits already handed out. All other values come from a random function drawn in advance, since released inputs can be read in superposition. In the ideal run these tables are classical and unread before their release, as K3 requires of successive passes. So $\mathcal B$ produces exactly the ideal distribution, and there is no term for adaptive reprogramming. ∎

#### What the terms come to

[We compute](../../code/systems/sealed-cell-design/signature_bits.py) the bound with $\varepsilon=2^{-132}$, 256-bit seeds and keys, and $\mathrm{OW}$ at its generic value. For $R$ we take the value $`T_c^{*}+2^{80}`$ from Section 4 of [the cell design's bounds](cell-transfer-bounds.md), at $2^{40}$ cells. The table is for $2^{30}$ users with $2^{64}$ runs each, in the tweak layout.

|  | Form S | Form S+ |
| --- | --- | --- |
| Bits of the term in $e_c$ alone, classical / quantum | 225.9 / 111.9 | 255.9 / 126.9 |
| Bits of the whole bound | 128.4 / 65.4 | 128.4 / 65.4 |
| Work-independent term, with one verification and $\mathrm{fr}=0$ | $2^{-99}$ | $2^{-99}$ |

So with 32-byte digests the choice of form changes no bit count, here or in B.5. It starts to matter at the wider profile P2 of B.5, which aims at 128 quantum bits. There we take a 296-bit seed and 304-bit spend keys, with $2^{31}$ users and $2^{66}$ runs in all. If $\mathrm{ck}$ stays at 256 bits, we estimate that spend authority has 111.4 quantum bits in form S and 126.7 in form S+. To reach 128.5, the key needs 296 bits in form S and 272 in form S+.

H1 alone asks a good deal of the random source. At $2^{66}$ runs with $q_m=2^{20}$, a min-entropy of 128 bits gives $\mathrm{fr}=2^{-43}$. At the table's $2^{94}$ runs with $q_m=2^{64}$ it gives a vacuous bound, and 192 bits give $2^{-35}$.

In this design's layout, a direct adaptation of the proof would add about $N_r^22^{22}p$ to $\mathrm{bad}$, for equal digests at different positions. That is $2^{-102}$ at $2^{66}$ runs, but $2^{-46}$ at $2^{94}$. The bound that B.12 proves in its oracle model has no such term.

#### Why the rule has its clauses

The proof explains the first three clauses below. The last two serve privacy. Of them the theorem uses only that the order of nonces reads nothing but the values that h3 lists, so that equal inputs give equal orders (A.10).

- **The randomness key has one use, and the seed enters only two functions.** With the rule that the stream enters nothing else, this gives h1 and h2.
- **The firmware is measured, and the set makes the signature a function of $\mathrm{ask}$, $\mathrm{msg}$ and the masks.** Then one user's equal inputs $y$ give equal signatures, so H0 holds, with neither entropy nor collision resistance of the digests. It would not be enough to fix what the prover reads. If the signature check left some value free, unmeasured code could change it. With a stuck source the same masks would then meet new challenges, and [our signer would reveal its key](../signing/one-call-device-signatures.md).
- **The tests that skip a nonce read neither the message, the request nor the draw.** Otherwise the answers drawn in advance would not fix a run's challenges, as extraction requires.
- **Nonces are tried in a fixed order.** An order that depended on the request's digest would leak that digest.
- **The digest names the hardware model, and not the unit.** Otherwise a replayed draw would tell a clone from its original.

### B.11 The one-layer lemma and the fold

The recursion heuristic hands us an attacker for whom the proof keys of one rank are a random oracle. We want to extract the witnesses of its proofs at that rank, find the child proofs inside them, and pass those down as an attack on the next rank.

The obstacle is that a circuit never finishes verifying its children. It takes their matrix evaluations as hints and folds them into its accumulator, so we can rely on an extracted child only if its hints and its own accumulator are true. But we can test them. If one is false while the parent's accumulator is true, we hold a run of the fold that turned a false claim into a true one, and such runs are hard to find.

So there are two things to prove: that folds are sound (Lemma Fo), and that one layer can be peeled off (Lemma X). Both rest on one lemma about hash queries. We give the classical arguments first, and the quantum forms at the end of the section. Throughout there is one registry, and it has no *region*, which is our name for the [bit lanes](../signing/hidden-stock-signatures.md) and [product lanes](../signing/product-lane-signature-proof.md) that an ML-DSA check adds to a proof. Symbols are local, and the circuits are those of A.3.

#### Transcripts, claims and folds

We work in $\mathrm{GF}(2^{192})$, so plus and minus are the same. A *class* is one hash key, used on inputs of whole words. The named keys agg, fb, fp and fc are classes, and we write $\mathrm{agg}(x)$ for $`\mathrm{KH}_{\mathrm{agg}}(x)`$, and so on. The keys of the Merkle trees are classes too. So are $\mathrm{tr}(\mathrm{shape},l,n)$ and $\mathrm{fold}(\mathrm{id},l,n)$, the keys for step $n$ of the transcript of a proof or of a fold at rank $l$. Each of these derives from a tag and $\mathrm{reg}$, and is xored with a constant that depends on $n$. Classes are distinct by rule E4 of B.0.

A transcript starts from $`\mathrm{st}_0=\mathrm{reg}`$. Its step $n$ hashes $`\mathrm{st}_{n-1}`$ with at most 124 new words to give $`\mathrm{st}_n`$. A challenge is 24 bytes of $`\mathrm{st}_n`$, or of its extended output stream.

View the constraint matrices of all ids below $2^\beta$ as one table $`\mathrm{Mx}^\beta:\{0,1\}^\nu\to\mathrm{GF}(2^{192})`$, whose variables come in five groups: row, block, word, slot and id. A tilde marks its multilinear extension. There are three *formats*, with $(\beta,\nu)=(3,42)$ in wallets, $(5,54)$ in the tower up to `top`, and $(6,55)$ at the seal. A *claim* is a pair $(w,y)$ of a weight vector and a value. It is *true* if $\langle\mathrm{Mx}^\beta,w\rangle=y$, in the format of the step that folds it. The seal's own claims are decided outside the circuit.

Write $V^\circ(\mathrm{id},l,\mathrm{St},\mathrm{proof},v_1,v_2)$ for the verifier that circuits run, with the two matrix evaluations $v_1$ and $v_2$ as hints. Its first transcript step absorbs $[1,\mathrm{St},\mathrm{id},l,0]$. It outputs its last state $\mathrm{st}$ and a list $\bar e$ of field elements, computed from challenges and messages. With the id, this list determines the weights of two claims, $(w_1,v_1)$ and $(w_2,v_2)$. Unless the shape is one of the wide shapes W and D, the list includes an element $\mathrm{s6}$ that must not be zero.

An accumulator $\mathrm{acc}$ consists of a point and a value, and is a third claim. Its weight is the equality polynomial $\mathrm{eq}$ at that point, with each group of variables padded by zeros.

**Accepted objects.** An object is in Acc if $V^\circ$ accepts it on $\mathrm{St}=\mathrm{agg}([\mathrm{id},l],\mathrm{reg},\mathrm{root},\mathrm{acc})$, and $v_1$, $v_2$ and $\mathrm{acc}$ are true. (P has no accumulator.) Its rank $l$ must be 0 for P, at most 21 for a wallet id, and from 22 to 39 for a tower id, but its band is not tested. An object that passes Check is in Acc.

**The fold.** A step with a given id and rank folds its children's claims $(w_j,y_j)$, of which there are $N\le 160$, as follows.

1. For each slot $i$, it absorbs the child's $\mathrm{st}$, the word $`\mathrm{id}_i+256\,l_i`$, and $v_1$. An Au slot of the tower puts $\mathrm{fb}(\mathrm{St},\bar e)$ before these. This extra hash is Bind (A.3), and we call all other slots *unbound*.
2. It absorbs every $v_2$. A hiding step then absorbs $(T',k',d')$, which commits to its pads $p=(p_t)$ as in A.1. Here $d'=\mathrm{fc}(y'\Vert s')$ and $y'=\mathrm{fp}(p)+k'+T's'$, with $s'$ the 64-byte salt. A plain step has zero pads.
3. It draws a challenge $\mu$, and sets $`\sigma=\sum_{j<N}\mu^jy_j`$.
4. In each of $\nu$ rounds $t$, it absorbs two coefficients $(h_0,h_2)$, sets $r_t$ to a new challenge plus $p_t$, and replaces $\sigma$ by $h_0+r_t(\sigma+h_2)+r_t^2h_2$.
5. Given a value $`y^{*}`$, it tests that $`y^{*}\sum_j\mu^j\tilde w_j(r)=\sigma`$, and outputs $`\mathrm{acc}=(r,y^{*})`$.

**The fold verifier.** FV checks a fold on its own. Its input $\varphi$ lists the id, the rank $l$, the contents of the slots, the pads, the messages and $`y^{*}`$. It tests the slots, that the id is listed, and that $l$ is in its band, so that $l_i\le 38$, or $l_i\le 20$ in a wallet. For an unbound slot it recomputes $\mathrm{St}$ and the child's transcript, without the Merkle openings, and so obtains $\bar e$. For an Au slot of the tower it takes $\mathrm{root}$, $\mathrm{acc}$, $\bar e$, $\mathrm{st}$, $v_1$ and $v_2$ as free words, and computes $\mathrm{St}$ and Bind. It tests that $\mathrm{s6}\ne 0$ unless the shape is wide, and runs the fold.

**The events.** FOLD occurs if FV accepts, the accumulator that it outputs is true, and some claim that it folded is false. $`\mathrm{FOLD}_S`$ is the same event at a tower id, with the false claim in a slot for P or for a tower object. The event brk is Col (including collisions of agg), TD or FOLD, all under the concrete hash. For supply integrity it has $`\mathrm{FOLD}_S`$ in place of FOLD.

The ranks *in use* are 39 down to 22 and then 0 for supply integrity, and 39 down to 0 for spend authority. The game $G_l$ is that of B.4, in *plus form*: the attacker wins by showing the event, with evidence $`\mathrm{Ev}_l`$ for its items, or by showing brk. In $G_l[O]$, the test of Acc at rank $l$ reads the tree and transcript keys of $(\mathrm{reg},\mathrm{shape},l)$ from a random oracle $O$. For supply integrity these shapes are the tower's, and at rank 0 that of P alone.

#### What correct circuits must do

The assumption FC says that a valid witness for a circuit's matrices decodes to values that meet the following clauses. They refer to the registry of A.3, without the joined variant.

- **FC0 (start-up).** Test hooks are off, the strict assertions hold, and start-up has run the tests of E4 and compared $\mathrm{reg}$ with the branch's value.
- **FC1 (gadgets).** The hash gadgets, with their selector inputs, compute BLAKE3. Words lie in $\mathrm{GF}(2^{64})$. The gadgets for arithmetic, division, selection, equality, bits and comparison are right. No wire is aliased across slots or copies, Au slots included.
- **FC2 (frame).** The public words are $(\mathrm{agg}([\mathrm{id},l],\mathrm{reg}',\mathrm{root},\mathrm{acc}),\mathrm{id},l,0)$, where $\mathrm{reg}'$ is the digest in the witness. The tests of the band, the trapdoor and the root hold.
- **FC3 (slots).** The choice of a child, the tests of its rank, its keys and its statement $\mathrm{St}$ follow the registry. The choice is one-hot over a field, so the child's id and its bits are those of one listed id. Its shape and format are the slot's.
- **FC4a (the verifier).** For every shape, the seal's included, if $V^\circ$ accepts with true hints, then the proof system's verifier accepts.
- **FC4b (the verifier's constraints).** The constraints for a child's shape, with keys derived from $(\mathrm{reg}',l_i)$, imply that $V^\circ$ accepts, with the same $\mathrm{st}$ and $\bar e$ that FV computes, and with $\mathrm{s6}\ne 0$ unless the shape is wide. In a circuit, the range of the rank comes from FC3. Supply integrity needs this clause for the shapes of P, W, D, `rel` and `top`.
- **FC5 (fold).** The fold's transcript, Bind, the pads and the accumulation compute FV.
- **FC6 (matrices).** Deciding an accumulator evaluates $\widetilde{\mathrm{Mx}}^\beta$ for one fixed table, on every fast path of the code. The values $v_1$ and $v_2$ computed outside the circuit are the true ones, in the format of the step that folds them. A smaller format is a larger one with its extra variables set to 0. Supply integrity needs this from $\beta=5$ to 6, and spend authority also from 3 to 5.
- **FC7 (applications).** P computes its relation, and the tower's applications compute their trees, openings, climbs and one-hot stops, the lone export $\mathrm{sn}(t,Z)$, and the wrap $\mathrm{au}$ at exactly the Au slots. Spend authority also needs the applications of Au0, Au, Arr and J.

The other assumption, RBR, gives each shape a round error $\varepsilon\le 2^{-132}$ and a straight-line extractor (B.13).

#### A lemma on hash queries

A challenge is safe only if everything that it tests was fixed before it was drawn. A transcript fixes things indirectly: the input that yields the challenge contains a digest, whose preimage contains more digests, and so on. An extractor follows these digests through the table $\mathcal D$ of the attacker's queries. The attacker can cheat in three ways: by a lucky challenge, by a collision, or by finding a preimage for a digest after using it. The next lemma counts all three.

Put the classes in an order, and let each entry $\xi$ of $\mathcal D$ *name* some digests in lower classes. Its *reading* $\mathrm{rd}(\xi)$ is the set of entries reached by following names, together with their output streams. Let $\mathrm{Bad}(\xi,\mathrm{rd}(\xi))$ be a set of answers, and call $\xi$ *bad* if its answer lies there. Let Rb be the event that $\mathcal D$ has a bad entry or a collision within a class.

**Lemma D (database lemma).** Suppose that each set Bad has density at most $e$. Suppose that, absent collisions, an entry $\xi$ names at most $m$ digests per class, each of which is determined by $\xi$ and by the entries of $\mathrm{rd}(\xi)$ above the named class. Then a fresh answer moves $\mathcal D$ into Rb with probability at most $e+m\vert\mathcal D\vert 2^{-256}$, and out of it with probability at most $m\vert\mathcal D\vert 2^{-256}$. Hence:

- (a) $Q$ classical queries reach Rb with probability at most $Qe+mQ^22^{-257}$.
- (b) For $q$ quantum queries and a classical verifier that makes $v$ calls, the bound is $10Q^2(e+mQ2^{-256})+2v2^{-256}$, where $Q=q+2v$.

*Proof.* Take a new input in class $t$. An old entry forbids its own digest if it is in class $t$, and otherwise the digests that it names there. If the answer avoids all of these, no collision arises and no old reading changes. The new entry's reading lies below $t$, so its set Bad is fixed before its answer. Summing over the queries gives (a). Part (b) is Lemma D(b) of [the tower theorem](../recursion/tower-theorem.md), which is stated for $m=1$ but uses only the two probabilities. ∎

If a query is charged by its 64-byte blocks, the same sum proves (a) with $Q$ counting blocks and $m$ counting the names of one class per block. In our uses, this makes $m\le 2$. We call this counting *by blocks*, and the other counting *at price 1*.

#### The fold is sound

Once the claims are fixed, the fold is an ordinary batched sumcheck.

**Lemma F0 (fixed claims).** Fix the pads and the $N$ claims, at least one of which is false. Unless $\mu$ takes one of at most $N-1$ values, or some round's challenge takes one of at most 2 values, an accepted fold outputs a false accumulator.

*Proof.* The polynomial $\sum_jX^j(y_j+\langle\mathrm{Mx},w_j\rangle)$ is nonzero and has degree below $N$. Put $W=\sum_j\mu^jw_j$, and let $S_t$ be the sum of $`\widetilde{\mathrm{Mx}}\,\tilde W`$ over the variables that are still free after $t$ rounds. Unless $\mu$ is a root, the fold starts with $\sigma\ne S_0$.

In each round, the polynomial $g$ that is sent has $g(0)+g(1)=\sigma$, and the true one has the sum $S_t\ne\sigma$. Both have degree at most 2, so they agree on at most 2 points, and the pad only shifts these. At the end $\sigma\ne\widetilde{\mathrm{Mx}}(r)\tilde W(r)$. If $\tilde W(r)=0$, the last test rejects. Otherwise $`y^{*}\tilde W(r)=\sigma`$ gives $`y^{*}\ne\widetilde{\mathrm{Mx}}(r)`$. ∎

So a challenge of the fold is unlucky with probability at most $e_f=159/2^{192}\approx 2^{-184.7}$.

It remains to see that the claims really are fixed before $\mu$. For an unbound slot, the state $\mathrm{st}$ commits to the child's transcript, which determines $\bar e$. But we would like supply integrity not to depend on the transcript of Au, and that is why Bind hashes $\bar e$ directly.

For the shape of Au, $\bar e$ has 150 elements. One claim, on the hash blocks, takes 8 row coordinates, two elements $z$ and $\mathrm{s6}$, 2 slot weights, a table of 64 for the blocks and 8 word coordinates. The other, on the glue between blocks, takes 14 row coordinates, a table of 32 for the slots, and 8 word and 12 block coordinates. With $\mathrm{St}$ these make $4+450$ words, and Bind costs 60 hash calls.

**Lemma Bd (Bind fixes the claims).** For a shape with no region, any values of the input of $\mathrm{St}$, $\bar e$, $v_1$ and $v_2$ with $\mathrm{s6}\ne 0$ determine the three claims of an Au slot, and each weight is multilinear.

*Proof.* To evaluate a weight, the fold reads only these wires, the point $r$, constants (among them the id), and 64 hints $\ell_i$. The hints satisfy $\ell_i(z+\omega_i)=\mathrm{s6}$ at fixed points $\omega_i$, which determines them because $\mathrm{s6}\ne 0$. Each factor of a weight is $\mathrm{eq}(a,r_t)=1+r_t+a$, or $1+r_t$, or the inner product of a table with $\mathrm{eq}(r)$. The factors involve disjoint sets of variables, which together cover all $\nu$. ∎

Bind has to cover the whole list. In FV the words of an Au slot are free, so an element that stayed out of fb could be chosen after $\mu$ and $r$. The last test of the fold is then one polynomial equation in that element, and a solution cancels the error of a false claim in any other slot. In [an experiment](../../code/systems/sealed-cell-design/tower/tests.out) on real proofs, with the fold run outside the circuit, 138 of the elements can cancel a false claim of P without Bind, and none can with it.

The claims of a region do not pass through Bind, so the lemma fails for shapes with an ML-DSA check.

The next lemma holds in *FOLD's model*. There $\mathrm{Mx}$ and $\mathrm{reg}$ are fixed, and one random oracle serves the fold keys, fb, agg, fc, fp and the transcript keys of unbound children. Circuits evaluate these keys, so this is a further use of the random-oracle heuristic. For $`\mathrm{FOLD}_S`$, the only folds are those of tower ids, and the only transcripts are those of P at rank 0 and of tower shapes at ranks 22 to 38.

**Lemma Fo (the fold).** In FOLD's model, for the registry of A.3, the probability of FOLD or of $`\mathrm{FOLD}_S`$ obeys the bounds of Lemma D with $e=e_f$ and $m=16$, where the calls of FV count as queries.

*Proof.* Put agg and fp lowest, then fc, fb and the transcripts of proofs, and then the folds, with the steps of each transcript in order. Entries name digests as follows.

- Every transcript step but the first names the step before it.
- In a fold, the output of Bind names an entry of fb, which names one of agg. The state $\mathrm{st}$ beside it names nothing.
- The state $\mathrm{st}$ of an unbound slot names the last transcript step for the slot's shape at rank $l_i$. The first step of that transcript names an entry of agg, if the shape has an accumulator. The claims of P depend only on the value of $\mathrm{St}$.
- The digest $d'$ names an entry $y'\Vert s'$ of fc. With that entry, $T'$ and $k'$, it also names the digest $y'+k'+T's'$ in fp.

These rules meet the condition of Lemma D. The class fixes the position of each digest in the input, and an input of any other length names nothing. The slots' digests start at multiples of 4 words, and 4 divides 124, so none straddles two steps. The rank $l_i$ is 0 for P. The folds with other unbound children absorb at most 88 words, in a single step, so the word $`\mathrm{id}_i+256\,l_i`$ is in the same entry as $\mathrm{st}$. It determines $l_i$, since $`\mathrm{id}_i<256`$ and $`l_i<40`$. Likewise $T'$, $k'$ and $d'$ share one step of 30 words.

Call the reading of a fold's entry *complete* if it holds all the calls that FV has made so far, on the words that FV would use, except for agg in a slot for P. Everything is absorbed before $\mu$, so a complete reading fixes the pads, the earlier rounds and all the claims. For an unbound slot, it gives $\bar e$ through the child's messages and challenges, and $\mathrm{acc}$ through the input of agg, and it holds the id and the hints directly. For an Au slot we use Lemma Bd.

If the reading is complete and has a false claim, let Bad be the unlucky answers of Lemma F0, and otherwise let it be empty. Outside Rb, each reading is FV's own run and no challenge is unlucky, so Lemma F0 rules out the event. ∎

At price 1 this [gives](../../code/systems/sealed-cell-design/integrity_bits.py) 126.5 classical and 82.9 quantum bits. By blocks we may take $m=1$, which gives 128.5 classical bits. To see this, cut the input of a step in stage 1 of the fold into pieces of 4 words, two to a block. The first piece is the previous state. An unbound slot fills two pieces, $\mathrm{st}$ and then the id's word with $v_1$, and an Au slot puts the output of Bind before them. So the piece before a slot's naming digest is the previous state or holds no digest, and the piece after it names nothing. Two names share a block only if one of them is the previous state, and that one lies in a class of the fold's own steps. The values $v_2$ and the round messages name nothing, so in the later stages a step names its previous state and, once in a fold, through $d'$, one digest of fc and one of fp. Every other entry names at most one digest of a class. The counts 88, 16 and 160 are particular to this registry. A step above the first level with 16 slots would split a state from its rank, and the proof would not cover it.

#### Evidence for a set of cells

The fact $b$ says that a transaction's cells split into disjoint masks, each of them signed. It is tempting to follow each cell's evidence down the ranks by itself. But then one opening of $b$ might put cell 0 in the mask $`\{0,1\}`$, while another puts cell 1 in the mask $`\{1\}`$. Results that speak of all the masks at once, such as the bound on losses in Theorem B of B.3, would learn nothing from that.

So the evidence for a transaction is a single tree, shared by all its cells. Its nodes are positions, with falling ranks, and not digests. One digest can honestly have several openings, since Arr and an idle Au export their child's root.

An item for a fact $d$ is as in B.4. Each transaction or shadow cell that the event names has one *$`b`$-item* $(b,I_0)$, which comes with the validator's openings of $M$ and $R$. The event fixes $I_0$, as either one cell or all $c$ cells.

A *goal* $(y;I,p;o)$ asks for an account of a root $y=\mathrm{sn}(p',o')$: which masks cover the cells $I$, and which signatures lie behind the state $o$ of the Signer gadget. If $I$ is nonempty, then $p$ consists of words $(\mathrm{cov},M,R)$ with $p'=\mathrm{PART}(p)$ and $I\subseteq\mathrm{cov}$. The part $o$ is either absent, or words $(\mathrm{state},\mathrm{msg})$ with $o'=\mathrm{OK}(o)$. A goal is *empty* if $I$ is empty and $o$ is absent.

The evidence $`\mathrm{Ev}_l`$ for a nonempty goal, in a given slot and under a bound $r$ on the rank, is exactly one of two things.

- An *unopened object* in Acc, with root $y$, an id that the slot accepts, and a rank that is at most $l$ and below $r$.
- A *node*. This has an id that the slot accepts, a rank $`r'<r`$ in that id's band, and words that satisfy its application under the concrete hash and export $y$. It comes with $`\mathrm{Ev}_l`$, under the bound $r'$, for each nonempty goal below it.

The goals below a node depend on its id.

- At Au, let $K$ be the mask of cells that the step closes, or the empty set if it closes none. There is one goal, for the child's root, with the cells $I\setminus K$ and the PART words that the step imported. It includes the imported OK words if the bit $`\mathrm{on}_o`$ is set and either $I$ meets $K$ or $o$ is present.
- Arr passes on its own goal.
- J has a goal for each child $j$, with the cells $`I\cap\mathrm{cov}_j`$, that child's PART words, and no $o$.
- Au0 has none.

Finally, $`\mathrm{Ev}_l(b,I_0)`$ takes one of two forms. It may be an object of rank at most $l$, of a tower id (at rank 22 or more) or of P, with a path of $\mathrm{sn}$ moves from its root to $\mathrm{au}(\mathrm{sn}(b,Z))$. Or it may be $`\mathrm{Ev}_l`$, with id Au and rank 21, for the goal with root $\mathrm{sn}(b,Z)$, the cells $I_0$, the words of $b$ and no $o$. A transaction with bare proofs starts in the second form.

**Lemma Q(b) (for sets of cells).** Unless Col occurs:

- (i) The goals below a node are well formed.
- (ii) A $b$-item holds at most $\vert I_0\vert\le 32$ unopened objects, at depth at most 22.
- (iii) Call a mask $K$ *counted* if it meets its node's $I$. At $l=-1$, the counted masks are pairwise disjoint and cover $I_0$, and each is signed as the meaning of PART requires (B.1).

*Proof.* (i) The node exports $y$, so its two halves equal $p'$ and $o'$, and then its words equal the goal's. At Au we have $\mathrm{cov}=\mathrm{cov}'\cup K$, where $\mathrm{cov}'$ is imported, so $I\setminus K\subseteq\mathrm{cov}'$. If this set is nonempty, the bit $`\mathrm{on}_p`$ must be set, and either bit makes the child's root the $\mathrm{sn}$ of the imported halves. If $o$ is present, the bit $\mathrm{keep}$ is set, and the step's new state and its $\mathrm{msg}$ are those of $o$. At J the second half is $Z$, so $o$ is absent, and $`\mathrm{cov}=\mathrm{cov}_1\cup\mathrm{cov}_2`$. At Au0 the root cannot be $Z$, which is no value of $\mathrm{sn}$, so its first half is $Z$ and $I$ is empty.

(ii) Let each nonempty goal *own* a nonempty set of cells that contains its $I$, starting with $I_0$. Au and Arr hand their set to their one child, and J hands on the disjoint sets $`I\cap\mathrm{cov}_j`$. So the unopened objects own disjoint subsets of $I_0$. The depth is bounded because ranks fall from 21.

(iii) By induction on the rank, the counted masks at and below a goal lie in its $\mathrm{cov}$ and cover its $I$. They are disjoint, because $K$ is disjoint from $\mathrm{cov}'$ at Au, and $`\mathrm{cov}_1`$ from $`\mathrm{cov}_2`$ at J. A step that closes a counted mask either starts from the zero state or, if $`\mathrm{on}_o`$ is set, passes its imported state down as a goal. Such goals descend through Au steps on one $\mathrm{msg}$ until they reach a step that starts from the zero state. They cannot pass through Arr, which leads to J and so to Col. The argument for the Signer gadget in Lemma I now shows that the mask's policies are met. The openings of $M$ and $R$ are the validator's throughout. ∎

*The count of objects.* The bound of 32 objects per rank is for $b$ alone. With the facts $d$, a transaction has at most $c+1$ objects at a rank of the tower, and $2c\le 64$ at rank 0, or 128 together with the rival transaction of Theorem R. Aiming at each cell in turn, with $d_i$ and $b$ aimed at cell $i$, can give $2c$ at every rank, so a single tree costs no more. The bits of B.5 charge 128 objects at every rank.

#### Peeling one layer

The *core* of the challenger consists of the devices, the chain and the test of the event. It also does the honest miners' proof of work, up to the cap given after Theorem TQ.

**Lemma X (one layer).** Assume FC0 to FC7, RBR, and the rule by which the entries of a Merkle tree name their children in Section 5, item 1, of [the port to BLAKE3's standard modes](cell-standard-blake3-mode.md). Let $l$ be a rank in use, and $l'$ the next lower one, or $-1$ if $l=0$. Suppose that the core calls no key of $O$. There is a reduction $`\mathrm{Red}_l`$ such that, for every classical attacker $\mathcal A$ in $G_l[O]$ with time $T$ and $n$ unopened objects,

```math
\mathrm{Adv}(\mathcal A)\le\mathrm{Adv}(\mathrm{Red}_l\,\mathcal A\text{ in }G_{l'})+\kappa_l.
```

The reduction runs in time $T+nt_X$, where $t_X$ is its time per object. The loss $\kappa_l$ is the bound of Lemma D(a) at $e=\varepsilon$ and $Q=\beta_qT+nk_V$, with $m=2$ by blocks or $m\le 396$ at price 1. Here $\beta_q$ is the number of queries per unit of time, and $V^\circ$ makes $`k_V<2^{13}`$ calls. The lemma holds for every function $\mathrm{KH}$ that meets FC.

*Proof.* (0) The reduction samples $O$ lazily and relays the core. It passes on any brk, all nodes, paths and openings, and the objects of rank below $l$. These keep their meaning, because only the test of Acc at rank $l$ reads $O$. Lower objects use other keys (E4), and calls under witnessed keys miss $O$ because their inputs are not whole words. The rest is judged under the concrete hash in both games, even where FV recomputes a transcript under the keys of $O$.

(1) Run $V^\circ$ on each object of rank $l$, and apply Lemma D with the names in the trees. For Bad take the set that RBR gives for the id's matrices. It is well defined for every id of the shape, because the id, $l$ and $\mathrm{reg}$ appear in the clear in the first transcript step. Outside Rb, the extractor gives valid witnesses for all the objects at once. Decode them. By FC2, $l$ lies in each id's band.

(2) The object and its witness each give an input of agg that hashes to $\mathrm{St}$, so the two are equal, or we have Col. Hence the keys of the children and of the fold derive from the true $\mathrm{reg}$, and the witness has the object's root and accumulator.

(3) If a hiding step takes its trapdoor branch, output TD. Otherwise the root is the application's output.

(4) Move each item's path down to a child, or end it, as described below.

(5) Evaluate the two or three claims of each child that we keep. Suppose that one is false. By FC2 to FC5, the witness holds an input $\varphi$ on which FV accepts and outputs the object's accumulator, and that is true because the object is in Acc. So output FOLD. For a fact $d$ the slot takes P or a tower id, so this is $`\mathrm{FOLD}_S`$. If the claims are all true, then FC3, FC4 and FC6 put the child in Acc under the concrete hash, with $`l_i<l`$.

(6) For supply integrity, the child is P at rank 0 or a tower object of rank at least 22 (FC3). So at $l=22$ it is P, and $`\mathrm{Ev}_0`$ holds. At $l=0$, only P and Au0 have witnesses (FC2).

For spend authority, replace each wallet object by one node that holds its decoded words (FC2, FC7). Each nonempty goal below it takes a child, which has passed through (5) and has the right id and rank by FC3. A child is dropped exactly if it carries no path and no nonempty goal.

*Moving a path.* The path and the witness both open the object's root. At each move their inputs are equal, or we have Col. Inputs of different kinds cannot be confused, since their lengths are 40, 64, 72, 168 and 272 bytes, and an output $Z$ is also Col. A node of an application's tree is either its left value or the $\mathrm{sn}$ of both, so the path runs down to a leaf value. It cannot end above one, since the item's words would then equal an input of $\mathrm{sn}$. What follows depends on the circuit.

- At the first level, the leaf value is the root of a P, the $\mathrm{au}$ of the root of an Au, or $Z$, which is Col. At an Au slot only a path to an $\mathrm{au}$ value fits, so a path to $d$ gives Col. For a $b$-item the two roots are equal, which gives its goal at rank 21. If a $b$-item's path enters a slot for P, that object waits until rank 0, where its 272-byte input gives Col.
- At Zip, the leaf value is the left or right half of a child's root, and we put that move at the front of the path.
- At Canon, drop the move of the lone export, if there is one, and follow the path to one of the selected values. Put in front of it that value's climb to $u$, which the one-hot vector selects, and descend from $u$ to a child's root.
- At `dn`, `rel`, `top` and the seal, the root is the child's.
- P has no child. Its path is empty and its root is $d$, or we have Col.

A path grows by one move at Zip and by at most 22 at Canon, and $t_X$ includes this work. ∎

Theorem T2 follows as in [the tower theorem](../recursion/tower-theorem.md), by summing over the $L$ ranks in use. Each reduction adds $nt_X$ to the time, so the heuristic is needed for times up to $T+Lnt_X$, and every $\kappa_l$ is taken at that time. The times add in the cost model of Section 2 of that page. Memory is free, so a reduction may keep a table of all the queries at its rank, and simulating a query costs no more than making it. That page bounds the cost of simulating a call on one block by $1/15$ of a compression. If each reduction paid this on top of the query, the factors would compound, and the 125.6 and 125.0 classical bits [would fall](../../code/systems/sealed-cell-design/bound_ranges.py) to 124.5 and 122.4.

To count brk only once, we need the heuristic for the plus form of the games, in which one key can be concrete in FV and an oracle in Acc. The plain form does not give this, since running an attacker and then its counterpart would double the time at each rank. Little depends on the difference. The plain form pays for Col and FOLD at every rank, which costs 0.4 classical bits (B.5).

#### Events that concern every cell

Several guarantees of B.3 speak of all the masks of a transaction at once, and for them we need three conventions. First, the openings in the game's log of approvals count among those that an event brings. The clause of Theorem B on transparent inputs needs this. Second, Corollary G is read in its event form, where a *foreign* cell is one whose brought openings show no honest policy. An approval opens its whole mask, so the foreign cells are the same for every family of masks. Third, in the event form of Theorem R(b) the attacker shows a transaction and a chain that meet that part's list, and an extension of the chain, still on the transaction's branch and in its window, on which the transaction is invalid although the caps allow it and none of the four causes named there has occurred. Its items are those of a rival transaction that shares a nullifier with it or, if rule C5 fails, the value facts of the extension and of the transaction itself, with the co-payers' P as evidence (B.4).

**Theorem T3 (all-cell aims).** Under the hypotheses of Theorem T2 of B.5, the recursion heuristic among them, its bound holds for the event forms of Theorem A, Theorem B, Corollary G and parts (a) and (b) of Theorem R, all in B.3. Theorems B and R(b) and Corollary G keep their further hypotheses from there.

*Proof.* The evidence for $b$ is a single tree, which the game itself checks. So it does no harm that the heuristic replaces the attacker at each rank. At level $-1$, with $I_0$ all the cells, Lemma Q(b) puts a cell $i$ with an honest nullifier in exactly one counted set $K$. The witness of $d_i$ and the step that counts $K$ open $`\mathrm{rk}_i`$ alike, and Met holds for the policy. Each honest pair $(\mathrm{kd},\mathrm{msg})$ is then either in the log or a forgery, which a lookup finds with no loss. If it is in the log, the device and the validator both computed $\mathrm{msg}$, so their inputs to $`\mathrm{KH}_{\mathrm{msg}}`$, $m_k$ and $m$ are equal, or we have Col.

The counted sets are the family that the event form asks for, and the last steps of the proof of Theorem A apply to each. Theorems A and R(a) follow. Theorem B follows because the counted sets are disjoint and cell 0 is in $I_0$, and with our conventions so does Corollary G. For Theorem R(b), its proof leaves two ways to fail. A rival files a nullifier of the transaction, and then the argument above, on the rival's items, gives it a cover unless the nullifier is a co-payer's. Or rule C5 fails. The proof of Theorem S excludes that, since it values the pool after the transaction at a sum of values that are not negative. ∎

#### Expiry

Theorem H of B.3 speaks of the age of headers, which no proof mentions. So its event splits in two. One part says that the approvals name this chain's pinned block, and Theorem T3 bounds it. The other says that a named block is younger than its approval. That part concerns only the header hash, and we bound it in the real run, with no heuristic.

The record of an approval fixes its class $k$, the height $p_k$ and the block hash $v$ that the device signed. For an accepted transaction with $c>0$ on the attacker's chain $C$, we use four events.

- $E_A$ is the event form of Theorem A. An approval counts for a mask only if the device's inputs to $\mathrm{msg}$, $m_k$ and $m$ are those of the validator of $C$.
- $E_X$ occurs if a transparent input of $W$ is accepted, and no recorded approval signed for it on the validator's inputs to the digest of its signature.
- $\mathrm{Late}$ occurs if $C$ holds at height $p_k$ a header with the hash $v$ of some recorded approval, and this header or one below it was first hashed after that approval.
- $\mathrm{Young}$ is the same, with an honest block at or below $p_k$ that was made after that approval.

Let $`\mathrm{Adv}_A`$ be the bound of Theorem T3 on $E_A$. No proof bears on $E_X$, whose probability $e_X$ is at most $`\mathrm{EUF}_X`$ plus that of a collision between a device's digest and a validator's.

**Theorem T4 (expiry through proofs).** Take the hypotheses of Theorem T3, a classical attacker and $n_p$ approvals. The event form of Theorem H has probability at most $`\mathrm{Adv}_A+e_X`$ for part (a) and the first sentence of part (b). The second sentence of (b) adds the probability of a collision of the header hash. For part (c), let the header hash be a random oracle that gets $q$ queries in all and that no circuit evaluates, and read the games of Theorem T3 with a core that answers its queries. Then the bound grows by $(n_pq+q^2/2)\,2^{-256}$. For part (d) it grows by the $\eta$ of that part.

*Proof.* Outside $E_A$ and $E_X$, take the family of masks that $E_A$ denies, and any approval that counts for one of them or signed for a transparent input. Rule C2 holds on $C$, and the device had the validator's inputs to $m$, among them $x$. That is (a). It also had the hash of block $p_k$ of $C$, which is (b), and two chains that hold this block and differ below it show two headers with one hash. Since $`t-p_k\le 64+\mathrm{dl}_k`$, part (c) can then fail only by $\mathrm{Late}$, and part (d) only by $\mathrm{Young}$. The core still calls no proof or fold key, so Theorem T3 bounds $E_A$ as before.

For $\mathrm{Late}$, log the queries to the header hash in the real run, and exclude two equal answers, at a cost of $q^22^{-257}$. At the time of an approval, follow parent links down from $v$ through the headers logged so far. The walk is a single path, and it ends at genesis or at one value $u$ that no logged header has. If $\mathrm{Late}$ occurs for this approval, take the highest header of $C$ at or below $p_k$ that was first hashed afterward. The headers above it lie on the walk, and no header logged earlier has its hash. So its hash is $u$, which each later query hits with probability $2^{-256}$.

For $\mathrm{Young}$, the proof of Theorem H(d) runs the real system twice from a guessed approval, with the devices and the honest miners inside it. It reads no witness. ∎

At $2^{66}$ approvals and $q=T$, the terms of part (c) leave the 125.0 classical bits of spend authority [as they are](../../code/systems/sealed-cell-design/integrity_bits.py), before $e_X$. Part (d) loses the factor $n_p$ and a square root. Take the generic value $\mathrm{CR}(2T)=(2T)^2/2^{257}$. At $2^{66}$ approvals part (d) gives 61.4 bits only as a count of calls to the header hash, the honest miners' included. In time it gives nothing, since the collision finder also runs the devices, and $2^{66}$ approvals take more than $2^{61.4}$ steps. At $2^{40}$ approvals, if the devices and the honest miners do $2^{68}$ work in all, [it gives](../../code/systems/sealed-cell-design/bound_ranges.py) 87.4 bits and a term of $2^{-19.5}$ at no work. The fresh bits add at most $`n_p\sqrt{n_b2^{-\kappa}}`$, which is $2^{-50}$ for $2^{66}$ approvals, $2^{24}$ honest blocks and $\kappa=256$.

Theorem TQ below carries parts (a) and (b) to quantum attackers, since $E_A$ is among its events, with $e_X$ and the collision term of (b) taken against such attackers. For the age of a header against such attackers, B.3 has the sketch H(e).

#### Quantum attackers and two budgets

Lemma X adds the extractor's time to the attacker's, and the counterpart at the next rank may spend all of that time on a Grover search. With $n=2^{40}$ objects and $t_X=2^{34}$, it gets $2^{74}$ quantum queries, and the bound of Lemma D(b) exceeds 1. So a single budget gives no quantum bound for supply integrity or for burning (Theorem R), where the items can span the whole chain.

But extraction is classical work, and $2^{74}$ classical queries find a bad challenge with probability only about $2^{-58}$. So we follow [the quantum tower theorem](../quantum-proofs/tower-quantum-theorem.md), which gives the attacker two budgets and charges extraction to the classical one. There, each recorded query rules out one value of a new answer. Here one query can name $m$ digests of a class, and the next lemma allows for that.

**The machines.** We use class X from Section 2 of that page. A machine is a classical program that drives qubits, so its control flow and its widths are classical. The budget $(T,D,T_c)$ allows work $T$ in at most $D$ *time steps*, and between them $T_c$ *free* classical steps, which add no depth. A machine may also hold *banks*, which are private random functions that record their queries. They do so as in the compressed oracle of [Zhandry](https://eprint.iacr.org/2018/276), which keeps a superposition of small *databases* in place of a query log. Put $p=2^{-256}$ and $T_b=T+T_c$. We adapt the class to our hash in four ways.

1. A call takes a key and an input of whole words. Its value is an *oracle cell*, which holds the digest and an output stream of one fixed finite length. A call for part of a cell is one query.
2. Each input $\xi$ has a *weight* $\pi(\xi)\ge 1$, and a call of price $b$ reaches only inputs of weight at most $b$. *At price 1*, every weight is 1. *By blocks*, the input of a root or a fold weighs its number of 64-byte blocks.
3. There may be any number of banks. Closing one yields the whole cells of its free calls, and the measured database of its other cells.
4. A classical table routes each call, by a route index and its listed key, to $\mathrm{KH}$, to $O$ or to a bank. Routing costs nothing, even with the key in superposition. A lookup by key and digest in a closed bank costs 1.

To bound what a batch of parallel queries can do to an old entry, we count the places at which that entry reads each class. A Merkle root, for example, reads the nodes of one height through one *slot* for each position.

**Lemma (two budgets, $m$ names).** Take the setting of Lemma D, with the classes totally ordered, and let an entry $\xi$ name at most $m\pi(\xi)$ digests of each class, where $m\ge 1$. Suppose that each class $j$ has numbers $a_j$ and $s_j$ with the following property. Fix an entry $z$ above class $j$ and all oracle cells outside class $j$, with no collision among them. Then there are at most $a_j$ slots, each a digest with a set of *eligible* inputs of class $j$, and no input is eligible for more than $s_j$ of them. Barring collisions in class $j$, whether $z$ is bad depends on that class only through the eligible entry, if any, that has each slot's digest. Put $c=\sum_j(13a_js_j+12)$.

Let a run start independently of the oracle. Let it make quantum queries of total price $T$ in at most $D$ batches, and classical queries of total price $T_c$, with the order and the widths chosen classically. Let $\mathcal D$ be the log of the classical queries, as whole cells, together with the measured database of the other cells. Then $\Pr[\mathcal D\in\mathrm{Rb}]\le\kappa(T,D,T_c;e,m,c)$, where

```math
q=mT_bp,\qquad\eta=\sqrt{T_ce},\qquad w=T_c\sqrt{q},\qquad\omega=T_cq+2\sqrt{qT_cT},
```

```math
u=\min\big\{T(\sqrt{6e}+\sqrt{6q}),\ \sqrt{DT}(\sqrt{6e}+\sqrt{cT_bp})\big\},
```

```math
\sqrt{\kappa}=u+\min\big\{\sqrt{(4\eta+2w)u}+3.45(\eta+w),\ 2\sqrt{\eta u}+4.24\eta+\sqrt{\omega}\big\}.
```

If the classes split into groups that name only inside the group, $c$ may be taken as the largest sum over one group. The property of slots always holds with every input eligible, and with $s_j=a_j$ the largest number of digests of class $j$ that the entries of one set $`\{z\}\cup\mathrm{rd}(z)`$ name.

Up to constants, then, the search for a bad answer costs $T^2e$ for the quantum budget, and only $T_ce$ for the classical one.

*Proof.* Write $g_z$ for "$`z`$ is bad", $B$ for $\mathrm{Rb}$, $\mathrm{Hs}$ for the log, and $`B_{\mathrm{Hs}}`$ for a collision or some $g_z$ with $z\in\mathrm{Hs}$. A query of price $b$ changes one cell of weight at most $b$. So every database in the state has total weight, and hence size, at most $T_b$.

Take an input $x$ of class $t$ outside a database $\mathcal D'$. If $\mathcal D'$ has a collision, then $B$ and $`B_{\mathrm{Hs}}`$ hold whatever the cell of $x$ is, and we put $L_0=L_1=\emptyset$. Otherwise let $L_0=\mathrm{Bad}(x,\mathrm{rd}(x))$, which has density at most $e$, and let $L_1$ be the cells whose digest some entry of $\mathcal D'$ forbids. An entry forbids its own digest or its names in class $t$, and never both, so $L_1$ has density at most $q$. By the proof of Lemma D, adding $(x,y)$ with $y\notin L_1$ makes no collision, changes no old $g_z$, and gives $g_x=[y\in L_0]$.

Lemma 3 of the quantum tower theorem is proved from these facts, the two densities and the numbers of queries, which are at most $T$ and $T_c$ because weights are at least 1. Its proof needs only one thing more: numbers $e_r$, with sum at most $u$, that bound the amplitude which batch $r$ moves into $B$ or across $`B_{\mathrm{Hs}}`$. We get them from [the oracle lemmas](../quantum-proofs/quantum-oracle-kit.md), whose labels we use.

Widths are classical, so a batch may be cut into single queries. A query to a logged cell acts on the attacker alone. At any other cell, $B$ flips only inside $L_0\cup L_1$, and $`B_{\mathrm{Hs}}`$ only inside $L_1$. So K4c gives $\sqrt{6(e+q)}$ per query, and the first form of $u$.

For the second form, follow Lemma 2 of the quantum tower theorem. Apply a batch on $k$ unlogged inputs class by class, lowest first, with $k_j$ inputs in class $j$. The parts in which a queried cell turns bad are orthogonal, since $L_0$ reads only lower classes, and their squared norms sum to at most $6ke$. For $`B_{\mathrm{Hs}}`$ they are absent. What remains of step $j$ is either a collision in class $j$, of squared norm at most $12k_jT_bp$ by the bound (C), or no collision and $g_z$ for one of at most $T_b$ entries $z$ above $j$.

For such a $z$, drop the slots whose digest belongs to an unqueried entry of class $j$. Barring collisions, $g_z$ is a set of patterns of the other slots. The bound (W) needs no disjointness, by side condition 8 of K7. With $k_b$ queried inputs eligible for slot $b$, it bounds the norm by $\sum_b\sqrt{13k_bp}\le\sqrt{13a_js_jk_jp}$, because $\sum_bk_b\le s_jk_j$. Squares add over these events, and Cauchy–Schwarz over the classes gives $\sqrt{k}(\sqrt{6e}+\sqrt{cT_bp})$ per batch. Over $D$ batches, that is the second form.

Groups are components in the sense of K4d. For the last claim, the names in class $j$ are fixed by the cells above $j$. Barring collisions, $\mathrm{rd}(z)$ is then fixed by the entries that have those digests and by the lower classes. ∎

**Constants for the keys of one rank.** We read a database as in H.3 of [the standard-parts design](standard-parts-design.md), under the hypotheses K1 to K6 of its H.1, which say how a proof's hash calls are keyed and laid out. Here a key fixes the shape (E4), so each shape is a group. A transcript step names one digest of a class, and a node names two. The root of a level with $t$ queries names $2t$, which is two per block. So $m=396$ at price 1, and $m=2$ by blocks.

The calls carry no position, but a leaf ends with its index, and that limits where a node can be used. Let $m_i$ count the tree positions of height $i$ over all levels, with leaves at $i=0$. The slots of height $i$ are the positions that the reading reaches. An input is eligible for a position if one of its $2^i$ descents ends in a leaf that has the right length and last word for the leaf position so reached. An ineligible entry gives zero symbols, just as a missing one does, and each descent fixes one position. So $a=m_i$ and $s=\min(2^i,m_i)$, as in Section 5, item 1, of [the port to BLAKE3's standard modes](cell-standard-blake3-mode.md). Roots have $a=s\le 3$, and each of at most 1,023 steps has $a=s=1$. For the shapes of A.3 [we compute](../../code/systems/sealed-cell-design/integrity_bits.py) $`c<2^{27}`$.

For the oracle of FOLD's model (Lemma Fo), $e=e_f$, and $m$ is 16 at price 1 and 1 by blocks. Our quantum figures take 2 there, as for the proofs, which costs at most 0.1 bit. With one name per slot, $a_j=s_j\le 64$. There are fewer than $2^{20}$ classes if no transcript or fold has more than 1,023 steps, and then the constant is $`c_f<2^{36}`$.

**Lemma (one layer, quantum).** Assume FC0 to FC7, RBR and the hypotheses K1 to K6 just named. Let the challenger's core be classical, call no key of $O$ and take no evidence. Let $\mathcal A$ be in class X with budget $(T,D,T_c)$, and play $G_l[O]$ from a start state independent of $O$, with at most $n_l$ unopened objects of rank $l$. Then there is a machine $`\mathrm{Red}_l\mathcal A`$ in class X, with budget $(T,D+1,T_c+n_lt_X)$ and one more bank, such that

```math
\mathrm{Adv}(\mathcal A)\le\mathrm{Adv}(\mathrm{Red}_l\mathcal A\text{ in }G_{l'})+\kappa(T,D,T_c+n_lt_X;\varepsilon,m,c).
```

Here $t_X$ includes the price of the verifiers' calls.

*Proof.* The reduction routes the keys of $O$ to a new bank and relays the core. By free calls, it runs $V^\circ$ and the proof system's verifier on the objects of rank $l$. It then closes the bank, and runs steps (1) to (6) of Lemma X on the resulting table by free steps. It gives up if a lookup has two answers.

Logging the whole cell at a free call is diagonal in the oracle's values, so it commutes with all queries. Until the bank is closed, the outputs, the core's state and the answers of $V^\circ$ therefore have their joint distribution in $G_l[O]$, where by step (0) nothing else reads $O$. Take $\mathcal A$, its other banks, $\mathrm{KH}$ and the core, followed by the verifiers, as one run. The previous lemma applies to it, with time steps as batches, because $\mathrm{Bad}$ does not read the core. It is the set that RBR gives for the id, which stands in clear in the first transcript step.

The verifiers' calls are in the log, so reading them out costs nothing. Outside $\mathrm{Rb}$, step (1) reads only the table, and gives a valid witness for every object that meets Acc, by FC4a and Lemma 2 in H.3 of the standard-parts design. Steps (2) to (6) are deterministic, and yield classical strings that are judged under the concrete $\mathrm{KH}$. ∎

**Theorem TQ (integrity through proofs, with two budgets).** Take an event of Theorem T2 or T3. Assume FC0 to FC7, RBR and the same K1 to K6. Assume the recursion heuristic in plus form for class X, with each counterpart keeping the budget, the banks and the caps $n_l$. Let the core be classical, take no evidence and call no proof key (B.4). Let $L$ be the number of ranks in use, 19 or 40. Let $n_l$ be the cap on unopened objects of rank $l$ that the items give: one for a $d$-item, and the count after Lemma Q(b) for a $b$-item. Put $`T_c^{*}=T_c+\sum_ln_lt_X`$. For $\mathcal A$ in class X with budget $(T,D,T_c)$ playing $`G_{39}`$, there is $`\mathcal A_{-1}`$ in class X with budget $`(T,D+L,T_c^{*})`$ such that

```math
\mathrm{Adv}(\mathcal A)\le\mathrm{Adv}(\mathcal A_{-1}\text{ in }G_{-1})+\sum_l\delta_l+L\,\kappa(T,D+L,T_c^{*};\varepsilon,m,c).
```

In FOLD's model, if the core calls no key of that model's oracle, a machine with the larger budget outputs FOLD (or $`\mathrm{FOLD}_S`$) with probability at most $`\kappa(T,D+L,T_c^{*}+v;e_f,m,c_f)`$, where $v$ is the price of FV's calls.

*Proof.* From rank 39 down, apply the heuristic and then the last lemma. The reduction leaves the items in the same form, so it keeps the caps, and $\kappa$ is monotone in the budget. For the fold, the banks are independent of the oracle, FV's calls are logged, and outside $\mathrm{Rb}$ the proof of Lemma Fo rules out a win. ∎

**Bits.** A run of the ledger enters $`G_{39}`$ as in the proof of Theorem T2, with honest work counted in $T_c$ (Lemma 0 of the quantum tower theorem). We allow $2^{28}$ for that work per cell of a transaction, as [the cell design's bounds](cell-transfer-bounds.md) do, and estimate $t_X$ at $2^{34}$, or $2^{31}$ for P. With $2^{31}$ per cell, no entry of the table below moves by more than 0.2 bits. We take all $\delta_l=0$, $c=2^{27}$ and $c_f=2^{36}$, and we assume that FOLD's model and IM also give counterparts in class X. Col and TD make one term, $`\mathrm{col}(T,D+L,T_c^{*}+2^{80};p,p)`$, by Lemma 3C of that page. Its third budget is the cap $R$ of [the cell design's bounds](cell-transfer-bounds.md). For a chain of $2^{40}$ cells, with 128 objects per rank in the case of spend authority, [we compute](../../code/systems/sealed-cell-design/integrity_bits.py) these quantum bits.

|  | Long inputs | Any depth | $D=2^{40}$ | $D=2^{62}$ |
| --- | --- | --- | --- | --- |
| Supply integrity | By blocks | 62.5 | 84.1 | 63.1 |
|  | At price 1 | 62.5 | 81.0 | 63.0 |
| Spend authority, before the signature's term | By blocks | 62.0 | 84.0 | 62.0 |
|  | At price 1 | 62.0 | 83.9 | 62.0 |

The allowance per cell leaves out mining, which the core does, up to the quantum tower theorem's cap of $2^{83}$ calls. Col covers the header hash, so these calls add to the third budget of $\mathrm{col}$, which moves no entry of the table. Charged as honest work, they would bring the column for $D=2^{40}$ down to 77.7, 70.7, 75.9 and 68.6.

With no limit on depth the leading term is $6L\varepsilon T^2$, a Grover search for a bad challenge at each rank. Lemma D(b) has 10 in place of the 6, so even for a single object it gives only 62.2 bits over 19 layers and 61.6 over 40. Pricing by blocks is a property of the machine class, so in those rows the heuristic must also cover inputs that share blocks.

All these bounds count calls rather than gates, and class X records a query at no charge beyond the call. They cover attackers with plain gates, but take the heuristic for class X. Theorem 5 of the quantum tower theorem prices the recording when the heuristic is taken for other machines. With an associative quantum memory, the work grows by a factor at each layer. At that page's price of 5,186 gates on a call of $2^{15}$, [we estimate](../../code/systems/sealed-cell-design/bound_ranges.py) that supply integrity falls from 62.5 bits to 59.8, and spend authority from 62.0 to 55.3. That price is for the input of one compression, and ours can be longer. With quantum RAM or plain gates, the reductions turn the free budget into quantum work, and the honest work of $2^{68}$ alone puts the bound above 1 at the second layer. With plain gates, the known way to record $T$ queries also takes on the order of $T^2$ gates. At $T=2^{68}$ that is enough to find collisions, so no bound is left even through one layer.

The classical figures of B.5, 125.6 and 125.0 by blocks, follow from Lemma D(a) at $\beta_q=1$ query per unit of time. Allowing $\beta_q\le 8$ costs up to 3 bits.

#### Why supply integrity takes 19 layers

A layer is one use of the heuristic, and steps (4) and (6) of Lemma X fix their number, by FC3 and FC7. The evidence for a fact $d$ passes through ranks 39 to 22 and then drops to a value proof at rank 0. It would take 40 layers or more only in the joined variant, or without the slots' least ranks, their tests of a child's id or the au wrap.

Bind does not affect this count, and the round error of Au stays out of the bound with or without it. What Bind keeps out is the transcript of Au and its keys. Without Bind, we would let the state $\mathrm{st}$ of an Au slot name the last transcript step of Au's shape at rank 21. Lemma Fo then holds if we add those keys to its oracle, and assume the clauses of FC4b on $\bar e$ and $\mathrm{s6}$ for that shape. With neither Bind nor these clauses, we have no bound on FOLD at any number of layers.

### B.12 The signature bound in this design's hash layout

A device keeps no count, so we allow each key $2^{64}$ signatures. Over $2^{31}$ keys that makes $2^{95}$ Merkle trees, and collisions among *honest* digests begin to show in the bound. The proof of B.10 copes with them in the tweak layout, where every hash call names its position. But in this design all nodes of one height share a key, so a forger can try an honest node at a position for which it was not made. Excluding equal digests at different positions would cost a birthday term of about $N_r^22^{22}p$, which is $2^{-44}$ at $2^{95}$ signatures.

We can do better, because each leaf contains its own index. Move an honest node to the wrong position, and the path below it leads to a leaf with the wrong index. Unless the forger finds a second preimage, the path can get back on course only at a digest that two honest inputs share. And the moved node confuses the extractor only if its own digest is shared too. So trouble takes two collisions on one path, and at our sizes that costs only $2^{-184.9}$ (Lemma S).

The result is Theorem A-STD. With the signature's hash as a random oracle on whole inputs, its key function one-way at the generic level, and fault-free devices, it gives 125.9 classical and 65.4 quantum bits. It is stated for the randomness rule of A.1, which is form S+ of B.10.

Symbols are local, and those not defined here are B.10's. The *base theorem* is again Theorem A of [the quantum bound for the signature](../signing/preimage-proof-signature.md), and RBR and Lemmas C, F, O, P, Q and Z come from its page. We also use [the one-layer bounds](../quantum-proofs/one-layer-fold-quantum.md), K3c of [the page on atomic runs](../quantum-proofs/closing-atomic-runs.md), and K2, K3, K4e and (W) of [the oracle lemmas](../quantum-proofs/quantum-oracle-kit.md).

#### The layout

The signer encodes its masked trace as Reed–Solomon rows. It hashes the 1,536 columns into 48 subtrees, whose roots are the *caps*. It then answers a degree test, runs 32 short rounds, and sends a masked combination $Y$ of the rows with some public weights $`A^{*}`$. Finally it opens $t=24$ columns.

A parameter set has 46 public BLAKE3 keys, and each key is a *class*. An *oracle cell* is now a key, an input and a block number $i$, and its value is the first 32 bytes of output block $i$. A *slot* is a field of an input that holds a digest of a lower class, and a *squeeze* stretches a state into a longer challenge. We write $V$ for the signature's verifier, $m_j$ for the number of positions of class $j$, and $p=2^{-256}$.

| Class | Input, and its number of 64-bit words | Positions | Slots | Hash calls of $V$ |
| --- | --- | --- | --- | --- |
| Leaf | 25 symbols and the index (26) | 1,536 | None | $24\times 4$ |
| Nodes 0 to 4 | Left and right child (8) | 768 down to 48 | 2, of the class below | $24\times 5$ |
| Step 0 | Caps 0 to 31 (128) | 1 | 32, of node class 4 | 16 |
| Step 1, called $s$ | State, caps 32 to 47, $\mathrm{kd}$, $\mathrm{msg}$ (76) | 1 | $1+16$ | 10 |
| Steps 2 to 4 | State, part of the degree test's answer (128, 128, 57) | 1 each | 1 | 40 |
| Steps 5 to 36 | State, a round's message (6 or 8) | 1 each | 1 | 32 |
| Step 37 | State, $Y$, $`A^{*}`$ (106) | 1 | 1 | 14 |
| Squeezes after steps 1 and 37 | State (4) | None | None | 2 |

The last column sums to the 330 calls of a signature check. Every input fits in one chunk, so BLAKE3's tree mode is never reached. The block number is 0 except at steps 4 to 37, where it is the grinding nonce, below $2^{32}$. Cells with other lengths or block numbers never match a slot. The *tree* consists of the leaves, the nodes and step 0, with 3,025 positions, and the *transcript* of steps 1 to 37, so that $`N_{\mathrm{pos}}=3{,}062`$. The set with $t=23$ is a little smaller, with 14 caps in $s$.

The round error is $\varepsilon=2^{-132}$, up to a factor of about $1+2^{-40}$ from Lemma Q. The degree test errs with probability $2^{-154.6}$. The middle rounds have at most 63, 2, 6 or 1 bad challenges among $2^{128}$, and grind 10, 5, 7 or 4 bits respectively. The last round has $`\max(7/2^{128},\,2^{-126}+3/2^{192})`$ before 8 bits of grinding, or $2^{-120}$ before 12 bits when $t=23$. The words that make up a challenge are disjoint. A looser count of the last round, which takes $2^{-125}$ for its queries and adds the two terms, still gives $2^{-132.1}$ at $t=24$. Lemma 9 in Appendix A of [the one-proof design](one-proof-design.md) treats the round errors and hiding in this layout, block by block.

#### The model and the game

- **M1 (keyed hash).** The cells under the signature's keys, on inputs of whole words, are independent, uniform and programmable. This is the heuristic's step for the signature (readings 1 and 11 of B.5). The key function $f$, whose input has 60 bytes, stays concrete, as do calls under witnessed keys and under all other keys. The real hash also shows the upper 32 bytes of each output block, and we leave them to the loss of that step.
- **M2 (price).** One priced query forbids at most $\omega$ digests. If every query costs 1, then $\omega=32$. For classical attackers only, $\omega=2$ if a query costs its new prefix blocks. Figures at $\omega=2$ need the heuristic to cover shared prefixes as well.
- **M3 (derivation).** $F$, $\mathrm{H2}$ and $\mathrm{XK}$ are random oracles, whose cells are whole streams.
- **M4 (OW).** The function $f$ is one-way on $U$ keys. Our figures assume the *generic value* of OW, the bound that Lemma O gives for a random function. Classically that is $2U/2^{256}$ per guess, since a guess may be any user's key or another preimage of its digest.

There are $U_s$ seeds and $U$ users, a user $u$ being a seed with a path. The keys $\mathrm{ask}$ and $\mathrm{ck}$ and the signing randomness are those of A.1, and $y$ is the list of fields in the randomness rule. The attacker chooses the device's draw. It gets $y$, the tags of the double run (rule SR8), and every derived value except the seed, $\mathrm{ask}$, $\mathrm{ck}$ and the masks. The rules of A.1 give hypotheses h1 to h3 of B.10. They also give h4 with $\mathrm{fr}=0$, because $y$ names $\mathrm{kd}$, the set and $\mathrm{msg}$, and the set makes the signature a function of $\mathrm{ask}$, $\mathrm{msg}$ and the masks.

A *run* is a distinct pair $(u,y)$. There are at most $q$ for each key and $N_r$ in all, and the challenger finishes any run that is cut off or given up. Corrupting a seed reveals it, and corrupting a user reveals only that user's $\mathrm{ask}$ and $\mathrm{ck}$. A leaked stream counts as corrupting the user, and so does run $q+1$. The attacker then signs for that user itself, within $T_c$. The event Forge is that $V$ accepts a message under the key digest of an uncorrupted user who did not sign it. As in B.10, $R$ counts the open calls on the tags for seeds and signing randomness.

The $B'$ parameter sets are listed at the start. So that it can draw everything in advance, the reduction gives each possible run a *name* $(u,\text{set},i)$ with $i\le q$. A query's key belongs to one set, so it can meet only $N_1=Uq$ names. A *point* is the hash input of a name, used or not, at one position.

**Premises.** Besides M1 to M4, the theorem assumes the following.

- Devices are classical and fault-free, their sessions are atomic (B.7), and every set under which a user signs meets the base theorem's conditions on a build, the signer's rules SR1 to SR4 and SR6 to SR8, and the randomness rule.
- Seeds have 256 uniform bits. At 128 bits, equal seeds alone would add $U_s^22^{-129}$, which is $2^{-69}$ for $2^{30}$ seeds.
- Every set has the layout above, with $t=23$ or 24. At $t=22$ the last round has $2^{-114}$ before grinding, at $t=27$, with its $64t=1{,}728$ columns, the degree test [has](../../code/systems/sealed-cell-design/signature_bits.py) $2^{-131.5}$, and above 24 the counts of positions grow.
- The $46B'$ keys are distinct, and differ from the domain, proof and fold keys (E4 of B.0).
- The filler in an idle signature check counts as signed by a key that is corrupted from the start.
- $V$ is the relation that the circuit checks. The caps, the siblings and the entries of the masking rows are free inputs, and $V$ does not test the base theorem's rule A3 on good challenges. It pads a short signature and ignores trailing words, so we prove existential rather than strong unforgeability.

A search for a nonce can fail in two ways, and only one of them enters the bound. A device may give up after a public number of tries. With a cap of $2^{g+7}$ tries at $g$ grinding bits, and no tests beyond those of rule A3, each of which excludes at most $2^{64}+2$ of the $2^{128}$ challenges (Lemma Z), a try passes with probability about $2^{-g}$. So this happens in one of the 34 searches of some run with probability about $34N_re^{-128}$, or $2^{-84.6}$ at $2^{95}$ runs. It costs nothing, because the challenger finishes the run, the cut is a function of the nonces, and the message counts as signed. The device just draws again. The challenger itself fails only if none of the $2^{32}$ nonces passes. Each passes with probability at least $2^{-13}$, since $g\le 12$ and the tests pass at least half of the states with $g$ zero bits. So this has probability at most $34N_r(1-2^{-13})^{2^{32}}\le 34N_re^{-2^{19}}$, which is the term in $\mathrm{bad}$ below.

#### The theorem

Put $e_1=U_sp$, $e_c=p$, $e_z=N_r2^{-1024}$, $P=2^{-360}$ and $\sigma_0=2^{-365}$. Let $S=\sum_jm_j^2\approx 2^{21.6}$, $`\mu=3025\,B'N_1^2p/2`$ and $`h_n=1536\,N_1p`$, and let $`\mathrm{ks}^{*}`$ be the extraction error of Lemma F\* below. We estimate the reduction's classical work as

```math
T_{c,\mathcal B}=2T_c+2^{17}(N_r+N_{\mathrm{pos}})+2^{22}+2^{84}.
```

The last term is the allowance, stated after Corollary C on the base theorem's page, for an inverter that also runs the challenger and routes the released rows of seeds.

**Theorem A-STD (unforgeability).** Under the premises above, for signers of form S+, there is a straight-line inverter $\mathcal B$ of $f$, with time $11T$, depth $7D+1$ and $`T_{c,\mathcal B}`$ classical units, such that

```math
\sqrt{\mathrm{Forge}}\le 2\sqrt{DT}\,(\sqrt{e_1}+\sqrt{e_c}+\sqrt{e_z})+2\sqrt{TN_rP}+\sqrt{\mathrm{OW}(\mathcal B)+e^{\mu}\,\mathrm{ks}^{*}+(2\sqrt{DT}+\sqrt{T_c})^2h_n+2T_cp+\mathrm{bad}},
```

```math
\mathrm{bad}=R(e_1+e_c)+U_s^2p/2+(T_c+N_r)N_r\sigma_0+T_ce_z+1488\,B'SN_1^3p^2+SN_1p+B'd_Q+34N_re^{-2^{19}}+e^{-256}.
```

Against classical attackers,

```math
\mathrm{Forge}\le\mathrm{OW}(\mathcal B)+e^{\mu}(T_b\varepsilon+\omega T_b^2p/2)+T_bh_n+T(e_1+e_c+e_z+N_r\sigma_0)+\mathrm{bad}.
```

The terms $e_1$, $e_c$ and $e_z$ pay for guessing a seed, a randomness key or an unopened leaf. The terms in $P$ and $\sigma_0$ pay for predicting what a signer will hash, and $h_n$ for hitting an honest digest. Honest collisions at one position cost only the factor $e^{\mu}$. The last term of $\mathrm{bad}$ pays for the inverter's nonce tries passing their allowance, as in the base theorem.

#### Links without positions

The extractor reads a proof out of the compressed oracle's database $\mathrm{Db}$. A *walk* from an entry follows its slots down to the entries with the digests that they name, and so reads a prefix of a transcript. The event $\mathrm{Bad}$ is that $\mathrm{Db}$ has a collision, written $\mathrm{CL}$, or an entry whose value is a bad challenge for its prefix. An entry can turn bad when it is queried, or later, when another query makes or breaks a *link* in its walk.

Lemma F bounds this event in the tweak layout. Let $e_2=2\varepsilon+4\varepsilon^2$ and $\kappa=3p(1+\sqrt{6T_bp})^2$. Let $\mathrm{cl}$ be that lemma's bound on $\mathrm{CL}$, and $t_1$ the sequential bound of Theorem 1 of the one-layer bounds. Then $\Pr[\mathrm{Bad}]\le\min(t_1,\mathrm{cl}+a^2)$, where

```math
a=\sqrt{e_2T_c}+\min\big\{T\sqrt{e_2}+\sqrt{4p/3}\,T_b^{1.5},\ \ T\sqrt{e_2}+T\sqrt{3pT_b}+r,\ \ \sqrt{e_2DT}+\sqrt{\kappa mDT_b\min(T_b/2,T)}+r\big\}.
```

Here $m$ is a constant of the layout. The term $r$ pays for the links that the challenger's calls change, and is the smaller of $T_c\sqrt{3pT_b}$ and a second form. With tweaks, a walk names one digest that a given input could match. Without them it names up to 768, one for each position of the lowest nodes.

**Lemma F\* (links without position).** Lemma F holds in this design's layout with the following changes, and we call its bound $`\mathrm{ks}^{*}`$.

- In $t_1$, $\omega p$ replaces $p$.
- In the terms for links made by one input at a time, which are $`\sqrt{4p/3}\,T_b^{1.5}`$, $T\sqrt{3pT_b}$ and $T_c\sqrt{3pT_b}$, $`p^{*}=769p`$ replaces $p$.
- The constant is $`m=1538+\sum_{\text{nodes}}(m_j^2+2m_j)+114\approx 2^{19.6}`$.
- $\mathrm{CL}$ means equal digests within a class, and $\mathrm{cl}$ is unchanged.
- The second form of $r$ is

```math
\sqrt{3mT_cT_bp}+T_b\sqrt{45N_{\mathrm{pos}}T_cp^{*}(\varepsilon+769\,T_bp^{*})}+4p^{*}T_c\sqrt{T_b}.
```

*Proof.* The walk itself carries the position down. A *match* at position $b$ is an entry of the class of $b$ that has the named digest and, if it is a leaf, the index $b$. Lemma F rests on Theorems 1, 2, 3 and 3′ of the one-layer bounds, and we go through them. In this proof, Lemmas A and C are from that page.

In Theorem 1, take a new cell of class $j$. An old entry forbids its own digest, if it is of class $j$, or its slots of class $j$, and never both. That is at most 32 values. For $\omega=2$, price a classical query by the distinct prefix blocks that it computes. Each block gives one digest of class $j$ or two slots of that class, so after $c$ blocks a new cell must avoid at most $2c$ values.

In Theorems 2 and 3′, the walk above class $j$ is fixed. It names at most $m_j$ values, and only one for the cell of a leaf or a step. Pinch the cell by one block for each named value, and one for all other values. By Lemma A(1), the off-diagonal part has norm at most $`\sqrt{3\cdot 768p}+4\cdot 768p\le\sqrt{3p^{*}}`$.

In Theorem 3, leaves and steps are treated as before. For a class of nodes, take the distinct named values as slots, and let all $K_j$ queried cells be eligible. Let $Q_b$ say that at most one of them has the value $b$, and $Q$ that every $Q_b$ holds. The first case in one step of that proof uses only $1-Q\le\sum_b(1-Q_b)$, and gives $2\kappa m_jK_j$. In the second case the projectors are diagonal, so the telescope of pinchings in (W), with Lemma C(1), gives the norm $m_j\sqrt{\kappa K_j}$. The inputs of the two cases are orthogonal, so the class contributes $m_j^2+2m_j$.

For the second form of $r$, group the errors into a match by the first position that names the value. With $n_j$ calls of a class $j$ of nodes, they sum to $m_j\sqrt{3pT_bn_j}$. A leaf or a step can match at only one position, so the $n_b$ calls for position $b$ give $\sqrt{3pT_bn_b}$. By Cauchy–Schwarz the total is at most $\sqrt{3mT_cT_bp}$, since $`1536+\sum_{\text{nodes}}m_j^2+38\le m`$. A change of value costs $`4p^{*}`$, and an error out of a match costs $`3p^{*}`$. In the count of pairs of a walk and a named cell, one cell gives at most 769 walks of $`N_{\mathrm{pos}}`$ names, with 2 candidates each. ∎

#### Proof of Theorem A-STD: simulating the signers

The plan is that of the base theorem. We move the signers' hash calls to a private oracle, whose answers can be drawn in advance, and then sign without the keys. Lemma K3 calls this *closing* a point, and a point is *released* when the attacker may learn it. We then extract a preimage from the forgery, in the next subsection.

**Passes 1 and c** are those of B.10, in form S+. The seed's cells for distinct triples $(\text{tag},\mathrm{path},\mathrm{tv})$ are independent and uniform. Corrupting a user hands out two values and releases the oracle's rows keyed by $`\mathrm{ck}_u`$ under the tag $\mathrm{coin}$ and that user's $\mathrm{kd}$. It releases no row of a seed. The challenger halts if two users have equal $\mathrm{kd}$, which wins OW. Since $2^{256}\varepsilon=2^{124}$, Lemma Q lets us fix good squeezes.

**Pass z** gives zero knowledge, by K3 and by K3c, which is proved on [the page on atomic runs](../quantum-proofs/closing-atomic-runs.md). Suppose that each of $N_r$ adaptive runs closes its points in layers, and that no given point lies in layer $j$ with probability above $p_j$, the layer's *mass*. K3c says that this costs $2\sqrt{TN_rP}$, where $P=(\sum_j\sqrt{p_j})^2$.

Our run closes one layer for each class, lowest first. A grinding layer is the whole row of its input, over all nonces below $2^{32}$. At the end of the run all points but the unopened leaves are released, and a corruption releases those. Halts and presampling are as in the base theorem, with one more halt if two points of a layer are equal. The masses are these.

| Layer | Mass | Reason |
| --- | --- | --- |
| Leaves | $2^{-1024}$ | The index picks one point, and 16 of its symbols are uniform |
| Nodes of class $j$ | $m_jp^2$ | Two fresh digests, at any of $m_j$ positions |
| Step 0 | $p^{32}$ | 32 fresh caps |
| Step $s$ | $p^{15}$ | The digest of step 0 and at least 14 fresh caps |
| Steps 2 to 37 | $2^{-371}$ | A state of mass $2^{13}p$, and two uniform words |

The call $s$ has mass $p$ in the tweak layout, so here $P$ is far smaller. But the last row needs care. Its two words are uniform over the masks, while the points of the lower layers determine the masks. Given those points, the mass would be $2^{-243}$. Fortunately the classes are disjoint registers, so their closings commute, and K3c can use the unconditioned mass.

**Lemma (masses of pass z).** Assume Lemma Z, the signer's rule SR2 and the base theorem's conditions on a build. Let $Z_j$ be the set of cells that a run closes in class $j$.

(a) K3c holds for these runs with $p_j$ any bound on $\Pr[x\in Z_j]$ for all cells $x$ and all histories before the run. The probability is over the masks and fresh uniform answers, with no conditioning on the points of lower layers.

(b) For steps 2 to 37, $p_j\le 2^{-371}$. Hence $(\sum_j\sqrt{p_j})^2\le 2^{-360}$ and $\sum_jm_jp_j\le\sigma_0$.

*Proof.* (a) This is the mass that K3c defines, and its hypotheses hold. The run's randomness is its masks, which by pass c are uniform and unread before the run. The squeezes are fixed functions, so $Z_j$ is a function of the history, the masks and the earlier answers. A run is atomic and calls only cells of the layer just closed, reading repeated calls from its own record. The challenger halts if $Z_j$ meets a closed or logged point, if two points of a layer are equal, or if no nonce passes. After a halt, read the later $Z_j$ as empty.

Fix the masks and the list $\mathrm{tr}$ of answers, and use the notation of Section 2 of the page on atomic runs. The projectors $P_j$, $\Phi_j$ and $Q_j$ and the swap of layer $j$ act only on the registers of the cells in $Z_j$. These cells have the key of class $j$, and the keys are distinct, so different layers act on different tensor factors and commute. The mass enters that proof once. By commutation, and since $`\Phi_{<j}P_{<j}\Phi_{<j}=\Pr_{\mathrm{fresh}}[\mathrm{tr}_{<j}]\,\Phi_{<j}`$,

```math
\Vert P_{<j}\Phi_{<j}Q_ju\Vert^2=\Pr_{\mathrm{fresh}}[\mathrm{tr}_{<j}]\,\Vert\Phi_{<j}Q_ju\Vert^2\le\Pr_{\mathrm{fresh}}[\mathrm{tr}_{<j}]\,\langle u,Q_ju\rangle.
```

The admissible vector $u$ of that proof does not depend on the masks. So summing over $`\mathrm{tr}_{<j}`$ and averaging over the masks gives $\langle u,\mathbb E[Q_j]u\rangle$, and $\mathbb E[Q_j]$ is diagonal in $\mathrm{Db}$ with entries $`\Pr[Z_j\text{ meets }\mathrm{dom}\,\mathrm{Db}]\le Tp_j`$. The lower layers have been averaged out.

(b) Until a halt, the cells of a run are distinct. So its answers are distributed as a table $\mathcal T$ of independent uniform values, indexed by position and try, and independent of the masks. Give $\mathcal T$ unlimited tries and drop the halts, which can only enlarge $Z_j$. A cell $x$ of step $j$ lies in $Z_j$ only if its first field $v$ is the state $`y_{j-1}`$ and its message is the run's.

The tests by which the signer skips a nonce include the base theorem's rule A3. Of the messages they read only two values, $\bar a$ and $\bar b$. These are the message of one step $j_0$, and no test reads them before that step. So $`y_{j-1}`$ is a function of $\mathcal T$ if $j\le j_0$, and of $(\mathcal T,\bar a,\bar b)$ if $j>j_0$.

By Lemma Z, all messages except $`A^{*}`$ and one value, $\mathsf e_0$, are jointly uniform for every $\mathcal T$. By rule SR2, the call holds two words of such a message. So these words are uniform given $\mathcal T$, and given $(\mathcal T,\bar a,\bar b)$ if $j>j_0$, and $`\Pr[x\in Z_j]\le 2^{-128}\Pr[y_{j-1}=v]`$.

The pair $(\bar a,\bar b)$ is independent of $\mathcal T$. Fix it, and the answers of the steps below $j-1$. The tries of step $j-1$ are independent and uniform, so the first that passes is uniform on the passing set. That set holds at least half of the states with $g\le 12$ zero bits, so the state has mass at most $2^{13}p$. At steps 1 to 3, which have one try, it has mass $p$. Hence $p_j\le 2^{13-256-128}$.

The 36 steps contribute $`(36\cdot 2^{-185.5})^2<2^{-360.6}`$ and $`36\cdot 2^{-371}<2^{-365.8}`$. The other classes add less than $2^{-248}$ to $\sum_j\sqrt{p_j}$, and less than $2^{-490}$ to the second sum. ∎

The lemma gives the term in $P$. Overlaps between runs cost $N_r^2\sigma_0$, and meeting a logged point costs $T_cN_r\sigma_0$. Overlaps and halts inside a layer cost $m_jp_j$, which is $2^{-492}$ at nodes and $2^{-1013}$ at leaves, and fits in the slack of $\sigma_0$. Squeezes are never programmed, and a replay is the same run.

For the term in the attacker's queries, condition on every $\mathrm{ask}$ and all answers. A point that is closed and not released is the whole input of an unopened leaf. By Lemma Z at one more column, its symbols in rows 0 to 15 are uniform given the view. There are at most $N_r$ such points for each index, which gives $e_z$.

**Removing the witness.** The output and the released points are now functions of $(\mathrm{kd},\mathrm{msg})$, the answers and the view of Lemma Z, so $\mathcal B$ can sign without $\mathrm{ask}$. At a corruption it opens $\mathrm{ask}$, and samples each run's masks uniformly among those that fit the view. It fills the stream with these masks, the tags already handed out, and further bits from a presampled bank, and it routes the unopened leaves to their answers. This is exactly the distribution of the ideal run, so it adds no term.

#### Proof of Theorem A-STD: extracting from the forgery

A forgery may reuse honest subtrees, which are not in the database, so the walk must be able to read them from elsewhere. Let $w^{+}$ consist of the keys $\mathrm{ask}$, the masks and the answers of all names. It fixes the tries and each name's set $J$ of opened columns. It also fixes the points of every tree, since $\mathrm{msg}$ enters only at $s$. Let $`\mathrm{Hon}_j`$ be the set of honest digests of class $j$, counting only accepted tries, so that it has at most $m_jN_1$ elements.

Two names may have the same digest at one position. A *selection* $\sigma$ picks one name $\sigma(b,v)$ for each tree position $b$ and each value $v$ taken there. By Lemma C, the expected number of selections is at most $e^{\mu}$, so we can afford a union bound over them.

Now change the walk. A tree slot at position $b$ whose value $v$ lies outside $`\mathrm{Hon}_j`$ names an entry of $\mathrm{Db}$, as before. Otherwise it names nothing, and the walk reads it by the first rule that applies.

1. If a point of position $b$ has the digest $v$, read from $\sigma(b,v)$.
2. In a class of nodes, if exactly one point of the class has the digest $v$, read from it.
3. Read zero.

The slots of an honest point hold honest digests in turn. A leaf reads as zero if its name has the $\mathrm{kd}$ of the prefix and its index is outside $J$, since the inverter cannot know those columns. Whether a slot names an entry depends only on the input, so Lemma F\* gives $`\Pr[\mathrm{Bad}^{\sigma}]\le\mathrm{ks}^{*}`$ for every $w^{+}$.

Two more events can spoil the reading. The event B3 is that a call of the challenger, answered by the public oracle $H$, has its digest in $`\mathrm{Hon}_j`$. This is a search for targets drawn in advance, which K2 bounds at density $h_n$. The event Bad2 is that a point and a proper node ancestor of it, under the same name, each share their digest with another point of their class.

**Lemma S (misplaced points).** Bad2 has probability at most $`B'(SN_1^2p)(1488\,N_1p)`$. Outside B3 and Bad2, a released point that $V$ calls at position $b$ either belongs to position $b$, or is the only point of its class with its digest.

*Proof.* The first claim is a union bound, since the classes are independent and there are 1,488 positions of nodes. For the second, let the point $(n,b')$ of name $n$ be called at a position $b\ne b'$. It is not a step, and it is not a leaf, because $V$ wires in the index. The call that $V$ makes for the child on side $c$ has the digest of $(n,b'c)$, which is honest. So outside B3 that call is closed, and since pass z has not halted, it is released.

If that call is $(n,b'c)$ itself, it is again misplaced, and we descend. Otherwise it is another point with the same digest. The descent cannot end at a misplaced leaf, so it reaches such a pair. Outside Bad2, the ancestor $(n,b')$ is then alone with its digest. ∎

By K4e, at a cost of $2T_cp$, we may assume that $\mathrm{Db}$ holds the challenger's calls and their answers. Suppose that Forge occurs, and none of B3, Bad2 and the events $\mathrm{Bad}^{\sigma}$. The call $s$ holds the unsigned pair $(\mathrm{kd},\mathrm{msg})$ in clear, so it is not a released point. Neither is any later step, since the first such step would have an honest state that came from $H$, which is B3.

A call in the tree is either answered by $H$ or released. In the first case its parent is not released, and barring $\mathrm{CL}$ the walk finds this entry and no other. In the second case, Lemma S shows that rule 2 applies, or rule 1 with $\sigma$ chosen to pick this point. These choices do not conflict, because the opened columns lie in disjoint subtrees and $V$ visits each position once. No released leaf is set to zero. So the walk reads what $V$ read, and Fact 0 of the one-layer bounds and RBR give a preimage of $\mathrm{kd}$.

Elsewhere, let $\sigma$ prefer names that were used. The inverter walks on used names only, and opens the other users' keys that it meets. Its walk names at most $m_j$ values of a class, and these are independent of the unused digests, which the ideal run never reads. So it differs from the walk above with probability at most $SN_1p$, which takes the place of the term $3T_bNp$ of B.10. Its router is that of the base theorem, working on a key, an input and a block number, and we estimate its time factor at $`1+(9\times 8{,}300+366)/2^{13}<11`$. ∎

#### Bits

We take $U_s=2^{30}$ seeds and $U=2^{31}$ users, since a seed has one path for each account that it holds or shares (A.6). We allow $B'=2^{10}$ parameter sets, and take $T_c=2^{52}$, $R$ as in B.10, and OW at its generic value. [A script](../../code/systems/sealed-cell-design/signature_bits.py) evaluates the bound, and the figures of this section that link to no other. The last column is the work-independent term for *one verification*, which means $T_c=330$. That excludes a second check of bytes that are not honest, and any run of a key that is corrupted or past its limit.

| Case | Classical | Quantum | $D=2^{40}$ | $D=2^{62}$ | Work-independent term |
| --- | --- | --- | --- | --- | --- |
| $q=2^{64}$, so $2^{95}$ runs; $\omega=32$ | 125.9 | 65.4 | 90.9 | 68.9 | About $2^{-112}$ |
| $2^{66}$ runs in all; $\omega=32$ | 125.9 | 65.4 | 90.9 | 68.9 | $2^{-122.6}$ |
| $q=2^{64}$; $\omega=2$ | 127.9 | 65.4 | 90.9 | 68.9 | About $2^{-112}$ |
| $q=2^{84}$; $\omega=2$ | 127.8 | 64.0 | 88.1 | 66.1 | About $2^{-92}$ |

The quantum columns take $\omega=32$ throughout. In the first row the limiting quantum term is $2DT\varepsilon$, the search for a bad challenge, which we would have with no signers at all. That is why the device can do without a count. At $2^{95}$ runs, no added term in the square of the number of signatures exceeds $2^{-175}$.

The factor $e^{\mu}$ sets the range of the bound. The exponent [is](../../code/systems/sealed-cell-design/bound_ranges.py) $2^{-45.4}$ in the first three rows, where $N_1=Uq=2^{95}$ (the second row limits the runs, but keeps $q=2^{64}$ names for each key), and $2^{-5.4}$ in the last, where $N_1=2^{115}$. It exceeds 1 at $N_1=2^{118}$, and the bound is vacuous at $2^{121}$. Our $U$ allows two paths for a seed on average. With all 64 single accounts of every seed in use, $U=2^{36}$. The first row, now at $2^{100}$ runs, keeps its bits and its last entry rises to $2^{-102}$. The last row falls to 97.9 classical and 48.4 quantum bits.

Each further classical call is another try at a bad challenge, so the work-independent term grows with $T_c$. It is $2^{-79}$ at $T_c=2^{52}$, and $2^{-63}$ at $T_c=2^{68}$, the honest work of a chain of $2^{40}$ cells.

Theorem T2 uses the bound for such a chain, at $2^{66}$ runs in all, rather than $2^{64}$ for every key. With the heuristic, spend authority then has 125.0 classical bits if the signature's term is taken at $\omega=2$, and 124.8 at $\omega=32$. It has 62.0 quantum bits at any depth and at $D=2^{62}$, and 84.0 at $D=2^{40}$. Its work-independent term is $2^{-54.5}$.

#### What the work-independent term rests on

**The level of one-wayness.** Even if the attacker does nothing, the inverter must simulate the signers, and OW charges for that work. We estimate $2^{17}$ units of work per run, which makes $2^{112}$ for $2^{95}$ runs, and on $2^{31}$ keys the generic value is $2^{-224}$ per unit. Their product is the $2^{-112}$ of the table. The estimate assumes fast encoding: at a corruption the inverter encodes each run's 25 rows of 43 coefficients at 1,536 points. That takes $2^{16.8}$ field products by FFTs on 64 points, and $2^{20.7}$ without.

Since $f$ is concrete, the generic value is an assumption, and it is well above the 128 bits that BLAKE3 claims. If we assume only a success probability of $2^{-c}$ per unit, the term is $2^{112-c}$, or $2^{-16}$ at $c=128$. At $2^{66}$ runs the inverter has $2^{84.6}$ units, and the term at $c=128$ is $2^{-43}$. The counts of bits move too, since the inverter takes time $11T$ and depth $7D+1$. With $2^{-128}$ in place of $2U/2^{256}$ in Lemma O(ii), the first row of the table [has](../../code/systems/sealed-cell-design/bound_ranges.py) 124.3 classical and 59.8 quantum bits, the last row is vacuous, and spend authority has 123.9 and 59.8. At $c=144$ no count of bits moves, in the table or for spend authority. A 128-bit PRF would give $f$ only 96–97 bits at these numbers of keys (Section 4 of [the port to BLAKE3's standard modes](cell-standard-blake3-mode.md)), and at that level the bound is vacuous at $2^{95}$ runs.

**Inner chaining values.** The model treats each input as a whole, but the real hash works through it in 64-byte blocks, and the middle blocks carry no key or position. A run has 4,682 chaining values between blocks, of which a signature shows 146. By the birthday bound for any 256-bit value, two of them agree somewhere with probability $2^{-42.6}$ at $2^{95}$ runs, or $2^{-52.6}$ among the visible ones. At $2^{66}$ runs the first figure is $2^{-100.6}$. So the birthday term that left the model's bound now sits in the loss of the heuristic's step, together with shared prefixes, and our figures take that loss as zero. We have no bound at the level of compressions, because circuits run the same middle blocks.

What would such a pair do? The likeliest case that touches the extractor is a pair at the same block of two opened leaves. It gives a leaf that opens in two ways at *every* index, since the index comes in the last block, and so Lemma C's count of selections no longer applies. The expected number of such pairs is $\lambda=3(24N_r)^2p/2$, or $2^{-56.2}$ at $2^{95}$ runs. The next subsection shows that only the degree test pays for one.

Putting the index first would divide $\lambda$ by 1,536, to $2^{-66.8}$. It would also confine the pair to one position, where it costs a factor of 2 inside $e^{\mu}$. This takes no further hash call, and the step to the real hash would remain a heuristic.

#### Leaves with several openings

We give the attacker such pairs outright. In model **M1′**, an equivalence on the prefixes of one, two or three blocks of a leaf's input is fixed before the oracle and the masks are drawn, and is public. Two leaf inputs are equivalent if one turns into the other by exchanging equivalent prefixes. Equivalent inputs share one oracle cell, and all else is as in M1. They also share their last block, and so their index. Let $\nu\le 2^{20}$ bound the number of inputs in a cell.

A digest now commits to up to $\nu$ columns, and the prover chooses which to open after it has seen all the challenges. But the answer $R$ to the degree test already makes that choice. We use the notation of Sections B and C of [the signature's protocol page](../signing/one-call-device-signatures.md): a column holds the entries of 18 rows $\phi_n$ and of three masking rows $D_e$, the rows have $k'=t+19$ coefficients, and step 1 has three equations at each point. Let $\varepsilon_\gamma$ be the error of the degree test, $2^{-154.6}$ at $t=24$.

**Lemma V (several candidates).** Let each index have a nonempty set of at most $\nu$ candidate columns, fixed before $\gamma$, and let the prover open any candidate. No column is erased and no stratum is free. Then RBR holds with the error $(\nu^{k'+1}+1)\,\varepsilon_\gamma$ for $\gamma$, with $3\nu/2^{192}$ in place of $3/2^{192}$ in the last round, and with all other errors unchanged.

*Proof.* Put $\delta=(6/2^{192})^2(18/2^{64})$, so that $`\varepsilon_\gamma=\binom{N}{k'+1}\delta`$ for $N$ indices. Call $\gamma$ bad in two cases. In the first, there are $k'+1$ indices and a candidate at each, such that their parity check does not vanish on some $\phi_n$, and yet the three equations of step 1 hold after the parity check is applied. The proof of Lemma 3 on that page gives $\delta$ for each choice, and there are $`\binom{N}{k'+1}\nu^{k'+1}`$ choices. In the second case, two candidates at one index give the same three combinations. If they agreed on all the $\phi_n$, they would then agree on the $D_e$ too. So their difference is nonzero on some $\phi_n$, and each $\gamma_e$ is a root of a fixed nonconstant polynomial of degree at most 6, 6 or 18. That has probability $\delta$ for each of at most $N\nu^2/2$ pairs, and $`N\nu^2/2\le\binom{N}{k'+1}`$.

Let $\gamma$ not be bad, and take any $R$. At each index at most one candidate meets the three equations. Let $\Sigma$ be the set of indices that have one, and take it as the column there. These columns are fixed by the prefix up to $R$, and on $\Sigma$ the rows $\phi_n$ have degree below $k'$. From here the proof of Lemma 4 on that page reads only the rows interpolated on $\Sigma$, up to the column check. There, let $\Sigma'$ be the set of indices at which some candidate meets all four column equations. That candidate is the one chosen, so $\Sigma'$ has at most $k'-1$ points whenever it did before. At the first opened index outside $\Sigma'$, each candidate passes check (V3) for at most 3 values of that check's challenge. ∎

**Theorem A-STD′ (given pairs).** In model M1′, Theorem A-STD holds with $\varepsilon$ replaced by $`\varepsilon_\nu=\max(\varepsilon,(\nu^{k'+1}+1)\varepsilon_\gamma)`$ and $e_z$ by $\nu e_z$, for an inverter that makes three more lookups for each query.

*Proof.* Read the proof of Theorem A-STD with a leaf's cell in place of its input. The inverter brings a leaf input to a canonical member of its class by one lookup for each length of prefix. Passes 1 and c do not touch the leaves. In pass z, a leaf's input lies in a given cell with probability at most $\nu\,2^{-1024}$, which the slack in $P$ and $\sigma_0$ absorbs, and a guess at an unopened leaf costs $\nu e_z$. Lemmas F\* and S and the selections use of a leaf only its class, its digest and its index, which belong to the cell. Where the walk read one column from a leaf, it now reads all the columns of the cell as candidates, and where it read zero it still does. The column that $V$ opened is among the candidates. So Lemma V gives the bad sets, whose density the term $3\nu/2^{192}$ raises by less than a factor $1+2^{-50}$, and Lemma Q applies to them as before. ∎

With one pair, $\nu=2$ and $\varepsilon_\nu=2^{-110.6}$, and the first row of the table falls to 110.6 classical and 54.8 quantum bits. It remains to weigh this by the chance of the pair. To concede every pair would add $\lambda$ to the bound, which moves no count of bits but swamps the work-independent term. The theorem avoids that. Treat the chaining values of the $n=24N_r$ opened leaves as independent and uniform. If at most $i_j$ of them are equal at block $j$, then $\nu\le i_1i_2i_3$. Three equal values have probability at most $n^3p^2/2$, or $2^{-214}$ at $2^{95}$ runs, and we concede that case. Otherwise $\nu$ exceeds 1, 2 or 4 only if there are pairs at one, two or three blocks, with probability at most $\lambda$, $\lambda^2/3$ and $(\lambda/3)^3$. These are $2^{-56}$, $2^{-114}$ and $2^{-173}$. We weight the bounds for $\nu=2$, 4 and 8 by them, with each bound capped at 1. All the bits of the table stay as they are, and of the work-independent terms only the last moves, to $2^{-66.7}$.

The theorem fixes the equivalence in advance, whereas the real pairs arise among honest leaves. Its extraction half holds for every $w^{+}$, and so also for an equivalence that depends on $w^{+}$. Passing from the real hash to M1′ is still the heuristic's step, and pairs inside step 0 or the steps of the transcript stay in its loss.

#### Set ids

The theorem bounds only forgeries that $V$ accepts under a conforming set. If the registry also held a signature check that did not conform, a key could be forged under that check, or could leak by signing for it.

A.1 asks that a replacement check take an unused set id, and that the id enter every hash key of the signature. So the id cannot be a function of $t$ alone. It must also change whenever the grinding, the network or the field $\mathrm{gen}$ of the key tag does (Appendix G of [the standard-parts design](standard-parts-design.md)).

### B.13 The proof system's soundness formula

Theorem T2 assumes RBR, that no round of the proof system lets a cheating prover escape with probability above $\varepsilon=2^{-132}$. This section says where that figure comes from. It traces each round to its source, prices the last level, and describes tests of the verifier and of the circuits' building blocks.

The figure needs a theorem of our own. A proof ends with a Reed–Solomon test, and each query of that test is worth more if a false claim can pass at fewer points. In the seal, the last code has $n=131{,}072$ points and dimension $k=448$. The Johnson bound, $\sqrt{nk}$, would allow about 7,700 points, for 4.1 bits per query. Our prover first sends one polynomial, a combination of the committed rows with multipliers made from random seeds, and this answer *pins* it to a single candidate. The [seeded-pin theorem](../short-proofs/seeded-polynomial-pin.md), Theorem 1 on that page, then brings the threshold down to 781 points, for 7.4 bits per query. With 16 queries and 14 bits of grinding, the round of queries has 132 bits instead of about 80.

The table of rounds below gives the formula, with the source of each term. It omits a few terms, each smaller than one that it keeps and none above $2^{-162}$. [The prover](../../code/shared/cell-prototype/prover/src/circuit.rs) evaluates the leading terms in `Shape::bits`.

#### Notation and shapes

Here $K$ is the field of $2^{64}$ elements, and $F$ is its cubic extension, of size $q=2^{192}$. A proof commits to Reed–Solomon codewords at levels 0 to $J$. A level has length $n$, degree bound $D$, agreement threshold $A$, list size $L$ and multiplicity parameter $M$, and it takes $t$ queries and $g$ grinding bits. We write $L_0$ for the list size at level 0, and $`\rho_{-}=D/n`$. A shape has $2^{n_b}$ blocks and $L_n$ multiplication lanes.

The last level, which we call the *seeded level*, has $w$ rows over $K$, of dimension $k$. The verifier sends $\rho$ seeds $(y_j,a_j)\in K^2$, and we put $r=\rho-1$. The prover answers with one polynomial $g_1$ of $k+r$ words, and folds by a factor $\mu$ to a polynomial $h$. It then gets a point $\zeta$ and sends a polynomial $g_2$ of $k_2=k+3\mu-1$ words, which a linear map $\Lambda$ tests. The formula is valid only if $A\ge k+3\rho-2$, which the prover tests in `Shape::check`.

We evaluate the formula on the registry's eight shapes, with the names and strings of A.3, and write `P_S` and `P_L` for those of P at $d=15$ and $d=24$.

#### Limits

**The last level rests on the seeded-pin theorem.** All eight shapes end in the seeded level, with [a threshold](../../code/systems/sealed-cell-design/seeded_level.py) between 0.09 and 0.29 of the Johnson bound. The published theorems that we cite do not reach that range (Section I of the theorem's page has the related work).

Published bounds give a weaker guarantee for the same protocol. For `P_S` and S, unique decoding [gives](../../code/short-proofs/reed-solomon-polynomial-multipliers/published_bounds.out) 29 to 34 bits in the weakest round, and a count at the Johnson bound gives 39 to 42, by Section 8 of [the polynomial-multiplier test](../short-proofs/reed-solomon-polynomial-multipliers.md). In the registry's shapes, the last round of queries alone would have 78.6–81.7 bits at the Johnson bound. These figures are classical.

The theorem's exact form matters. In bits, the error of the seeds' round is the difference of two numbers between 1,400 and 6,000. The weaker form of the bound, in Section B of its page, gives at most 97 bits and is vacuous for some shapes. We outline the theorem's proof below. Lean checks it for the monomial basis (`SeededPinCounts.pin_sharp` and `pin_unique`), and Appendix G of [the standard-parts design](standard-parts-design.md) carries it to the prototype's basis on paper.

The seeds take 52–186 words. We read them from the output stream of one hash call, with no grinding, and treat them as independent. That holds in the oracle model. For the real hash it is part of reading 1 (B.5).

**The verifier is a composite.** The figure of $2^{-132}$ is for [the hiding interactive oracle proof](../zero-knowledge/hiding-binary-iop.md) with the changes that A.1 names. That page alone describes a different verifier, with 14 rounds of linear checks, tweaked ternary trees and no seeded level. Of the changes in [the pinned last level](../recursion/pinned-folding-level.md), we take D1, D3 and D5. A leaf masks a whole column, where D2 masks a digest, and a root is one hash input, where D4 has a chain.

Appendix G of the standard-parts design states the rounds, keys, trees and eight shapes in one place, and its Appendix H makes the protocol non-interactive, with a bound for one layer. That text fixes pads, end points, key bytes and lengths, but it leaves each circuit's matrices and the remaining encodings as branch constants (A.11). No Lean proof covers these shapes end to end.

**132 bits is the weakest single round.** It consists of 113–120 bits from queries and 12–19 from grinding. The errors of all the rounds of a proof sum to 130.9–131.8 bits. Once hash collisions are counted, the bound for even one layer of proofs has 127.6 classical and 64.7 quantum bits (B.5). So with 32-byte digests these bounds stop short of 128.

**Regions are not covered.** The formula has no term for the rounds of a region, the [bit lanes](../signing/hidden-stock-signatures.md) and [product lanes](../signing/product-lane-signature-proof.md) that check an ML-DSA signature. Those rounds have degrees 5 and 8 and reuse a challenge, and Appendix G of the standard-parts design treats them. None of the 17 circuits has a region, and the circuit digest fixes this.

#### Rounds

The table gives the error of each kind of round. Theorem I in Appendix G of [the standard-parts design](standard-parts-design.md) proves all but the last row, and names the challenges. The bits are the least over the registry's eight shapes, as [a script](../../code/systems/sealed-cell-design/round_errors.py) computes them. The queries set the figure of 132, and every other round has room to spare.

Lemmas 1 to 4 are those of [the hiding proof system](../zero-knowledge/hiding-binary-iop.md). By Lemma 1, the list at an unseeded level has at most $L=n(A-D)/(A^2-nD)$ members.

| Round | Error | Rests on | Bits |
| --- | --- | --- | --- |
| Weighting the constraints | $`L_0(L_n+2)\,2^{n_b+2}/q`$ | Counting roots | 162.42 |
| Skip round; other sumcheck rounds; $\lambda_1$; $\lambda_2$; $\alpha$ | 126; 2; 2; 1; $3L_n+5$, each times $L_0/q$ | Counting roots | 171.97 |
| Wide shapes: first round; $\gamma$, $z$, cubic rounds, $\alpha$ | $L_0(2^{n_b-5}/2^{64})^3$; 7, 765, 3, $3L_n+6$, each times $L_0/q$ | Theorem W of [the wide aggregation level](../short-proofs/wide-aggregation-level.md) | 147.01 |
| Ring switch | $2^{31}L_0/q$ | Lemma 4, with change D3 | 147.95 |
| Folding a codeword, and $\lambda_3$ | $`\big(\frac83n(M+\frac12)^3/\rho_-+2L\big)/q`$ | Correlated agreement, and Lemma 2 | 135.16 |
| Out-of-domain point, in $m$ variables (shape W only) | $`\binom L2\,2^m/q`$ | Counting roots | 153.46 |
| Queries and code switch | $2^{-g}((A-1)/n)^t$ | Lemma 3 | 132.26 |
| Batching the queries | $(t+1)L/q$ | Counting roots | 173.59 |
| Last level: seeds | $(w/2^{64})^{\rho}\binom{n}{k+2r+1}\big/\binom{A-\rho}{k+r}$ | The seeded-pin theorem | 134.82 |
| Last level: $\zeta$; sumcheck rounds | $(r+k/\mu)/q$; $2/q$ | Theorem A of [the pinned last level](../recursion/pinned-folding-level.md) | 184.97 |
| Last level: queries | $2^{-g}((\max(A,k_2+r)-1)/n)^t$ | The same | 132.12 |
| Batching a step's claims (A.1) | At most $160/q$ | Lemma F0 of B.11 | 184.68 |

The one bound that we take from the literature is on *mutual correlated agreement*, a notion from WHIR (below): for all but a few challenges, where a folded word agrees with a codeword on many points, so do its parts. [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056) prove this bound, up to the Johnson radius, for any field and points with $1\le D\le n-2$ (their Theorem 5.12, which has the list size too). We give [a short proof](../short-proofs/johnson-correlated-agreement.md) of it on another page, which also credits the earlier bounds. Lemma 2 extends it to interleaved codes, a step that [Jo](https://eprint.iacr.org/2026/891) also studies.

Most of the other rounds are our own forms of known techniques. The *skip round* replaces six sumcheck rounds by one polynomial of higher degree, much as [Gruen](https://eprint.iacr.org/2024/108) does. The *ring switch* turns a claim about bits into one about the field elements that pack them, as does that of [Diamond and Posen](https://eprint.iacr.org/2024/504). The *code switch* turns the answers to one level's queries into claims about the next, much as in Ligerito, by [Novakovic and Angeris](https://eprint.iacr.org/2025/1187). The out-of-domain point goes back to DEEP-FRI, by [Ben-Sasson, Goldberg, Kopparty and Saraf](https://eprint.iacr.org/2019/336), and our use of it follows [STIR](https://eprint.iacr.org/2024/390) and WHIR, by [Arnon, Chiesa, Fenzi and Yogev](https://eprint.iacr.org/2024/1586).

The extractor starts at the last level, where it solves for a denominator and numerators, and then interpolates backward. Appendix H of the standard-parts design compiles the protocol into a non-interactive proof in an oracle model, for one level of recursion only, and Appendix A of [the port to BLAKE3's standard modes](cell-standard-blake3-mode.md) carries the bound through the cell design's tower. The grinding factor $2^{-g}$ holds in the oracle model because the zero bits, the indices and the batching challenge all come from one hash output, taken after the nonce.

#### Why the seeded pin holds

The verifier expands the seeds into a polynomial multiplier of degree at most $r$ for each row, and the prover claims that $g_1$ is the resulting combination of the rows. Let $S$ be the set of points where that is true. The theorem says that, unless the seeds are bad, either $`\vert S\vert<A`$ or the rows are fractions on $S$, with one common denominator of degree at most $r$ and numerators of degree below $k+r$.

*Proof sketch.* Call a set of points *rigid* if some linear combination of the rows, over an extension field, is not such a fraction on it. For a fixed rigid set of $k+2r+1$ points, the seeds allow some $g_1$ to pass at all of them with probability at most $(w/2^{64})^\rho$. There are at most $\binom n{k+2r+1}$ such sets. Now suppose that $\vert S\vert\ge A$ and the rows have no common denominator on $S$. Since $A\ge k+3r$, the set $S$ is rigid, and so it contains at least $\binom{A-\rho}{k+r}$ rigid sets of $k+2r+1$ points (Lemmas 2 and 4 of [the seeded pin](../short-proofs/seeded-polynomial-pin.md)). All of these pass at once, and Markov's inequality gives the seed term. Our multipliers use another basis, whose $j$-th polynomial also has degree $j$. The first $\rho$ of them span the same space as the monomials, which is all that the bound for a fixed set uses (Lemma 3 there). ∎

Given a common denominator, the true value of $g_2$ is a fraction too. Its difference from a false $g_2$ has a nonzero numerator of degree at most $k_2+r-1$, which gives the last level's query term. And $g_1$ is sent before the queries of level $J-1$, so the list at level $J$ has size 1. [The polynomial-multiplier test](../short-proofs/reed-solomon-polynomial-multipliers.md) has the argument in a more general form, and its Section 6 asks how tight it is.

#### Bits

How much depends on which bounds we use? The first two columns of figures follow the formula. The next three take only the unseeded levels, under three published bounds. The older Johnson bound is that of [Ben-Sasson et al.](https://eprint.iacr.org/2025/2055), as [Arnon, Boneh and Fenzi](https://eprint.iacr.org/2026/680) state it in their Theorem 4.12, and has $M^5$ in place of $M^3$. Unique decoding follows Corollary 4.11 of WHIR. The script takes the best $M\le 1{,}024$.

| Shape of | Weakest round | Seeds | Unseeded: as above | Unseeded: older bound | Unseeded: unique decoding | Last queries, at the Johnson radius |
| --- | --- | --- | --- | --- | --- | --- |
| P at $d=15$ (`P_S`) | 132.49 | 134.82 | 132.49 | 132.24 | 53 | 81.3 |
| P at $d=24$ (`P_L`) | 132.25 | 139.05 | 132.52 | 132.27 | 53 | 78.6 |
| Au0, Au, Arr | 132.78 | 144.24 | 132.99 | 132.71 | 61 | 81.7 |
| J | 132.20 | 146.83 | 132.26 | 132.07 | 78 | 81.4 |
| Wide steps (W) | 132.23 | 176.35 | 132.68 | 132.26 | 81 | 78.7 |
| Wide steps (D) | 132.12 | 151.73 | 132.50 | 132.27 | 71 | 80.2 |
| `rel`, `top` | 132.18 | 174.78 | 132.73 | 132.43 | 59 | 80.7 |
| The seal (S) | 132.28 | 169.33 | 132.50 | 132.20 | 53 | 79.6 |

So either Johnson bound keeps the unseeded levels of the registry at 132 bits, and it is only the last level that needs our theorem.

#### Shapes without the seeded pin

One can do without our theorem by making the last level an ordinary one. That level then takes more queries, so each proof grows, and so does each circuit that verifies one. The table follows this growth through the tower, still at 132 bits. [A script](../../code/systems/sealed-cell-design/seeded_level.py) lists the shapes, computes their sizes and hash calls, and tests that each has room for its grown circuits. The sizes leave out an object's id, rank and accumulator.

| Shape of | Bytes | Without the pin | Verifier's hash calls | Without the pin |
| --- | --- | --- | --- | --- |
| P at $d=15$ | 42,880 | 49,168 | 1,093 | 1,248 |
| Au0, Au, Arr | 70,408 | 83,872 | 1,602 | 1,891 |
| J | 86,352 | 98,328 | 1,988 | 2,205 |
| Wide steps (W) | 353,464 | 382,616 | 7,589 | 8,054 |
| Wide steps (D) | 129,256 | 155,040 | 2,688 | 3,185 |
| `rel`, `top` | 69,416 | 86,568 | 1,586 | 1,924 |
| The seal (S) | 58,672 | 72,824 | 1,414 | 1,706 |

A payment's two proofs grow by 17%, and the seal grows by 24%. For P, [proving takes](../../code/systems/sealed-cell-design/proof-system/times.out) 3% longer. The other six shapes without the pin are computed and not timed. The coding bounds of these shapes are all published ones, while the early rounds, the code switch and the compilation remain ours.

Unique decoding alone is out of reach for the hiding shapes. A query is then worth less than one bit, and these shapes grind at most 24 bits. So the first level would need at least 109 queries, where the masks cover 64.

#### Tests of the verifier

The formula is about a protocol. To see whether the prototype's verifier is that protocol, we wrote [a second one](../../code/shared/sealed-cells/reference/) from Appendix G of the standard-parts design and, for W and D, from [the wide aggregation level](../short-proofs/wide-aggregation-level.md). It has its own hash, field arithmetic and models of the blocks, sums every hint term by term, and decides accumulators by a sum of its own. It takes each circuit's wiring from the prover's set-up. We call the shapes other than W and D *narrow*.

[Both verifiers accept](../../code/systems/sealed-cell-design/proof-system/verifier.out) real proofs of the eight narrow circuits and of one circuit of each wide shape, and on junk proofs they reach the same state and hints. We changed each word of the eight narrow proofs and their statements in turn, 67,301 changes in all, and 623 words of the two wide ones. Both refused every change. That might be the work of Fiat–Shamir alone, so we also let a prover change one absorbed word and continue from the new challenges, at 1,262 places in P and 194 in Au. None of its proofs passed. With the closing equation left out of the second verifier, 1,152 of those for P pass. An Au over a forged child has a valid proof, and both implementations of Check refuse it at the accumulator. These tests leave out the fold inside a circuit.

The second verifier also serves the prototype's start-up tests, which add to those of A.1 a comparison on junk proofs and stored proofs with one word changed. A fault or a miscompilation can drop one of the verifier's tests and leave $\mathrm{reg}$ as it is, and then only invalid proofs show it. [The changed words find](../../code/systems/sealed-cell-design/proof-system/startup.out) a verifier that lacks its test of roots or of the closing equation. They miss one that lacks its test of the pin or of grinding. A proof built to fail that test alone finds it, but start-up does not try such proofs. The test of tables finds a table that was emptied in memory, for each of the 17 circuits. Without the start-up tests, Check accepts a forged object of any narrow circuit whose table is empty.

Two points concern the verifier's use. The in-circuit verifier leaves it to the calling circuit to keep a rank below $2^{16}$. A circuit that did not could reach the hash keys of another domain, so the bound is part of FC3 in B.11. And the verifier does not test that a grinding nonce is the least one. This costs no soundness, but nothing may rely on a proof's bytes being unique.

#### Tests of the arithmetization

We also tested whether the constraints say what they should, using the prototype's registries for $d=15$ and $d=24$. A *block* is the set of constraints for one hash call. The nine wide steps use the *wide block*, and the other circuits a narrow one.

The narrow block's 12,095 constraints [equal those of a separate model](../../code/systems/sealed-cell-design/proof-system/arithmetization.out). On 64 sampled inputs, propagating values through the model fixes every other bit and gives BLAKE3's output. For the wide block, Lemma W2 of [the wide aggregation level](../short-proofs/wide-aggregation-level.md) proves that the constraints compute a BLAKE3 compression. Lean checks a hand-written model of that block (`wide_sound` and `wide_high`, in C.12 of [the cell design](cell-design.md)), whose rows [equal the code's](../../code/systems/cell-design/circuit-checks/assignments.out) on random blocks.

In the same run, the eight narrow circuits accepted none of 4,085 false assignments with an error in the wiring between blocks, and none of 2,306 with an error in a committed bit. The cheating provers in these tests otherwise follow the honest strategy, so they test whether constraints are enforced, and not the error bound. The wide steps have only the attacks of Appendix I. B.9 says how much the constraint checker and Lean add. Three points need care.

- The gadgets do not test that a compression's selector or an adder's carry-in is a bit. A circuit that omits that test lets the prover rewrite the length, flags and IV of a hash call, and such a circuit accepted a false Merkle node in our run. A.1 makes the test a duty.
- The digest $\mathrm{reg}$ covers shapes and matrices, and not the constants in the verifier's code, so the registry's number `gen` (A.11) must change whenever those do.
- The gadgets that equate two lists of wires stop at the shorter list and do not assert equal lengths, so each call has to pass the full widths. The signature check ignores extra witness words and reads missing ones as zero, as the premises of B.12 allow.

The signature check does not enforce the relations that define seven of the signer's pads (46 to 51 and 54 in Section B of [one-call device signatures](../signing/one-call-device-signatures.md)). Soundness does not need them. Lemma 4 there and [the signature's round-by-round analysis](../signing/preimage-proof-signature.md) take the pads as arbitrary committed values, and a broken relation only shifts the claim's error by an offset that is fixed before the challenges.

## Appendix C. Privacy

What does an attacker learn from the bytes that honest wallets send? Some things must show, such as the number of cells or a nullifier that is broadcast twice, and more shows to anyone who holds a viewing key or makes a proof for the wallet. So the hard part is to say what should stay hidden.

We follow [the cell design's privacy theorem](../zero-knowledge/cell-privacy-theorem.md), which is what "as in the cell design" refers to below, and Appendix B of [the hash-node design](hash-node-design.md). The adversary submits pairs of commands, and must tell whether the left or the right ones were run. To decide whether a pair is fair, the challenger runs both sides *symbolically*, writing a serial number in place of each value that is derived under a key that the adversary lacks. It accepts the pair if the two outputs show the same pattern.

Take a one-cell payment between accounts whose keys are all hidden, and look only at its two nullifiers, its two note commitments and $\mathrm{rk}$. Paying Bob from a single account reads $(1,2,3,4,5)$. So does paying Carol ten times as much from a 2-of-3 account, so the design must hide the difference. Now suppose that the payment spent one note and a dummy, and expires. A retry with the same note reads, say, $(1,6,7,8,9)$, while a payment from another note would read $(6,7,8,9,10)$. The game refuses this pair, which is its way of saying that retries link.

C.2 to C.4 give the assumptions, the game and the theorem. C.5 then turns the patterns into a plain list of leaks, and C.6 has the proof.

Throughout, $p=2^{-256}$. From Appendix A we use the consensus rules C0 to C5, the scan levels B, S and D, the wallet rules W1 to W3 and the relay rules R1 to R7. The *device checks* are device rules A1 to A4 and, where we say so, the test of the fee share in A5. E1 to E17 are the conditions of C.10. The letter $t$ is the signing threshold, except in $t-h$, where it is the height at which a transaction is mined. The letter $k$ is the class of the pinned block or a note key, and $j$ is a rung or an action's index in its cell.

### C.1 Result

Theorem P says that the two sides are hard to tell apart, even for an adversary who acts as a co-payer or a prover and supplies the chain. Wallets may be restored, cloned and rolled back, transactions may be dropped and blocks reorganized, and randomness may be replayed. The adversary may also be shown keys, provided that it asks for each when the key is made. With L34, or with plain ML-KEM outside form S (A.6), it may query the oracles in superposition.

The bound has no term for forging a proof or a signature, unless we also want wallets to be unaffected by invalid data. It also does without four terms of the cell design's bound, which pay for a chain of PRFs that hides the policy, for dummy nullifiers, for a circular use of $\mathrm{pk}$ and $\mathrm{ow}$, and for a salt.

The theorem is about the specification, and it covers only bytes. When and whether a host releases a payment, raises a fee or waits is either chosen by the adversary or counted as a leak. And $c$, $h$, $j$, the success of each command and repeated nullifiers leak in full. So the theorem cannot say whether rules W1 to W3 choose them well. Lemma NI of C.6 and the numbered list of C.5 deal with that question.

### C.2 Model

The proof treats three kinds of component differently. Hashes outside the circuits are random oracles. Commitments and proofs hide statistically, whatever function BLAKE3 is, once their randomness is uniform. The keyed hashes and the KEM rest on computational assumptions.

#### Oracles

**M0.** The hashes $\mathrm{H2}$, $G$ and $\mathrm{B2}$, the header hash and the call $\mathrm{XK}$ are random oracles, and no circuit evaluates them. This covers $F$, and also the calls of SHAKE256 that make $\mathrm{Ex}$ and the commitment's linear map. BLAKE3 is a concrete function. We write $X_0$ for the output of $\mathrm{XK}$ on the seed, which gives the transparent keys. The ML-DSA option computes Keccak in a circuit, so M0 confines the theorem to the preimage-proof signature.

The adversary makes $T_1$ *online* queries, which are all those before the challenger's last step, even if they precede its first. It makes $T$ in all, at a *depth* of $D$ rounds. The challenger makes $l$ calls, those of its two symbolic runs (C.3) included. These numbers count only queries to the oracles. The advantages against BLAKE3 depend on running time instead.

Our main tool is Lemma K3 of [the oracle lemmas](../quantum-proofs/quantum-oracle-kit.md). It lets the challenger *close* oracle inputs that hold a hidden key, which means answering its own calls there with private random values, and later *release* them to the adversary. It may close a single *point*, or the *row* of all inputs with a given tag and key. The adversary notices only by guessing such an input, and the function $K$ of C.4 is the cost.

#### Commitments

**Lemma CH (commitments hide).** Let $f$ be any function from 1,024 bits to 256. Let $D_f$ be its output distribution on a uniform input, and $P_m$ the distribution of $f(m\oplus Ts,s)$ for a uniform mask $s$, where $T$ is now the linear map of A.1. On average over the words $\alpha$ that define the map,

```math
\mathbb{E}_\alpha\sum_m\chi^2(P_m,D_f)\le 2^{-256}.
```

This is Lemma C in Section 2 of [the port to BLAKE3's standard modes](cell-standard-blake3-mode.md), which proves it by pairwise independence. It holds against any amount of work.

Write $D_g$ for $D_f$ with $`f=\mathrm{KH}_g`$. The lemma says that a commitment looks like a draw from $D_g$, but not that such a draw is hard to guess. So let $\mu$ be the largest probability of any one value under $D_g$, for $g$ among cm, pk, ow, pol, rk, lk and nf. The value $\mu\approx p$ follows from 256-bit preimage resistance at every target. Collision resistance, read as the bound $T^2p$, gives only that $\mu$ is at most about $2^{-128}$.

Each of these keys has its own sum in Lemma CH, with mean at most $p$. Let $S$ be the largest. Then no value of a commitment to any message has probability above $\mu+\sqrt{\mu S}$. The proof uses the larger bound

```math
g'=8\big(\mu+\sqrt{\mu S}\big)+2^{-235}.
```

At $\mu=p$ and a typical $S$, this is about $2^{-235}$. It also limits how often a wrong key opens a note. For all but a $2^{-248}$ share of the oracles, for every possible output and every $\mathrm{pk}$ or $\mathrm{ow}$, at most a share $g'$ of the note keys $k$, or of the KEM seeds, passes Open. This is Lemma Gam in Section 4 of [the cell design's theorem](../zero-knowledge/cell-privacy-theorem.md), with $\mu+\sqrt{\mu S}$ in place of its bound $\mathrm{spr}$ on the probability of one value of $\mathrm{cm}$. The same count, applied to $\mathrm{Ex}$, shows for those oracles that at most a share $g'$ of the seeds of a mask takes a given message to a given commitment.

#### Keyed hashes, signatures and the KEM

$\mathrm{PRF}$ is the multi-key advantage against BLAKE3's keyed hash and its XOF. A prover expands a *proof seed* into its randomness by a cascade of hashes, whose PRF advantage is $`e_{\mathrm{coin}}`$ when each seed serves one statement and witness. Under a memo key $\mathrm{km}$, SIV has the 16-byte tag $F(\mathrm{km};\mathrm{ad},\mathrm{cm},\text{text})$ and the pad $F(\mathrm{km};\text{tag})$.

**S0.** The seed enters only $\mathrm{H2}$ and $\mathrm{XK}$, where $\mathrm{H2}(\mathrm{seed};\ldots)$ means $F(\mathrm{seed};\ldots)$, as in A.1. Honest signatures verify. A signature is a function of the spend key $\mathrm{ask}$, the set id, $\mathrm{msg}$ and the signing randomness

```math
\mathrm{sc}=F(\mathrm{ck};\mathrm{kd},\text{set id},\text{firmware},\mathrm{msg},\mathrm{B2}(\text{request}),\text{device's bits}),
```

and $\mathrm{ck}$ derives from the seed by $F$, as in A.1 (E12).

The request's digest adds no term to the bound, as step 1 of C.6 shows. Let $`P_{\mathrm{sig}}`$ be the probability that two spend keys share a key digest, that two signing runs give one signature, or that an upgrade word equals another or a key digest.

For the KEM we use the game in Section 1 of [the labeled KEM](../delivery/cell-labeled-kem.md), which is DK2′ of D.1. The adversary can have addresses issued (Issue), obtain a ciphertext with its note key (Chal), and have anything decrypted and checked by re-encryption (Dec). In the ideal world, a challenge is a filler with a uniform key, and only its owner accepts it. The addresses' *classes*, which say which of them share a key $\mathrm{ek}$, are uniform. On other inputs the ideal Dec runs a test for each issued address. It reads the address, the oracles, and either a key for the address's class or the list of queries to the KEM's oracle. Let $`e_{\mathrm{DK}}`$ be the advantage in this game, which includes the cost of decryption failures, and let $\mathrm{fil}$ be the largest probability that Dec accepts a filler.

Plain ML-KEM meets this game by Theorem A of D.1, and L34 and D87 by Theorem 1 and Appendix L of [the second page on our diversified KEM](../delivery/lwe-diversified-addresses.md). Padded ML-KEM meets it by Theorem 4 of D.2, whose bound includes $`n\,2^{-182.5}`$ for the padding. Evaluating Dec in form K or S, plain or padded, adds the bound of Lemma 2 there twice, and for form S that bound is classical. Plain ML-KEM and L34 also have [proofs against quantum attackers](../delivery/delivery-kem-quantum.md). For padded ML-KEM we have a sketch (D.2), and for D87 the question is open.

#### Proofs

**The simulation trapdoor.** We assume that a preimage $`s^{*}`$ for the trapdoor branch of A.1 exists, and we take $\mathrm{PRF}$ and $`e_{\mathrm{DK}}`$ against adversaries who hold it as advice. We also assume a public valid input for every hiding circuit and rank. For P it is two dummies, for Au the NULL child and a filler signature, and so on upward.

**(PWI) and (U).** [The page on unlinkable re-proofs](../zero-knowledge/unlinkable-reproofs.md) shows that a proof can hide its witness whatever the hash, if the underlying oracle proof has two properties. (PWI) says that it is perfectly witness indistinguishable when the challenges are *good*, that is, when they leave the masks effective. (U) says that each committed symbol is uniform and independent of the past. The last lemma of this section gives both for our hiding shapes.

The prover must also meet the conditions in Appendix A of that page. It draws a fresh Hankel key for each attempt, and its leaf hashes read no such key, message or challenge. It grinds for the least nonce, ends an attempt whose challenges are not good, and aborts on nothing but the attempt's public record.

**Fold completeness.** On true claims, the constraints of the padded fold are satisfied for all pads.

A step might still fail because its circuit rejects a child that Check accepted, and whoever made the child could recognize it by that. So a wallet first tests $\mathrm{Fit}(o)$: the object $o$ passes Check, and the parent's verifier, run outside the circuit, accepts it. The test reads only $o$ and the parent's id and rank (E1). With it we need not assume that the two verifiers agree on a stranger's object. For merging, and for Corollary (c) of C.7, that is so only if the tower's provers run the test too (E16).

Let $\mathrm{ab}$ bound the probability that an honest step fails, or that its output fails Fit for some parent whose slot takes it, when a hidden proof seed lies in it or below it. It also bounds the probability that a signing run with hidden randomness gives up. A step that is a public function of sent data needs no such bound, since anyone can tell whether it fails. Let $`P_{\mathrm{obj}}`$ be the probability that two hiding runs with distinct seeds give the same string.

The statistical cost of $q$ proofs is

```math
\varepsilon(q)=\sqrt{2qR(\delta'+N\delta)}.
```

Here $R=8$ is the number of attempts, and $N\delta$ is the cost of one attempt with $N$ leaves, from Theorem C.1 of [unlinkable re-proofs](../zero-knowledge/unlinkable-reproofs.md). The term $\delta'=2^{-256}$ is for the padded fold. For every hash and list of claims, its challenges are within that KL divergence of uniform, by Lemma F″(b) in Appendix B of [the hash-node design](hash-node-design.md).

**Lemma P0 (proofs can be simulated).** Assume (PWI), (U), the conditions on the prover and fold completeness. Let provers with true randomness release $q$ hiding objects, made from valid inputs whose children pass Fit. There are distributions $`D^{*}(\mathrm{id},\mathrm{rank},\mathrm{root})`$ such that these objects are within statistical distance $\varepsilon(q)/2$ of draws from them. This holds for every hash, even against an unbounded adversary who holds the children. Given $`s^{*}`$ and the public valid inputs, a simulator $\mathrm{Sim}(\mathrm{id},\mathrm{rank},\mathrm{root})$ comes within $\varepsilon(q)$ of the real objects.

*Proof.* We use the results of [unlinkable re-proofs](../zero-knowledge/unlinkable-reproofs.md). P has no child and no accumulator, so Theorem C.1 applies, as it does to Au0, whose accumulator is a constant. For Au, Arr, `rel` and `top`, use Theorem D.2 with the padded fold, Corollary D.3 to allow several circuits, and Proposition D.5(a) to allow ranks. Their completeness condition serves only to make the prover's input a witness, which follows here from Fit of the children and fold completeness. The simulator runs the prover on the public valid input, with $`s^{*}`$. That is a witness for any root, so its objects are also within $\varepsilon(q)/2$ of $`D^{*}`$. ∎

A wallet would also leak if some payments were too large for the circuits.

**Lemma Fit (every payment fits).** Given the device checks, with the test of the fee share, and the value ranges of the specification, no wallet step is refused on private data, apart from the failures that $\mathrm{ab}$ counts.

*Proof.* A party needs $s\le 15$ signatures, either $t$ for one account or one each for at most 4 accounts. They take an Au0, if $s\ge 2$, and $\max(1,s-4)\le 11$ steps of Au, so the last can have rank 12 or 21. A join of $\mathrm{np}\le 16$ parties takes at most 4 levels of J and Arr, which fit in ranks 13 to 20. The child's root has the fixed form $\mathrm{sn}(p,o)$ of A.3, the digest $R$ has 32 slots, and paths have a fixed depth. The running sum satisfies $`\vert u-2^{62}\vert<2^{58}`$ in any order of the actions. ∎

#### Time

**CLK.** Time is an argument of each command, so the adversary does not see how long anything takes. As specified, scanning, the device's reads and the KEM meet this idealization, but proving does not (item 12 of C.5, and C.8). [Tramèr, Boneh and Paterson](https://eprint.iacr.org/2020/220) measured such leaks in Zcash's software: response times identified payees, a flaw since patched, and proving time depended on the amount. We also assume that channels between honest parties are ideal, that there are no faults, and that there is one registry and one build of the software.

#### Hiding with eight rounds

It remains to establish (PWI) and (U). Theorem F.2 of [unlinkable re-proofs](../zero-knowledge/unlinkable-reproofs.md) proves them for a protocol whose linear check takes 14 sumcheck rounds: eight to pick a word, and six to pick a bit in it. Our proof system leaves out the last six (change D3 of [the pinned last level](../recursion/pinned-folding-level.md)). Those rounds only choose a vector $\epsilon$ of weights for the 64 bits, and the masks turn out to work for any $\epsilon$.

Until the end of C.2, the letters and the steps, numbered from 0, are those of Appendix F of [unlinkable re-proofs](../zero-knowledge/unlinkable-reproofs.md), and the numbered results are that page's too. We include its partial cube and its dot-product lane, but not the bit and product lanes of the ML-DSA option. Write an index of $M$ and $\bar z$ as $(y,i)$, where $`y\in\{0,1\}^8`$ is the word and $`i\in\{0,\ldots,63\}`$ is the bit. In the *8-round form*, three steps change.

- Step 5 stops after its eight rounds over $y$, with challenges $r'\in F^8$, and sets $`\epsilon_i=\sum_y\mathrm{eq}(r',y)\,M(y,i)`$. The values $u^{\mathrm{row}}$, $u^{\mathrm{pos}}$ and $\varsigma$ are as before.
- Step 6 sends $`\phi_3=\langle\epsilon,o\rangle+W[q^{*},p^{*}]`$, padded, with this $\epsilon$.
- The first equation of step 7 becomes $`\langle\epsilon,\varsigma'\rangle+\lambda_2(\phi_3+W[q^{*},p^{*}])=\Gamma`$.

Good challenges are defined as before, without the condition on $v_1$. There are now $100+2(\nu+n_l+k)$ pads.

**Lemma (8-round hiding).** Let the pads be distinct entries of $G$ on $I_p$, so that there are at most 159, and let the sealed oracle be opened once, at $t\le 64$ distinct points. Then, for all block matrices $\mathsf A,\mathsf B,\mathsf C$ and all lane forms off the zone, Lemma F.1 of [unlinkable re-proofs](../zero-knowledge/unlinkable-reproofs.md) holds for the 8-round form with $`\Omega'[p^{*}]=\lambda_2\,\mathrm{eq}(r'',q^{*})`$, and the 8-round form has (U) and (PWI).

*Proof.* First we check that an honest prover's claims are true. Steps 0 to 4 are unchanged, and end with $`\Gamma=\sum_{y,i}M(y,i)\,\bar z(y,i)`$. Each of the eight rounds keeps $\Gamma$ equal to the partial sum, so they end with

```math
\Gamma=\sum_i\epsilon_i\sum_y\mathrm{eq}(r',y)\,\bar z(y,i)=\langle\epsilon,\varsigma\rangle.
```

Since $\varsigma'=\varsigma+\lambda_2o$, the left side of step 7's first equation is this sum, plus two copies each of $\lambda_2\langle\epsilon,o\rangle$ and $`\lambda_2W[q^{*},p^{*}]`$. The copies cancel in characteristic 2, so the equation holds. The second equation does not read $\epsilon$, and step 8 runs on the sum of the two as before.

Next come the supports. The vector $\epsilon$ is a function of the challenges $\zeta,\xi,\alpha,r'$, and $\varsigma'$ is sent. So that left side adds to $\theta$ a function of challenges and sent values. It adds $\lambda_2$ to $\Xi$ at the pad of $\phi_3$, and $\lambda_2$ to $\Omega$ at $`(q^{*},p^{*})`$. All other updates are as before, so the other terms of $\Omega$ lie off the zone or on $I_m$, and $\Xi$ stays on $I_p$. This is Lemma F.1, with the stated entry.

Property (U) concerns step 0 only. For (PWI), fix good challenges, and take the seven blocks in the proof of Theorem F.2 in their order. Blocks 1, 3, 5, 6 and 7 use that $\lambda_1,\lambda_2,\lambda_3\ne 0$, the two spanning conditions and the $t\le 64$ distinct points. Block 2 uses the supports, the span over $K$ and $`\Omega'[p^{*}]\ne 0`$, which holds for good challenges. In block 4, each padded value has its own pad. Before padding, the eight rounds read only the witness, $\phi_3$ reads the randomness of blocks 1 and 2 whatever $\epsilon$ is, and the other values are as before. So the outputs are jointly uniform. The values $e_2$ and $e_0$ and the last entry of each opened leaf follow from the outputs, $x$ and the challenges, by the same formulas as there. ∎

The lemma applies to the protocol in Appendix G of [the standard-parts design](standard-parts-design.md), where $\nu$, $k$, $n_l$ and $n_r$ are called $\mathrm{nb}$, $k_0$, $\mathrm{Ln}+1$ and $R$, and $`q^{*}`$ is the row of the entry called star. Its conditions on a hiding shape give $t\le 64$ and at most 146 pads, and its first 159 pads lie in $I_p$. Our four hiding shapes need 130 pads (for P) or 140, and open 35 to 43 points.

The rest of a proof adds nothing. Later levels, the seeded pin, tree roots and challenges are functions of $x$, the key, the leaf digests, the opened salts and the view, which holds $f_1$. So they belong to the arbitrary functions $H$ and $\mathrm{Out}$ in Theorem C.1 of [unlinkable re-proofs](../zero-knowledge/unlinkable-reproofs.md). That theorem covers the leaves of B.13, and its Corollary C.2 covers those of change D2. The value $\langle\epsilon,\varsigma'\rangle$ is not sent. A parent takes it as a hint, whose claim is linear in the matrices and is true for the true hint. With Fit and fold completeness, that is all that Theorem D.2 there needs of it.

[A test](../../code/systems/sealed-cell-design/proof-system/hiding.out) runs (PWI) on the prototype's prover. It takes a proof and a second witness, and solves block by block for masks under which that witness gives the same messages, the same $f_1$ and the same opened columns. On test circuits with many witnesses, in the four hiding shapes, this succeeds in all 192 samples. On the six hiding circuits themselves, a table for another statement changes only $e_0$, in all 72 samples. As a control, we withhold each of the 130 pads of P from the solver in turn. Its message then differs in 127 cases, and in the other three it does not depend on the table. Masks must not serve twice: under different nonces, eight proofs of P on the same masks give its table away, or six of Au. The test samples the challenges, and leaves out timing and the seeding of the masks.

### C.3 The game

The challenger holds the honest seeds, the devices, the hosts' files and a secret bit $\beta$. The adversary sends pairs of commands, and the challenger runs the one on side $\beta$. If the adversary ends by outputting 1 with probability $`P_\beta`$, its advantage is $\mathrm{Adv}=\vert P_0-P_1\vert$. Most of this section builds up to the rule EQ, which says which pairs the challenger accepts.

#### Commands

The commands follow the specification.

- **Setting up.** Seed, Enrol and Account make seeds and accounts. Host starts a host with a given level and birthday (A.6). Addr issues an address, which may be *handed* to the adversary.
- **Reading.** Feed gives a host a chain, and Scan reads it. The adversary drops transactions and reorganizes blocks by what it feeds.
- **Paying.** The commands are Build, Mint, Log (wallet rule W2), Share (with a co-signer), Approve, ProveP, ProveAu, Bump and Release. Release sends any of the cells' fields, P and Au, either to the adversary or over an honest channel. A repeated offer under relay rule R6 is a form of Release. It repeats the tests, and sends the same strings to the node of the first offer. A *build* is the result of one Build.
- **Joint transactions.** The commands are Agree, Draft, Part, Join and Send.
- **Other roles.** Delegate hands out the proving of Au or of a cell's P, and Accept takes the object back. Attest and Disclose make the disclosures of A.6. Merge makes a `rel`, a `top` or a seal.
- **State.** Restore, Clone, Rollback, Lose and Crash act on what a host has stored.
- **Others.** Idle does nothing. Tell returns any predicate of the plaintext, sent choices and sent strings in a host's result.

Users' decisions are arguments, and so are the times at which a payment is released or offered again. Chains, mempools, paths, and other parties' cells, plans and objects are strings from the adversary. They need not be valid, but they are the same on both sides.

Enrollment nonces are always fresh. All other randomness may be fresh, chosen by the adversary, or a replay of hidden randomness in the same role. That covers a build's bytes $z$, a prover's bytes $z'$, the operating system's bytes and the device's bits.

Two random *choices* can affect a pattern: a build's order of actions, and an address's class. If each side drew its own, a fair pair could be refused by bad luck. So the two sides' choices are coupled, each keeping its own distribution, and are sent to the adversary as in the cell design. A build's order goes when the build is *first sent*, that is, when any part of it is. No test reads the order before then.

#### Shown and hidden keys

Keys are of two main kinds, which the proof deals with at different stages. The *out-of-circuit keys* belong to the following.

| Owner | Keys |
| --- | --- |
| A device or host | The seed, $\mathrm{ck}$, the hedge keys and nonces |
| An account | The view secrets $\mathrm{vb}$, $\mathrm{vs}$ and $\mathrm{vr}$; $F(\mathrm{vs};\mathrm{nk})$ and $\mathrm{nk}$; the scanning keys $\mathrm{iv}$, $\mathrm{chg}$, $\mathrm{ovk}$ and $\mathrm{dt}$; the seed of the mask $`s_{\mathrm{pol}}`$ |
| Its addresses | $\mathrm{dk}$, $\mathrm{bk}=F(\mathrm{dk};\mathrm{bk},\ldots)$ and $\mathrm{bl}$ |
| A build | $z$, its digest $V$ (E2), its seed $r$, and the seeds of $`s_{\mathrm{rk}}`$, $`s_{\mathrm{lk}}`$ and the gates |
| A note | The note key $k$, $\mathrm{km}$, $\mathrm{rcm}$, the blind $\mathrm{bl}$ of an own output or dummy, and the secret $\mathrm{fs}$ of a payment that leaves no record |
| A proof or signature | $z'$, the prover's hedge $G(\mathrm{prove};\ldots)$, and the bytes from the operating system or the device |

The *circuit keys* are $\mathrm{nk}'$, $\mathrm{bl}'$, $\mathrm{rcm}'$, $\mathrm{kn}$ and the masks of commitments. We also count as keys a payment's KEM seed $\mu_s$, the values $\mathrm{pol}$, $\mathrm{ow}$ and $\mathrm{idx}$, and the $\mathrm{pk}$ of an address that is not handed. In the game, the key $\mathrm{aak}$ for proving Au consists of $\mathrm{alg}$, $t$, every $\mathrm{kd}$, the preimages of the policy's leaves and $`s_{\mathrm{pol}}`$.

When a key is first made, each side may *mark* it as *shown*, though $r$, $V$, $\mathrm{kn}$ and $\mathrm{ck}$ cannot be marked on their own. A key that is not shown is *hidden*. When a build is first sent, its shown keys, including those of the notes it makes, go to the adversary together with their subterms, as does every open $\mathrm{ct}$ of the build. A shown $z$ goes when it is drawn, and a shown key that no build makes goes when it is made. Seed always shows $X_0$.

A call is *closed*, meaning that the adversary lacks a key to it, in the following cases. Otherwise it is *open*, and we use the same words for its output.

- It holds a hidden out-of-circuit key, or it is a keyed call under a hidden key. The fields of $\mathrm{ZA}$ count as arguments of the calls that hash it.
- It is $G(\mathrm{note};\ldots)$ with $\mu_s$ or $\mathrm{pk}$ hidden, the fingerprint $\mathrm{fp}$ with $\mathrm{pk}$ hidden, or $F(k;\mathrm{bl},\mathrm{ow})$ with $\mathrm{ow}$ hidden.
- It is Enc with $\mu_s$ and $\mathrm{dt}$ hidden, or $\mathrm{Com}$ with a hidden mask.
- It makes an early digest (below) from an unsent closed $\mathrm{cm}$, $\mathrm{rk}$, $\mathrm{out}$ or lower digest. These are the points that step 8 of the proof closes.

An account is *closed* if its description $\mathrm{ZA}$ is hidden. Only the challenger's hosts name such an account to a device, and only for their own builds. The adversary uses other paths.

#### Terms and serials

A *serial* is a random draw or the output of a closed call. Open calls combine serials and known values into *terms*, whose inputs are their *subterms*. For example, the plain digests $\lambda$, $`\mathrm{lk}_0`$, $d$, $M$, $R$, $\mathrm{msg}$, $\mathrm{PART}$, $\mathrm{OK}$ and $\mathrm{kr}$ are open terms.

Each serial has a *name*, and two serials of one kind are the same when their names are. Table C1 gives the names of the main serials, and so says what can repeat. A nullifier's name holds only a key of its note and the note's leaf, so it repeats whenever that note is spent again. The name of $\mathrm{rk}$ holds the whole build, so $\mathrm{rk}$ changes with the plan even if the host's randomness is replayed. A serial that is not in the table is named by its draw, or by its call's tag, the names of its hidden keys and the values of its other arguments. A diversifier under a shown $\mathrm{dk}$ is such a value, so two indices that give one diversifier give one address on both sides.

**Table C1. Serials.**

| Serial, and its distribution | Closed by | Name |
| --- | --- | --- |
| Order, $\mathrm{fs}$, filler and its randomness, a mint's nonce, seeds of $`s_{\mathrm{rk}}`$, $`s_{\mathrm{lk}}`$ and the gates | $r$ | The build ($z$, hedge keys, input of $V$), a tag and an index |
| $`\mathrm{rk}\sim D_{\mathrm{rk}}`$; $`\mathrm{lk}_i,g_j\sim D_{\mathrm{lk}}`$; $`\mathrm{pol}\sim D_{\mathrm{pol}}`$ | Its mask | The mask's seed; for $\mathrm{pol}$, the account |
| $\mathrm{ct}$, distributed as a filler | $\mu_s$ and $\mathrm{dt}$ | The label $\mathrm{ad}$ |
| $\mathrm{out}$ | $\mathrm{ovk}$ or $\mathrm{fs}$ | The label |
| $\mathrm{hdr}$, $\mathrm{mem}$, $\mathrm{rcm}$, an own output's $\mathrm{bl}$ | $k$, itself closed by $\mathrm{chg}$, $\mu_s$ or $\mathrm{pk}$; for $\mathrm{bl}$, also $\mathrm{ow}$ | The label |
| A dummy's $\rho$, $\mathrm{rcm}$, $\mathrm{bl}$ | $\mathrm{chg}$ | The account, $\mathrm{rk}$ and $j$ |
| $\mathrm{cm}$; $\mathrm{pk}$; $\mathrm{ow}$ | Its mask | $\mathrm{rcm}$; $\mathrm{bl}$; $\mathrm{nk}$ |
| $\mathrm{kn}$; $`\mathrm{nf}\sim D_{\mathrm{nf}}`$ | The first hidden one of $\mathrm{rcm}'$, $\mathrm{bl}'$, $\mathrm{nk}'$ | That key and $\lambda$ |
| An address's $d$; $\mathrm{sg}$; $\mathrm{ek}$; an account's $\mathrm{idx}$ | $\mathrm{dk}$ or $z$; $\mathrm{dt}$; $\mathrm{dt}$; a nonce | As in the cell design |
| $\mathrm{ask}$, $\mathrm{vb}$, $`\mathrm{uw}_i`$, a policy's filler leaves, $\mathrm{H2}(\mathrm{vs})$ | The seed or $\mathrm{vs}$ | The path or the account |
| An account's name $\mathrm{acc}$ | A $\mathrm{vb}$ | The account |
| $\mathrm{sc}$ | $\mathrm{ck}$ or the device's bits | Its input |
| The digest of a request to a device | A key in the request | Its input |
| A joint transaction's nonce | $z$ or a hedge key | Its input |
| A proof seed | The operating system's bytes, $z'$ or a hedge key | All its arguments, with the witness and children as terms |
| An early digest | An unsent closed $\mathrm{cm}$, $\mathrm{rk}$, $\mathrm{out}$ or digest below it | Its input |

An *early digest* is one that may be sent before the fields below it, as when the parties to a joint transaction exchange drafts. These are $`\mathrm{B2}(\mathrm{nf}_0,\mathrm{nf}_1,\mathrm{cm}_0,\mathrm{cm}_1)`$, a cell's first and third digests, the section digests, txid, $m$, $m_k$ and the digest for a transparent signature. A cell's second digest is open, so sending it sends $\mathrm{hdr}$ and $\mathrm{ct}$. The ids of log entries are terms in txid, which are compared but never sent.

#### What showing a key brings

One key often exposes others, so the game shows those too.

**Rule X.** Randomness that the adversary chooses is shown, and so is any key that an open call outputs. Sending an open term sends its subterms, and the challenger refuses if one of them is a hidden key. The exceptions are $\mathrm{ask}$, the KEM's seed $\mathrm{sd}$, and the randomness of signatures and fillers, though an open $\mathrm{sc}$ is sent with its subterms. A shown key also *brings* the following, which must be shown from the time that they are made.

- Each key level of A.6 brings the levels below it.
- $\mathrm{nk}$ and $`s_{\mathrm{rk}}`$ each bring $\mathrm{pol}$, and $`s_{\mathrm{pol}}`$ brings $\mathrm{aak}$. Each of $\mathrm{chg}$, $\mathrm{iv}$ and $\mathrm{bl}$ brings $\mathrm{ow}$.
- A mask brings its seed. $\mathrm{nk}'$ and $`s_{\mathrm{nk}}`$ each bring $\mathrm{nk}$, and likewise for $\mathrm{bl}$ and $\mathrm{rcm}$. And $\mathrm{rcm}$ brings $\mathrm{pk}$.
- $\mu_s$ brings $k$, unless $\mathrm{dt}$ is shown. The key $k$ brings $\mathrm{pk}$, $\mu_s$ and its cell's core.
- An address is brought by an open $\mathrm{out}$ field, by an address proof, by its $\mathrm{bl}$ or $\mathrm{pk}$, and by the $k$ or $\mathrm{rcm}$ of a payment to it.
- $\mathrm{dt}$ brings the $\mu_s$ and $d$ of the payments that it receives. Its addresses are then handed at once or never.
- A member's seed, or a Share to the adversary, brings $\mathrm{ZA}$ and the keys of the plan, the gates' masks among them.
- Only $z$, a hedge key or a $\mathrm{vb}$ can close $r$. If $r$ is open, then $\mathrm{vr}$, $\mathrm{nk}$ and all keys of the plan are shown.

Under the same rule, some commands need keys to be shown.

- Disclose, or paying an address that the challenger did not issue, needs $k$. A link beside a cell of the adversary needs its $`s_{\mathrm{lk}}`$.
- Delegate needs the witness. For a cell's P, that is the inputs' $\mathrm{nk}$, $\mathrm{bl}$ and $\mathrm{rcm}$, the outputs' $\mathrm{rcm}$, and the masks of $\mathrm{rk}$, the links and the gates. For Au, it is $\mathrm{aak}$, the signatures, the class, the mask of cells and those cells' $`s_{\mathrm{rk}}`$.
- An object with an open seed needs the same, and its children must be sent. The command that makes it sends its witness, so that anyone can tell whether it succeeds. It is then an open term, Test 5 runs on its string, and steps 3 and 4 of the proof skip it. Likewise, an Approve sends $\mathrm{sc}$ and $\mathrm{msg}$ if $\mathrm{sc}$ is open.

#### The symbolic run

$`\mathrm{Sym}_0`$ and $`\mathrm{Sym}_1`$ run the two sides' commands on terms. They read a string that equals a sent serial as that serial. A hiding object is the pair of its seed's name and the term $(\mathrm{id},\mathrm{rank},\mathrm{root})$. A plain object, such as J or a wide step, uses no randomness and is an open term, and so is a seal.

A wallet also branches, so the symbolic run must answer its tests without knowing the values of unsent serials. Call something *listed* if the challenger built it. Five kinds of test are allowed.

- **Test 1 (the scan's trials).** The challenger's unsent data is tried by terms. On other data, shown keys run the real trial, and hidden keys answer as follows. A note that opens, unless it is a mint, must then have $\mathrm{amt}\le v$.
  - With $\mathrm{chg}$ hidden, Own accepts exactly when $(\mathrm{ad},\mathrm{cm},\mathrm{hdr})$ is a listed own output. If $k$ is shown, it accepts exactly when the label is such an output's and Open passes.
  - With $\mathrm{ovk}$ hidden, Out accepts exactly when $(\mathrm{ad},\mathrm{cm},\mathrm{hdr},\mathrm{out},\mathrm{dx})$ is a listed payment that keeps a record. The test for the account's own dummy feeds only this verdict (E8).
  - In and memos are as in the cell design. A listed $\mathrm{ct}$ that is open is tried on its string. It is sent when its build is first sent or released (EQ). Before that no host meets its label, unless $r$ is open and the adversary can compute it (Lemma U1).
- **Test 2 (does this nullifier or txid occur?).** On the challenger's unsent data, this is decided by terms. Elsewhere it is decided by the string if the value is sent or open, and otherwise the answer is no.
- **Test 3 (equality).** Inputs, ids, txids and drafts are compared as terms.
- **Test 4 (plaintext).** Ranges, $h$, pinned blocks, the fee, the selection and fit of inputs, the device checks, whether a log entry is live or expired, and waits are all computed from plaintext, choices, strings, verdicts and the log.
- **Test 5 (verification).** Check, Fit, and the tests of ids, ranks, roots, tokens, paths and signatures are open. On any of its hosts, the challenger's own unsent object passes exactly when $(\mathrm{id},\mathrm{rank},\mathrm{root})$ matches by terms, and its unsent signature when $(\mathrm{kd},\mathrm{msg})$ does. By E15 a host compares these first. Terms that differ give strings that differ, outside the events of $\mathrm{col}$ and $g$, and an object or signature whose terms match passes, outside the event of $\mathrm{ab}$.

**SYM.** Hosts and devices branch on nothing else. They sort serials only once these are sent, or to order arguments: key digests, nonces, and the txids below `top`. When rule W1 takes the least member of a set, it goes by position, with prevouts ordered by height, rank and index. It finds the oldest log entry by the step that wrote it. Every value sent is described by its term, with serials named as above, and Rule X omits no key.

#### Which pairs are accepted

**EQ.** The challenger refuses a pair unless the two symbolic runs give the same success bits and send the same *pattern*. That means the same terms, up to one bijection of serials for the whole game, which must preserve their distributions.

Some things count as sent although they are not on the wire. A Release, Send or Mint, whether it succeeds or fails, sends the build's shown keys, each $\mathrm{ct}$ that is open, and $\mathrm{rk}$ if $\mathrm{chg}$ is shown. A $\mathrm{cm}$ sends its $\mathrm{hdr}$, the digests $\mathrm{dc}$ and $\mathrm{dm}$ send $\mathrm{ct}$ and $\mathrm{mem}$, and a Merge or a cut sends its txids. Lists are sent in the command's order. An early digest remains a serial forever, and is sent again with any field below it. Once all keys in its input are sent, it is also an open term.

A fee bump publishes a gate's seed after the transaction has gone out. Rather than make the adversary foresee this with a mark, the game gives it the seed early, whenever the two sides agree on the amount.

**Rule Gt (gates).** Suppose that, in one accepted pair, both sides send a term over some $`\mathrm{lk}_0`$ for the first time. This may be $d_0$, a digest, $m$, $\mathrm{msg}$ or a signature. Then the two builds that own cell 0 are *paired*. For each gate $j$ whose amount $a_j$ is the same on both sides, the seed is sent at once, as part of the pattern that EQ compares. The gates of builds that are not paired stay hidden, and EQ bars both Bump and the release of their cell 0.

So Bump needs no mark. A release needs the same $c$, $e$ and $X$ on both sides, and so the same $`\mathrm{rung}_j`$. Each $a_j$ is 0 or $`\mathrm{rung}_j`$, so where the amounts differ, the bump fails on one side and EQ refuses it.

#### Two readings

Suppose that the adversary copies a nullifier that it has seen into an invalid block, and feeds it to a wallet. If the wallet owns that note and believes the block, it will act as though the note were spent, and so give itself away. A wallet that checks proofs ignores the block. The game has a reading for each.

- In **reading (a)**, the symbolic runs read all the data that they are fed. So whatever such a probe reveals is a leak.
- In **reading (b)**, data that fails Check or rules C0 to C5 is dropped, and sending a signature or an object on $m_k$ sends $m$. The bijection must preserve which serials are nullifiers of closed accounts. The symbolic runs ignore such a nullifier if it is *out of place*, that is, not in its listed cell under an $m$ that was sent in this way, whatever the pinned blocks.

Reading (b) lets the adversary probe, and so we must show that it cannot make the copy valid. That is how privacy comes to rest on spend authority.

#### Counts

**LIM.** The following limits count both sides.

| Limit | On |
| --- | --- |
| $n$ | Each of: cells (a mint counts as one), builds, addresses (issued or accepted by Dec), and outputs supplied by the adversary (a listed output counts as one when it is fed under a leaf that its build does not give) |
| $4n$ | Released objects |
| $n_s\ge 15n$ | Steps, seeds and signatures, counted together |
| $U\le n$; $q$; $q_m$ | Accounts; trials of a scan; altered memos |
| $B$ | Closes, in the sense of Lemma K3 |
| $P_N$ | Pairs of an unsent serial and a string or serial that is tested against it |
| $P_d$ | Pairs of diversifiers in one account, of which at least one is closed |
| $P_i$ | Pairs of a closed index $\mathrm{idx}$ and another shared account's path |

### C.4 Statement

Two functions make up much of the bound. Closing oracle inputs costs

```math
K(v;p')=(T+T_1+l)\,v\,p'+2B(B+l)\,p',
```

when one query can hit any of $v$ hidden keys, each with probability at most $p'$. We write $K(v)=K(v;p)$. Replacing $N$ commitments by draws from their distributions $D_g$ costs $`C(N)=\sqrt{N\,2^{-257}}`$ (Lemma CC of C.6).

Let $\mathrm{col}$ be the probability that the challenger's values show a hash collision. An enrollment that reaches the path of a closed shared account, whether or not its index is shown, costs $`\mathrm{enr}=(T_1+2n_s)\,Up`$. Accidental repeats and false acceptances cost

```math
g=(P_N+3q+1)\,g'+q\,\mathrm{fil}+(P_d+q_m)\,2^{-128}+P_i\,p+n^2\,2^{-247}+P_{\mathrm{sig}}+P_{\mathrm{obj}}.
```

The proof turns one side of the real game into its symbolic run in nine steps, and a tenth compares the two sides at no cost. Let $\delta$ be the sum of the costs.

| Step of C.6 | Deals with | Cost |
| --- | --- | --- |
| 1 | Out-of-circuit keys | $K(n_s)+\mathrm{enr}$ |
| 2 | Names and the scan's verdicts | $\mathrm{col}$ |
| 3 | Provers' failures and randomness | $`n_s\,\mathrm{ab}+e_{\mathrm{coin}}`$ |
| 4 | Simulating the proofs | $\varepsilon(4n)$ |
| 5 | Policies, addresses and the KEM | $`C(9n)+e_{\mathrm{DK}}`$ |
| 6 | The keys of paid notes | $K(3n)$ |
| 7 | Commitments and nullifiers | $`C(10n)+K(2n;\mu)+C(3n)+2\,\mathrm{PRF}+C(9n)`$ |
| 8 | Early digests | $K(2n;\mu)$ |
| 9 | The wallet's tests, and accidents in earlier steps | $g$ |

Against quantum queries, closing costs

```math
K^{\mathrm q}(v;p')=2\sqrt{DTvp'}+B\sqrt{4T_1p'}+l\,v\,p'+2B(B+l)\,p'.
```

Let $\delta^{\mathrm q}$ be $\delta$ with $K^{\mathrm q}$ for each $K$, with $K^{\mathrm q}(4n;\mu)+2C(3n)$ for the part $K(2n;\mu)+C(3n)$ of step 7, and with $`(2T_1+3n_s)^2\,Up`$ for $\mathrm{enr}$.

**Theorem P (privacy).** Assume the model and the hypotheses of C.2, SYM, and the conditions E1 to E17 of C.10. Let the adversary keep within LIM, and in (a) to (d) let it be classical.

- **(a)** In reading (a), $\mathrm{Adv}\le 2(\mathrm{col}+\delta)$.
- **(b)** In reading (b), $\mathrm{Adv}\le 2(\mathrm{col}+\delta)+\delta+I_3(T_1,l)$. Here $I_3$ is the event that spend authority (Theorem A of B.3) fails for a closed account, and $I_3(T_1,l)$ bounds its probability for an attacker that holds the transparent keys, makes $T_1$ queries and runs the hosts, with their $l$ classical calls.
- **(c)** For an adversary who sees only the chain, Corollary (c) of C.7 holds, under the further hypotheses there.
- **(d)** The same bounds hold if the adversary supplies each plan itself, as the fields of $V$. The order of actions is still drawn from $r$.
- **(e)** Let the KEM be L34, or plain ML-KEM with Dec as A.6 defines it or in form K. Take the ideal world of Theorem QD or QM in [the quantum proofs for delivery](../delivery/delivery-kem-quantum.md), and for form K add the $\kappa$ of Theorem QK there to $`e_{\mathrm{DK}}`$. Then (a) to (d) hold for a quantum adversary, with $\delta^{\mathrm q}$ for $\delta$. Every advantage and probability is taken against quantum algorithms that also run the challenger and simulate the oracles, which takes about $4(T+l)^2$ multiplications more (K6 of the oracle lemmas), or one step per call for a machine that has a random function of its own. For L34, $\delta^{\mathrm q}$ gains $2\sqrt{(T_1+l)np}+n^2p$, and the two terms $\mathrm{PRF}$ are for reductions that run a compressed oracle, and gain at most $n^2\,2^{-470}$ each.

SYM is a hypothesis on hosts and devices. It is where the wallet's logic enters, and we take it from the rules of Appendix A as they are written. It is not proved of a model of the wallet or of code. A field with the wrong name, or a key that Rule X omits, could let a pair pass EQ and win the game outright. The terms $\mathrm{PRF}$, $`e_{\mathrm{coin}}`$ and $\mu$ are assumptions on BLAKE3, and so are the parts of $\mathrm{col}$ and $`P_{\mathrm{sig}}`$ that concern it. The term $`e_{\mathrm{DK}}`$ holds the Module-LWE advantages, and our bound on $I_3$ rests on the recursion heuristic (B.5).

Each advantage is taken at the size of its reduction, which runs the adversary, the challenger's $l$ calls and the provers. A classical reduction samples the oracles lazily, and stores up to $T+l$ entries. Of the two ways to simulate them in (e), only the second leaves a bound at the counts of C.9. There $l=2^{76}$, so $4(T+l)^2$ is at least $2^{154}$. About $2^{128}$ steps already find a 256-bit key by Grover's search, or a collision of 256-bit digests. So at that size $\mathrm{PRF}$, $`e_{\mathrm{coin}}`$ and $\mathrm{col}$ say nothing.

The terms $\mathrm{col}$, $\mathrm{enr}$, $\mathrm{ab}$ and $g$ depend only on the $T_1$ online queries and the time spent up to the challenger's last step, as does $I_3$. So the bound pays nothing for collisions or forgeries that are found after the wallets have stopped. C.9 evaluates the bound.

### C.5 What leaks

Theorem P hides everything except the pattern that EQ compares, so we now say in plain terms what that pattern holds. From the body of an ordinary payment, a bystander learns the number of cells, the height, the fee, any transparent items and which nullifiers repeat. Much of the rest needs an adversary who is paid, joins a transaction or watches a command fail.

**Proposition (Leak).** In reading (b), with only addresses shown, EQ compares the following.

- **L1 (public fields).** These are $c$, $e$, $h$, $j$, the anchor, the three pinned blocks and the values of mints. The transparent items $X$ show, and so does which seed and account index each of their keys comes from. A transparent input means that action 0 is from that single account and that $k=0$. The adversary also sees what is released to whom at which command, and an attestation's kind, subject and height.
- **L2 (success bits).** These are the answers to Tell, and whether each command that the adversary watches succeeds. That can depend on the funds, on whether the payment fits, on the device checks (among them $k\le\mathrm{kmax}$), on the refusals and waits of W1 to W3, on needing level B, on the other rules that stop a host, and on whether an input is change that was mined at another rung. Six cases are less obvious.
  - A Bump shows that the transaction was built with W1's reserve, and that its session was kept.
  - After a Crash, Release and Bump show whether the payment keeps a record, since otherwise its session was only in RAM.
  - A repeated offer under relay rule R6 fails after a Crash, or if a test of Release does. Its other conditions are public.
  - A payer proof shows that the spent note is in the host's cache record or is a dummy.
  - Proving on a $\mathrm{root}(h)$ that the adversary supplied, as a post-dated payment does or a user who proves again, shows that all inputs of nonzero value lie under it.
  - A fact $b$ under a changed pinned block shows another class or another approval.
- **L3 (repeats).** A nullifier repeats exactly when its leaf does, so a retry or a race shows real inputs and their positions. The adversary also sees a repeated $m$, a joint draft's cells under a second $m$ (from copies of a session), an address proof's nullifier under the same challenge $\nu$, and which addresses share $\mathrm{ek}$. With chosen or replayed randomness, a build repeats exactly when $z$, the hedge keys and the whole input of $V$ do, and nonces and delays are alike (E17). A diversifier repeats exactly when its account, mode and argument do. Numbered and default diversifiers take no randomness.
- **L4 (receipts).** An output to the adversary shows its value, its text and its cell's core, as soon as the build is first sent.
- **L5 (reads).** A host shows its level, whether it reads the mempool, and the ranges that it reads, which start from its least cache record.
- **L6 (joint sessions).** Peers and the joiner see $\mathrm{np}$, the masks of cells, $h$, each $\mathrm{rk}$, and the running sums beside their own cells, which E3 makes public anyway. At Send they see all nullifiers. That holds even for a peer who has no note, withholds its cells, or proposes spent notes to a pruned or light host.
- **L7 (repeated proofs).** The bytes of an object or a signature repeat exactly when all arguments of its seed do. So replaying all random inputs but one tests whether that one is read.
- **L8 (merging).** A block's stamp bytes show which transactions are bare and which share a seal. An aggregate shows its grade, its set of transactions, and its cuts with their facts.
- **L9 (choices).** The distributions of the choices of C.3 show.

*Proof.* Every other field is a serial, whose position fixes its distribution. Roots are functions of L1 and the fields, and $b$ covers all three $m_k$. Names show only by being equal, as L3 and L7 list. The nullifier paths of A.5 are functions of the blocks. ∎

One more entry comes from the rules outside the game.

- **L10 (network).** An offer shows its origin to the entry node. A relay's answers show that a nullifier or transparent input is in its mempool or barred. Nullifier paths are requested by block.

In the setting of the proposition, suppose also that each build, address and proving step has a fresh random input. Take the shielded part of a payment in which the adversary is neither a payee nor a peer. Then the notes and their accounts, ages and values, the dummies, the payees and texts, $t$, $n$, the signers, $k$ and $\mathrm{kmax}$ matter only through $c$, $h$, $e$, $j$, the transparent items, repeated nullifiers, L2 and L9. The same goes for the time of approval, the co-payers and their masks, the order in which P and Au were made, delegation, and the cap on a bump.

Reading (b) fits nodes that check everything, and a pruned node's pause counts as a success bit. A *light* host, which has no full node, cannot drop invalid data, and neither can a node for the history that it skipped or took from a snapshot (A.5, D.7). For them we have the larger list *Leak(a)*, which adds whether the host holds a nullifier that the adversary knows. The adversary mines a block with that nullifier, needing no approval, and watches the host's success bits and later plans. Lemma NI of C.6 does not hold for such hosts.

#### Thirteen leaks beyond the allowances

Part V of [the barriers for stateless sync](../sets/memoryless-sync-barriers.md) lists what we allow a stateless wallet to leak. We take it to cover whether funds suffice, repeated nullifiers, replayed randomness, L4 to L6, what provers and viewers learn in Table C2, and all of L1 except $j$. The rest of L2, and L9, show through these or through the items below, which go beyond the allowances. We do not show that the list is complete. Remarks on $k>0$ include index 7, the one single account that may sign under class 1 (A.6).

1. **The fee.** Every default build has both gates, so a bump shows that a user acted, that the session was kept and that the payment does not sweep the whole balance. The reserve can raise $c$, and a spend without it cannot bump. So if a user waives the reserve, someone who both pays that user and is paid by them can test one bit about their free funds, as refusals and $c$ also allow. A joint proposer's reserve grows with its peers' cells, so its refusal shows that its funds are below its need plus $3\varphi$. Also, $e>0$ or $j>0$ can mark a retry, a lost session never bumps, and a post-dated payment's $e$ is stale.
2. **Shared KEM keys.** Under wrapped ML-KEM, addresses in one scope link, against our goal of [unlinkable addresses](../../goals.md#z4).
3. **Merging and relay.** L8 and the relays' answers show. After a log entry is lost, a first try that is in a mempool, barred or held by miners blocks its repeat. The repeat then expires, which adds one more link, or is mined late, so that $t-h$ hints at the first try's expiry. Under relay rule R6, a wallet also offers a payment again to the node that it first used. This names that node to a spy, for 2–11% of payments under cheap floods in the model of F.10, and ties the wallet's pending transactions together there. If the node is the wallet's own, it is the origin. If not, it can learn the wallet's uptime and its new network addresses.
4. **Refusals and waits of W2.** Naming a log entry in a shared or joint plan shows the peers its expiry and its fate. A retry on other notes, requested at once, has a height 96–104 above the expired try, or at least 216 if $k>0$ (F.2). The inputs that W1 forces can raise $c$. A shared account's redo waits where a single account's does not, except at index 7.
5. **Filled blocks.** Filling blocks at a fee above the top rung makes payments expire. Their retries then link, the difference of the heights shows $k$, and the positions of the repeated nullifiers show co-payers.
6. **The mining lag.** The lag $t-h$ can show post-dating (C.8), slow or refusing signers, a host that was off at block $h+10$, a session read from disk, or a co-payer's choice. If a peer sends a joint transaction, that is a second origin, and the peer cannot bump. A canceled try can still be sent from a rolled-back host, or by a host that holds the session in RAM while its clone cancels.
7. **Proving again.** These are the last two cases of L2.
8. **Pauses.** A wallet at a pruned node pauses while the header chain that it follows is undecided, or while nobody serves its paths. An attacker who causes pauses can find a host by bisection. In a toy model, one with a share $a$ of the mining power pauses the node for about $a/(1-a)$ of the time (E.8).
9. **Transparent coins.** Transactions with no cells, and a coinbase's transparent outputs, are in the clear.
10. **Helpers.** A delegate who proves Au can link payments, as one who proves P can. So can a server at level D.
11. **A stale tip.** A host that has lost its files and is fed a stale tip may show its entry node a spent nullifier beside fresh ones.
12. **Proving time.** The times from approval to release, and from Draft to Part, grow with $t$, the number of accounts and $\mathrm{np}$. Nothing pads them.
13. **Deep reads.** When a host says that it needs level B, this invites a read that starts at a log entry's height. Reads more than 1,280 blocks deep go to an archive.

#### What each key or role adds

Table C2 is read off Table C1 and Rule X.

**Table C2. What the adversary learns from a key or a role.**

| It holds, or is | It also learns |
| --- | --- |
| Addresses | Under wrapped ML-KEM, which share a scope. Otherwise nothing from the bytes, but see item 1. |
| $\mathrm{dtk}$ | Which payments arrive, and their diversifiers. In the game, also a payment's label, once its build is first sent or is released to anyone. |
| $\mathrm{ivk}$ | The receipts, and $\mathrm{ow}$. |
| $\mathrm{ovk}$ | The payments that keep a record. |
| $\mathrm{chg}$ | Own outputs, and so the cells built, the change and the cap. From a payer proof, the value of the attested input and whether it is a dummy. |
| $\mathrm{pak}$ | $\mathrm{ow}$, and the spends of notes whose $\mathrm{rcm}$ and $\mathrm{bl}$ it knows. Not $t$, $n$, the keys or the kind of account. It cannot test an $\mathrm{rk}$ whose $r$ is closed. |
| $\mathrm{fvk}$ | All but the payees of payments with no record. The kind of account, $t$, $n$ and $k$ show only through plans, success bits, time and, under chosen or replayed randomness, the repeats of L3 and L7 (Lemma VK). |
| $\mathrm{fvk}$, when several accounts pay together | For the home account, the change and the payments beside dummies, even if the others fund them. For another account, its inputs and the payments beside them. |
| The prover of a cell's P | For both inputs, $\mathrm{pak}$, $\mathrm{ow}$, the note, its position and address, and whether it is a dummy. The outputs, the payee's address, $\mathrm{root}(h)$, the amount $\mathrm{out}$, the sums at its links and the cap. Not $m$, the memo, any key above $\mathrm{pak}$, $t$ or $k$. |
| The prover of Au | $\mathrm{aak}$, the signers, $k$, the mask of cells, $c$, every $\mathrm{rk}$, and the $m_k$ as serials. The policies of the mask's cells, by which it links all that it serves. No note, value or nullifier before release. |
| A co-signer | $\mathrm{ZA}$, the whole plan, and W2's verdict, which depends on the log entries that the plan meets or names, the tip and the range read. |
| A co-payer or joiner | L6. No nullifier before Send, unless it is paid in that cell or holds a key for it. The bytes show neither $t$ nor $k$ (E9), but see item 12. |
| A hedge key, with the host's random input | $V$, that build and its witnesses. For a host without $\mathrm{hk}$, the hedge key follows from $\mathrm{fvk}$ or $\mathrm{sak}$. |

### C.6 Proof

The proof replaces secret values by independent random ones, until the challenger is doing nothing but filling in the symbolic pattern. The order matters, because a value can be replaced only when nothing else reads the secret that hides it.

Follow one $\mathrm{rk}$ in a build whose keys are all hidden. Its mask comes from the build's seed through oracles, so step 1 makes the mask uniform. Lemma CH does not yet apply, since the mask is also in the witnesses of P and Au. Step 4 replaces those proofs by simulated ones, which read only their statements. Now $\mathrm{rk}$ alone reads the mask, and step 7 replaces it by a draw that is independent of the policies.

#### Seven lemmas

**Lemma ML (host memory).** At a cost of $\mathrm{col}$, the challenger can recompute a host's files when they are needed, instead of storing them.

*Proof.* This follows [the cell design](../zero-knowledge/cell-privacy-theorem.md). A cache record is a function of the keys and the chain up to a block hash. Each step of a host writes once: it adds a log entry, sets $\mathrm{sent}$, makes or drops a session, notes the node of a first offer (relay rule R6) or the greatest tip adopted (A.4), removes entries by height, or loses its RAM in a Crash. An edit to something that was lost has no effect. So a host's state comes from replaying a subset of its steps, and no key is needed to say which. For W3 we also note a transaction's index among all those read from the mempool. Reads depend on the birthday, height, tip and setting, and a new account's birthday is an argument or the height of the cache (A.6). ∎

**Lemma NI (what outsiders can influence).** In reading (b), and outside the event $I_3$, an outsider affects a host's plans and success bits only by paying it, by choosing the chain and mempool, through public transparent data, through a plan that the user loads, or, as the node of a first offer, by whether it takes the objects (relay rule R6).

*Proof.* W1 to W3 look in the chain and mempool only for held nullifiers, the host's own prevouts, logged txids and heights, and a checked use of a held nullifier has an approval. A loaded plan meets log entries only through its own input set (E5). An id that the user names brings in its entries and those that meet them, of any account. Release also reads the nullifiers of dummies and peers, the pinned blocks, $\mathrm{root}(h)$ and the shielded pool's balance (rule C5). Each of those is public or is counted in $P_N$. A repeated offer also reads whether the node of the first offer took all the objects. No rule reads a payee. ∎

**Lemma Hr (a mask has one message).** After step 1 below, a closed $r$ and the closed seeds are uniform for each name, equal names give equal bytes, and a proof seed's name fixes its statement and witness. So each $`s_{\mathrm{rk}}`$ is used with one pair of policies, each $`s_{\mathrm{lk}}`$ with one sum $u$ (E3), and each gate's mask with one $a_j$ (E2). Likewise $`s_{\mathrm{pol}}`$ has one key root, since $\mathrm{vs}$ hashes $\mathrm{ZA}$, a note key has one $(\mathrm{pk},v)$, and $\mu_s$ has one address.

The proof is that of Lemmas Hr and He in the cell design.

**Lemma U1 (labels are fresh).** Except with probability $P_Ng'+\mathrm{col}$, values $\mathrm{rk}$ with distinct names differ, and none whose $r$ is closed equals a string of the adversary before it is sent. The same holds for labels and for the names of dummies. For a mint's label, the 256-bit nonce takes the place of $\mathrm{rk}$.

*Proof.* Halt the game if this fails. If its mask is hidden, $\mathrm{rk}$ is after step 7 a draw from $`D_{\mathrm{rk}}`$ that nothing has read. If its mask is shown, nothing reads the mask's seed until the build is first sent, so the seed is independent of the oracle and the adversary, and the count in C.2 applies. Either way a comparison succeeds with probability at most $g'$. An unsent build is compared with strings only through its labels and txid, which hold $\mathrm{rk}$, and at Release through its dummies' nullifiers, which count in $P_N$ if $\mathrm{chg}$ is hidden. If the adversary copies a sent $\mathrm{rk}$ into a cell of its own, the label is a listed one if $\mathrm{nf}$ and $j$ also agree, and otherwise unlisted. When $r$ is open, all trials and tests run on strings. ∎

**Lemma CC (many commitments).** Let $N$ commitments $`\mathrm{Com}_g(m_i;s_i)`$ be made in turn, each with a mask that is uniform given the past and is read nowhere else. Replacing them by draws from $D_g$ costs $C(N)$.

*Proof.* As in Appendix B of [the hash-node design](hash-node-design.md), the chain rule bounds the KL divergence between the challenger's histories by the sums of Lemma CH, one for each commitment. Here $N$ adds up a fixed cap for each key $g$, so the bound has mean at most $Np$ over the linear map. Apply Pinsker's inequality, and then Jensen's to average over the map. Given the history, a quantum adversary is in the same state in both games, so the bound holds for it too. ∎

A commitment may hold a key whose oracle rows we want to close, under a mask that comes from those very rows. Closing them makes the mask uniform, but the ideal world of K3 still reads the key through the commitment. For a classical adversary we carry the event "a query hit a closed input" through Lemma CC. A quantum query leaves no such event, and the next lemma takes its place. We use the halting rule S2 of [the oracle lemmas](../quantum-proofs/quantum-oracle-kit.md), with its ideal run $R_0$, and the words *unread* and *keyed* from the Lemma (close bound) of [the cell design's theorem](../zero-knowledge/cell-privacy-theorem.md).

**Lemma CK (keys inside commitments).** In a use of K3 with at most $B$ closes, let $R_0$ make $N$ commitments as in Lemma CC, whose messages may depend on the keys of the closes, and whose masks are never released. Let $R_1$ be $R_0$ with draws from $D_g$ in their place. Suppose that in $R_1$ every close is keyed, by keys with no value likelier than $p'$, and that given the view any one input is closed and unreleased with probability at most $vp'$. Then for a quantum adversary, and every event $E$ on its output and on the challenger's history,

```math
\vert P_L(E)-P_{R_1}(E)\vert\le 2\sqrt{2DTvp'}+B\sqrt{4T_1p'}+2C(N)+P_{R_1}(\mathsf{bad}).
```

*Proof.* By M0 each $`\mathrm{KH}_g`$ is a fixed function. Fix the words $\alpha$ of the linear map too, and leave their cell out of K3. Let $R_1$ also write down a mask for each draw $c$, uniform among those that commit the message to $c$, or zero if there is none. Nothing reads it. For a history $h$ with messages $m_i$ and values $c_i$, put $`\rho(h)=\prod_iP_{m_i}(c_i)/D_{g_i}(c_i)`$. The denominators are not zero, since each $c_i$ is an output of $`\mathrm{KH}_{g_i}`$.

The private tables are classical. We sample each part of an entry when it is first read, so that a mask is drawn at its commitment. So $R_0$ and $R_1$ take the same steps, except that a commitment splits a branch with weights $P_m(c)$ in one and $D_g(c)$ in the other. By induction, the state of $R_0$ on the branch $h$ is $\sqrt{\rho(h)}$ times that of $R_1$. Let $\tau$ be the statistical distance between their final histories. It bounds the change in probability of every event, and its mean over $\alpha$ is at most $C(N)$ by Lemma CC.

Let $A$ be the event that $\rho$ exceeds 2 at some time. Summing over the histories at which it first does gives $`P_{R_0}(A)\ge 2P_{R_1}(A)`$. Also $`P_{R_0}(A)-P_{R_1}(A)\le\tau`$, and so $`P_{R_1}(A)\le\tau`$.

Now let $`C^{*}`$ halt at the first bad step, and also as soon as $\rho$ exceeds 2. This is a function of its history, in both worlds of K3. World R of $`C^{*}`$ equals $R_0$ until it halts, and a halt ends the run, so that later rounds ask nothing (K8). On every branch that has not halted, $\rho\le 2$ and no open call of the challenger meets a closed input. So K3's $\alpha_s$ and $\beta_r$ are at most twice what the adversary's queries contribute to them in $R_1$. Hence $\sum_s\alpha_s\le 2Tvp'$, and $\beta_r\le 2T_1p'$ by part (i) of the close bound. K3 gives the first two terms, $\Delta$, and

```math
P_L(E)\le\Delta+P_{R_0}(E\vee\mathsf{bad}\vee A)\le\Delta+\tau+P_{R_1}(E)+P_{R_1}(\mathsf{bad})+\tau.
```

Average over $\alpha$, and apply the same to the complement of $E$. ∎

**Lemma VK (a viewer does not see the quorum).** Suppose that $\mathrm{fvk}$ is shown, and $\mathrm{aak}$ and $\mathrm{idx}$ are hidden. Then the account's kind, $\mathrm{kmax}$, $\mathrm{idx}$, $t$, $n$ and members may affect plans and success bits, through the wallet's tests (C.3). Apart from those tests, they are read only by the seed's oracle rows, by points that $\mathrm{vb}$ closes, by signatures and witnesses of Au, and by the message of $\mathrm{pol}$.

This is read off Appendix A, under SYM. What the tests show, such as whether $k\le\mathrm{kmax}$, is among the leaks of C.5. Of the other four kinds of reader, step 1 hides the first two, step 4 the third and step 5 the last. What they read stays in the names of serials, so it can still decide what repeats when randomness does (L3 and L7). Let the host of a 1-of-2 account prove Au twice for one transaction, with all randomness replayed. The proof repeats if the same member signed, and changes if the other one did. Likewise each member has its own hedge key, so whether a build repeats can depend on whose host makes it.

#### Ten steps

We first apply Lemma ML, at a cost of $\mathrm{col}$. After that, the cost of each step bounds the change in probability of every event on the adversary's view and the challenger's history. A halt is such an event, so we may add one early and bound its probability in a later game. The symbolic run answers without reading any unsent value.

**Step 1 (out-of-circuit keys): $K(n_s)+\mathrm{enr}$.** We use K3 once. As each hidden seed, key of $F$, $\mathrm{nk}$, $\mathrm{bl}$, $\mathrm{rcm}$ or mask seed is made, close its oracle row. This includes $k$, $\mathrm{km}$, $\mathrm{rcm}$ and $\mathrm{bl}$ for own and dummy notes, but the keys of payments wait for step 6. Nothing is closed under $\mathrm{dt}$, the keys below it, $\mu_s$ or a filler's randomness. Those calls, among them the ones that give $\mathrm{sd}$ and $\mathrm{sg}$, are left to step 5. Close, as points, the other calls that hold a hidden out-of-circuit key. Release a gate seed's row when Rule Gt sends it. Halt if two keys or two points meet, if an open call is closed, if a closed diversifier equals another of its account, if Lemma U1 fails, or if the adversary names a closed account's path. The halts that $K$ and $\mathrm{enr}$ do not cover are paid in step 2 and in $g$.

K3 applies because BLAKE3, the provers, the KEM, the signature and the hosts' branches read only values that key no such call. Each closed input holds its key in a position that the run and the other keys fix. For $\mathrm{idx}$ it is the nonce that is left when the others are struck from the sorted list. The keys are random draws or outputs with distinct names, so they are uniform given the view until they are released. A tag meets at most $n_s$ keys, as the proof seeds' tag may. That of $\mathrm{bl}$ meets $7n$, for $n$ addresses, $2n$ own outputs and $4n$ dummies.

The signing randomness needs E12. If $\mathrm{ck}$ is hidden, it is an output of the seed's row, named by the path and $\mathrm{tv}$, and it keys only the call that gives $\mathrm{sc}$. So its row is closed with the others, $\mathrm{sc}$ is uniform for each input, and a device's second run repeats a closed call. The digest of the request is closed as a point if the request holds a key of this step, at a position that the request's layout fixes. There is one such point for each approval. Its key is a $\mathrm{vb}$, $\mathrm{rcm}$, $\mathrm{bl}$ or $\mathrm{fs}$ (E12) and never a gate's seed, so the point is never released. The key $\mathrm{ck}$ is shown only with the seed, which brings $\mathrm{ZA}$ and the keys of the plan. Then the request holds no hidden key, and its digest is an open term. The call for $\mathrm{sc}$ is closed as a point if the device's bits are hidden, and otherwise $\mathrm{sc}$ is sent with its subterms. Whenever $\mathrm{sc}$ is closed, the digest is only an argument of a closed call. So from step 2 on, where the tables are indexed by terms, it is not computed. Two requests with one digest are a collision, counted in $\mathrm{col}$.

A closed index $\mathrm{idx}$ is now an entry of a private table. While it is hidden, it meets only the test on paths, which costs $P_ip$. Once it is sent, a command that simply names the path is outside the game (C.3). The challenger refuses it by terms, and on both sides alike, since EQ matches the index and a shown $\mathrm{ZA}$ is part of the pattern. The adversary can still reach the path through an enrollment of its own, if $\mathrm{H2}(\mathrm{enrol};\ldots)$ gives that index at an open input. Draw the $U$ closed indices at the start, as targets that are independent of the oracle at open inputs, and fix the oracle under all other tags. The adversary and the challenger make at most $T_1+n_s$ queries under the tag enrol, and at most $n_s$ inputs are tested. Lemma K2 of the oracle lemmas gives $\mathrm{enr}$. That lemma hands the targets to the attacker, so the bound holds for shown indices too.

If all the nonces of a closed account are shown, its index is open and is no such target. An enrollment that reaches it has a device's fresh nonce in its input. Either that nonce equals an earlier one, which $F$ gave at another input, or two inputs give one index under $\mathrm{H2}$. Both are collisions among the challenger's values, counted in $\mathrm{col}$.

**Step 2 (names and verdicts): $\mathrm{col}$ and part of $g$.** Index the private tables by terms. Draw masks, $\mathrm{out}$ fields and pads directly, so that nothing reads $V$, or the values $\mathrm{adr}$ and $\mathrm{fp}$ of a hidden $\mathrm{pk}$. Halt on a collision among public values of $\mathrm{KH}$, $\mathrm{B2}$ or $\mathrm{H2}$, or on a second opening of a credited $\mathrm{cm}$. These are found without $`s^{*}`$, which is not yet in use.

We can now answer the scan's trials from lists. For Own with $\mathrm{chg}$ hidden, an unlisted label gives a fresh note key, and Lemma Gam applies. A listed label with another $(\mathrm{cm},\mathrm{hdr})$ either unmasks the same value and fails, or gives a fresh $\mathrm{rcm}$ and passes with probability at most $g'$. Out is as in the cell design. When its test reads a dummy's name, we make that dummy as an unsent one, and count a hit in $P_N$. There are at most $4n$ dummies: with $\mathrm{ovk}$ hidden only a listed $\mathrm{rk}$ reaches the test, and with it shown only one account for each output does, barring a collision.

**Step 3 (completeness and randomness): $`n_s\,\mathrm{ab}+e_{\mathrm{coin}}`$.** When Tests 4 and 5 pass, a witness exists. Credited notes open under clause S1 of P, the host's path ends in the root that it proves on, the children pass Fit with the recomputed root, and Lemma Fit applies. A foreign child is refused by a test on the adversary's own string. We halt if a step fails anyway, or if an object with a hidden seed fails Fit at any parent, in Merge too. The challenger can then report success at once, and put off each proving step and device call until a sent value first uses it. After that, a build whose $r$ is closed meets strings only through $\mathrm{rk}$ until it is first sent (Lemma U1), so we also put off its open calls until then, Enc among them. If $r$ is open, the build is a function of sent values and of the command, and the challenger makes its calls for both symbolic runs. The hidden seeds of released steps are uniform, one for each name, so we replace their expansions by true randomness.

**Step 4 (simulation): $\varepsilon(4n)$.** By Lemma P0, replace each such released object by an output of Sim, once for each name. Inner steps, paths, unsent signatures, the class $k$, masks of cells, the sums $u$ and the $a_j$ now enter only names and the messages of commitments. Distinct terms give distinct digests, except in the events of $\mathrm{col}$, $`P_{\mathrm{sig}}`$ and $`P_{\mathrm{obj}}`$. The adversary's own steps, seals and paths are functions of sent data.

**Step 5 (KEM): $`C(9n)+e_{\mathrm{DK}}`$.** First apply Lemma CC to each $\mathrm{pol}$, $\mathrm{ow}$ and $\mathrm{pk}$ whose mask was closed in step 1. Then play the KEM game, with one wallet for each hidden $\mathrm{dt}$. Call Chal for each label that pays with $\mu_s$ and $\mathrm{dt}$ hidden, and answer In through Dec. This is allowed because only Enc and $G(\mathrm{note})$ read $\mu_s$, once for each label by Lemma U1. It costs nothing that $\mathrm{rk}$ may have been sent early, since the KEM game lets the adversary choose the labels. Every other listed $\mathrm{ct}$ is a filler or is open. An open one is tried as a string, by Dec under a hidden $\mathrm{dt}$ and by the real trial under a shown one. If it fails to decrypt, that is a verdict like any other, and step 10 makes it the same on both sides.

**Step 6 (payments' keys): $K(3n)$.** The note keys of these payments are now random draws. Use K3 on their rows, and on those of their $\mathrm{km}$ and $\mathrm{rcm}$. Unlisted pairs and memo tags are handled as in step 2.

**Step 7 (commitments and nullifiers).** There are four parts.

(i) Apply Lemma CC to $\mathrm{rk}$, the links, the unreleased gates and each $\mathrm{cm}$ whose mask step 1 or 6 closed, for $C(10n)$. This removes the policies, $u$, $a_j$, $v$ and $\rho$. The other closed values $\mathrm{cm}$ follow in (ii). After steps 2 to 4, only names read a gate $g_j$ until Rule Gt applies. So we make it then, as a real commitment if its seed is released and as a draw otherwise.

(ii) A hidden $\mathrm{pk}$ is still read by rows of $G(\mathrm{note})$, and by $\mathrm{cm}$ when $\mu_s$ is shown. A hidden $\mathrm{ow}$ is still read by the points $F(k;\mathrm{bl},\mathrm{ow})$ with $k$ disclosed, and by their $\mathrm{pk}$. Close those rows and points, and the rows of the keys below them: $k$, $\mathrm{km}$, $\mathrm{rcm}$ and $\mathrm{bl}$. On a hidden $\mathrm{pk}$, In now answers no to an unlisted pair, and we halt if the trial would have passed, or if a test finds a hidden $\mathrm{pk}$ or $\mathrm{ow}$ equal to a string. Each has probability at most $g'$ once the commitments are draws. The resampled masks are uniform, so Lemma CC replaces those commitments by draws, of which there are at most $n$ values $\mathrm{cm}$ and $2n$ values $\mathrm{pk}$. That leaves the hidden $\mathrm{pk}$ and $\mathrm{ow}$ as draws that nothing reads, so we bound the queries at closed inputs after that change. An input meets at most $2n$ keys, and the cost is $K(2n;\mu)+C(3n)$.

The rows of a $\mathrm{pk}$, and those of the keys below them, are released if its address is handed out later. By Rule X that needs a hidden $\mathrm{dt}$, and no payment to the address with a shown $\mu_s$, so those rows have served only trials. An $\mathrm{ow}$ that is hidden stays hidden. So the masks of the replaced commitments are never released.

(iii) The hidden keys $\mathrm{rcm}'$, $\mathrm{bl}'$ and $\mathrm{nk}'$ are now in no message, and are used on distinct leaves $\lambda$. A change note has one leaf for each rung at which it is mined. So there are at most $9n$ nullifiers, for $2n$ outputs, $2n$ further rungs, $4n$ dummies and $n$ outputs of the adversary's, and at most as many keys occur in their names. For one term $\mathrm{PRF}$, over those keys, $\mathrm{kn}$ becomes uniform for each name.

(iv) For another term $\mathrm{PRF}$, so does the mask that $\mathrm{kn}$ gives. By Lemma CC, for $C(9n)$, each such nullifier becomes a draw from $`D_{\mathrm{nf}}`$.

**Step 8 (early digests): $K(2n;\mu)$.** A digest such as $m$ may be sent before the fields below it. Use K3 on $\mathrm{B2}$, with those fields as the keys. An unsent $\mathrm{out}$ is uniform. An unsent closed $\mathrm{cm}$ or $\mathrm{rk}$ is a draw that nothing has read, since sending the fact $d$ or the digest $R$ would have sent it. Release a point once all the keys in it are sent. Pinned blocks are open arguments.

**Step 9 (tests): the rest of $g$.** The serials are now independent, each with its own distribution, and by Lemma U1 each pad is named once. So we can answer the remaining tests by terms. The challenger has become $`\mathrm{Sym}_\beta`$, and we call this game $I^\beta$.

**Step 10 (the two sides agree).** Fix the oracles. In $I^0$ and $I^1$, draw the serials, choices, spend keys, the ideal KEM's keys and Sim's randomness from one shared source, each when it is first sent. Both games run both symbolic sides on the same strings, so they halt, refuse and apply Rule Gt alike. They also make the same calls to the KEM's oracles. The calls of a build are made when it is first sent, on terms that EQ has compared, or else for both runs (step 3), and each game makes the trials under shown keys of both symbolic runs, which it needs to decide EQ. So an ideal test that reads the list of queries reads the same list. A released gate commits to equal amounts under a shared seed. Hence $I^0=I^1$. Lemma ML and steps 1 to 9 have moved each side by at most $\mathrm{col}+\delta$, which proves (a).

For (d), the steps used Build only through Lemma Hr and step 3.

For (b), let $S$ be the game of reading (a) with four changes. The challenger drops invalid data, by Tests 2, 4 and 5. Sending a signature or an object on $m_k$ sends $m$. The bijection preserves which serials are nullifiers of closed accounts. And the game halts as soon as either symbolic run finds such a nullifier out of place in valid data. Steps 1 to 10 apply to $S$ as they stand, since $m$ is an early digest and the halt treats the two runs alike. Until the halt, the game of reading (b) is $S$. So $P_0$ exceeds $P_1$ by at most $2(\mathrm{col}+\delta)$ plus the probability of a halt in $I^0$, and likewise with the sides exchanged.

In $I^0$ the two runs find the same nullifiers out of place, as in Lemma U2 of the cell design's theorem. A run recognizes a nullifier only if it is a sent serial, which the bijection matches, or an open term. An open one is a single term on both sides, and its account is closed on both or on neither, since a shown $\mathrm{ZA}$ makes $\mathrm{nk}$ an open term. And a string has a sent $m$ as its digest only if all the fields below $m$ were sent (step 8), in which case both patterns hold that term. So a halt is one that $`\mathrm{Sym}_0`$ finds.

To bound it, return to the game after Lemma ML, for another $\delta$, with the hosts inside the adversary and the device calls put off as in step 3. This adversary makes the transparent signatures itself, since they are functions of $X_0$ and the digest (A.1). It may hold $X_0$, because Theorem A uses no $`\mathrm{EUF}_X`$, and the bounds on Forge in B.10 and B.12 give it the transparent keys. A device then approves only when a signature or an object on $m_k$ is sent, which sends $m$. An approval follows a Build, and $m$ fixes the cell. So a nullifier that is out of place in valid data has no approval on that data's sighash, which is the event $I_3$.

For (e), each step bounds the change in probability of every event on the adversary's output and the challenger's history. The halts are such events.

- *Steps 1, 6 and 8* use K3 with the halting rule. The ideal run indexes its tables by names, and treats a test that finds a hidden key equal to a string as a bad step. There a key is unread until its row or point is released, and when that happens does not depend on its value. So the closes are keyed, as in Lemma BT of the cell design's theorem, and each use costs $K^{\mathrm q}$. Lemma K2 gives the quantum form of $\mathrm{enr}$, with the depth replaced by the number of queries.
- *Step 7(ii)* is Lemma CK, with $v=2n$, $p'=\mu$ and $N=3n$. Its bad steps are the halts that $K^{\mathrm q}$ and $g$ pay for.
- *Steps 2 and 9* and Lemma U1 compare strings with values that are fresh entries of private tables, or that are made from an unsent seed under an oracle fixed in advance. The adversary's state is independent of those entries and seeds, however it queries, so the classical counts stand. The term $\mathrm{col}$ is an event on the history.
- *Lemmas P0 and CC* are statistical, and concern only the challenger's classical messages.
- *Steps 3, 5, 7(iii) and 7(iv)* and part (b) are straight-line reductions, which simulate the oracles as in K6 of the oracle lemmas. The oracles that the ideal Dec of Theorem QM or QD reads are left out of K3 in steps 6 to 8, and $G(\mathrm{note})$ is not among them. The Dec of QD searches one of them as a whole. The two reductions to $\mathrm{PRF}$ search its database instead, at the cost of Lemma E in step 5 of that theorem's proof.
- *Step 10* fixes the oracles. After step 7(ii), In answers no at an address that is not handed, and at a handed one the ideal test reads only that address and the oracles. In QM the oracles depend on the list of all keys, so we draw that list at the start, and deal the keys out to the classes in the order in which these are first sent. In QD an address's matrix is resampled when it is issued. We undo that after step 5, by Corollary K3b of the oracle lemmas, since the tag $\mathrm{sg}$ is drawn at that moment, after at most $T_1+l$ queries. Both sides then send the same messages to the same adversary. ∎

#### Moving a released proof to another fork

Privacy has a consequence for safety. By Theorem H(b) of B.3, a chain that accepts a transaction holds the pinned block that was signed. For a slow account this may be block $p_1$ or $p_2$, so the same signatures would also serve on a fork that replaces only the later block $p_0$. Can someone who has seen just the released transaction move it to that fork? If they could, they would learn that its class is not 0, which Theorem P hides.

Take the game of C.3 in form (d) and reading (a), with equal commands and equal choices on the two sides. The adversary picks one Build as its target, at the time that it asks for it. This build has a single mask of all $c$ cells, with class $k$, input set $S$ and sighash $m$. Its *hosts* are the builder's and those that get a Share of it. Its *own commands* are Build, Log, Share, Approve, ProveP, ProveAu, Bump, Release, Delegate and Disclose on its session. Let $\tau$ be the moment before any of the last four first runs, toward any recipient. As in A.7, $T$ is a host's tip, and $x$ stops at the end of its branch.

Four conditions on the symbolic run ensure that the payment could just as well have been built and approved at $\tau$.

- **Va (sending time).** Every Log, Share and Approve on the build comes before $\tau$, and all own commands before $\tau$ succeed and send nothing. Until $\tau$, each host has $`T<x`$. At $\tau$, each has $T\ge p_0+10$, and $S$ is held at or below $h_0$ and unspent on its chain. If that chain holds block $h$, the inputs lie under $\mathrm{root}(h)$.
- **Vb (sharing).** The plan's accounts are closed. All randomness of own commands is fresh, hidden and never replayed. So $r$, the signing randomness and the seeds of P and Au are closed, under names that no other command repeats. The adversary gets no Share and no Delegate of Au, and none of the build's signatures, $\mathrm{msg}$ or Au objects below rank 21 is sent.
- **Vc (the log).** The request is new, and no request names its id. No other plan, log entry or mempool transaction with another txid meets $S$. Before $\tau$, only own commands name the build, its session or its objects. No Tell reads its entry, its session or the result of an own command. Between Build and $\tau$, no Restore, Clone, Rollback, Lose or Crash acts on its hosts, and no later command returns to a state from that interval.
- **Vd (the pinned blocks).** There is one block $B_0$ such that, at $\tau$, each host's chain holds $B_0$ at height $p_0$ and the approved block at $p_k$. Every Au step on the build that reads $M$, and every ProveAu after $\tau$, is asked on a chain with $B_0$ at $p_0$. All these chains agree at $p_1$ and $p_2$, as linked headers do unless a hash collides, so there is one fact $b$. A proof P made before $\tau$ is on the $\mathrm{root}(h)$ that its host has at $\tau$.

The adversary *wins* if these hold, all cell fields of the build are sent, and it outputs a chain that passes C0 to C5, accepts the transaction with sighash $m$, and holds a block other than $B_0$ at height $p_0$.

Let $e_H$ be the probability of the event form of Theorems A and H(b) of B.3, on the plan's accounts and for the approvals of masks only, for an adversary that also runs the hosts and holds the transparent keys. It includes collisions, forgeries and the terms for extraction, and counts all queries, online or not. Those terms rest on the recursion heuristic, and Theorem T4 of B.11 bounds them, without its term $e_X$, which pays only for transparent inputs.

**Corollary V (one fact, one fork).** Under the hypotheses of Theorem P, a classical adversary wins with probability at most $2(\mathrm{col}+\delta)+e_H$, where the counts include the commands that the proof adds and the check of the output chain. If the target is not picked in advance, the bound gains a factor $n$.

At the counts of C.9 that factor raises the work-independent term from $2^{-46}$ to $2^{-6}$. It costs 40 bits in the terms that are linear in the queries, and 20 in those that are quadratic.

The reduction below runs the adversary once, and reads only its commands and its output. So under the hypotheses of Theorem P(e) the corollary holds for a quantum adversary too, with $\delta^{\mathrm q}$ for $\delta$ and with $e_H$ taken against such adversaries. Theorem TQ of B.11 bounds the terms of $e_H$ for extraction, under its own hypotheses.

The four conditions leave out some ordinary events for a slow account: a host that crashes during the wait, a co-signer's host whose tip is below $p_0+10$ at $\tau$, a retry on the same inputs, and proving Au again under another pinned block.

The proof reads the game as follows. Idle succeeds and sends nothing. The orders of two builds that are first sent in one pair are coupled then, even if the builds were made in different pairs, as step 10 allows. And ProveP, Release, Bump, Delegate and Disclose do not test $k$, since times of release are arguments and the delay of a post-dated Release lies outside the game (E11). Release reads the pinned blocks only through the fact $b$, which covers all three.

*Proof.* For $k=0$ this is Theorem H(b). Let $k>0$, so that there is no transparent input, by device rule A4. We turn the adversary into one against Theorem P(d), which reads $\tau$ from the commands and $B_0$ from the chain fed to the builder's host.

It sends each own command before $\tau$ as the pair (command, Idle). At $\tau$ it repeats these commands in order, as pairs (Idle, command), with the same marks and fresh randomness. The plan is the same, except that it has class 0, the hash of $B_0$ and the new tip's hash. Every other command goes to both sides, each using its own build, entry and objects.

It stops with output 0 if one of the unequal pairs is refused, if a Log, Share or Approve on the build follows $\tau$, if any other plan names one of this plan's input leaves, or if a command or mark breaks Vb. Otherwise it outputs 1 exactly when all cell fields are sent and the chain passes C0 to C5, accepts $m$ and holds another block at $p_0$.

*On side 0*, Va to Vd make the added pairs pass EQ. They send nothing, and the early commands succeed by Va. The late ones succeed too. In form (d), Build takes $h$, the class and the inputs from the plan, so it does not matter if $`h<h_0`$ by then, and every account allows class 0. By Va, Vc and Vd, rule W2 finds $x>T$, the block $B_0$ at $p_0\le T-10$, the inputs free, and no entry named or met. The device checks read the same plan. The proofs have the same $\mathrm{root}(h)$ and pinned blocks, and Lemma Fit applies.

Before $\tau$, the entry and the session exist only on side 0, but no other command reads them (Vc, E5). At $\tau$, both sides hold an unsent entry with the same $S$, $x$, $\mathrm{pays}$ and label. Their sessions differ only in names, in $k$, and in the unsent $\mathrm{msg}$ and signatures. Map the names of one build to those of the other, and fix all other names. By Vb and Vc this bijection preserves distributions. The orders have one distribution and are coupled to be equal, and Rule Gt meets equal $a_j$. By Vd, the sides agree on $M$, $b$ and the term of the released Au. A later ProveAu runs on a chain with both approved blocks, and the other own commands do not test $k$. So every pair is accepted or refused as in the game with equal commands. Side 0 is that game, and outputs 1 whenever the adversary wins.

*Side 1* is a real run, with no simulated proof. The accounts are closed, so their policies are honest, with no leaked member, and each approval follows a Build on the challenger's hosts. A device that approves a mask with a nullifier of $S$ recomputes that nullifier (device rule A2), so unless a hash collides, the Build had that leaf as an input. Hence, when the output is 1, all such approvals are those made at $\tau$, of class 0 and on the hash of $B_0$. By Theorems A and H(b), a chain that accepts the transaction then holds $B_0$ at $p_0$, so side 1 outputs 1 with probability at most $e_H$. The two sides differ by at most $2(\mathrm{col}+\delta)$. ∎

### C.7 An observer of the chain, and shown keys

Most observers never see a mempool. They miss expired tries, repeated proofs and the parts of a join, and the seal should not bring any of these back.

For this case, let the challenger also run the relays, aggregators and miners. The adversary sees only final blocks. It may submit transactions, but gets no answer. It names, for both sides, what is mined where, and with which rung $j$ and stamp byte.

**Corollary (c) (chain only).** Suppose that the planners of A.3 succeed, that E16 holds or the in-circuit verifier is fully complete, and that EQ passes with certainty. Then Theorem P(a) holds with only the bare objects and the `top` objects, including those of range seals, counted as released. The leaks are:

- L1, without who received what;
- the heights and order of the transactions, and which share a seal;
- L3, L4 and L9 on the mined bodies, and L7;
- the bits of L2 that mined fields imply, so that $j>0$ shows a kept session and change of at least $`\mathrm{rung}_j`$.

When the leaks are stated in this way, on plaintext, the bound is that of Theorem P(b).

*Proof.* A seal is a function of its `top` object, whose rank is fixed (E10), and a block holds no cut, anchor or path. Apply step 4 to `top`, and go on as for (a). ∎

So a payment's history leaves only two traces. It can affect later plans, since W1 moves $c$, $h$ and the inputs. And it can affect the lag $t-h$, which the adversary names here, and which in practice marks slow signing, post-dating (C.8) or a repeat that an earlier try held back. The corollary does not cover relay rules R1, R2 and R7. For a seal that was made dishonestly, only Theorem P(b) remains.

A wallet that hires a server to scan gives away one key, and a user might also give one away long after making it. Table C3 says what the theorem gives in these cases.

**Table C3. Two further cases of shown keys.**

| Case | What shows | What stays hidden |
| --- | --- | --- |
| An account's $\mathrm{dtk}$ is shown. This is Theorem P(a) with $\mathrm{dt}$ marked and addresses handed at once. | Its arrivals, and a miner's mints to it, link and can be told from filler. Their contents show if $\mathrm{pk}$ is known. | Spends, change, $t$ and $k$, if nothing else is shown but addresses. A prover of P who also holds $\mathrm{dtk}$ reads all spends at its inputs' addresses. |
| A key is shown after it was made. | Its entry in Table C2, for the past as well. | The theorem does not say, since it takes marks only when a key is made. |

At levels B and S a host reads only ranges (L5), and its level acts through L2 and its plans. Level D, at which a host only watches, is outside Theorem P. With a passive server it is the first case of Table C3, together with the clause on a wallet's own detection server in [the cell design's theorem](../zero-knowledge/cell-privacy-theorem.md). That clause adds the verdicts of Dec to Test 1, for $T_1Up$ and the failure term $e_f$ of D.1 more. A server that omits receipts can also identify a nullifier (D.8), which is beyond the allowances of C.5. [The page on light wallets](../sets/cell-light-clients.md) has more on such servers.

### C.8 Release time

The bytes hide whether a payment was post-dated. Can its timing hide that too? A *prompt* payment takes the default height, a multiple of 8, and is sent as soon as it is requested. So it leaves at some moment in the *window* between blocks $h+10$ and $h+18$. A post-dated payment that is ready before the window opens can imitate this by waiting a random time.

The imitation cannot be perfect. A window that happens to last twice as long catches twice as many prompt payments, but no more post-dated ones, whose height was chosen in advance. So a payment in a short window is more likely to be post-dated, whatever the wallet does.

**Proposition T (release time).** Let blocks arrive as a Poisson process with fixed mean spacing $\theta$, and let prompt payments be requested at uniform times and signed without delay. An observer sees when blocks and payments appear. For a post-dated payment, of a slow quorum or of a joint session with one delay, every rule that always releases it is at statistical distance at least

```math
8^8e^{-8}/8!\approx 0.14
```

from a prompt release. Releasing at a uniform time in $[0,8\theta)$ after block $h+10$ meets this bound, for an observer who looks only at the times, measured from block $h+10$, of the release and of the later blocks.

*Proof.* Let $W$ be the length of the window, and $f$ the density of a sum of eight block spacings. For a prompt payment, $W$ and the offset of the release have the joint density $f(w)/(8\theta)$, on offsets below $w$. So its $W$ has density $wf(w)/(8\theta)$, while that of a post-dated payment has density $f$. The distance between these is

```math
\tfrac12\,\mathbb{E}\,\big\vert W/(8\theta)-1\big\vert=\mathbb{E}\,(W-8\theta)^{+}/(8\theta)=8^8e^{-8}/8!,
```

with $W$ drawn from $f$. Under the uniform rule, the joint density is $f(w)/(8\theta)$ on offsets below $8\theta$. Its distance from the prompt density is the probability that a prompt offset exceeds $8\theta$, which is the middle expression. Both joint densities keep their form with the eight spacings in place of $W$, and later spacings are independent of them. ∎

At 75 s per block, this is the delay of A.7, uniform up to 600 s. The difference that remains shows on chain. If payments are mined in the next block, a lag $t-h\ge 19$ has probability 0.14 for a post-dated payment and 0 for a prompt one. Among 20 post-dated payments, at least one has such a lag with probability 0.95. Real signing delays put prompt payments in that tail as well.

Earlier blocks can show more, because a post-dated payment also tends to be *requested* in a long window. A joint session takes the height $h_0+16$, so it starts between blocks $h-6$ and $h+2$. If sessions start at uniform times, the length of that earlier window has density $wf(w)/(8\theta)$, against $f$ for a prompt payment. The two windows are independent, so for an observer who looks at both, the uniform rule is at distance $1-(1-0.14)^2\approx 0.26$.

These figures assume that the payment is ready and its host online at block $h+10$, since the specified delay starts when the host acts. A joint session draws a single delay, but also waits for its peers. If their answers take $0.4\theta$ on average, [we compute](../../code/systems/sealed-cell-design/models/release_timing.py) that the distance in the lag $t-h$ alone is 0.14 with 2 parties and 0.17 with 16 (F.3, F.4).

The delay does not help against someone who knows when the payment was requested or last approved. They can see whether it was post-dated, and how many steps its Au took: 1 to 12, and 3 to 31 more for a join. Only the closing step has to wait for block $p_0$.

### C.9 Bits

To see which terms of Theorem P matter, take $n=U=q_m=2^{40}$, $n_s=2^{45}$, $B=2^{47}$, $q=2^{74}$, $l=2^{76}$ and $P_N=2^{88}$, with $P_d=2n^2$ as in the cell design. Each account is a wallet of the KEM, and one key may receive all $n$ payments. [A script](../../code/systems/sealed-cell-design/privacy_bits.py) computes the figures of this section, and [a second one](../../code/systems/sealed-cell-design/kem_losses.py) those for Module-LWE.

The terms $\mathrm{PRF}$, $`e_{\mathrm{coin}}`$ and $\mu$ have no numerical value for concrete BLAKE3. We estimate them in *model M*, in which its compression function is an oracle too. There we take $\mu=p$, and value each of the two PRF terms as $K(9n)$. We value $`e_{\mathrm{coin}}`$ as $K(4n)$, after the lemma on seeded randomness in [the cell design's theorem](../zero-knowledge/cell-privacy-theorem.md). That lemma needs a new seed for each attempt, which A.1 provides. The choice of $\mu$ matters: at $\mu=2^{-128}$, which is about all that collision resistance gives, the terms $K(\cdot;\mu)$ add about $1/4$ to the bound before the attacker makes any query.

The table gives $\log_2$ of the number of queries at which each part of the bound reaches 1. A *lasting* term counts all queries, including those of an attacker who studies the chain years later. An *online* term counts only those made before the challenger's last step. The lines for $`e_{\mathrm{DK}}`$ are for wrapped ML-KEM, and leave out its Module-LWE terms, which we price below. Their classical figures are from Theorem A of D.1, with $e_f$ counted twice, as for an ideal world that holds a key for each class. Their quantum figures are from Theorem QM of [the quantum proofs for delivery](../delivery/delivery-kem-quantum.md). *Two openings* of one ciphertext are the second term of $e_f$.

| Part of the bound | Queries | Classical | Quantum |
| --- | --- | --- | --- |
| Guessing hidden keys: the seven terms $K$ | Lasting | 209.0 | 101.7 |
| Enrollment, $\mathrm{enr}$ | Online | 215.0 | 106.5 |
| Collisions, $\mathrm{col}$ | Online | 127.5 | 84.1 |
| $`e_{\mathrm{DK}}`$: guessing the KEM's secrets | Lasting | 208.1, or 168.1 padded | 102.8 |
| $`e_{\mathrm{DK}}`$: decryption failures | Online | 129.8 | 64.4 |
| $`e_{\mathrm{DK}}`$: two openings, plain ML-KEM | Online | 123.5 | No such term |
| The same, in form S, plain or padded | Online | 121.3 | 82, estimated |
| Spend authority, $I_3$, in (b) only | Online | 125.0 | 62.0 |

The first line is close to the cell design's [211.5 and 103.1 bits](../zero-knowledge/cell-privacy-standard-mode.md). Its quantum figure rises to 163.5 if the depth is limited to $2^{40}$. It does treat BLAKE3 as stronger than its 128-bit target. If we grant the PRF only that target, the generic loss over $9n$ keys leaves 84 bits for each term, and 82 classical bits in the advantage.

The figure 208.1 uses Lemma M′ of D.1, which treats all payments at once. For padded ML-KEM, Lemma 3 of D.2 pays one hybrid for each key and payment, and we value its term for the expansion of seeds at $p$ per query. The estimate for form S takes its term to be cubic in the queries, as D.2 expects, and lies outside part (e). Lemma 2 of D.2 has the term for ML-KEM in form K. The terms for L34 are in Section 5 of the quantum proofs for delivery, and the classical ones for D87 in Section G of [the page on our diversified KEM](../delivery/lwe-diversified-addresses.md).

The last line is the figure of B.5, under the recursion heuristic. Part (b) also pays $\delta$ three times instead of twice, which costs the other lines less than a bit.

**The Module-LWE terms** are lasting too, and carry hybrid factors. As a rough model, let an advantage against Module-LWE be the reduction's work divided by the [core-SVP cost](../../conventions.md#lattices) at the block size of D.3, and count each query or call as one operation. For wrapped ML-KEM the block size is 877, which costs $2^{256}$ classical or $2^{232}$ quantum operations, and $n_Kn_1=2^{83}$. The classical term has the factor $`2\cdot 24\,n_Kn_1=2^{88.6}`$ by Lemma M′, or half of that in the padded form. It reaches 1 at about $2^{167}$ queries, or $2^{168}$ padded. In Theorem QM the factor $n_Kn_1$ lies under a root with the depth, and the reduction also makes the challenger's $l$ calls. That term reaches 1 at about $2^{67}$ sequential queries, or $2^{103}$ queries at depth $2^{40}$. It exceeds 1 from the start if the reduction takes the $4(T+l)^2$ multiplications of part (e). So for plain ML-KEM, at equal depth, these terms give out before the lasting lines of the table.

For L34 the payer's randomness has block size 624, and its hybrids run over addresses times payments to one address, $2^{80}$ here. The classical term then reaches 1 at about $2^{100}$ queries, and the rooted term of Theorem QD within about $2^5$ sequential queries.

These block sizes count the primal attack alone. At core-SVP rates a dual hybrid [costs](../../code/shared/lattice_prices.out) $2^{241.8}$ classical operations against ML-KEM-1024 and $2^{175.8}$ against L34's randomness, which lowers the classical figures to $2^{153}$, $2^{154}$ padded and $2^{93}$ queries. Each bit off the quantum cost takes one bit off the quantum figures for these terms, so at a cost below about $2^{229}$ the $2^{67}$ of Theorem QM falls under the table's line for decryption failures. All these figures are limits of the proofs in that model, and none is an attack.

**The work-independent term** of (a) is $2^{-46}$ at these counts, under wrapped ML-KEM with Dec as defined or in form S, or apart from the KEM's terms. It pays for the event that two 16-byte diversifiers of one account are equal. Under wrapped ML-KEM, decryption failures come next, at $2^{-53.8}$. The challenger's own calls count as queries in the KEM game, unless that game's Dec makes them, and this figure counts all $l$ of them. The KEM's other oracle terms add at most $2^{-95}$ each at those calls, or $2^{-90}$ in the padded form and in form S.

Outside the KEM, the next largest terms are $2^{-87}$ for altered memos, $2^{-94.3}$ for the proofs, $2^{-103}$ for collisions among the challenger's $l$ calls, and $2^{-104}$ for the commitments. The figure for the proofs is for true randomness and at most $2^{19.3}$ leaves each. For a single proof, $\varepsilon(1)$ is $2^{-117.4}$ for P, $2^{-116.8}$ for Au, and $2^{-116.4}$ for `rel` and `top`. The figure for the commitments is an average over the linear map. With the map fixed it is $2^{-84}$ instead, for all but a share of about $2^{-37}$ of the maps.

Under wrapped ML-KEM, and apart from its Module-LWE terms and the term of form K, the other terms are at most $2^{-128}$. An attempt to prove is abandoned with probability $2^{-64}$ and a prover makes up to 8, so if circuits and folds are complete, $`2n_s\,\mathrm{ab}`$ is $2^{-466}$ for provers. For a signer that gives up at the caps of B.12 it is $2^{-133}$. In model M, $`2P_{\mathrm{sig}}`$ is below $2^{-161}$. Each object sends a fresh key of at least 35 words, so $`2P_{\mathrm{obj}}`$ is below $2^{-2000}$. And $`2q\,\mathrm{fil}`$ is at most $2^{-163}$, its value for plain ML-KEM.

A quantum attacker with $2^{64}$ online queries adds $2^{-44.2}$ from the closes in the seven terms $K^{\mathrm q}$. It adds $2^{-47.4}$ from the four terms $\mathrm{col}$, by Lemma 3C of [the quantum tower theorem](../quantum-proofs/tower-quantum-theorem.md) with $l$ classical calls, and $2^{-85}$ from enrollment. With the diversifiers these come to $2^{-43.7}$. Guessing keys with the same $2^{64}$ queries outweighs them all, and brings the total to about $2^{-38}$, apart from the KEM. Under wrapped ML-KEM, however, the failure term exceeds $1/2$ at that many queries. That is a limit of the proof, which charges every query for all the wallets' keys.

### C.10 What the proof needs of the specification

The proof leans on seventeen details, most of them about what a wallet hashes, reads and sends. They are rules of Appendix A, as the proof reads them.

- **E1.** A wallet also tests Fit on each object that it makes (A.3). P and Au0 have the trapdoor branch.
- **E2.** $V$ is $\mathrm{H2}$ of the branch, the parameter text, the text of Build with the digest of the host's program, the tip's hash, $h$, $e$, $k$ and the pinned block's hash. It covers the accounts as in A.7, the home account and the account of each item. It covers the inputs' leaves and values, the own mask, $c$, the payments (whole address, value, text and whether they keep a record), the change, the $a_j$ and $X$. A joint $V$ adds the nonces and the layout, which lists all parties' masks. In any other transaction the own mask holds every cell. A mask's seed is $F(r;\mathrm{tag},\text{cell index})$, and a link's is drawn by the owner of its cell. The hedge key is $\mathrm{hk}$, or else one of the two values that A.6 derives from $\mathrm{vs}$ and $\mathrm{vr}$.
- **E3.** The masks of a joint transaction are intervals. The running sum at a border is computed from the masks, $c$, $e$, $X$ and $\mathrm{be}$, and any other sum is refused. The J and Arr objects stay with the joiner, $`\mathrm{lk}_0`$ is not opened, and only the proposer delays.
- **E4.** Whatever $k$ is, a read takes the headers from 8,256 blocks below its range, and all block roots.
- **E5.** W2 runs the device checks first, with the test of the fee share. In W2 and Release, "input" means a member of the plan's own input set.
- **E6.** An attestation's shadow cell is a Build with the $V$ of A.6, a fresh $\mathrm{rk}$ and $a_j=0$. A payer proof uses the root at the default height $h_0$, which is not below the first height of the branch, on a chain that holds the txid.
- **E7.** Enc is total and the KEM accepts an account's own $\mathrm{ek}$, so that $\mathrm{rk}$ is never drawn again. An address whose version the branch does not list is refused outright. All four instances meet this. A key from ML-KEM's key generation passes the check of FIPS 203, and Lift succeeds on every ciphertext (Lemma 1 of D.2). In D87 and L34 every string of the right length is a key, and Enc refuses only seeds that are not canonical.
- **E8.** Only Out reads the test for a dummy. Neither W1 to W3 nor the choice of what to record does, since own cells are found by a held nullifier or by Own.
- **E9.** A joint session has $k=0$, and at Agree its $p_0$ is at least 10 blocks below the tip.
- **E10.** The seal tests that its child is `top`, at the rank just below its own.
- **E11.** Release has no wait, apart from the delay of a post-dated payment. A host that asks again delays first, and then builds.
- **E12.** The key $\mathrm{ck}$ and the signing randomness $\mathrm{sc}$ are as in C.2, and $\mathrm{ck}$ keys no other call. No randomness that is derived under the spend key or a transparent key takes the request or its digest as an input. That of a transparent signature takes only the key and the digest that it signs (A.1). No delegate gets $G(\mathrm{prove};\ldots)$. A signer must also keep to three points.
  - Its prover reads only $\mathrm{ask}$, $\mathrm{kd}$, the set, $\mathrm{msg}$ and the masks. The set fixes the tests and caps, and nonces run $0,1,\ldots$. If their order depended on the request, S0 would fail, and a signature could show a delegate which text was signed.
  - The firmware's digest names the hardware model and not the unit. Otherwise a replayed draw would tell clones apart.
  - The request holds hidden keys ($\mathrm{vb}$, $\mathrm{rcm}$, $\mathrm{bl}$ and $\mathrm{fs}$), so its digest is made with $\mathrm{B2}$. Step 1 needs an oracle there, which BLAKE3 is not.
- **E13.** No host asks a node about a nullifier, not even for the check in Release. A payment is offered again only under relay rule R6, or by an act of the user.
- **E14.** Cache records are written at the ends of ranges, and a host reads its chain without gaps. The home account is a function of the request and the inputs. A mint's $V$ holds its value, payee and text, its nonce derives from $r$ by $F$, and it has $\mathrm{fs}=0$.
- **E15.** A session stores and sends the root with each object and $\mathrm{msg}$ with each signature, and compares them before Check.
- **E16.** The tower's provers test Fit on what they receive, and on the child of `rel` and `top`.
- **E17.** At Release and Send, the delay also hashes $m$. Otherwise two equal requests at one tip, with a replayed $z$, would wait equally long.

### C.11 Where the proof stops

The game leaves out:

- delays, transport, active servers, the fetching of memos, and the relay rules other than a wallet's repeated offers;
- self-tests, faults, showing an address on the device and rebuilding an account;
- changes of branch, the ML-DSA option and profile P2;
- showing a key after it was made, apart from the gates' seeds;
- showing $\mathrm{ck}$ alone, which never leaves the device and would give away the signing randomness.

Delays can leak under replayed randomness. The one before a Build cannot hash $m$, which does not yet exist, so two equal unattended requests at one tip then wait equally long.

In L2, the theorem counts what W1 to W3 decide as a leak, and only Lemma NI limits it. The wallet rules remove only part of the leak through co-signers' waits (item 4 of C.5). For a retry that is locked out after a lost log entry, we know no more than item 3 lists.

## Appendix D. Delivery and discovery

How does a note reach its payee, when nothing on chain may say who the payee is? The payer encrypts a seed to the address, and the wallet tries every ciphertext, accepting one only if it can repeat the encryption exactly. D.1 to D.5 are about the KEM. Most of its analysis is the cell design's, and the main new piece is a code that makes ML-KEM ciphertexts look like random bytes (D.2). D.6 to D.10 ask how little a wallet can read and still find all its payments.

In this appendix the hashes outside circuits, including those of FIPS 203, are random oracles on disjoint inputs. Attackers are classical unless we say otherwise.

### D.1 What the KEM must do

The slot of A.6 takes a *diversified labeled KEM*, DK. A wallet's detection key $\mathrm{dt}$, exported as $\mathrm{dtk}$, determines its KEM seed $\mathrm{sd}$. An address holds a 16-byte diversifier $d$, a 32-byte tag $\mathrm{sg}$ derived from $\mathrm{dt}$ and $d$, an encapsulation key $\mathrm{ek}=\mathrm{Addr}(\mathrm{sd},d,\mathrm{sg})$, and the address key $\mathrm{pk}$. A *label* $\mathrm{ad}$ names one action.

The payer encrypts a seed $\mu$ deterministically, as $c=\mathrm{Enc}(d,\mathrm{sg},\mathrm{ek},\mu,\mathrm{ad})$. In a *trial*, $\mathrm{Dec}(\mathrm{dt},c,\mathrm{ad})$ recovers $(d,\mu)$, recomputes $\mathrm{sg}$, and rejects unless encrypting again gives $c$. Both sides derive the note key $k=G(\mathrm{note};\mu,\mathrm{ad},d,\mathrm{pk})$. The wallet's whole test, In, runs Dec and then opens the note under $k$. Anyone who has $\mu$ can read $d=\mathrm{Lab}(\mu,c,\mathrm{ad})$ without $\mathrm{ek}$: in all four instances, the last 16 bytes of $c$ are $d$ xored with a mask derived from $(\mu,\mathrm{ad})$. A cell with no payee carries a *filler*, made by Fill.

We ask for the following properties.

- **DK1 (correctness).** On an encryption of any canonically encoded $\mu$ to an honest address, Dec gives the right answer except with probability $e_f$. This error includes the failure rate $\delta$, an average over keys, and terms for an attacker who searches for failures.
- **DK2 (privacy).** The attacker chooses the labels, and may run In *merged* over wallets, so that it does not see which wallet answers. Addresses show only their *class*, that is, which of them share $\mathrm{ek}$. A payment's $(c,k)$ looks like a filler and a uniform key.
- **DK2′ (privacy beside Dec).** The same holds when the attacker may run Dec, in the game below, and at most one address accepts a ciphertext under a label. The advantage $`e_{\mathrm{DK}}`$ in this game also bounds that in DK2.
- **DK3 (binding).** Beside one note commitment $\mathrm{cm}$, a pair $(c,\mathrm{ad})$ can be shown to pay only one $(d,\mathrm{sg},\mathrm{ek})$.
- **DK4 (constant work).** No early exit, branch, index, loop bound, division, variable-time instruction or operand class depends on a secret or decoded value, and $(d,\mu)$ is zeroed on rejection. ML-KEM's matrix sampling is excepted.
- **DK5 (no state).** There is no counter or limit on use. This holds as far as the bounds do, and we evaluate them with up to $2^{64}$ wallets and payments.

**The game for DK2′.** The attacker adaptively calls $\mathrm{New}(W)$ to create a wallet, $\mathrm{Issue}(W,d)$ to get an address, $\mathrm{Chal}(i,\mathrm{ad},\mathrm{pk})$ to have address $i$ paid, and $\mathrm{Dec}(W,\mathrm{ad},c)$. The $`j`$th call of Chal returns $(c_j,k_j)$, and we call $`(\mathrm{ad}_j,c_j)`$ a *challenge pair*. When Dec accepts one, it returns a placeholder instead of the seed.

In the world Real, Chal encrypts a uniform seed. In the world Ideal, an address is made from $d$ and its class alone, and Chal returns a filler and a uniform key. Dec accepts a challenge pair exactly when $W$ owns the address that was paid, and on other inputs it runs a test that does not depend on an address's owner. So a payment passes for a filler only while the answers at its label are withheld.

**Counts.** There are $q$ oracle queries, of which $q_1$ come before the last Issue, Chal or trial. These include the queries of New, Issue and Chal, but not those of Dec. There are $n_W$ wallets, $q_D$ trials, $n_F$ fillers and $n_C$ payments, with at most $n_1$ payments to one key and $m$ under one label. We write $p=2^{-256}$, $\mathrm{CR}$ for the probability of a hash collision, and $\mathrm{prf}$ for the advantage against the derivation of keys from $\mathrm{dt}$.

#### Plain ML-KEM

In plain ML-KEM (MK), a wallet has eight key pairs $`(\mathrm{ek}_j,\mathrm{dk}_j)`$, its *scopes*, and a secret function $\mathrm{scope}(d)$ picks one for each address. So there are $n_K=8n_W$ keys. Write $G_c$, $G_w$ and $G_m$ for $G$ under the tags `mk.coin`, `mk.wrap` and `mk.mask`. Enc derives ML-KEM's message $m'$ from the seed, encapsulates it, and wraps the seed under the shared key:

```math
m'=G_c(\mu,\mathrm{ad},d,\mathrm{sg}),\qquad(K,\mathrm{ct})=\mathrm{Encaps}(\mathrm{ek},m'),
```

```math
w=\mu\oplus G_w(K,\mathrm{ad}),\qquad x=d\oplus G_m(\mu,\mathrm{ad}).
```

The ciphertext is $c=(\mathrm{ct},w,x)$. In D.1 and D.2, $\mathrm{ct}$ means this inner ML-KEM ciphertext, and a *point* is an input $(\mu,\mathrm{ad},d,\mathrm{sg})$ of $G_c$. A fresh message gives any fixed $K$ with probability at most $\sigma=2^{-249}$. We take the following from [the cell design's delivery proofs](../delivery/cell-labeled-kem.md), under their names there.

- *Lemma M.* Let $\mathrm{pr}$ be the advantage, given $\mathrm{ek}$ and $m'$, in telling an encryption of $m'$ with uniform randomness from a compressed uniform vector. Then $\mathrm{pr}\le 3(\mathrm{MLWE}+\mathrm{PRF})$, the advantages against Module-LWE and against ML-KEM's expansion of seeds. The lemma also bounds $\mathrm{spr}$, the advantage, without Decaps, in telling $(\mathrm{ek},\mathrm{ct},K)$ from $\mathrm{ek}$ beside an encapsulation to a fresh key and a uniform $K$.
- *Theorem A.* MK meets DK1 and DK2′ with the following errors, given the bound $\sigma$ and that no three messages give one $\mathrm{ct}$ under a key (Step 1 in the proof of Lemma 3 in D.2). Here $e_f$ is for ideal, independent keys, and deriving them from $\mathrm{dt}$ adds $\mathrm{prf}$.

```math
e_f=(q_1+n_C)\,n_K\delta+(q_1+8n_C)^2\sigma,
```

```math
e_{\mathrm{DK}}\le\mathrm{prf}+e_f+(q_1+n_C)\,n_Wp+8q_D\sigma+2n_Kn_1\,\mathrm{spr}+4(q+n_C)\,mp.
```

- Its ideal Dec searches the list of queries to $G_c$. With a key for each class instead, the bound gains $e_f+8q_D\sigma$. By *Lemma M′*, the term in $\mathrm{spr}$ may be replaced by $`24\,n_Kn_1\,\mathrm{MLWE}+13\,q\,(n_K+n_C)\,p`$.
- *Theorem C(a).* MK meets DK3 by collision resistance alone. The commitment $\mathrm{cm}$ fixes $(\mu,\mathrm{ad},d)$, then $w$ fixes $K$, which fixes $(m',\mathrm{ek})$, and $m'$ fixes $\mathrm{sg}$.
- *Theorems F, P and KE* hold for any KEM with these properties. They cover, in turn, the safety of funds, the privacy of the delivery layer, and the privacy of a note's contents when the detection key is disclosed but $\mathrm{pk}$ stays hidden. Theorem P also asks that the ciphertext carry $d$ under a mask made from the seed and the label, as all four instances do. Theorems P and KE are stated for the cell design's keyed-data hashes. For this design's commitments, Theorem P of C.4 and Table C3 of C.7 take their place.

That page's Dec compares $(K,\mathrm{ct})$ where ours compares $c$. The two differ only on a message that fails to decrypt, which Theorem A's terms $e_f$ and $8q_D\sigma$ already cover. Theorem QM of [the quantum proofs for delivery](../delivery/delivery-kem-quantum.md) is the quantum form of Theorem A.

**The failure term.** The first term of $e_f$ pays for ML-KEM's decryption failures, and it is the same for the padded form. We [evaluate it](../../code/systems/sealed-cell-design/delivery.py) at $\delta=2^{-174.8}$, the rate that FIPS 203 gives for ML-KEM-1024, which is a heuristic estimate ([Barbosa et al.](https://eprint.iacr.org/2025/1562)).

| Wallets and payments | $2^{40}$ of each | $2^{64}$ of each |
| --- | --- | --- |
| The payments' part, $n_Cn_K\delta$ | $2^{-91.8}$ | $2^{-43.8}$ |
| Classical queries at which the term reaches 1 | $2^{131.8}$ | $2^{107.8}$ |
| Quantum queries at which its form in Theorem QM does | $2^{64.9}$ | $2^{52.9}$ |

The second term of $e_f$, for pairs of points, reaches 1 at $2^{124.5}$ classical queries. So with $2^{64}$ wallets the failure term gives out first. That is a limit of the proof, which charges every query for all $n_K$ keys.

#### Why an address carries a tag

A payer knows everything about its own ciphertext, so nothing in ML-KEM stops it from writing in a diversifier that the wallet never issued. Suppose that there were no tag. An attacker with two addresses, under different keys, could encrypt to the key of the first with the diversifier of the second. If one wallet owns both, that diversifier belongs to another scope, and the wallet rejects. If two wallets do, the diversifier falls in the first wallet's right scope one time in eight. So an acceptance shows that the owners differ. The tag stops this, because only the holder of $\mathrm{dt}$ can compute it for a new diversifier.

The same holds for KS, the wrapper in Appendix D of [the standard-parts design](standard-parts-design.md), which checks a 16-byte authenticator $t$ instead of encrypting again. In all three wrappers, $\mathrm{sg}$ is a direct input only of the encryption's randomness, of the address's fingerprint and, in KS, of $t$. Call an encryption of a fresh seed under a fresh label a *probe*.

**Proposition (the tag sg).** Take MK, its padded form MKs, or KS, with $g$ keys per wallet, where $g$ is a power of 2 and $n_K=gn_W$. Delete $\mathrm{sg}$, or replace it by a public function of $(d,\mathrm{ek})$. For (a) and (b) in KS, it is enough to do so in $t$. Put $\psi=\delta+n_K2^{-127}$.

(a) Let Ideal test issued addresses only, by searching the oracle queries or with one key for each class. A holder of one address can make $q_D$ calls of Dec such that the probabilities that some call accepts, in Real and in Ideal, differ by at least $1-(1-1/g)^{q_D}-2q_D\psi-\mathrm{prf}$.

(b) Let $g\ge 2$, and issue just two addresses, with distinct $d$. Consider the event that their keys differ, and that merged Dec accepts a probe with the $d$ of the second under the $\mathrm{ek}$ of the first. It has probability at most $\psi+\mathrm{prf}$ if one wallet owns both, and at least $1/g-\psi-\mathrm{prf}$ if two wallets do.

(c) A holder of a payer's outgoing viewing key $\mathrm{ovk}$ can test whether a recorded payment ($\mathrm{fs}=0$ in A.6) went to a given honest $\mathrm{ek}$, and errs with probability below $2^{-127}$. This part also holds if $\mathrm{pk}$ replaces $\mathrm{sg}$.

*Proof.* At cost $\mathrm{prf}$, make the keys and scopes uniform. Two keys then share their hash $h$ with probability below $2^{-248}$. A probe's message is uniform, so decapsulation under its own key returns $K$ except with probability $\delta$. Dec then recovers $d$, and every test but that of the scope repeats an equation of Enc.

Under another key the probe passes with probability below $2^{-127}$. In KS, the input of $t$ depends on $h$, so $t$ is fresh. In MK and MKs, either Dec recovers a fresh point, which passes with probability at most $\sigma$ (case (ii) in the proof of Lemma 3, D.2), or it recovers the probe's point, and two keys with distinct $h$ give one wrap $w$.

(a) Probe $\mathrm{ek}$ at $q_D$ distinct unissued diversifiers. Their scopes are independent, and Ideal accepts only on a failure or under another key. (b) In one wallet, distinct keys are distinct scopes. With two wallets, the first wallet's scope of the second $d$ is uniform. (c) The payer's record gives $\mathrm{pk}$, the seed and $d$. Run Enc at $\mathrm{ek}$ and compare; under another $h$ the wrap is fresh. ∎

So without the tag, Theorem A, Lemma 3 and Theorem 4 of D.2, and the standard-parts design's Theorem A for KS all fail, at the step that rejects unissued diversifiers. By (b), for $g\ge 2$ no other test in Ideal would restore DK2′, since merged answers in Ideal show only classes. Parts (a) and (b) do not extend to DK2, because In also needs the wallet's $\mathrm{pk}$ at $d$, but our bound for DK2 goes through DK2′.

Nor can $\mathrm{pk}$ do the tag's job. A server that scans for a wallet must run Dec from $\mathrm{dt}$ alone, and Theorem KE needs $\mathrm{pk}$ hidden from it. The proof for [our diversified KEM](../delivery/lwe-diversified-addresses.md) uses the tag at the same step, and also to keep an address's matrix unread until it is issued (Games 2 and 3 of Theorem 1 there).

### D.2 Padded ML-KEM

An ML-KEM ciphertext does not look like random bytes, because of the way it is compressed. It is a pair $\mathrm{ct}=(u,v)$, in which $u$ consists of 1,024 residues modulo $Q=3329$, each compressed to 11 bits. Of the 2,048 compressed values, 1,281 have two preimages and the rest have one. These *heavy* values make up 77% of the entries of a ciphertext, against 63% of those of a random string. So MK cannot use random bytes as a filler, and encapsulates to a throwaway key instead.

Padded ML-KEM (MKs) removes the bias. It undoes the compression of $u$, choosing at random between the two preimages of a heavy value, which turns compressed uniform residues back into uniform ones. Then it converts those base-$`Q`$ digits to bits. This is also the approach of Kemeleon, by [Günther, Stebila and Veitch](https://eprint.iacr.org/2024/1086). The encoding in their paper takes 1,658 bytes and rejects some ciphertexts, and their Internet-Draft, *Kemeleon Encodings*, has a variant that rejects none. Ours takes 1,688 bytes and also rejects none, so Enc never has to retry.

#### The code

The code is defined in A.6, and is easiest to follow in the direction of decoding. The function Unc reads a string $X$ of 13,504 bits. It takes the first 192 as a state $z$, and the rest in 256 steps. Each step appends 52 bits $t$ to the state, and divides by $M=Q^5$ to get a quotient $a$ and five base-$`Q`$ digits. Four digits are entries of $l$, the uncompressed $u$. The fifth, $y$, selects a 5-bit entry $v$ by the interval in which it lies. That interval starts at $s(v)$ and has length $f(v)$, which is 105 at $v=0$ and 104 otherwise, just the number of residues that compress to $v$. The position within the interval is not needed, so it goes back into the state:

```math
z'=f(v)\,a+y-s(v).
```

Thus Unc turns $X$ into $(l,v,z)$, with a final state $z$ of a little over 240 bits. To encode, $\mathrm{Lift}(\mathrm{ct},\beta,\tau)$ picks $l$ by 1,024 bits $\beta$, and picks $z$ by 448 bits $\tau$, below a bound $B$ that depends on $v$. Enc derives $(\beta,\tau)$ from its point by the oracle $G_l$, which is $G$ under the tag `ms.lift`. It runs Unc backward to get $X$, and outputs $c=(X,w,x)$.

Let $D_c$ be the distribution of a compressed uniform vector, and let $h$ be the SHA3-256 hash of $\mathrm{ek}$. [A script](../../code/systems/sealed-cell-design/delivery.py) runs the code, and checks by exhaustion the facts about compression that the next proof uses.

**Lemma 1 (the code).** (a) Unc is injective, and every output of Lift, on any $\mathrm{ct}$, has a preimage under Unc.

(b) If $\mathrm{ct}$ is drawn from $D_c$ and $(\beta,\tau)$ is uniform, then $X$ is within statistical distance $\varepsilon=2^{-182.5}$ of uniform.

(c) For honest wallets, except with probability $`\xi'=n_W^2\,2^{-382}`$ over the keys, tags and oracles, no pair $(\mathrm{ad},c)$ is an output of Enc at two addresses whose keys have distinct $h$.

So $n$ payments cost $n\varepsilon$, which is $2^{-142.5}$ at $n=2^{40}$ and $2^{-118.5}$ at $n=2^{64}$. Part (c) will give each pair $(\mathrm{ad},c)$ at most one owner. For keys from seeds that the attacker picks we have DK3 instead.

*Proof.* (a) A step can be inverted. Dividing $z'$ by $f(v)$ gives $a$ and $y-s(v)$. With the other digits these give $2^{52}z+t$, and so $z$ and $t$. Lift's bound starts at $2^{192}$, and each step takes it from $B$ to $B'=f(v)\lfloor 2^{52}B/M\rfloor$. If $`z'<B'`$, then $`a<\lfloor 2^{52}B/M\rfloor`$, so $`2^{52}z+t<2^{52}B`$ and $`z<B`$. Lift picks the last state below the last bound, so the first state is below $2^{192}$.

(b) Compression to 11 bits has one preimage or two adjacent ones, so $l$ is uniform, and $(l,v)$ has probability $P=\prod_i f(v_i)/Q^{1280}$. Without the floors, the last bound would be $2^{13504}P$. The floor in step $i$ loses a share of at most $M/(2^{52}B_i)$, and $B_i$ is least when every $f$ is 104. Summing, $`B\ge(1-\eta)\,2^{13504}P`$ with $\eta=2^{-182.52}$. Since $`B<2^{246}`$, each $z$ has probability at most $(1+2^{-202})/B$. So every string has probability at most $2^{-13504}(1+2^{-202})/(1-\eta)$.

(c) Fix two wallets, perhaps equal. We bound the expected number of cases $(\mathrm{ad},\mu_1,d_1,\mu_2)$ that give equal outputs. Equal $x$ fixes $d_2$, and each $d$ fixes its tag and key. Since $h_1\ne h_2$, the pairs $(K_1,r_1)$ and $(K_2,r_2)$ of shared key and encryption randomness are uniform, and independent of each other, of the matrices and of the noise oracle. The wraps agree with probability at most $p$ in the $2^{896}$ cases with $\mu_1\ne\mu_2$, and $2p$ in the $2^{640}$ others. So we expect fewer than $2^{641}$ cases to remain, and at most $2^{385}$ with $\mu_1=\mu_2$. In these, $(l,v,z)$ must agree too.

Suppose that the two inputs of $G_l$ differ. Then $(\beta_2,\tau_2)$ is fresh, and $z$ agrees with probability below $2^{-242}$, since $B>2^{242.1}$. If $r_1\ne r_2$, the error on $u_2$ is also fresh. An entry of $l_2$ then takes a fixed value with probability at most $3/8$, so $l$ agrees with probability below $2^{-1448}$. The case $r_1=r_2$ has probability $p$, and there $\beta_2$ must agree with $\beta_1$ at every heavy entry of $u_1$. Over its error, an entry fails to be heavy with probability at most $3/8$, so this has probability at most $`(11/16)^{1024}<2^{-553}`$. The total is below $2^{-409}$.

Suppose that the two inputs are equal. Then $\mu_1=\mu_2$ and $d_1=d_2$, so the wallets differ. Their tags agree with probability $p$, which leaves $2^{129}$ cases. If $r_1\ne r_2$, then $u$ agrees with probability at most $`(5/8)^{1024}<2^{-694}`$. If $r_1=r_2$, which has probability $p$, the two matrix seeds agree with probability $p$, and otherwise $u$ agrees with probability below $2^{-858}$, by the proof of Lemma X in [the quantum proofs for delivery](../delivery/delivery-kem-quantum.md). The total is below $2^{-382.9}$.

The count needs only that the matrix seeds, matrices and tags are uniform, so it holds in both Real and Ideal. ∎

#### Two faster ways to run Dec

As defined, a trial decapsulates and encrypts again under each of eight keys. A.6 allows two shortcuts.

*Form K* uses only the standard's calls. Instead of encapsulating again, it tests that $K$ is the first half of $\text{SHA3-512}(m'\Vert h_j)$, and that Lift gives $(l,v,z)$.

*Form S* uses our own code for K-PKE, the encryption scheme inside ML-KEM. Under each key it decrypts $\mathrm{ct}$ to a message $m_j$, derives $(K,r)$ from $m_j$ and $h_j$, and goes on to $\mu$, $d$ and $m'$. Scope $j$ is a *candidate* if $m'=m_j$ and $\mathrm{scope}(d)=j$. It then picks the least candidate's cached matrix without branching, encrypts once, and compares Lift with $(l,v,z)$. With no candidate, it does the same work at scope 0 and rejects.

**Lemma 2 (the forms).** (a) For classical queries and honest keys, form K accepts all that Dec accepts, except with probability $e_f+q_D\sigma$. It accepts more with probability at most $\kappa$, the bound of Theorem QK in [the quantum proofs for delivery](../delivery/delivery-kem-quantum.md).

(b) If form S accepts $(j,d,\mu)$, then Enc gives $c$. For $q_1\ge2^{11}$, form S and Dec differ at some trial with probability at most $18q_1^2\sigma+q_D\sigma$, even at wallets whose detection keys the attacker picks.

*Proof.* (a) All scopes read one $\mathrm{ct}$. At each scope, form K and Dec are MK's two tests on $(\mathrm{ct},w,x)$, each joined with the same test of Lift. If form K passes where Dec does not, then $K$ matches although $m'$ does not encrypt to $\mathrm{ct}$, which is the event that the proof of Theorem QK bounds. If Dec passes where form K does not, then $m'$ encrypts to $\mathrm{ct}$ and fails to decrypt. At points that have been read, in the sense of (b), this is the first term of $e_f$. The others cost less than $\sigma$ for each trial, as shown there.

(b) If the lifts are equal, then $\mathrm{ct}$ is the encryption of $m'$ under $`\mathrm{ek}_j`$. Since $K$, $\mu$ and $d$ were computed from $m_j=m'$, Enc reproduces $w$ and $x$, and by Lemma 1(a) it reproduces $X$. Decaps then returns $K$, so Dec's test passes at $j$.

Conversely, let Dec's test pass at scope $j$, at a point with message $m'$. If $m'=m_j$, then Decaps returns the $K$ of form S, the two forms compute the same point, and $j$ is a candidate at which the test of form S would pass. So the forms differ only in two events. In event F, a scope passes Dec's test although $m'\ne m_j$. In event T, there are two candidates.

Write $G'$ for SHA3-512 inside Encaps, $K(m,h)$ for the first half of $G'(m\Vert h)$, and $J$ for ML-KEM's rejection hash. A *name* is a pair $(d,\mathrm{sg})$, and a wallet *has* it if $\mathrm{sg}$ is its tag at $d$. We fix all oracles but $G_c$, which fixes the keys, tags and scopes of all $2^{256}$ possible wallets, and let the attacker read these oracles for free. Among $2^{256}$ independent events, 160 of probability $p$ occur with probability at most $`1/160!<2^{-945}`$, 1,024 of probability at most $160p$ occur with probability at most $`160^{1024}/1024!<2^{-1270}`$, and 2,048 of probability at most $480p$ with probability at most $`480^{2048}/2048!<2^{-1338}`$. Outside a share $p$ of the oracles, the following hold.

1. *At most three messages give one $\mathrm{ct}$,* under any matrix seed, vector $t$ and digest $h$. Two messages with the same encryption randomness differ in $v$. Four with distinct randomness have independent errors on $u$, and agree there with probability at most $(5/8)^{3\cdot1024}$. There are fewer than $2^{1532}$ choices of the seed, $h$ and the messages, which gives $2^{-551}$.
2. *At most 159 wallets have one name, and at most three have two given names with distinct $d$.* The first claim has $2^{384}$ cases. For the second, four wallets and two names can be chosen in fewer than $2^{1787}$ ways, and the eight tags match with probability $2^{-2048}$.
3. *For each $h$ and $\mathrm{ad}$, at most 1,023 messages $m$ give one value of $G_w(K(m,h),\mathrm{ad})$.* First, $G_w(\cdot,\mathrm{ad})$ takes no value 160 times, in $2^{512}$ cases. Given that, each message gives a fixed value with probability below $160p$, independently, in $2^{768}$ cases.
4. *For each wallet, scope and $\mathrm{ad}$, fewer than 6,144 messages are bad.* Call $m'$ *bad* if its encryption $\mathrm{ct}$ decrypts to another message, and yet $G_w(\cdot,\mathrm{ad})$ takes one value on $K(m',h_j)$ and on the output of Decaps. Fix everything but $K$ and $J$, and group the messages by $\mathrm{ct}$, at most three to a group. The output of Decaps is $J$ at $\mathrm{ct}$, or $K$ at another message of the group. So $m'$ is bad with probability below $160p$, a group holds a bad message with probability below $480p$, and different groups are independent. In each of $2^{515}$ cases, fewer than 2,048 groups have a bad message.

Call a point *read* once the attacker, New, Issue or Chal has queried $G_c$ there, so that at most $q_1$ points are read. Answer the trials by Dec, but let a scope fail if its point is unread. This game uses $G_c$ only at read points, so each value is uniform when it is first read. It agrees with the real games until F or T occurs at read points, or some trial has an unread point that passes Dec's test or is a candidate. An unread point passes only if its message encrypts to $\mathrm{ct}$, and is a candidate only if its message is $m_j$. By fact 1 that costs $3p+p$ at each scope, and $32q_Dp\le q_D\sigma$ in all.

In event F, Enc reproduces $w$, so $m'$ is bad for a wallet that has the point's name. By facts 2 and 4, a point costs at most $`159\cdot6144\,p<2^{13}\sigma`$ when it is first read.

In event T, the two candidates have distinct scopes, and so distinct $d$. Both points have the trial's label and names of the trial's wallet, and both give $w$ as $\mu\oplus G_w(K(m',h),\mathrm{ad})$. When the later one is first read, the earlier point and the wallet fix $w$, and the wallet fixes $h$. By facts 2 and 3 a pair costs at most $`3\cdot1023\,p<24\sigma`$, and there are at most $q_1^2/2$ pairs.

The sum is $12q_1^2\sigma+2^{13}q_1\sigma+q_D\sigma+p$, which is within the bound once $q_1\ge2^{11}$. The proof never reads the lift, so it also serves form S of plain ML-KEM. ∎

We [compute](../../code/delivery/delivery-kem-quantum/bounds.py) $\kappa$ at two sets of counts. With honest keys, $2^{64}$ wallets, payments and queries, and $2^{128}$ trials, it is about $2^{-49}$, and it reaches 1 at $2^{84.8}$ quantum queries. If $2^{74}$ trials are all under keys that the attacker picked, it is about $2^{-19}$. The bound of (b) reaches 1 at about $2^{122}$ queries. We expect its quantum form to be a collision term $q_1^3\sigma$, which reaches 1 at $2^{83}$, constants aside. The harm in (b) is that a payer could craft a ciphertext whose delivery it can prove, although the wallet rejects it (event I8 of [the cell design's specification](cell-specification.md)).

The lemma compares the forms only as functions. Form S holds the raw decryptions and the candidate bits, which ML-KEM's transform exists to hide, so it leans on constant work more than form K does. DK4 must cover $`\mathrm{dk}_j`$, $m_j$, $K$, $r$, $\mu$, $d$, $\mathrm{sg}$, the candidate bits, the recomputed $\mathrm{ct}$, and both directions of the code with $\beta$ and $\tau$. DK4 must also cover $h$ and the vector $t$ of the *public* key, which identify the payee's key in Enc and the chosen scope in form S. The time to sample ML-KEM's matrix typically depends on the public key as well, as [Arriaga, Barbosa and Jarecki](https://eprint.iacr.org/2025/1399) explain, and DK4 leaves that uncovered in our wrapper. Neither form is a validated use of FIPS 203.

#### Privacy

We would like to say that MKs is private because it only recodes MK. But a reduction needs $(\beta,\tau)$, both to recode a challenge and to test a lift, and these come from the secret seed. So we first prove MK private in a game that hands them over.

**The game MK+** is the game of D.1 for MK, with uniform 32-byte seeds and these changes.

- New shows the wallet's eight public keys, and Issue gives $\mathrm{sg}$ and $\mathrm{scope}(d)$.
- Chal also gives $(\beta,\tau)$, the value of $G_l$ at its point.
- $\mathrm{Dec}(W,j,\mathrm{ad},c)$ decapsulates under key $j$ alone, so a trial is at most eight calls. It accepts if $\mathrm{scope}(d)=j$ and Enc gives $c$, and then returns $(d,\mu,\beta,\tau)$, with the placeholder for $\mu$ on a challenge pair.
- Fill draws $\mathrm{ct}$ from $D_c$, with uniform $w$ and $x$.

In Ideal, the $n_K$ keys are independent outputs of ML-KEM's key generation, and tags and scopes are uniform. Chal returns a filler with uniform $k$, $\beta$ and $\tau$. A challenge pair (the first, if one repeats) is accepted only at its payee's key, with the $(\beta,\tau)$ that Chal gave. Every other call is answered by the search in step 2 below.

**Lemma 3 (privacy in MK+).** Against classical queries, MK+ meets the bound of Theorem A with $`2\,\mathrm{pr}+qp`$ in place of $\mathrm{spr}$:

```math
e_{\mathrm{DK}}(\text{MK+})\le\mathrm{prf}+e_f+(q_1+n_C)\,n_Wp+8q_D\sigma+2n_Kn_1(2\,\mathrm{pr}+qp)+4(q+n_C)\,mp.
```

The idea is that whoever makes an acceptable ciphertext has almost surely queried $G_c$ at its point. So Dec can be answered from the list of queries, with no secret key, and then Module-LWE replaces the challenges one by one. Names, $G'$ and $K(m',h)$ are as in the proof of Lemma 2, and $G_k$ is the oracle that gives note keys.

*Proof.* *Step 0: one challenge.* For a distinguisher with $q$ queries to $G'$ and no Decaps, $(\mathrm{ek},\mathrm{ct},K)$ is within $`2\,\mathrm{pr}+qp`$ of $\mathrm{ek}$ beside a draw from $D_c$ and a uniform key. To see this, draw $K$ and the encryption randomness privately, which changes nothing until $G'(m'\Vert h)$ is queried. Replace $\mathrm{ct}$ by a draw from $D_c$, paying $\mathrm{pr}$ for the output and $\mathrm{pr}$ for that query. Now $m'$ is unused, so the query has probability at most $qp$.

*Step 1: keys.* At cost $\mathrm{prf}$, make the key seeds, scopes and tags uniform and independent. At cost $n_Cmp$, let Chal take its seeds from $m$ distinct values drawn beforehand for each label. Let Guess be the event that, before the last call, the attacker queries $G_c$ at a name of a wallet that has not issued it, or Issue returns a name of a second wallet. Outside Guess, every queried point with an issued name was queried after the issue, and belongs to one key.

Now fix all keys, and all oracles but $G_c$. For all but a share $n_K2^{-459}$ of these oracles, every key has two properties. First, $K(\cdot,h)$ takes no value 128 times, which gives the bound $\sigma$; each of $2^{256}$ values does so with probability at most $2^{-716}$. Second, no three messages give one $\mathrm{ct}$. Two messages with the same encryption randomness differ in $v$. Messages with distinct randomness have independent errors on $u$, and each meets a fixed $u$ with probability at most $`(5/8)^{1024}<2^{-694}`$. So each of $2^{766}$ triples collides with probability at most $2^{-1388}$.

The same share serves for ML-KEM-768 and ML-KEM-512, which compress $u$ to 10 bits. For all but a share $2^{-788}$ of their matrices, $\mathrm{ct}$ fixes the encryption secret, and no secret has probability above $2^{-859}$ (Section 2 of [trial decapsulation](../delivery/trial-decapsulation.md)). So a triple collides with probability at most $2^{-1718}$.

*Step 2: no secret key.* In game J0, challenge pairs are answered as in Ideal. On any other call, Dec searches the points that the attacker has queried, with this label and with a name that $W$ was the first to issue, at scope $j$. It takes the first one that encrypts to $c$ and returns its $d$, its $\mu$ and its value of $G_l$, or rejects if there is none. Outside Guess, a point that only Chal has queried encrypts only to its own challenge pair, so the search can leave it out.

J0 uses no unissued tag, so Guess has probability at most $q_1n_Wp$ there. Call a point *read* if the attacker or Chal has queried it. Outside Guess, the real answer differs from that of J0 only in three cases, each of which we bound in J0.

(i) *The message of a read point fails to decrypt under some key.* It is uniform when first read, and the keys' failure rates sum to $n_K\delta$ on average, so this costs $`(q_1+n_C)\,n_K\delta`$. Otherwise, if a read point encrypts to $c$ under key $j$, then Decaps returns its $K$, and the real test recovers that point and accepts with the same $(\beta,\tau)$. This covers a challenge pair at its payee's key.

(ii) *The real test accepts at a point that is not yet read,* as it would have to at an unissued $d$. The point is fixed before its message $m'$ is drawn, and $m'$ must encrypt to $\mathrm{ct}$ under $`\mathrm{ek}_j`$. At most two messages do, whether or not they decrypt correctly. So a call costs $2p\le\sigma$, and all calls cost $8q_D\sigma$.

(iii) *Two read points give one pair $(\mathrm{ad},c)$.* This covers a repeated challenge pair and, with (ii), a challenge pair accepted at another key. Outside (i), the later point's $K(m',h)$ must equal the decapsulation of the earlier $\mathrm{ct}$ under the later point's key, a value fixed before that point is read. So a pair costs $\sigma$, and all pairs at most $(q_1+n_C)^2\sigma$.

Cases (i) and (iii) together are within $e_f$, and J0 uses no secret key.

*Step 3: challenges.* Let Hit be the event that the attacker queries $G_c$, $G_m$, $G_l$ or $G_k$ at one of the drawn pairs $(\mu,\mathrm{ad})$. We make three more changes.

- In J1, Chal draws $m'$, the mask on $d$, $(\beta,\tau)$ and $k$ privately. Each of the four oracle inputs holds $(\mu,\mathrm{ad})$ and serves one challenge, and the search reads $G_m$ and $G_l$ only at the seeds of the attacker's points. So J0 and J1 agree until Hit.
- In J2, each challenge's $(\mathrm{ct},K)$ is a draw from $D_c$ and a uniform key. We use step 0 once for each key and each index of a payment to it. The reduction shows its $\mathrm{ek}$ at New, and makes everything else from public keys. The search adds one query to $G'$ and one to $G_w$ for each query to $G_c$, so each of the two still meets at most $q$ inputs. The cost is $`n_Kn_1(2\,\mathrm{pr}+qp)`$, for any event that the reduction can test.
- In J3, $w$ is uniform. Draw the $m$ values of $K$ for each label beforehand. J2 and J3 agree until $G_w$ is read at one of them, under that label and outside its own challenge, or until two that Chal uses under one label are equal. In J3 this has probability at most $`(q+n_C)\,mp`$.

J3 is Ideal. It uses no drawn seed, so Hit has probability at most $qmp$ there. We pay for the steps from J1 to J3 twice, once for the output and once for Hit. The terms in $mp$ then sum to $`3(q+n_C)\,mp`$. Since $q\ge n_K$, a fourth such term covers the share of oracles set aside in step 1. ∎

**Theorem 4 (privacy of padded ML-KEM).** With Dec as defined in A.6, MKs meets DK2′ against classical queries, with

```math
e_{\mathrm{DK}}(\mathrm{MKs})\le e_{\mathrm{DK}}(\text{MK+})+2\xi'+n_C\varepsilon+q\,n_Fp+n_Cn_K2^{-10000}.
```

Form S adds the bound of Lemma 2(b) twice, for $q_1\ge2^{11}$, and form K adds $\kappa$ twice. The classes are the scopes, $e_f$ is that of MK, and DK3 holds as in Theorem C(a). Fillers are uniform strings, and the probability $\mathrm{fil}$ that Dec accepts one is at most $2^{-13000}$.

*Proof.* We give a straight-line reduction to MK+. It recodes each challenge by Lift. On a trial it runs Unc, compresses $l$ to recover $\mathrm{ct}$, calls Dec on $(\mathrm{ct},w,x)$ at each key, and tests that Lift gives $(l,v,z)$ under the $(\beta,\tau)$ returned. By Lemma 1(a) this is the test that Enc gives $c$, so Real is simulated exactly wherever Dec returns a seed.

Suppose that Dec returns the placeholder. If the test fails, then the real Dec rejects too, since Enc is a function of its point. If it passes with the $(\beta,\tau)$ that Chal gave, then the input is the challenge pair. It never passes with another $(\beta,\tau)$ in Ideal, so in that case the reduction stops with whichever output is likelier in Real than in Ideal, at no cost.

In Ideal, a challenge's $\mathrm{ct}$ is drawn from $D_c$. A key has only $2^{256}$ encryptions, so $\mathrm{ct}$ is one of them with probability at most $`2^{256}(2/Q)^{1024}(105/Q)^{256}<2^{-11978}`$. Otherwise Ideal's test rejects every other lift of it, as the reduction does, and Lemma 1(c) gives each pair $(\mathrm{ad},c)$ at most one owner. Only Lift reads $(\mathrm{ct},\beta,\tau)$, which is independent of $(w,x)$, so $c$ is within $\varepsilon$ of uniform by Lemma 1(b). Expanding fillers from 32-byte seeds costs $`q\,n_Fp`$.

Form S differs from Dec only as Lemma 2(b) allows. For form K, take the first trial at which its answer differs from that of game J0 in the proof of Lemma 3. Either Dec's answer differs too, which that proof has paid for, or form K accepts more than Dec, which costs $\kappa$, or Dec accepts at a read point whose message fails to decrypt, which is its case (i).

For $\mathrm{fil}$, a wallet has $2^{384}$ points under one label, and there are $2^{13888}$ strings. The proof of Theorem C(a) uses $w$, $K$ and $m'$, and never $\mathrm{ct}$. ∎

Theorems F, P and KE therefore apply to MKs, as does step 5 of [the cell design's privacy proof](../zero-knowledge/cell-privacy-theorem.md). Theorem F(d), that disclosures are sound, holds up to $e_f$, taken against attackers who know $\mathrm{dt}$, or who pick it if a shared account has a corrupt member. Form S adds the bound of Lemma 2(b), and form K, on honest keys, the two bounds of Lemma 2(a). What does not carry over from MK is its black-box proof, Theorem B of the cell design's delivery proofs, along with Lemma M's bound by indistinguishability and anonymity.

**A sketch for quantum queries.** We expect MK+ to meet the bound of Theorem QM without its terms $n_C(e_4+e_5)$ for fillers, and with eight times as many trials and slots, a *slot* being a pair $(\mathrm{ad},c)$ that is tried. Let Ideal show uniform public keys at New, and run that theorem's test at the key asked. In its proof, steps 1 and 4 act on the keys at the start, so showing them at New changes nothing. Steps 2 and 3 go key by key, and its Lemma X names at most one key for each $\mathrm{ct}$. Step 5 hides $G_l$ at a challenge's seed along with the other oracles, so $(\beta,\tau)$ is fresh. Step 6 ends at Ideal, and step 7 is not needed.

The open step is that adding $G_l$, which Dec reads when it accepts, leaves the constants unchanged. For classical attackers, treating all the hybrids jointly, as Lemma M′ of the cell design's delivery proofs does for MK, should likewise improve the term $2n_Kn_1qp$ of Lemma 3, which is $2^{-124}$ per query at counts $2^{64}$.

### D.3 The four instances

Wrapped ML-KEM rests on a standard, but its addresses fall into eight classes. Our diversified KEM gives every address a class of its own, under Module-LWE. We pick no default.

In the table, a *cell scan* is all that a wallet does for one cell and one account: In, Own on both outputs, and Out (A.6). The times are [medians](../../code/systems/sealed-cell-design/scan_tables.out) for [the prototype's KEMs](../../code/shared/sealed-cells/kem/), on one core of an Intel Xeon Platinum 8375C, with MK and MKs in form S.

|  | MK | MKs | L34 | D87 |
| --- | --- | --- | --- | --- |
| Ciphertext, in bytes | 1,616 | 1,736 | 1,488 | 2,384 |
| Address, in bytes | 1,667 | 1,667 | 1,507 | 2,563 |
| Body of a one-cell payment, in bytes | 2,407 | 2,527 | 2,279 | 3,175 |
| What a wallet reads for it at level S (D.6), in bytes | 1,880 | 2,000 | 1,752 | 2,648 |
| Cell scan with AVX-512, in µs | 44 | 56 | 70 | 379 |
| Cell scan with AVX2, in µs | 52 | 65 | 74 | 436 |
| Cell scan with SSE2, in µs | 69 | 83 | 132 | 2,068 |
| A day's scan at 100 payments per second, with AVX2 | 7.5 min | 9.4 min | 11 min | 63 min |
| Restoring, per cell, with AVX2 | 0.42 ms | 0.52 ms | 0.60 ms | 3.5 ms |
| Enc with AVX2, in µs | 29 | 45 | 24 | 114 |
| BKZ block size for the payee's key | 877 | 877 | 937 | 863 |
| BKZ block size for the payer's randomness | 877 | 877 | 624 | 863 |

The body is counted without its version field, branch id and transparent items. A day's scan and a restore are scaled from the cell scan with AVX2. A restore tries eight accounts for each key version, and the table has one version.

**Assumptions.** The block sizes are core-SVP estimates for the two Module-LWE instances behind each KEM, from [the page on our diversified KEM](../delivery/lwe-diversified-addresses.md). They compare with 624 for ML-DSA-65 and 863 for ML-DSA-87, whose instance is the one to which D87 reduces. They count the primal attack alone. With the dual and hybrid attacks, [we compute](../../code/shared/lattice_prices.out) that ML-KEM-1024 lies 3 to 5 bits below ML-DSA-87, and L34's randomness 5 bits below ML-DSA-65.

The block sizes make no allowance for the reductions' losses. With $2^{64}$ wallets, addresses and payments, D87 loses a factor of about $2^{69}$ on the key and $2^{129}$ on the randomness. L34 loses nothing on the key and, like D87, about $2^{129}$ on the randomness. Wrapped ML-KEM loses 24 times $n_Kn_1=2^{131}$, or 12 times in the padded form. Model an advantage as the reduction's work divided by the core-SVP cost, as in C.9. Then these losses [leave](../../code/systems/sealed-cell-design/kem_losses.out) $`e_{\mathrm{DK}}`$ about 120 classical bits of that work for MK, 121 for MKs, 123 for D87 and 53 for L34. The reductions also run the game, with its $2^{64}$ payments, so at these counts the bound on DK2′ for L34 says nothing. In Theorem QM the loss lies under a root with the depth, and that term reaches 1 by depth $2^{34}$.

The two diversified sets also assume different things of the key. Every address shows more samples under one secret, and L34 avoids a loss by assuming Module-LWE with any number of them. Its 937 is for the primal attack, which uses only a few thousand scalar samples, and Section G of that page prices the attacks that use many. D87 pays its loss to get down to the eight module samples of ML-DSA-87. That is a precaution against algorithms that need many samples, such as [Arora–Ge](https://doi.org/10.1007/978-3-642-22006-7_34) and BKW ([Albrecht, Player and Scott](https://eprint.iacr.org/2015/046)).

All four meet DK2′ against classical attackers. Against quantum attackers there are [proofs for MK and L34](../delivery/delivery-kem-quantum.md) and the sketch of D.2 for MKs. For D87 the question is open.

**Links.** Under our eight-key wrapper, links between randomly drawn addresses soon become likely. Four addresses of a wallet contain a pair with one key with probability 59%. Someone who holds $m$ of its addresses links a new one with probability $1-(7/8)^m$, which is 66% at $m=8$ and 95% at $m=22$. More keys would help, and each adds only 1.5 to 2 µs to a scan. With 64 keys, two addresses would link one time in 64, and a cell scan takes 0.13–0.18 ms.

**Time.** For its uniform fillers, MKs pays 120 bytes and 1.2 to 1.3 times the scan time of MK. Both are timed on our own K-PKE code, batched across the eight keys, while L34 is not batched across cells. Through the standard's calls, in form K and with AVX2, a cell scan under MK [takes](../../code/systems/sealed-cell-design/scan_tables.out) 0.10 ms on the library of [note 000003](../../../000003-fast-mlkem-mldsa/), 0.26 ms on AWS-LC and 1.1 ms on the portable `ml-kem` crate. Under D87 the trial accounts for nearly all of the scan, at 0.40 ms with AVX2.

**On a device.** For each payment that it approves, the device checks the address and recomputes the output and its envelope, including Enc (device rule A3). G.7 gives the cost of this under each instance.

### D.4 The policy commitment as a nonce

The cell design makes its labels unique by putting a fresh 24-byte nonce $N$ in each cell. Our cells already publish a fresh value, the policy commitment $\mathrm{rk}$, so the labels use that instead. Its mask $s$ is expanded from the 32-byte seed $F(r;\mathrm{rk},i)$, where $r$ is the randomness of the build. The build's digest $V$ fixes both policies (A.7), so each mask meets one message.

Unlike a nonce, a commitment need not be uniform, and the provers see it. The cell design's arguments survive both differences, with one loss for each, in (c) and (e) below.

As in C.2, $\mu$ here is the largest probability of one value of the commitment's hash on a uniform input, and $\chi^2$ is the divergence of Lemma CH. Given its message, $\mathrm{rk}$ takes any one value with probability at most $`\mu_{\mathrm{rk}}\le\mu+\sqrt{\mu\chi^2}`$. For all but a share $2^{-40}$ of the commitment's linear maps, this is about $2^{-236}$ if $\mu=p$, and about $2^{-128}$ from collision resistance alone.

**(a) The KEM.** DK1 to DK5 and Theorem 4 are unaffected. In their games the labels are the attacker's strings, and Dec may be called at a label before Chal.

**(b) Funds.** Theorem F (D.1) needs only that the sighash covers $\mathrm{rk}$. Its proof uses $N$ as a field under the sighash and inside the label. Labels on one chain differ in their nullifiers (rule C4), and those of mints in their first byte, height and rank. A malicious host may repeat or choose $\mathrm{rk}$, but a repeated dummy nullifier only invalidates its own transaction, and a repeated label shows only which values repeat (Lemma S of [the cell design's delivery proofs](../delivery/cell-labeled-kem.md)). A stranger who copies $\mathrm{rk}$ cannot copy the nullifier, which would need an authority proof, and so gets another label and matches no dummy. Nor is there a cycle: $\mathrm{rk}$ depends on the policies and $s$, a dummy on $\mathrm{rk}$, and the label on $\mathrm{nf}$ and $\mathrm{rk}$.

**(c) Unique labels.** Let $P_N$ count the pairs of an unsent nonce and a string or nonce that is tested against it. While $r$ is hidden, distinct builds or cells have distinct seeds and masks except with probability $P_Np$, and so distinct $\mathrm{rk}$ unless the hash collides. The mask is fresh when the cell is built, so a label or a dummy is tried before then with probability at most $`P_N\mu_{\mathrm{rk}}`$.

This replaces the term $P_N2^{-192}$ in U1 of [the cell design's privacy proof](../zero-knowledge/cell-privacy-theorem.md). That page doubles the term and takes $P_N=2^{81}$, for $2^{40}$ cells, which gives $2^{-110}$. For the same share of linear maps as above, ours is $2^{-154}$ if $\mu=p$, but only $2^{-46}$ from collision resistance alone.

Delivery does not need a label to stay unguessed until it is *sent*, although Lemma U1 of C.6 gives that too. Every field is fixed at Build, the privacy proof answers trials at built labels from a table, and the cell design's game already counts $N$ as sent once a proof is delegated. Part 2 of Lemma U in the cell design's delivery proofs then follows as written.

**(d) What the nonce shows.** Keep BLAKE3 concrete, and model $\mathrm{H2}$ and the expansion $\mathrm{Ex}$ as random oracles, so that $s$ is uniform until its seed is queried. While $s$ is hidden and the proofs are simulated (step 4 of C.6), only $\mathrm{rk}$ depends on $s$. With at most $n$ masks for each message, Lemma CH says that the commitments of all cells are within $\sqrt{n2^{-257}}$ of draws from one distribution, whatever their policies. At $n=2^{40}$ that is $2^{-108.5}$ on average over the linear map, and $2^{-88.5}$ for all but a share $2^{-40}$ of maps. A search for a seed adds $qp$ for each cell, since a holder of the proving key $\mathrm{pak}$ knows the message. Either prover sees $s$, and with it both policies.

**(e) A delegate could send the payment.** In the cell design, a delegated prover lacks $N$. Here a witness for P includes $\mathrm{rk}$, and we sketch what follows. Suppose that one party has the witnesses of all the cells, the change key $\mathrm{chg}$, the key $\mathrm{ovk}$, and the payees' addresses and memos. It can recompute the whole envelope of every paying cell that keeps a record. If all cells are of that kind and it also has the authority proof and any transparent signatures, it can send the transaction by itself, for any block from $h+11$ until expiry.

The effect is still the approved one, and all that the user loses is the chance to cancel by not sending. A filler, or a payment without a record, cannot be rebuilt without $r$. Seeing $\mathrm{rk}$ early also lets a holder of the full viewing key compute the dummies early, which $\mathrm{pak}$ alone does not.

### D.5 Testing the KEM code

Because Dec encrypts again, the payer's and the payee's code must agree to the last bit, and a rare slip can make a wallet reject a good payment. A version of Lift that skips the three lowest words of $\tau$, for example, changes only a few encodings in 100,000. That is why A.6 asks for a self-test before an implementation generates a key, makes or checks an address, encrypts or makes a filler.

[An implementation in C and Python](../../code/shared/uniform-ciphertext/) has the code and both wrappers. In [its tests](../../code/shared/uniform-ciphertext/tests.out), the C code equals the Python reference, and Dec agrees with its two forms on 1,440 inputs of nine kinds, for MK and for MKs. A flip in any byte of a ciphertext is rejected. With eight scopes, 13 scripted attacks on MK and 22 on MKs are refused, and each succeeds once the check against it is deleted. With $\mathrm{sg}$ deleted, the probe of D.1 passes in 34 (MK) and 50 (MKs) of 400 tries when two wallets own the addresses, and never when one does. Random inputs do not come near ML-KEM's decoding bound, where the forms could part.

Random inputs also miss rare slips, so the tests include randomness $\tau$ at a step of the state. A quick subset of the tests catches 66 of [69 planted bugs](../../code/shared/uniform-ciphertext/mutants.out), including the version of Lift above, and the other three change no output.

[The prototype's KEMs](../../code/shared/sealed-cells/kem/) have the self-test for all four instances. For the wrappers it compares each arithmetic step with slow arithmetic, and has known answers and ciphertexts that Dec must refuse. It notices 137 of [151 faults drawn by rule](../../code/shared/sealed-cells/kem/mutants.out) in the wrappers' code, ML-KEM and the hashes included, and the other 14 change no output on [48,000 ciphertexts](../../code/shared/sealed-cells/kem/src/bin/kem_io.rs). For D87 it has only the last two parts. It is sized for a host, and a device would need a smaller one. The ML-KEM code [passes NIST's vectors](../../code/shared/sealed-cells/kem/cross.out), and the known answers agree with the Python reference. In form S, [taint tracking](../../bench/ct/README.md) finds no branch or address in Dec, Addr or the padding code that depends on a secret. That test is blind to power; the code also leaves secrets unerased.

Constant work (DK4) covers each function, and not the choice between them. Under MKs, Fill [takes 5 µs](../../code/systems/sealed-cell-design/scan_tables.out) and Enc 45 µs, so a local timer can tell a payment from an output to oneself. Nor does it cover the sampling of a matrix. Credit (D.6) runs Enc under the key of the scope that $d$ selects, so its time can depend on that scope.

### D.6 Discovery: three levels of reading

Can a wallet find its payments without reading every ciphertext? The thinner scans and lookups of D.9 and D.10 either miss payments or give up one of our [goals for wallets](../../goals.md). So this design does not achieve [finding payments without a scan](../../goals.md#r28). A wallet either reads all the ciphertexts, or gives its detection key to a server that does.

What the format can do is let a wallet check whatever part it reads against the block header. A ciphertext is split into its last 16 bytes $\mathrm{dx}$, which are all that Lab reads, and the rest, its *bulk*. Identifiers hash only $\mathrm{dx}$, the bulk's digest $\mathrm{dc}$ and the memo's digest $\mathrm{dm}$. We call the bulk and the memo together a cell's *blob*. The memo's field has 528 bytes with its tag, so a blob is 512 bytes longer than the ciphertext.

The header binds two lists of short fields (A.6), at no cost in bytes on chain. *Column T* has each transaction's expiry and the fields that fix its weight and fee. For each cell it has the nullifiers, the note commitments with their masked values $\mathrm{hdr}$, and $\mathrm{rk}$, $\mathrm{dx}$ and $\mathrm{dc}$, and it has a similar entry for each mint. *Column O* has the payers' records, the fields $\mathrm{out}$. A.6 builds three levels on these.

- At **level B**, the default, a wallet reads whole bodies.
- At **level S**, it reads the columns with each bulk in place of its digest, along with txids and block roots. This saves the memos.
- At **level D**, it reads the columns, txids and block roots, and no bulk. A server that holds its detection key runs Dec, and sends 32 bytes for every cell and mint: the seed $\mu$, or 0 on a rejection.

The wallet does not take the server's word. It runs *Credit* on every answer, zeros included. Credit accepts if $\mu$ is canonically encoded, the note opens under the key derived from $\mu$ and $d=\mathrm{Lab}$, and encrypting $\mu$ to the wallet's own address $d$ gives a bulk that hashes to $\mathrm{dc}$. So a server can omit a payment, but cannot invent one.

Level D is for watching and receiving. Its balance is a lower bound, and the privacy theorem of C.4 does not cover it. To build a transaction, a host must have read the chain at level B or S, without gaps, from the wallet's birthday to its tip.

### D.7 What the levels guarantee

The first two results say that splitting the ciphertext harms neither funds nor the privacy of reads.

**Proposition 5 (funds).** Assume Theorem F (D.1), DK1 and collision resistance. A server may hold $\mathrm{dt}$, so in this section $e_f$ is the error against attackers who know $\mathrm{dt}$, or who pick it if a shared account has a corrupt member. For wrapped ML-KEM, Theorem C(b) of [the cell design's delivery proofs](../delivery/cell-labeled-kem.md) gives both. For a picked key its term in $\delta$ is $4q^2\delta$, which [reaches 1](../../code/systems/sealed-cell-design/kem_losses.out) at $2^{86.4}$ queries. For D87 and L34, Theorem 2(b) and (c) of [the page on our diversified KEM](../delivery/lwe-diversified-addresses.md) give both, and for a picked key their failure terms reach 1 at $2^{76}$ and $2^{93}$ queries. The following hold for any servers and any seeds that they offer.

(a) The proofs that the events I1 to I8 of [the cell design's specification](cell-specification.md) do not occur are unaffected by the split. In every range that they do not discard as incomplete, levels B and S find what the scan of A.6 finds.

(b) If Credit accepts, then In, with Dec as defined, accepts with the same $d$, $\mu$ and note, except with probability $e_f+\mathrm{CR}$. Form S adds the bound of Lemma 2(b), and form K, on honest keys, those of Lemma 2(a).

*Proof.* (a) Only the inside of the envelope's digest changes, and collision resistance carries over each use of it. (b) The digest $\mathrm{dc}$ fixes the bulk, which is that of Enc. Lab removed the mask from $\mathrm{dx}$ to get $d$, and Enc puts the same mask back (D.1), so it reproduces $\mathrm{dx}$ too. The ciphertext is therefore the encryption of $\mu$ to address $d$. So Dec returns $(d,\mu)$ except with probability $e_f$, and the rest of Credit is the rest of In. ∎

**Proposition 6 (reads).** Leave aside the fetching of a memo below level B, which shows a txid, and a change of level, which A.6 requires of a wallet at level S that takes up transparent inputs. At levels B and S, a scan shows the servers only its times, its ranges of blocks and its level. At level D, assume collision resistance, that answers which fail Credit are ignored, and that the connection to the detection server is CCA-secure and authenticated, with randomness that does not repeat. If that server is honest and its view stays hidden, the reads show everyone else only the number of accounts, each on its own connection, beyond what they show at the other levels. If it is malicious, they show it in addition only what follows from the detection keys, and the endpoint, time and range of each key's requests. It can hide receipts, but cannot invent them except with the probability in Proposition 5(b).

*Proof sketch.* No key affects which ranges are read, when they are read, or whether a range is discarded as incomplete. The argument is then that of Propositions B and D of [the cell design's light wallets](../sets/cell-light-clients.md). ∎

Both results are classical, and stand apart from Theorem P of C.4. Neither covers paying again for a payment that is already mined. A.6 guards against that with the record of the wallet's own cells and the marks "sent, unconfirmed" and "X unread", and level D builds nothing. Whether these guards suffice is open. A holder of the full viewing key can forge the first mark, but this affects only the display.

#### Must blobs stay in blocks?

Since identifiers hash only a blob's digests, it is tempting to let a block be valid without its blobs. A.6 rules otherwise: blobs are part of the body at any depth, and every validating node tests their lengths and computes their digests. A node may skip old blobs, but only as a local choice.

**Theorem 7 (blobs).** (a) The txid, the sighash, the stream digest, the facts $d_i$ and $b$ (A.3) and rules C2 to C5 depend on each cell only through 336 bytes of short fields and digests. So the checks behind supply integrity and spend authority never read a blob. A node that skips the blobs buried under 1,152 blocks of work disagrees with a full node only on a chain that has that much work on top of an invalid block.

(b) Unless the hash collides, a blob may be taken from any source.

(c) If a blob is lost, wallets at levels B and S stall at it, and its payee needs $\mu$ from the payer.

(d) Without the rule, a malicious host and a miner can together leave an approved output where its payee cannot find it. Exempting deep blocks from the rule makes validity depend on depth, and can split the network or force a reorganization of more than 128 blocks.

*Proof sketch.* (a) The 336 bytes are the cell's 192 bytes of core, its two fields $\mathrm{hdr}$, and $\mathrm{dx}$, $\mathrm{dc}$, $\mathrm{out}$ and $\mathrm{dm}$. (b) The digests fix the blob. (c) A missing part makes a wallet discard its range and all later ones (A.6). (d) Without the rule, the two mine the digests and never publish the blob. With an exemption, a block whose blob nobody has is invalid at first, and valid once it is buried. *Lazy* miners, who do not fetch blobs, will bury it. ∎

Miners can be lazy under the rule too. If a majority of them skips blobs, and extends a block one of whose blobs was destroyed, then nodes split, and scans at levels B and S are stuck. A possible remedy is for each header to commit to a hash of its coinbase's digest with the previous block's blobs. Whether that keeps miners from skipping them is open.

Could nodes check only samples? Fetching $s$ of $N$ blobs finds a single gap with probability just $s/N$, so sampling needs an erasure code. [Yu et al.](https://eprint.iacr.org/2019/1139), Hall-Andersen, Simkin and Wagner (in [their foundations](https://eprint.iacr.org/2023/1079) and [FRIDA](https://eprint.iacr.org/2024/248)), and [Evans, Mohnblatt and Angeris](https://eprint.iacr.org/2025/034) show how to do that with hashes. Here the codeword would also have to be tied to the signed $\mathrm{dc}$ and $\mathrm{dm}$. That takes either fraud proofs, or a proof that hashes every blob and links it to the code, and A.6 has neither. If the two digests were made with BLAKE3, the hashing alone would take 33–37 compressions per cell for the three shorter KEMs: one for every 64 bytes of the bulk and of the memo, and one parent node.

#### The archive

Like the cell and hash-node designs, this design needs an archive. Blobs make up 88–91% of a body, and we know of no way to tell, without a wallet's keys, that an old ciphertext is no longer needed. So one copy of each must live forever, or funds that are held only by a seed are lost. Nobody is paid to keep it. We see no way for consensus to pay for reads, and making miners hash old blobs would pay for only one copy.

By default, the holders of A.5 keep bodies and blobs from the block at which they started, and for at least 1,280 blocks, while pruned nodes keep 128 blocks. Recovery, replay, joining and any read deeper than 1,280 blocks need an archive. The default does not supply one, because a holder that joined without replaying the chain has nothing below its start. Once the original holders have left, no default node can serve a restore from genesis.

### D.8 Leaks and costs of the levels

Each level that reads less tells its servers more.

- At level B they learn only the times, ranges and level of the reads. So [what a wallet reads is independent of its secrets](../../goals.md#z24), and its reads show [no reaction to what it decrypts](../../goals.md#z25). A restored, copied or rolled-back wallet arrives at the same cache record.
- At level S they also learn a txid whenever the wallet fetches a memo. Two copies of a wallet that read at different levels may choose different inputs, which leaves them more room to pay twice.
- At level D the server holds a lasting key. It sees every payment arrive, links the wallet's addresses and the computers that use it, and opens the notes paid to addresses that it knows. By choosing which payments to omit, it can learn which nullifier is the wallet's. Each account has a connection of its own, but one range serves all accounts of a host (A.6), so their requests match in range and time. Reads now depend on a secret, and receiving no longer [depends on keys and the ledger alone](../../goals.md#z18).

[We compute](../../code/systems/sealed-cell-design/costs.out) the following traffic, at 100 one-cell payments per second.

| Level | Bytes per payment | Per day | Per year |
| --- | --- | --- | --- |
| B, under L34 | 2,279 | 20 GB | 7.2 TB |
| B, under MKs | 2,527 | 22 GB | 8 TB |
| S, under L34 | 1,752 | 15 GB | 5.5 TB |
| S, under MKs | 2,000 | 17 GB | 6.3 TB |
| D | 344 | 3.0 GB | 1.1 TB |
| D, watching only, without column O and txids | 264 | 2.3 GB | 0.83 TB |

The rows for level D are for one account, and each further one adds 32 bytes per payment, or 0.28 GB per day. Headers, roots and one mint per block add about 2 MB per day, or 4 to 5 MB at levels B and S. A restore reads everything since the wallet's birthday, and level D does not serve one. Of a year's history, the blobs take 6.3 TB under L34 and 7.1 TB under MKs. With each blob replaced by its two digests, the year takes 1.1 TB.

At levels B and S, a wallet spends the scan times of D.3. At level D it still looks for its own outputs and records, and tries the server's answer, in 64–87 µs per cell and account, or 529 µs under D87. Most of that is the Enc of Credit, which the constant work of A.6 asks for at every cell. Running it only when the note opens takes 25 µs per cell, but then a local timer sees a hit. The server runs Dec on every cell for every account. At 100 payments per second and with AVX2, each account [takes it](../../code/systems/sealed-cell-design/kem_losses.out) 4 to 6 core-minutes per day under wrapped ML-KEM in form S, 7 under L34 and 58 under D87.

Both traffic and time grow with the rate. At one payment per second, level S under MKs takes 173 MB and 6 s per day. At 50,000 it would take 8.6 TB and 3.2 core-days per day, and even level D would read 1.5 TB.

### D.9 Thin scans

Most of a scan's bytes are ciphertexts. Given the right seed $\mu$, Credit checks a payment against the columns of D.6 alone. So a wallet could read only the columns, the txids and the block roots, which take 312 bytes per payment against 1,752 to 2,648 at level S. That is enough to run Own, Out and Spent and to build Merkle paths. But it misses every incoming payment for which it has no seed, so its balance is a lower bound, and it must catch up by a pass over the ciphertexts. Unless each pass is tied to a range and a height, it misses notes, and after a rollback a mined payment can be paid again. With the passes it reads 32 bytes more per payment than level S does, and a restore costs the same. It gives an earlier answer, and saves no traffic.

Besides the server of level D, we know three sources of seeds, and none removes the pass.

- Seeds that Out recovers from a host's own payments credit a transfer between its accounts before the pass, and no other payment. A spend then shows which kind of payment it follows, which wins the privacy game outright. The same holds if a host sends seeds to itself.
- The payer can send the seed in the private session in which it got the address. The seed then lives only in the payee's files, and a restore misses it. Whoever taps the session learns the cell and $d$, and a late acknowledgment shows the payer how far the payee has read.
- The payee can encrypt the seed to itself, and have the payer put those 32 bytes on chain, much as a server hands its client a stateless session ticket. The payee must then answer before the payer signs, which shows it the payer's route, its timing and any abort. Inside a live session, a seed that is simply sent announces the payment with no bytes on chain. Outside one, the endpoint that answers holds a lasting key for the whole account, and anyone can probe it for free to link the payee's addresses.

### D.10 Other ways to find payments

A wallet can hand its scan to another machine. With a full node of its own, that is just level B at that node. With a detection server, it is level D, where the wallet also checks $\mathrm{dx}$ and $\mathrm{out}$ against the header. Proposition D of [the cell design's light wallets](../sets/cell-light-clients.md) proves what such a server learns from the reads in that design, and Proposition 6 of D.7 sketches the same for this one.

A server can also scan and learn less. In the fuzzy message detection of [Beck, Len, Miers and Green](https://eprint.iacr.org/2021/089), its key matches a chosen share of other payments too. In the oblivious message retrieval of [Liu and Tromer](https://eprint.iacr.org/2021/1256), it works under homomorphic encryption and learns nothing about the matches. Both have the payer attach a clue to each payment, for which A.6 has no field, and Appendix E of [the prime design](prime-design.md) prices them for that design.

Two more ways look values up in place of scanning. Each gives up a goal, and the design uses neither.

- With [an invoice nullifier](cell-design.md#finding-payments), the payer spends a dummy note that the payee chose, and the payee looks up its nullifier. This takes an input slot, and avoiding a clash between invoices needs state. Anyone who holds the invoice can burn it, against [the goal that nobody else can block a note](../../goals.md#z14). Its private lookup at two servers is a sketch, which leaves open when it is safe to retry.
- **Level P** of [the same light wallets](../sets/cell-light-clients.md) reads fingerprints of nullifiers, and fetches the matches privately from two servers. It gives up wallet properties that the linked page lists, among them [reads that are independent of the wallet's secrets](../../goals.md#z24).

## Appendix E. Pruning with a nullifier root

A static nullifier must differ from every nullifier before it, and at 100 payments per second that set grows by 0.2 TB per year. Must every validator store it? Following [Reyzin, Meshkov, Chepurnoy and Ivanov](https://eprint.iacr.org/2016/994), we divide the nodes in two. Those that choose transactions keep the set. Those that only check blocks keep a hash of it, and with each block they are shown just enough of the set to see that its nullifiers are new.

### E.1 The idea and its price

Put the nullifiers in a binary trie, where the bits of a key spell out its *path* from the root, and a path stops as soon as its key is alone. The trie depends only on the set, and not on the order of filing. Header $t$ commits to its root hash, $\mathrm{nr}(t)$.

Take three-bit keys and the set $`\{001, 011, 110\}`$, and let a block file 010. Its path goes left, then right, and ends at the leaf 011. A node is given that key and the two *sibling hashes* beside the path, which are those of the leaves 001 and 110. It hashes them up to the old root, and so learns that 011 is the only filed key that starts with 01. Hence 010 is new. It then splits the leaf into 010 and 011, and hashes up past the same siblings to get the new root.

In this appendix, a *witness* is the set of these paths for one block. A *pruned node* checks each block against its witness and two header roots. It keeps no nullifiers, although it keeps the whole transparent state. A *holder* keeps every nullifier and makes the witnesses, and any node with a mempool or a block template must be one.

The rule for a transaction is still that of Zerocash, Sapling and Orchard: its nullifiers must be new. So gossip does not change, and a spend needs nobody's help but a miner's. The chain grows by 40 bytes per block and nothing per transaction. There is no circuit, so the check needs no recursion heuristic. Starting from a true root, it can be fooled only by a collision or a preimage of zero for one keyed hash (Theorem 9).

For each nullifier, a pruned node downloads 0.6–0.7 kB and works for 4–5 µs, at any rate of payments. A holder keeps 35 bytes forever and works for 23–35 µs, against about 1 µs for a validator in [the cell design](cell-design.md). Nothing is deleted everywhere, and Proposition 12 shows that some linear state is forced.

At one payment per second there is little to prune, and at 100 pruning saves terabytes. At 50,000, which this design does not reach, a holder would add 0.1 PB per year, so few miners could make a block template unaided.

### E.2 Other ways to prune

Here are five other ways to keep less than the whole set.

- **Paths in gossip.** Keep the root, but let each transaction travel with its nullifiers' paths, so that miners prune too. The spender must ask a holder for them. Such requests are free and leak the origin, and a holder gains by withholding paths (Appendix H).
- **Proved updates,** as in [the cell design](cell-design.md), replace witnesses by recursive proofs, and so rest on the recursion heuristic. The one rule that we know to pay for them needs a burn and rewards withholding. They give up the goals that [nobody else can block a spend](../../goals.md#z14) and that [a note that decrypts is spendable](../../goals.md#z15), and we do not know whether [reads stay independent of secrets](../../goals.md#z24).
- **Keyed tags,** [a sketch](../../smaller-ideas.md) for nodes that do not mine, shorten each nullifier to 8 bytes and consult an archive on a match. The state is 4 to 6 times smaller than a holder's, but still linear.
- **Hidden exclusion,** sketched in Appendix E of [the hash-node design](hash-node-design.md), has the wallet prove that its nullifier is new. The proof's hash calls grow with the age of the chain.
- **Epoch trees,** as in the hash-node and [lattice-node](lattice-node-design.md) designs, keep each closed epoch's values as a sorted Merkle tree. They need evolving nullifiers.

The table compares them after ten years at 100 payments per second.

| Method | A validator's nullifier state | What else a spend needs | Unpaid work |
| --- | --- | --- | --- |
| No pruning | 2.0 TB, as a bare list | Nothing | None |
| Nullifier root (this design) | None if pruned; the whole set at miners and relays | Nothing | Serving witnesses |
| Paths in gossip | Cached parts of the trie, at miners too | A holder | Serving paths |
| Proved updates | 0.29 GB, at miners too, if updates keep coming | A holder and a prover | Paths and updates |
| Keyed tags | 0.5 TB | Rarely, an archive | The archive |
| Hidden exclusion | A window of recent keys | The lists of nullifiers | A tree over them, which the sketch leaves open |
| Epoch trees | 12.4 GB in the hash-node design | The epochs' lists | Archives |

### E.3 The rule

We recall what the proofs need from A.5. For a set $S$ of keys at depth $d$, let $S_b$ hold those whose bit $d$ is $b$. Then

```math
R_d(\emptyset)=Z,\qquad R_d(\{k\})=\mathrm{KH}_{\mathrm{nr}}(k),\qquad R_d(S)=\mathrm{KH}_{\mathrm{nr}}\big(R_{d+1}(S_0),R_{d+1}(S_1)\big)\text{ otherwise},
```

so a leaf hashes 32 bytes and an inner node 64. Write $R=R_0$. By consensus rule C0, $\mathrm{nr}(t)$ is $R$ of all nullifiers filed through block $t$, and by rule C4 each nullifier is new.

The witness of block $t$ is the part of the trie under $\mathrm{nr}(t-1)$ that lies on the paths to the block's nullifiers. It is sent as a *top* followed by *parts* of at most 64 nullifiers each, and checked piece by piece. Holders keep the witnesses of their last 1,280 blocks.

A *joiner* is a node that starts at a recent block $s$ without replaying the shielded history, and trusts that no block up to $s+1$ is invalid. It must trust that last block because the note tree's root, $\mathrm{root}(s)$, is in header $s+1$. A *loader* is a joiner that becomes a holder, by fetching a list of keys whose root is $\mathrm{nr}(s)$.

The check of a witness is only part of A.5, which also says how nodes join, ask, serve and choose a fork. To explain those clauses we compare them with a simpler *base rule*, which has the same check.

- A holder makes, on request, the witness of any block whose parent is at most 128 below its tip.
- A joiner starts at a checkpoint of the software release, or at any depth of 1,152 or more.
- A pruned node asks for a witness before checking the other rules, and counts a block as received once its witness is. It has no rules for choosing a fork, resuming a download or dropping a silent peer.

E.7 and E.8 show why A.5 changes all three. The theorems below hold under either rule, except for Theorem 11(b), which is about A.5. Part (c) of that theorem is about keys that have been filed.

### E.4 Theorems

We show that a pruned node cannot be fooled, and then ask what state is forced and who pays for it. Let Col be the event that two inputs of $`\mathrm{KH}_{\mathrm{nr}}`$ are found with the same output, or one with the output $Z$. Write $S_t$ for the set filed through block $t$ on the chain in question, and $S_p$ for the keys of a set that have the prefix $p$.

**Lemma 8 (a node fixes its keys).** Take a tree of empty, leaf, hash and inner nodes that lies at depth $d$ under the prefix $p$ and hashes to $R_d(S_p)$. Outside Col, if its root is empty then $S_p=\emptyset$, and if its root is a leaf $k$ then $`S_p=\{k\}`$. If its root is an inner node, then $\vert S_p\vert\ge 2$ and $`d<256`$, and the children hash to $`R_{d+1}`$ of the two halves of $S_p$.

*Proof.* $Z$ is not an output, so one side is empty only if the other is. Otherwise both sides are outputs under one key, so their inputs agree, and the length tells a leaf from an inner node. Distinct keys part before depth 256. ∎

**Theorem 9 (no double filing, and one verdict).** Let $`\mathrm{nr}(t-1)=R(S_{t-1})`$. Outside Col, whatever bytes it is sent, a pruned node accepts block $t$ only if the block's nullifiers are distinct and new and $\mathrm{nr}(t)=R(S_t)$. Its check of the witness condemns the block only if C0 or C4 fails. Unless the block repeats a nullifier within itself or has none, only one byte string gives a verdict, under the canonical encoding of A.5. So on any fork, starting from a true root, its verdicts agree with those of holders.

*Proof.* The top and the parts join into one tree with the hash $\mathrm{nr}(t-1)$. Applied down each path, Lemma 8 fixes every node, and hence the bytes, and it tells whether the key is present. The new root is computed by the same recursion as $R$. A subtree with no new key keeps its hash, the end of a path is rebuilt from its exact set of keys, and an inner node stays inner. Now induct from $R(\emptyset)$. A reorganization restarts from the header at the fork, which was accepted before. ∎

The proof uses neither timing nor anyone's honesty. A stale witness, or that of another block, is just another byte string.

**Lemma 10 (undoing, forks and catching up).** A holder at block $t$ that has the nullifier lists of blocks $s+1,\ldots,t$ can rewind to $s$, and make the witness of any block with the parent $s$. Walking backward, it makes all the witnesses of a range at a cost linear in the range's nullifiers. A pruned node can check them in that order with one block in memory, and the verdict binds once it reaches a root that it has accepted.

*Proof.* $R$ depends only on the set, $S_s$ is $S_t$ less the lists, and the nodes off their paths do not change. Each check proves the implication of Theorem 9, and these chain upward from the accepted root. ∎

So an old witness needs an archive, or a holder that still has the old transactions' cores and spends 21–27 µs per nullifier. A.5 does not oblige holders to do this (N2 and N4 of E.7).

**Theorem 11 (mining, following, grinding and joining).**

- (a) The root adds no cap, and no test of a transaction beyond C4, so a miner that is a holder can mine any valid transaction. Keys chosen by grinding change only the cost.
- (b) Let a pruned node follow A.5. Let its header chain $K$ (E.8) leave the node's own chain after block $s$, and let $B$ be a later block of $K$. Suppose that (i) the node has the true state at $s$; (ii) some holder with the true state and the node's software release keeps the data that A.5 lists for blocks $s+1$ to $B$, having accepted all of them, or all but $B$, which it found invalid in the sense of C0; (iii) the node puts each request to that holder after finitely many other peers, and the holder answers in full; (iv) neither the node nor the holder takes a range seal for these blocks, or none of them has a bare object that fails Check; and (v) neither skips any of their blobs or evidence (A.6). Outside Col and collisions of the header's commitments, while $B$ stays in $K$, the node reaches the holder's verdict on each of these blocks. No peer can undo what the node has checked. For a block with $n$ nullifiers, wrong bytes of a witness cost it at most one piece on each connection: $4n$ hashes and $250n$ bytes for the top, or 16,448 hashes and 0.53 MB for a part.
- (c) Model nullifiers as outputs of a classical random oracle. After $Q$ candidates, honest nullifiers among them, and for any positive integer $j$, every path has at most $\log_2 Q+j$ nonzero sibling hashes, except with probability $Q(e/j)^j$, where $e=2.718\ldots$.
- (d) Outside Col and collisions of the header's and the note tree's hashes, a joiner or loader at $s$ agrees with a node that replays the chain, if no block up to $s+1$ is invalid, it has the true transparent state, it skips no blob or evidence above $s+1$ (A.6), and no later block has a bare object that fails Check under a range seal that passes (B.1).

*Proof of (a), (c) and (d).* Part (a) holds by definition. For (d), the headers up to $s+1$ fix $\mathrm{nr}(s)$, $\mathrm{pool}(s)$ and the anchors, $\mathrm{root}(s)$ fixes the block roots, and $\mathrm{nr}(s)$ fixes a loader's keys. So the node starts from the true state, and Theorem 9 applies. For (c), let $D=\lceil\log_2 Q\rceil$. A path with $j$ nonzero siblings below depth $D$ needs $j$ filed keys under one prefix of length $D$. By a union bound, such keys exist with probability at most $2^D\binom{Q}{j}2^{-Dj}\le Q(e/j)^j$. Otherwise every path has at most $D+j-1$ nonzero siblings. ∎

*Proof of (b).* Induct on the blocks, and let the node have the true state at the parent of block $u$. A body, an opening or a piece of evidence that matches the header is the one that the holder has, and one that does not match marks nothing (C0). A range seal is in no header, and by (iv) it changes no verdict. So by (iii) the node gets the holder's sections, and runs the same rules on them from the same state. Finality bears only on whether $u$ is in $K$, and a rule that reads the clock only delays the verdict. If the block repeats a nullifier, or a rule other than newness and $\mathrm{nr}(u)$ fails, both refuse it from the body and openings alone. Otherwise the holder has the witness, by (ii). A top that hashes to $\mathrm{nr}(u-1)$ is the true one, by Lemma 8 down each path and the canonical encoding. So its cut hashes are true, and likewise each part that matches its hash. Whoever sent them, the pieces that the node keeps are therefore the first pieces of the true witness, and the holder's answer from the first missing piece on completes it. Theorem 9 gives the verdict, and after an acceptance the state at $u$ is true.

For the cost, a wrong piece ends the connection, and the node need compute only old hashes until a piece has passed. A node of the top lies over at least 65 distinct keys, so its depth is at most 249, and each depth has at most $n/65$ of them. Each takes one hash, at most three bits and at most two values. A part has at most 64 paths, each of at most 256 inner nodes and one end, and each of these takes one hash, at most two bits and at most one value. The bit count opens the frame and the bits fix the number of values, so a longer frame is refused unread. ∎

The holder's duties in A.5 give (ii) for its last 1,280 blocks above its own start, and on another chain from the fork to the first block that it refused there, while that chain has at least as much work as its own and for up to 1,280 blocks. Nothing guarantees (iii). A.5 does not say how a node picks its peers, and without a holder that serves, a node must stall or load the set. The theorem bounds work and not time, since a peer that sends a byte every few seconds is never silent. Nor does it bound junk in a body or in evidence, which costs up to the length of that section.

By (c) with $j=32$, grinding $2^{64}$ candidates leaves every path within 3.1 kB of siblings, except with probability $2^{-49.8}$, and each sibling costs a paid filing. The longest path can still have about $2\log_2 Q$ nodes, up to 256, since some pair of keys shares that many bits.

Part (c) fails against quantum queries. A Grover search finds a sibling at depth $d$ of a chosen path in about $2^{d/2}$ steps, so $2^{64}$ queries [give](../../code/systems/sealed-cell-design/pruning/table.out) one path more than 120 siblings, or about 4 kB. The only bound is then the cap of A.5, 8.3 kB per nullifier.

A joiner cannot check the hypothesis of (d) from the root, because filing a nullifier again leaves the set unchanged. The first block to break C0 or C4 can be exposed by its cores and its witness, but that evidence is as large as a block, and needs the body and a holder on the valid chain. A node that replays every nullifier, as in the cell design, trusts less.

Could a holder's state grow more slowly than the set? The usual counting bound for membership filters says that it cannot.

**Proposition 12 (linear state is forced).** Let the $N$ filed nullifiers and a fresh one be independent and uniform, and let a spend show nothing else to prove that its nullifier is new. Suppose that a state of $s$ bits never passes a filed nullifier, and refuses or defers the fresh one with probability $\varepsilon$. Then $s\ge N\log_2(1/\varepsilon)$.

*Proof.* Let $a$ be the density of the set of values that the state does not pass. All filed nullifiers lie in that set. So the entropy of their list is

```math
256N\le s+N(256+\mathbb{E}\log_2 a)\le s+N(256+\log_2\varepsilon),
```

where the last step is Jensen's inequality. ∎

A node with $o(N)$ state therefore needs help on almost every nullifier, and all parties together keep linear state. The constant is not forced. About 1.25 bytes per nullifier would pass 99.9% of fresh ones unaided, and our holders' 35 bytes are the price of having none elsewhere.

The ways out leave the model. A spend can show its note's age, against [a goal of Tachyon](../../goals.md#r17). The ledger can use accounts, as [O'Grady, Meier and Policharla](https://eprint.iacr.org/2026/1987) do in Bonsai. Or the wallet can prove exclusion, as in the hash-node design, which moves linear work to services or wallets.

**Proposition 13 (who is paid).**

- (a) No rule can pay the maker of a path, unless the spender signs a payee, which is then an ordinary output.
- (b) If the hash is a random oracle, then those who computed $\mathrm{nr}(t)$ for a valid block $t$ with cells have evaluated every node on the block's paths, unless they guessed a hash value.

*Proof.* (a) A path is a public function of the set and the nullifier, so the miner can name itself as the maker. (b) The root depends on the new value of each of those nodes. ∎

A miner needs that root for its header. So we expect shielded fees to go to holders and their customers. Whether that is an equilibrium is open. A holder keeps 70 bytes for every past payment. So at a steady rate, each new payment in year 10 must pay for 70 bytes times ten years, or $7\cdot 10^{-10}$ TB-years. If a TB-year costs $10^3$ to $10^4$ fees, then holding pays for a miner with about $10^{-6}$ to $10^{-5}$ of the mining power. At a fee a thousand times smaller, as high rates may need, that becomes $10^{-3}$ to $10^{-2}$.

Serving a pruned node that does not mine costs a holder no fees, but serving a rival miner does. A miner without the set must get a template, the paths or the new root from a holder, or mine blocks with no cells. It is also tempted to extend parents that it cannot check. No rule can stop that, and the hypothesis of Theorem 11(d) weakens as such miners gain share.

**Proposition 14 (privacy).** For wallets on holders, a privacy game with the nullifier root reduces with no loss to the same game with the whole set.

*Proof.* Roots, witnesses, requests and verdicts are keyless functions of blocks that the adversary sees, and requests name only blocks. So the reduction can compute them. ∎

This does not cover a wallet on a pruned node. It has no view of a mempool and submits payments as a light wallet does, with the same leak to its server (N5 of E.7), and its pauses show (E.8).

### E.5 Costs

Let every payment have one cell, so that a block files $n$ nullifiers, with $n=150$ for each payment per second. If $N$ have been filed so far, a witness takes about

```math
32.3\log_2(N/n)-17\ \text{ bytes per nullifier}.
```

The block's paths share the top $\log_2 n$ levels of the trie, and each needs its own siblings below that. So at a steady rate, the cost per nullifier depends only on the number of blocks, $N/n$. We [fitted the constants](../../code/systems/sealed-cell-design/pruning/costs.out) on a real trie of $2^{26}$ keys. Sampled paths of full depth, for $n$ up to 500,000, give 693 bytes in year 10.

In the same runs, on one core and with the trie in memory, a check takes 41–48 hashes and 4–5 µs per nullifier. Entry to the mempool accounts for 14 of a holder's 23–35 µs, and each template adds 4–7 µs. Loading takes 0.29 µs per key. The table [scales these figures](../../code/systems/sealed-cell-design/pruning/table.out) to year 10, and a trie on disk would be slower.

| Payments per second | 1 | 100 | 50,000 |
| --- | --- | --- | --- |
| Witness per block | 0.10 MB | 10.4 MB | 5.2 GB |
| Witnesses per year | 0.04 TB | 4.4 TB | 2,190 TB |
| Bodies per year, under MK | 0.08 TB | 7.6 TB | 3,800 TB |
| Pruned node: core-seconds per block | 0.001 | 0.07 | 35 |
| Pruned node: cold storage, if it relays blocks | 0.013 GB | 1.3 GB | 670 GB |
| Holder: keys | 22 GB | 2.2 TB | 1,100 TB |
| Holder: witnesses of 1,280 blocks | 0.13 GB | 13 GB | 6.7 TB |
| Holder: core-seconds per block | 0.005 | 0.3–0.5 | 170–260 |
| Of those, after a new tip | 0.003 | 0.1–0.3 | 70–160 |
| Holder: disk operations per second, estimated | 6–10 | 600–1,000 | 300,000–500,000 |
| Loader: list to fetch | 20 GB | 2 TB | 1 PB |
| Loader: core-hours | 0.05 | 5 | 2,500 |

A pruned node trades disk for traffic, since a year of witnesses outweighs ten years of keys. Tachyon's miners prune, and so do the cell design's once its pruning is on. At 100 payments per second, that design leaves validators with 0.29 GB and no witnesses to fetch, but its proofs take 0.6–0.9 core-ms per nullifier, or 9–14 core-seconds per block.

Two further ideas, both sketches, need no change of consensus.

- A pruned node could keep a private filter. After reading all nullifiers once, it could keep a mempool and relay transactions, refusing 0.1% of fresh nullifiers, and so 0.2% of one-cell payments. By Proposition 12 the filter takes at least 1.25 bytes per nullifier, or 8 GB per year at 100 payments per second. Simple filters that follow a growing chain [take more](../../code/systems/sealed-cell-design/pruning/table.out). A Bloom filter sized in advance takes 1.8 bytes, or 11 GB per year. Ten tables, one for each year, take at least 1.66 bytes, since their errors add.
- A seal could vouch that a range of blocks takes $\mathrm{nr}(s)$ to $\mathrm{nr}(t)$, given a digest of their nullifiers, and so replace their witnesses. Its circuit would make at least the hash calls of the check. This rests on the recursion heuristic, and needs a deeper circuit for paths lengthened by grinding. If it is optional, nobody is paid for it. If it is made mandatory after a lag, fees pay for it, but a miner with no prover halts.

### E.6 Other costs, and a test

Miners and relays keep linear state, pruned nodes need an unpaid server, and joiners trust proof of work. Validators update a structure over the whole block, which [Tachyon aims to avoid](../../goals.md#r33). At very high rates the few remaining holders could censor. The table also leaves out the bodies that holders keep by default. If they had to keep and serve ciphertexts and memos, they would hold 80 TB in year 10 at 100 payments per second, in place of 2.2 TB. As it is, nobody must keep those for more than 1,280 blocks, and nobody must serve the list of keys to a loader.

[Our trie](../../code/shared/sealed-cells/trie/), with the witness and the check of A.5, [agrees with a plain set](../../code/systems/sealed-cell-design/pruning/against_set.out) on 140,000 random blocks, 29,000 of them invalid. The run includes reorganizations up to 137 deep, junk and stale witnesses, and keys that share prefixes of every length.

The root does not excuse a node from careful bookkeeping. If a refused block loses undo data, then a legal reorganization allows a double spend, which is why A.4 says that a refused block changes no state.

Appendix J has the related work on stateless validation. [Kiffer et al.](https://eprint.iacr.org/2023/381) analyze consensus among nodes of bounded capacity.

### E.7 Why the node rules are needed

Theorem 9 protects a pruned node that starts from a true root and gets its witnesses. The trouble lies in starting and in getting them. The five cases below defeat the base rule, and explain the further clauses of A.5. Those clauses meet N4, and N1 to N3 in part. Theorem 11(b) says what they give a node that has one holder to serve it. The test of E.6 covers only the witness and its check.

**N1. The transparent state is in no header.** Suppose that a joiner takes it from a peer. By omitting one output, the peer makes the joiner condemn the valid chain, at no cost in work. By adding one, it can pay the joiner's wallet in worthless notes, for one block of work. No block up to $s+1$ is invalid in either case, which is why Theorem 11(d) needs the true transparent state, and the problem returns whenever a node loses its cache. So A.5 has the joiner replay that state, from genesis or from a snapshot named in the release. It also sets a minimum of work, since a depth of 1,152 blocks alone implies none.

**N2. Old witnesses are gone.** A node gets no witness for a block more than 1,280 deep. So it cannot join at an older checkpoint, replay the chain as a pruned node, or catch up after 27 hours offline, and every pruned node ends up trusting proof of work. Also, under the base rule holders keep no old lists and do not serve the set as it was 1,152 blocks ago, so a loader is left to start at the tip. It trusts one block of work and then mines and serves, with no lists from which to rewind. So A.5 starts joiners and loaders alike from 1,152 to 1,216 deep, and has holders keep and serve their lists, the openings of the headers' commitments and the block roots.

**N3. Withholding witnesses eclipses a node whose honest links are up.** Suppose that the only peers that serve a node are the attacker's. They stay silent about honest blocks, and serve the attacker's own valid fork. With any share of the mining power, the attacker gets the node to adopt the lighter fork and confirm a double-spent payment. After 129 blocks, finality keeps the node there. E.8 gives the remedy.

**N4. The duty to make witnesses amplifies a flood.** In [a run](../../code/systems/sealed-cell-design/pruning/costs.out) with $n=1{,}500$, a 1.4 kB witness for two nullifiers cost its holder 191 hashes at the tip, 318,000 one block below, and 10.4 million at 128 below, to rewind and restore. At 100 payments per second, the last would be about 12 core-seconds, for a request that is free to make. So A.5 has holders store their witnesses, and make them off their own chain only where a refused block lies on a chain with at least as much work, once for each such chain.

Also, the base rule asks for a witness before checking rules C1 to C3. Nullifiers then cost the attacker nothing, and it can choose them freely, so the model of Theorem 11(c) does not apply. In [the same run](../../code/systems/sealed-cell-design/pruning/costs.out), 7,500 pairs of keys with long common prefixes cost 1.9 million hashes, seven times the honest work, and nothing caps their number. So under A.5 a node asks only after the other rules pass.

**N5. Wallets on pruned nodes leak more.** A pruned node cannot check that a transaction's nullifiers are new before sending it. So A.7 asks a host only to check all the rules that it can, and each party to a joint transaction only its own part. A co-payer with a long-spent note can then make its victim show and lock its nullifiers, for free and repeatedly, and each retry is linked to the last. Each offer from a pruned node also names its origin. Both leaks remain under A.5, which neither bars such wallets from joint transactions nor asks for a fresh connection for each offer.

The rules for resuming and for silent peers have a simpler reason. Without them, junk in the last byte wastes a whole witness, about 10 MB at 100 payments per second, on each of the attacker's connections in turn.

One more weakness has no remedy in the rules. If an attacker and the miners who extend unchecked parents together have a majority for 1,152 blocks, then joiners and loaders accept a double spend forever. Committing to the number of nullifiers would not help, because a repeated nullifier and one junk key keep the count right.

### E.8 Fork choice at a pruned node

N3 suggests a naive rule: while some chain that finality allows is heavier than the node's own tip and has no verdict, adopt no block off that chain. Under it, one withheld block stops every pruned node forever. A miner shows a header that competes with the next honest block, and withholds its body or witness. The node adopts no honest block, so its tip stays put. The withheld block then stays heavier than the tip, and finality never rules it out. Ordinary stale headers do the same with no attacker. A watcher can also show such a header to half of the pruned nodes, see whether a wallet stops, and bisect its way to the wallet's IP address.

The repair is to compare chains with each other, rather than with the node's tip. Let $K$ be the header chain with the most work that has not been found invalid. The core of the rule in A.5 is to adopt only blocks of $K$. A withheld block now stalls a node only until the honest chain overtakes it, and the fork of N3 is adopted only while it has the most work. Theorem 11(b) of E.4 is stated for this rule, and is false under the naive one.

An attacker can do better by extending its own fork while withholding the bodies, and starting again at the honest tip once it is caught. With a share $a$ of the mining power, its lead rises by one with probability $a$, and otherwise falls by one until it is zero. The node is paused while the lead is positive, which is a share $a/(1-a)$ of the time. The table gives the share of time for which pruned nodes are paused, in [a simulation](../../code/systems/sealed-cell-design/models/fork_choice.py) of fork choice alone, with blocks of equal work and no delays. Each figure is a mean over runs of 20,000 blocks.

| Attacker's share of mining power | 0.1% | 1% | 3% | 10% | 25% | 33% |
| --- | --- | --- | --- | --- | --- | --- |
| Naive rule, single blocks withheld | 95% | 99.5% | 99.8% | 99.9% | 100% | 100% |
| Following $K$, single blocks withheld | 0.1% | 1.0% | 3.0% | 10.0% | 25.1% | 33.1% |
| Following $K$, a growing fork withheld | 0.1% | 1.0% | 3.1% | 11.2% | 33.6% | 49.5% |
| Longest lag in a year in that last case, computed, in blocks | 1 | 3 | 4 | 8 | 25 | 54 |

This attacker gives up its rewards. A selfish miner, which publishes its blocks in the end, gets most of the effect: in the same simulation it pauses nodes for 9%, 24% and 35% of the time in the last three columns. We know of no way for a minority to stop a node for good. But the pauses still show (item 8 of C.5), and a pause of 8 blocks spans the whole window in which a host may release a payment unattended. That problem is open.

Two more clauses keep nodes from getting stuck at a change of rules. If the side without an upgrade is heavier, then work alone would make it $K$, and no peer would serve it. So headers commit to the branch id, and $K$ must contain the release's checkpoints and branch ids. And when the note tree is deepened, its new root needs every block's root. So all nodes keep those, at 13 MB per year (A.4).

## Appendix F. Wallet and relay rules

Consensus stops a note from being spent twice, but it cannot stop a debt from being paid twice. A user approves a payment, sees nothing on chain and tries again, and if the two *tries* spend different notes then both are valid. Nor does consensus see to it that a valid payment is mined before it expires. The wallet rules of A.7 address the first problem, and the relay rules of A.9 the second. This appendix says how far they succeed. [A script](../../code/systems/sealed-cell-design/wallet_relay.py) evaluates its formulas.

### F.0 The idea and the results

There are two safe ways to retry. The retry can spend one of the first try's notes, so that the two share a nullifier and no chain holds both. Or it can wait until the first try has expired unmined. Waiting alone is not enough, because a reorganization could still put the first try on chain, and this is where the pinned block helps.

Suppose that the first try has $h=10{,}000$, and so expires at $x=10{,}064$. A retry on other notes takes $h=10{,}096$, and so pins block 10,064. Its host checks that the first try is not in the chain up to that block. Any chain that accepts the retry's approval contains that very block, and hence the same history below it. So the first try is not there, and in any later block it is invalid.

Claim WP of F.2 makes this precise, for a retry and an earlier try that it names in the host's log. Each wait that one earlier try imposes ends at a known height (Claim WL). Outside the 24 tips around the start of a branch, a wallet that keeps its log can redo a payment on the same notes one block after its expiry, while a retry on other notes waits up to 42 blocks more at class 0. But co-signers can still block each other indefinitely, and a wallet that has lost its log may be locked out for up to 54 blocks, about an hour.

For relays, F.6 proves that a mempool holds only valid transactions that do not conflict, up to a fixed weight, and that, where no other cap binds, a miner that follows the rules omits a payment that is in its mempool all the while it builds the block only if bids at least as high fill the block or its bare allowance to within twice the payment's weight. The rules do not resist censorship. Filling blocks at twice the default fee stops default payments, and at eight times it stops bumped ones. Cheaper floods evict payments from the relays, and the re-offers with which a wallet answers them can name its entry node (F.9, F.10).

### F.1 The wallet rules in brief

A.7 is normative. The host has a chain $C$, which it has read without gaps at level B or S, up to its tip $T$. The default signed height is $h_0=8\lfloor(T-10)/8\rfloor$.

Each approval leaves an *entry* in the log. It holds the txid, the set $S$ of the inputs in the signer's mask (nullifiers of nonzero value, and all prevouts if the mask has cell 0), the expiry $x$, whether the mask *pays* (a payee or a transparent output), a flag *sent* and a label. It also holds an *id*, which a request shares with its retries. A request is either new or *redoes* one id that its user picks, and then it *names* all the entries of that id. The rules read $`x^{*}`$, the lesser of $x$ and the last height of the entry's branch. While $`x^{*}\ge T`$ and $C$ spends none of its inputs, an entry *locks* them against other ids. A note held at or below $h_0$ is *free* if it is unspent and not locked.

A *plan* is a payment laid out for approval, and it *meets* an entry if they share an input. For a plan that pins block $p_k$, put $q=\max(p_k,T-128)$. Up to that height, the pinned block or finality fixes the chain. An entry is *live* if that part of the chain has not settled its fate, which means that $`x^{*}>q`$ and $C$ spends none of its inputs at or below $q$.

- **W1** chooses inputs. It takes one free note from each named entry where it can, and then the fewest free notes that cover the need and a reserve for the second rung.
- **W2** runs on the builder's host before the plan leaves it, and then on every signer's, before any signature. It requires that the plan's expiry is above $T$, and that the pinned block is block $p_k\le T-10$ of $C$. If the mask pays, W2 examines each named entry that pays. It refuses unless $C$ has been read from that entry's height and lacks its txid. It also refuses if the entry is live and not met, which we call the *live test*. If all its tests pass, it writes the new entry.
- The *sent test* of W2 refuses a plan that meets a sent entry of another txid, if $C$ spends none of the entry's inputs and $`x^{*}\ge\max(T,h+10)`$ for the plan's $h$. The *show test* shows the user any unnamed txid that spends from a named paying entry.
- **W3** sets *sent*, and writes missing entries, from a mempool whose transactions the host has checked against the rules for the next block. The entries of an id are one checksummed item, and they leave the log together once all have $`x^{*}\le T-128`$.
- **Build** takes the least class $k$ with $p_k\le T-10$. A build that is unattended, or that repeats a refusal, first waits for a random delay of up to 600 s.
- **Release** makes P, checks what it can, and sends. It starts unattended only from RAM and while $T\le h+18$.
- **Duty U5** asks the user to read the history and the log before paying, and to redo the id for any retry or correction.

Joint plans use class 0, and only the proposer sends one unattended.

### F.2 Wallet claims

Here an *approval* is rule W2 on a signer's host followed by APPROVE on its device, for a transaction with cells, and $C$ and $T$ are the host's chain and tip at W2. A try *runs* on a chain that accepts its txid, and an approval of it runs if that chain also has, at height $p_k$, the block that the approval pinned. Chains are valid under the schedule of branches that the host knows. The claims take the hypotheses of Theorems A and H of B.3, and assume that what an honest host has read of $C$ is what the headers fix (D.7).

**Claim WH (horizon).** Under any host, an approval of class 0, 1 or 2 runs at most 96, 1,280 or 8,256 blocks above the greatest height that existed when it was given. Under an honest host and at class 0, it runs at most 86 blocks above $T$, and at most 54 if $h\le T-10$, as at the default height.

*Proof.* The signed digest $m_k$ contains the hash of block $p_k$, which exists at the time of approval by Theorem H(c) of B.3, with that theorem's error and for a classical attacker. By rule C2, the transaction is mined at most $(h-p_k)+64$ blocks above $p_k$. An honest host tests that $p_0=x-96$ is at most $T-10$, so $x\le T+86$. If $h\le T-10$, then $x=h+64\le T+54$. ∎

**Claim WP (paying once).** Let W2 pass on an honest host for an approval $\beta$ whose mask pays someone and that names a paying entry of a try $\alpha$ with a different txid. Then no valid chain that equals $C$ up to height $q$ accepts both txids. At class 0 we have $q=p_0$, so no valid chain runs both the try $\alpha$ and the approval $\beta$. At classes 1 and 2, the same holds among the chains that hold block $T-128$ of $C$.

*Proof.* Let a valid chain $C'$ equal $C$ up to $q$ and accept both txids. A txid fixes its nullifiers and prevouts, so $C'$ spends every input in the plan's set and in the entry's. If the plan met the entry, $C'$ would spend one input twice, against C4 or the transparent rules. So it does not, and the live test passed only because the entry was not live.

There are two ways not to be live. If $`x^{*}\le q`$ for the entry, then by C1 and C2 the chain $C'$ holds $\alpha$ at or below $q$. If $C$ spends an input of the entry at or below $q$, then $C'$ holds the same spender at the same height, and since $C'$ spends no input twice, the spender is $\alpha$. Either way $\alpha$ is in $C$, above the entry's height, where the host has read. So W2 would have refused.

At class 0, the plan's expiry $x>T$ gives $p_0=x-96>T-128$, so $q=p_0$. A chain that runs $\beta$ holds block $p_k$ of $C$, and each header fixes its parent. So it equals $C$ up to $p_k$, and up to $T-128$ if it holds that block of $C$. ∎

The proof reads nothing but the entry and $C$. So at class 0 the claim holds for any tree of blocks, builder, delegate, co-payer and leaked member, for a stale view, and for a cloned or rolled-back disk that has the entry. A txid that is approved twice, on different pinned blocks, is tested each time. A *cancel*, which is a redo with no payee, never runs together with a try that it meets, but it says nothing of the id's other tries (F.4).

Claim WP concerns one pair of tries. While an id is in the log and forks respect finality, it pays only once if every approval of the mask of one of its paying entries, whoever gives it, passes W2 on an honest host and names all the earlier ones, as on a single host whose log is intact. For if two tries of the id ran, the later of their two approvals would have named the other's entry (two masks of one txid lie outside the claim and the model of F.3, and rest on a clause of W2 in F.4). On a cloned or rolled-back host this can fail (F.3).

Refusing everything would satisfy Claim WP too, so refusals must end.

**Claim WL (refusals end).** Let $A$ stand for the first height of a branch.

(a) An entry locks no note, and fails no plan in the sent test, at a tip $`T>x^{*}`$.

(b) An entry fails no plan in the live test at a tip $`T\ge x^{*}+128`$. For a plan that was built at that tip with the default height, $T\ge x+42$ is enough, or $`T\ge x^{*}+43`$ if the branch ends before $x$.

(c) Build refuses the default height only while $`h_0<8{,}192`$, and at the 24 tips from $A-14$ to $A+9$.

*Proof.* (a) Locks need $`x^{*}\ge T`$, and the sent test passes when $`x^{*}<\max(T,h+10)`$.

(b) We have $q\ge T-128$, which gives the first bound. At the default height $p_0=h_0-32\le T-10$, so the class is 0 and $q\ge h_0-32$. The entry is not live once $`h_0\ge x^{*}+32`$. If $`x^{*}=x`$, a multiple of 8, this holds when $T-10\ge x+32$. Otherwise $`x^{*}+1`$ is the first height of a branch and a multiple of 8, and $`T-10\ge x^{*}+33`$ is enough.

(c) The branch of $h_0$ must hold $h_0+30$. Both $h_0$ and $A$ are multiples of 8, so this fails exactly for $A-24\le h_0\le A-8$, that is for $A-14\le T\le A+9$. ∎

So a host whose log is empty, that reads at the level A.6 asks for and is not paused at a pruned node (A.5), refuses a new request at the default height only in case (c), for lack of free funds with the reserve, or because the payment exceeds a limit of A.2 or fails a device rule. A redo often need not wait at all. An entry's inputs were free when it was written, so a redo can take those of an unsent entry at once, unless a fork or another spend has taken them, or the account is shared and block $h+10$ has passed.

The claim bounds each test for a given entry, and every new try writes another. Two members of a shared account who each rebuild the plan can therefore refuse each other forever. Some cases need the user's help. A redo of a try with only transparent inputs must list them or wait. An unattended redo that is refused ends, and its caller must ask anew. Two declined plans have two ids, so spending both sets of notes needs a cancel, or a wait until $x$.

**Claim WE (entries leave the log).** An id leaves the log at most 214, 1,398 or 8,374 blocks above the greatest tip at which one of its entries was written, if the greatest class among them is 0, 1 or 2. The bound is 182 if each had $h\le T-10$ when it was written. At a tip $`T>x^{*}`$, an entry affects a request only if the request names it or has its txid. Writing an entry takes an act of the host's user or calling program, approvals under the policy of one of the host's notes, or a signature under one of its transparent keys.

*Proof.* W2 requires $p_k\le T-10$, so $x=p_k+(h-p_k)+64$ is at most 86, 1,270 or 8,246 blocks above $T$, and 54 if $h\le T-10$. W3 writes entries only for transactions with cells that are valid in the next block, which have $h\le T-10$. The id leaves once the tip is 128 above its greatest $x$.

The rules read an entry that is neither named nor of the request's txid only for locks, in the sent test, in the show test and in Release. By Claim WL(a) the first two are over. The other two read only entries with $`x^{*}\ge T`$, because every rule of A.7 reads an entry's expiry as $`x^{*}`$. Last, W2 starts on such an act, and W3 needs a checked transaction that spends the host's inputs, which has approvals by Theorem A of B.3 or, for a transparent input, a signature under the host's key. ∎

Theorem B of B.3 bounds what one approval can cost, whatever the log holds.

#### Where a wallet can still pay twice

Claim WP needs the log to connect the two tries, and that can fail in several ways. The user may repeat a payment without naming it, or split a batch. The entries may be lost, or may have left the log. One debt may get two ids, through a loss or through W3. Clones that cannot see each other, disjoint quorums or two users' hosts may each pay it. Two quorums of a slow shared account have a member in common, since A.6 requires $2t>n$, but that member may be malicious or may have lost its log. A transaction with no cell leaves no entry, and a wallet whose birthday is set too late reads too little of the chain.

The user or the host can also get around the rules. A user may pass over a spender that the show test displays, or pay by other means, trusting that a try is ruled out at a height $q$ above $T-128$. A lying host may collect two approvals. And a cancel that is not yet mined can be undone, by a user who releases the try after a rollback or from a clone, or by a builder outside the canceling quorum.

The first try stays dangerous for the time that Claim WH gives. That is 54 to 86 blocks at class 0 under an honest host. It is a day or a week for a slow account, including the single account at index 7, whose post-dated approvals no mempool shows.

The rules also cost time. A try that has been sent can be neither canceled nor retried on its notes before $x$, and a paying retry on other notes waits until the try's entry is no longer live. On a shared account every try counts as sent from block $h+10$. A co-payer needs no notes to learn a party's nullifiers, hold an option on its payment and keep its notes locked until $x$. A.7 lists a few more limits.

#### What the rules leak

A retry, or a clone that loses a race, may show a nullifier twice. A retry on other notes, made as soon as its wait ends, has a height 96–104 above the expired try, within one branch. At a slow class the wait ends only when $T-128$ or $p_k$ reaches the try's expiry, and Build takes such a class only if $h>T+22$, so the gap is at least 216. Items 1 and 3 to 6 of C.5 give the leaks from rungs, named entries, late releases and repeated offers.

A refusal in W2 shows a co-signer the host's tip and the range that it has read. It depends on the entries that the plan names or meets, on those of its txid, and on those that share an input with a named one. The inputs that W1 picks depend on all the locks. A user who acts as a block arrives shows that timing, and a co-payer who withholds its part will recognize the next spend of the same notes. A peer, co-signer or prover who also holds full viewing keys can read unsent cells through their digests, and a prover of P who has the full viewing key and the address can rebuild the body.

### F.3 The wallet model and its runs

The claims of F.2 are about wallets in trouble: restored, cloned or caught in a fork. We tested them on [a model](../../code/systems/sealed-cell-design/models/README.md) that plays out such histories at random, and we call each history a *world*. Its rates depend on distributions that we chose, so they serve to compare rules and are not forecasts.

The model runs Build, Release and rules W1 to W3 with the real constants, for transactions with one mask and with no fee exponent, bumps or delays. One user has two single accounts and a seat in a 2-of-3 account, of which at most one key has leaked. A world has 120 events on a tree of blocks with up to four tips. Hosts are restored, cloned and rolled back, and they lie. The user reads the labels of the log correctly. The attacker holds every signature and decides what is mined and what a mempool shows. After each approval, a search looks for a chain that breaks a claim.

In [32,000 worlds](../../code/systems/sealed-cell-design/models/wallet_worlds.out), with 794,000 approvals, no check failed, and no intact host paid twice from a single account. After a loss or on the shared account, 368 debts were paid twice, all but one of them under two ids. Refusals ended by the heights of Claim WL, and for nine in ten refusals in the live test the search found a chain on which both tries could run. Random search is a blunt tool, though. When we [switched off](../../code/systems/sealed-cell-design/models/wallet_clauses.out) 24 clauses one at a time, runs of 8,000 worlds noticed 17. F.4 gives the failures that need a rarer history.

#### How often a retry pays twice

Suppose that the attacker holds the first try of a payment, and that the retry comes 1 to 120 blocks later. The table gives the percentage of [4,210 runs](../../code/systems/sealed-cell-design/models/wallet_retries.out) that pay twice, for a busy wallet that receives a note every 8 blocks and pays every 12. Where there are four figures, they are for reorganizations of depth 0 / 3 / 10 / 127. The last column switches off step 3 of W2 in A.7, which tests the named entries, and the clauses on ids.

| Case | With the rules | Without the tests |
| --- | --- | --- |
| The host is intact | 0 | 0 / 0 / 1 / 17 |
| The first try is mined, and the caller reads no history | 0 | 100 |
| A clone has taken one of the inputs | 0 | 0 / 6 / 14 / 50 |
| The retry comes from another account | 0 | 35 / 37 / 43 / 66 |
| The host is restored, and does not read the mempool | 1 / 1 / 3 / 20 | The same |
| The host is restored, and reads the mempool | 0 / 0 / 2 / 19 | The same |
| The host is restored after a try of class 1, dated 200 blocks ahead | 5 | The same |
| The host is rolled back to before an earlier retry | 0.5 / 0.5 / 2 / 19 | 1 / 1 / 3 / 22 |
| The same, with that retry mined and no history read | 17 | 100 |

In the first four cases the host has its log, and the rules remove every double payment. The price is a mean wait of 14 blocks on an intact host, against 11 without the tests, and of 34 when the retry comes from another account. After a restore or a rollback the tests have little to read. What protects the retry then is mostly that W1 picks the same notes again, so that it conflicts with the first try, and the conflict shows: at class 0, 53–58% of these retries repeat a nullifier. A quiet wallet repeats one in 80% of such runs, and after a restore it pays twice at most about a third as often.

#### When a payment is mined

The lag $t-h$, from a payment's anchor to the block that mines it, is public. So a payment that was held back could stand out, and A.7 adds a random delay to blend it in (C.8). The table gives the statistical distance of its lag from that of a promptly sent payment, as [computed](../../code/systems/sealed-cell-design/models/release_timing.py) for blocks that arrive as a Poisson process. A pair of figures is for signers who take 2 s / signers whose mean times range from 10 to 300 s, two populations that are themselves 0.17 apart.

| Payment | With the rule | Without it |
| --- | --- | --- |
| Post-dated, and sent after a delay | 0.14 / 0.13 | 0.88 / 0.93 with no delay |
| A retry that has waited, built after a delay | 0.12 / 0.07–0.10 | 0.85–0.87 / 0.56–0.71 with no delay, and up to 0.88 / 0.76 if built before the delay |
| Joint, with 2 to 16 parties who answer in 30 s on average, anchor $h_0+16$ and one delay | 0.14–0.17 / 0.10–0.16 | 0.60–0.82 / 0.58–0.87 at anchor $h_0$, and 0.27–0.65 / 0.14–0.60 if every party delays |

### F.4 What each wallet clause prevents

Many clauses of A.7 look fussy until one sees what goes wrong without them. Each paragraph gives a clause and the failure that it excludes.

#### Paying twice

Claim WP protects a retry only from the tries that it names. The first four clauses keep an intact host from forgetting to name one.

**A redone id must have an entry, and a request ends at "mined" or at an unattended refusal.** Otherwise a program whose first try was mined can keep asking until the id leaves the log, at $x+128$. No entry is then named, every test is vacuous, and the debt is paid again.

**A request names one id, and a cancel pays nobody.** A plan that ended one id and paid under a fresh one would split a debt in two. The show test, which warns only of spenders that the request does not name, would stay silent.

**A logged txid redoes its own id.** A fork that replaces the pinned block voids the signature but not the txid, so the same transaction can be approved again. The fork must be 11 blocks deep, or 43 at the default height. Suppose that this transaction is a retry on other notes, which was safe only because its pinned block ruled out the first try. The new fork may mine that try. Without the clause, the second approval need not name it, so nothing tests for it and both tries pay.

**A logged txid is refused if the user picks another id.** Suppose that one debt has entries under the id that the user picks, and that a builder presents a plan whose txid is logged under another. If the previous clause overrode the user's choice, W2 would test the wrong entries, and the host would pay twice with no fork.

**The show test also reads the entries with $`x^{*}\ge T`$.** After a rollback or a clone, a host may find its own forgotten retry in the mempool. W3 logs it under a new id and so locks its notes, and a redo then avoids the very notes on which it should conflict. Without the clause, a host that reads the mempool would pay twice where one that does not read it conflicts. If this test and Release used $`x^{*}>T`$, the failure would return at the one tip $`T=x^{*}`$, where the lock still holds and a fork of one block can mine the forgotten retry.

**The entries of an id are one checksummed item.** Otherwise an id that has lost its live entry passes the test that an entry exists, and the lost try is not tested.

**W2 runs once for each host, session and mask of cells.** It also tests a named entry of the same txid if its input set differs, and the device shows the mask. Otherwise two masks of one transaction can each pay the debt, the second passing for a retry of the first. If W2 ran once per txid, it would also skip a plan that returns in a new session. The price is that a host cannot sign a second mask even honestly, so at $t=n$ a session that needs one never completes.

**An entry "pays" even if it has only transparent outputs.** Otherwise the redo of a payment to the transparent pool skips the tests.

**An entry keeps the expiry $x$ that is on the wire.** If $x$ were clipped to the end of the branch when the entry is written, a postponed change of branch would leave the try valid after the entry has ceased to be live.

**No status "canceled" is shown.** It would mean nothing if the paying entry had been lost, if the chain had not been read, or if the id had been paid and had left the log. A fork can also remove the cancel and revive the try.

**Joint sending starts under the same conditions as Release.** Otherwise it runs unattended from disk after a rollback or a clone, and hands over a canceled payment. A host that still holds the session in RAM can do so anyway when its clone cancels (A.7).

#### Being locked out

**Every entry has an id,** even for a sweep or a payment to oneself. An entry with none could not be named, so its inputs, with up to 64 notes among them, would stay locked for up to 86, 1,270 or 8,246 blocks, by class.

**W2 drops only the id's other sessions, and a new entry inherits the flag *sent*.** Dropping all named sessions would drop the one being signed, and a second approval of a sent txid must not make it look unsent.

**Locks and the sent test ignore an entry once the chain spends one of its inputs.** On this chain, such a try is either mined already or never will be. Without the exception for locks, a cancel that spends one input leaves the others locked until $x$, which may be a week away. Without it for the sent test, a canceled try still counts as sent, and W1 picks notes that W2 refuses.

**The builder's host runs W2 first.** A builder with no entry for its own plan rebuilds on other notes after a refusal, while co-signers who signed the old plan find it live and not met. Each new plan leaves new entries at some of them, so honest co-signers can refuse rebuilt plans in turn without end. With its own entry, the builder's W1 takes a note of the old plan, or the builder waits.

#### Showing too much

**An entry of a shared account counts as sent from block $h+10$.** Another member may have sent the try, and this host's mempool may not show it. Without the clause, the host signs a second try that shares inputs with the one already sent. Relays that hold the first refuse the second, so it may expire or be mined late, which marks it (K4 of F.9). The price is that an abandoned prompt plan locks the co-signers until $x$.

**W1 takes a transparent input only if the request lists it.** Otherwise a redo is forced to publish a transparent input of a try that nobody saw.

**Offers beyond those of relay rule R6 need the user, and a re-offer reads no peer's listing of its mempool.** This is the guard against K5 of F.9. Unlimited re-offers would also let a restored wallet's barred retry in late, which reveals the first try's $h$.

**Joint parties exchange their cells and value proofs at block $h+10$, while the proposer's delay runs, and only the proposer sends.** If the handover waited for the delay, the lag would show the number of parties. For 2, 4 and 16 parties who answer in 30 s on average, its distance from a prompt payment's would be 0.17, 0.19 and 0.24, against 0.14, 0.15 and 0.17 with the clause. Answers that take 120 s give 0.29, 0.46 and 0.83, against 0.16, 0.24 and 0.64.

**A session serves one sighash.** Otherwise the same cells can be approved under two txids, which links them, although no funds are lost.

**Release runs unattended only while $T\le h+18$.** Otherwise a plan that a co-signer has been refusing goes out just as the first try expires, which marks it on chain. The price is that slow signers must send by hand. A prompt payment has 2 to 9 blocks left before tip $h+19$, so signing times of 30, 120, 300 and 600 s miss the deadline in 1%, 10%, 38% and 79% of payments.

### F.5 The relay rules in brief

A relay fetches and checks 114 kB of proofs for a payment that may never pay a fee. So its rules are mostly about what an attacker can make it fetch, keep or throw away. A.9 is normative.

Only single transactions are gossiped, among nodes that hold the whole nullifier set. The *keys* of a transaction are its nullifiers and transparent inputs, and two transactions conflict if they share a key. A node never replaces a transaction by a conflicting one, but a block that mines one *kills* the other. With a token for gate $j$, a transaction's *bid* is $r=e+j$, and it pays $2^r$ fee units, $\mathrm{be}$, per unit of weight. Its *priority* is $2^{\min(r,2)}/w$, and $`x^{*}`$ is the lesser of its expiry and the last height of its branch.

All limits are in units of weight. A block holds $B_w$, of which a *bare allowance* of 80 may be unsealed. A mempool holds $N=16B_w$, and a fetch budget refills at $\rho=2B_w$ per 75 s. A reference payment weighs 5 and takes 116.6 kB with its proofs (G.6), so a unit stands for about 23 kB.

- **R1** admits a transaction in *stages*, all from one peer: an offer, the body and the proofs. The tip must be at least $h+10$ and at most $`x^{*}-4`$, the transaction must be valid in the next block, and nothing in the mempools may conflict with it.
- **R2** makes room by evicting a random transaction, with probability inversely proportional to its priority. That txid is then *barred* for 8 tips, or until a token raises its priority. Its keys are barred for 8 tips and never past $`x^{*}`$, against newcomers whose $\min(e,2)$ is at most its $\min(r,2)$.
- **R3** drops whatever a new tip makes invalid. It stores mined and killed transactions for 10 blocks, in case of a reorganization.
- **R4** keeps the highest token of each transaction.
- **R5** gives one budget to the peers that the node chose, and another to its inbound peers. One of each peer's waiting offers is *drawn* to go next. While a budget is positive, the node picks a peer with probability proportional to $1/w$ of that offer, debits $w$ and fetches it. It refunds what the fetch turns out not to cost.
- **R6** announces a new transaction after a random delay. A wallet *re-offers* an unmined payment 9 tips after its last offer, until $h+34$, and only to its *entry node*, the node to which it first gave the payment.
- **R7** builds a block. The miner orders its mempool by bid, and takes into a *list* each transaction that still fits under the caps of consensus rule C1 other than the bare allowance. It uses the best-paying seal in hand that covers only members of the list that are still in its mempool. Then it *walks* what is left of the list and the rest of the order, each by bid, and adds bare whatever fits.

### F.6 Relay claims

These results say that a node's mempool stays valid and bounded, that it shares its bandwidth fairly, and that, where no other cap binds, a miner omits a payment that its mempool holds both at the list and at the walk only if bids at least as high fill the block or its bare allowance to within twice the payment's weight. None says that a payment will be mined. Each concerns one honest node since its start. A transaction is *valid* at a height if a block there could hold it alone, under rules C1 to C4.

#### The mempool

**Claim NV (validity).** Assume that accepted facts hold (Theorem F of B.1), that the event Col of B.1 does not occur, and that the mempool for $c=0$ holds only valid transactions and refuses keys that either mempool holds. Then the transactions with cells in the mempool are valid at the next height, weigh at most $N$, and share no key with each other or with the other mempool. A block that R7 builds from them, with seals that pass Check and a correct header and coinbase, passes C1 to C5.

*Proof.* R1 admits a transaction, and R3 readmits one, only if it is valid at the next height and shares no key with the mempools. R2 then restores the bound $N$. Between tips, an eviction only removes, and R4 accepts a token only if it opens its gate on the checked body, as C4 asks. At a new tip R3 removes whatever is no longer valid. The checks of proofs need not be repeated, because block $h$ fixes the anchor, the pinned blocks and, by C2, the branch with its registry, and so the facts.

In the block, each transaction spends only mined prevouts and notes under $\mathrm{root}(h)$, so none depends on another. All of them are in the mempool at the walk, so they share no key, and C4 and the transparent rules hold for all together. R7 makes the list and the walk at one tip and tests the caps of C1, and C2 and C3 hold for each. The proof of Theorem S in B.2 needs only these facts, C4 and the exclusion of Col. It shows, without the test of C5, that the counter equals a sum of values that are not negative. ∎

**Claim NH (holding a key).** At a tip that R1 allows, a node drops a valid transaction that meets its policy, and that a peer delivers on time and as offered, for only two reasons. A transaction in one of its mempools has one of the same keys, or a bar of R2 applies. A transaction with cells holds or bars its keys only at the 54 tips from $h+10$ to $x-1$, and under spend authority it has approvals under each honest policy (B.3) whose note it spends.

*Proof.* The other drops concern validity, the tip, the policy or the peer. By Claim NV a transaction in the mempool is valid at $T+1$, so $`h+10\le T<x^{*}`$. A bar on keys starts at an eviction and ends at $`x^{*}`$. The last part is Theorem A of B.3. ∎

So nobody can hold a note without approvals under its policy, or a transparent input without its authorization, although whoever has a copy of an approved transaction can offer it. Any $t$ members can hold a note, and a rival quorum can hold it or race for it, again after each $x$. Nobody can get a txid rejected by sending junk under it, since no failure is remembered, or lower a token that the node has seen. A peer can deliver the transaction without its token first. If the bar outlived $x$, it would refuse the redo that a wallet with its log makes at $x+1$.

The bar on a txid limits little. With no reorganization, a txid enters at most 9 times: the 51 tips at which R1 accepts it leave room for 6 waits of 8 tips, and its priority rises at most twice. But new txids are free, and the same note can back a new transaction at once after a kill, and within 8 tips after an eviction.

**Claim NE (eviction).** One eviction picks a given transaction, of weight $w$ and bid $r$, with probability less than $2^{2-\min(r,2)}w/(N-80)$.

*Proof.* R2 evicts only while the mempool with the newcomer weighs more than $N$, so the candidates weigh more than $N-80$. Each has $1/p\ge w_i/4$, so these values sum to more than $(N-80)/4$, and ours is $w/2^{\min(r,2)}$. ∎

An eviction frees at least 5 units, and under a flood a full mempool admits up to $2\rho=N/4$ units per 75 s. That makes up to $N/20$ evictions per block. A reference payment is then evicted at a rate of about 1/4 per block by a flood at its own bid, and of 1 per block if it bids 0 and the flood 2. In that worst case the rate is about $w/5$, or 13 for a transaction of 32 cells.

Listings repair what a quiet node has missed. If nodes have room, share a tip and stay within their budgets, then after a tip that is 3 modulo 8 a node holds, or has a conflict or a bar for, whatever its chosen peers list and serve with at least 4 blocks left. An attacker can break each of these conditions.

#### Fetching

**Claim NB (fair fetching).** Take one budget under the schedule of R5, which starts at $b_0$ and may have a ceiling.

(a) The fetches that have ended by time $\tau$, in seconds, cost less than $b_0+\rho\tau/75+80$.

(b) Let at most $n$ peers share the budget at any time, and let one of them have a drawn offer of weight $w$. However the others stall, lie or reconnect, the expected wait until the node picks that offer is less than $75\,(nw+80)/\rho$ seconds.

*Proof.* A debit is at most 80, since R1 drops heavier offers, and is taken only from a positive budget, so the budget stays above $-80$. (a) The ended fetches cost at most the debits less the refunds, which is at most $b_0+\rho\tau/75$ less the present budget.

(b) Let $Y$ be the sum of $1/w_i$ over the drawn offers at some pick. Offer $i$ is picked with probability $1/(w_iY)$ and debits $w_i$, so the expected debit for other peers is less than $n/Y$. That is $nw$ times the probability of picking ours, whatever came before. Summing over the picks up to ours, the expected total $D$ of the earlier debits is less than $nw$, and ours is picked with probability 1 since each $w_i\ge 5$.

While our offer waits, the node picks again whenever the budget is positive, so the refill is never lost to the ceiling. A refund never lowers the budget. So after $\tau$ seconds the budget exceeds $-80+\rho\tau/75-D$, and our offer is picked before this is positive. ∎

With 117 peers, the bound is about 62 s for a reference payment at $B_w=400$, and 10 s at $B_w=2{,}560$. A stage may then wait for $m$ older open stages on the same txid or key, for at most $2+2\lceil\log_2(m+1)\rceil$ seconds by R5, or 16 s at $m=117$. The claim assumes that the honest peer has a connection at all. It also starts only when the offer is drawn, and attacks K1 and K3 of F.9 starve a payment before that, in the honest peer's queue. A node announces only what it has checked, so invalid data travels one hop.

#### Building blocks

**Theorem NM (room goes to higher bids).** Let a miner follow R7, and ignore all caps but $B_w$ and the bare allowance. Let $V$, of weight $w$, be in its mempool both when it makes the list and when it walks, but not in the block. Let $r$ be the bid of $V$ when the list is made, and call a transaction *high* if its bid at the walk is at least $r$.

(a) If $V$ is listed, the block's bare high transactions weigh more than $80-w$.

(b) If $V$ is not listed, either the bare high ones weigh more than $80-2w$, or all the block's high ones weigh more than $B_w-2w$. If the seal covers the whole list, the high ones weigh more than $B_w-w$.

*Proof.* By R4 bids only rise, so in each part of the walk whatever comes before $V$ is high.

(a) Until the walk of the list ends, the block holds only listed transactions, and these fit under $B_w$ together with $V$. So the allowance refused $V$, and the bare transactions before it weigh more than $80-w$.

(b) The listed transactions that came before $V$ in the order of the list are high, and weigh more than $B_w-w$, since $V$ did not fit beside them. This gives the last sentence. It also shows that the other listed transactions weigh less than $w$. At $V$'s turn, each transaction in the block is listed or came before $V$ in the second part of the walk, so those that are not high weigh less than $w$. If the allowance refused $V$, the bare ones weigh more than $80-w$, and if $B_w$ did, all weigh more than $B_w-w$. Subtract those that are not high. ∎

If seals could cover transactions outside the list, a supplier could crowd out a top bid. The loss of a second $w$ in (b) is real. Take $B_w=400$ and no seal. Eight transactions of weight 47 come first. Then comes $V$, of weight 31, which misses the list, and last a lower bid of weight 5, which makes it. The walk adds one 47 and the 5, and has no room left for $V$, although $V$ would have fitted beside the 47.

Let $s$ be the share of blocks whose miner has a seal of its whole list in hand, its own or an honest supplier's. If the other blocks have no seal, the chain's average capacity is

```math
\mathrm{Cap}=sB_w+80(1-s).
```

Suppose that all miners follow R7, that no other cap binds, and that a payment reaches their mempools and stays there. By the theorem, it expires only if high transactions fill every block to within $2w$ of its capacity. Even a few seals help. A promptly sent payment has at least 47 blocks left. If sealed blocks come independently and have room, it expires with probability at most $(1-s)^{47}$. That is 9% at $s=0.05$ and 0.7% at $s=0.1$. An attacker can take that room away by paying for all of $\mathrm{Cap}$.

No relay rule reads a merged proof. A seal does not depend on its block, so the seal of an orphaned block can be mined again whole, but one mined, killed or expired member voids it. A miner must therefore reseal after a new tip, and a block found in that time carries only bare transactions. If resealing takes $\tau$ seconds, the share of blocks found during it is $1-e^{-\tau/75}$: about 2% at the 1.3 s that G.5 measures from kept wide objects at 16 and 64 payments, and 12.5% at 10 s. From four merged objects, the step times of G.5 still add up to 1.3 s for up to 1,024 one-cell payments. A miner that keeps only its first-level objects [needs longer](../../code/systems/sealed-cell-design/wallet_relay.out). On one core it takes 2.4 s for 512 payments and 6.1 s for 1,536, or 3% and 8% of blocks, and about 30 s, or a third of blocks, scaled to 7,500. Much of that is merging, which can be done before the tip arrives. Range seals (C3, B.1) change no relay rule, and their only reward is the disk that they save.

#### What relaying leaks

We leave it to stem routing or Tor to hide where a transaction comes from. Relaying has these further leaks.

- A spy sees which peer announces a transaction first, how conflicting transactions spread, and what each node lists. A node that fetches from a listing shows that it lacked the transaction.
- Re-offers and fee bumps come from the wallet. A.9 removes the direct test of ownership (K5 of F.9), but a re-offer can still name the entry node (F.10).
- Whoever knows a nullifier can send a junk body to test whether a node holds it, even before the node announces it, and so can locate the entry node. A miss costs nothing, since "not found" is a legal answer when the node asks for Au (relay rule R5 in A.9).
- An exponent $e>0$ is public, and marks congestion or a retry. A retry that shares a note with a try in the mempool must wait for that try to leave, so a host that has lost its log may reveal the earlier try by having its retry mined late.
- A block shows which seal covers each transaction and which are bare, and a supplier can set this mark. Suppliers also see the miner's list.

### F.7 The relay model

[A scaled model](../../code/systems/sealed-cell-design/models/README.md) runs rules R1 to R7 on eleven relays and four miners, each of which chooses three peers. It has $B_w=50$, a bare allowance of 20 and $N=800$, and the real windows of heights. Honest payments have one cell and arrive at 1.5 per block. The attacker has four inbound connections to every node, and sees every node's state. The model has no bandwidth, deadlines or transparent items, and all nodes see a new tip at once. Its wallets read no listing. They lose their state only in the runs with a lost log, where the re-offers of the first try stop. No run drops R6's clause on RAM or plays attack K5 of F.9. As in F.3, the rates serve to compare rules and are not forecasts. F.10 has its runs under attack.

A simpler run shows why R7 breaks ties at random. With one miner, the real allowance of 80, $B_w=400$, no seals and no eviction, an attacker keeps a stock of decoys waiting at the victims' bid. Serving the oldest first is perfect until the queue is longer than a payment's life, and then almost nothing gets through. The table gives the [share of victims that expire](../../code/systems/sealed-cell-design/models/relay.out).

| Decoys waiting | 300 | 900 | 1,260 |
| --- | --- | --- | --- |
| Oldest first | 0% | 88% | 89% |
| Rule R7 | 8% | 42% | 54% |
| Rule R7, for a victim of weight 19 | 79% | 92% | 94% |

### F.8 Four open problems of the relay

The rules leave four problems, which we can price but have not solved. The prices depend on the block weight cap, so we compute them for three values.

|  | $B_w=400$ | $B_w=2{,}560$ | $B_w=37{,}500$ |
| --- | --- | --- | --- |
| Fetching at the full $2\rho$, in MB per second | 0.5 | 3.2 | 47 |
| Fee units per day to keep it there (O1) | 24,000 | 154,000 | 2,260,000 |
| Fee units to fill a sealed block at bid 1 (O2) | 800 | 5,120 | 75,000 |
| A full mempool, in GB (O4) | 0.15 | 0.96 | 14 |

**O1, unpaid traffic.** An attacker gives one transaction of 32 cells to the miners first, and then gives the relays a different one, of weight 80, on each of its 64 nullifiers. The relays fetch them all, and the next block kills them. Only the first pays a fee, of 67 units, and for a miner even that is free. This keeps relays fetching at four times the rate of a full honest load. The parked transactions of K1 are cheaper still.

**O2, paid censorship.** Miners order by bid, so whoever fills $\mathrm{Cap}$ at a higher bid in every block stops a payment. With no seals, outbidding the default fee costs 160 fee units per block. Seals raise that price, as in the table, but do not prevent the attack. Sweeps and restored hosts cannot bump their fees at all. Only the greatest bid is safe from higher ones (K2), and a payer who would pay more must go to a miner directly.

**O3, incentives.** No rule pays relays, suppliers or the makers of range seals, and at light load no miner needs a prover. At 0.1 payments per second, bare proofs then add 0.36 TB per year until someone seals them. A bare payment that other nodes have not already checked may cost a miner more in delay than it pays, and a sender can force this by giving different nodes different proofs. Miners can also pad their blocks for free, which floods every wallet's scan.

**O4, scale.** A relay keeps its mempool, a store of the same size for R3, and the whole nullifier set. Anyone can merge proofs, but merged proofs are not gossiped, so they save no traffic. At the 3,500 payments per second that the deepest note tree admits, every relay takes in 408 MB per second (G.6).

### F.9 Attacks on the relay rules

These five attacks explain several clauses of A.9, and show where those clauses stop. They delay or expose payments, and none steals funds. The rules remove only the last.

**K1, parked transactions.** An attacker can flood the relays with transactions that never pay. Suppose that no miner seals. A transaction of weight 76 to 80 then fits in a block only if it goes first. The attacker gives the miners such wide transactions, of 32 cells and at bid 0, and one of weight 5 per block at bid 1, so that the wide ones stay *parked*. Then it gives the relays small decoys at bid 2, each of which reuses a dummy nullifier of a wide one. The miners refuse the decoys as conflicts, so none is ever mined or killed, and they crowd honest payments out of the relays' mempools.

This costs 10 fee units per block, a sixteenth of the price of filling the bare allowance at bid 1. At $B_w=400$ it buys the relaying of 1,600 units of weight per block, and takes fresh proofs for 320 decoys. A full mempool holds 1,280 decoys, on the keys of 20 wide transactions. With no bar on keys these suffice, since the key of an evicted decoy is reused at once. With the bar of R2, a key is idle until its decoy expires or until 8 tips after the eviction. The attacker can pick an expiry 4 to 11 tips ahead, so the full rate at bid 2 needs the keys of 8 to 11 blocks of decoys, or 40 to 55 wide transactions. Decoys whose $e$ rises from 0 to 2 pass the bar twice, at a lower priority. The bar raises the attacker's stock and does not remove the attack.

The attacker also needs funded notes and proofs. A decoy at bid 2 must be able to pay 20 fee units, so it needs an input worth that much, and this input is a key too. The attacker therefore [holds](../../code/systems/sealed-cell-design/wallet_relay.out) 1,280 such notes with no bar, worth 25,600 units, and 2,560 to 3,520 with it, worth 51,200 to 70,400. They are tied up but never spent. Proving all the decoys afresh takes 67 core-seconds per block, or 6,300 at $B_w=37{,}500$, and offering a decoy again after its bar saves part of that. The model of F.7 counts neither the notes nor the proofs.

**K2, the exponent defeats fee bumps.** The gates can raise a default payment's bid only to 2, and an attacker can bid 3. Filling every block at that bid costs $`8\,\mathrm{Cap}`$ fee units per block, or 640 with no seals. The auction is also lopsided: to bid higher, the victim must wait up to 54 blocks and sign again, while the attacker needs one block. Capping the bid in the miners' order would restore the lottery among equal bids, but miners need not follow such a rule.

**K3, the exponent does not buy entry.** Priority stops at a bid of 2, so a flood at $e=2$ competes in the relays on equal terms with any higher bid. By Claim NE the risk of eviction grows with the victim's weight. The cap cannot simply be lifted, because the decoys of K1 never pay what they bid. Without it they would take the greatest bid for the same price, and a fee bump would protect nothing.

**K4, a restored wallet's retry is marked on chain.** Suppose that an attacker is filling blocks, and a host loses its log while its first try waits in the mempools. A retry on the same note cannot enter until that try leaves. So even at a higher $e$ it expires and links to the next retry, or it is offered again and mined late, with a lag that fresh payments at that bid seldom have. The larger fee may also lead the host to pick other notes, and then both tries can pay.

**K5, re-offers that follow a listing reveal the origin.** If a wallet re-offers whatever a peer lacks, the peer can leave a txid out of its listing, and so test, for free and with certainty, whether the wallet owns that transaction. Rule R6 therefore reads no listing.

Two things delay payments with no attacker at all. Under load, more of the sealing has to be done after the new tip arrives, and more blocks carry only bare transactions (F.6). And at a change of branch, wallets on default settings build nothing for 24 tips (Claim WL). At 90% load the deferred payments take $24\cdot 0.9/0.1=216$ blocks to clear, four times a transaction's life.

### F.10 Runs of the re-offer rule

Re-offers are how a wallet survives a flood: if its payment is evicted, it sends it again. But a transaction that has left every mempool can come back only through the node to which the wallet gives it, so a spy who sees it return has found the entry node. If that is the wallet's own node, the spy has found the wallet.

Rule R6 limits both sides of this trade. Its period of 9 tips outlasts a bar that began within a tip of the last offer. Its stop at $h+34$ keeps a barred retry from entering late, which would mark it. A payment gets two re-offers if it is sent by $h+16$, one if by $h+25$, and otherwise none.

The table has [runs of the model](../../code/systems/sealed-cell-design/models/relay.out) of F.7, with about 2,900 payments in each row and no seals unless it says otherwise. A payment *names* its entry node if a re-offer enters. In the model a wide transaction has 16 keys, so the 40 to 55 of K1 become 20 to 28.

| Case | Expire | Name the entry node | Expire with no re-offers |
| --- | --- | --- | --- |
| K1 with 20 parked, decoys at $e=2$ | 0.1% | 2% | 2.2% |
| The same, with no bar on keys | 4.5% | 14% | 14% |
| K1 with 20 parked, decoys with a rising $e$ | 2.0% | 9% | 9.0% |
| K1 with 28 parked, decoys at $e=2$ | 1.9% | 9% | 8.7% |
| K1 with 28 parked, decoys with a rising $e$ | 3.5% | 11% | 11% |
| K3 at $`4\,\mathrm{Cap}`$ and $e=2$, against payments at $e=3$ | 8.6% | 21% | 23% |
| The same, with half or all of the blocks sealed | 13%, 25% | 30%, 44% | |
| Blocks filled at $e=1$, against payments at $e=0$ | 100% | 10% | |
| The same, against payments at $e=3$ | 0% | 0% | |
| The same, against redos at $x+1$ and $e=3$, by hosts with their logs | 0% | 0.3% | |
| The same, against retries at $e=3$ after a lost log | 79% | 0.5% | |
| Reorganizations of depth 14 at one block in 30, all blocks sealed | 6.5% | 10% | 14% |
| 3 of 11 relays swallow what they are given | 26% | 0% | |

So cheap floods mostly fail. At 10 fee units per block, besides the notes and proofs of K1, 0.1–3.5% of promptly sent payments expire under A.9, and the price is that 2–11% name their entry node. Payments sent 8 blocks later have fewer re-offers left, and 1.4–7.7% of them expire. These figures need the wallet to stay online until $h+34$. With 36 parked, 20% expire, but the attacker then pays 30 fee units per block, close to the 40 that fill the model's blocks at $e=1$.

An attacker who pays does much better. A flood stops 9–25% even of higher bids, and filling blocks stops nearly everything that bids less. A restored wallet fares worst. Its first try holds the keys, so the first offer of the retry is dropped, and R6 re-offers only what the node took. Without that condition, 58% of such retries expire instead of 79%. But then 25% name the entry node, and 15% are mined at $t-h\ge 30$. Under R6 that lag still marks 2.5% of such retries, against less than 0.1% of fresh payments at that bid (K4).

## Appendix G. Costs

What does it cost to split a payment's proof in two? We begin by running the designs side by side, and then take the sealed-cell design's costs apart. Appendix D has the cost of scanning, and Appendix E has the cost of pruning. [A script](../../code/systems/sealed-cell-design/costs.py) gives the figures that are computed from sizes and times.

### G.1 The designs side by side

We timed the sealed-cell design beside its joined variant, which proves one cell and its authority in a single proof, and beside the [cell](cell-design.md) and [hash-node](hash-node-design.md) designs. All four run on one prover, and use shapes with 132 bits per round.

Times are medians on one core of an Intel Xeon Platinum 8375C, in milliseconds unless marked. Those for making and checking the cell design's proof are means. A dash means that we have no figure, and the sealed-cell time for one party's cell is the sum of those for P and Au. G.2 gives their spread.

The bodies are those of the KEM set L34. No circuit reads the ciphertext, so the choice of KEM affects neither the size of a proof nor the time to make it. The cell design's body is taken from its own page.

#### The wallet

The rows are for the reference payment unless they say otherwise. The first three columns come from [one series of runs](../../code/systems/sealed-cell-design/wallet-proofs/times.out), and the last from [the hash-node prototype](../../code/systems/hash-node-design/prototype/times/wallet.out).

|  | Sealed-cell | Joined | Cell | Hash-node |
| --- | --- | --- | --- | --- |
| Body, in bytes | 2,279 | 2,279 | 2,250 | 2,453 |
| Proofs uploaded, in bytes | 114,326 | 73,091 | 59,216 | 71,155 |
| Proving before approval | 35 | 0 | 0 | 0, or 396 for old notes |
| Proving after approval | 175 | 176 | 72 | 194 |
| Signing, in software | 12 | 12 | 12 | 12 |
| Joining value and authority proofs made apart | 0 | – | Not possible | 598 |
| All proving, 2-of-3 | 381 | – | – | 387 |
| All proving, 7-of-15 | 733 | – | – | 780 |
| All proving, 15-of-15 | 2,140 | – | – | – |
| Two cells, time and upload | 242, 157 kB | – | Two proofs | 384, 71 kB |
| 32 cells, time and upload | 1,333, 1.44 MB | – | 32 proofs | – |
| One party's cell in a joint transaction | 210 | – | – | 382 |
| Joining two parties | 468 | – | – | 1,195 |
| A fee bump | No proof | – | A new proof | 194 |

The sealed-cell upload is 42,883 bytes for P, which can be made before the approval, and 71,443 for Au, which is made after it. Joining three, eight and sixteen parties takes 0.80, 2.3 and 4.6 s. Opening a gate takes a microsecond. A reorganization that replaces the anchor but not the pinned block costs 35 ms for a new P, and no new approval.

The prover uses the fast arithmetic in E.1 of [the hash-node design](hash-node-design.md).

#### Relays, miners and validators

The relay-check figures are from the same series as the wallet's times. Payments are merged in the order in which they arrive. The first two columns take their merging times from [the tower's runs](../../code/systems/sealed-cell-design/tower/bench.out) and their whole-block times from [the ledger's](../../code/systems/sealed-cell-design/ledger/bench.out). Scripts in the hash-node prototype time [the cell design](../../code/systems/hash-node-design/prototype/times/cell.out) as well as that prototype's own [tower](../../code/systems/hash-node-design/prototype/times/tower.out) and [blocks](../../code/systems/hash-node-design/prototype/times/blocks.out).

|  | Sealed-cell | Joined | Cell | Hash-node |
| --- | --- | --- | --- | --- |
| A relay's check | 2.5 | 1.9 | 0.73 | 2.3 |
| Merging, per payment in a block of 512 | 23.9 | 16.5 | 10.5 | 15.9 |
| Of that, the check and the first level | 19.2 | 12.6 | 8.4 | 13.2 |
| Of that, the rest, up to the block proof | 4.6 | 3.9 | 2.1 | 2.8 |
| Merging, per payment in a block of 1,536 | 23.3 | – | 9.9 | 14.9 |
| Making the block proof for one payment | 719 | – | 157 | 684 |
| Block proof, in bytes | 60,019 | 60,315 | 59,580 | 60,315 |
| Checking a block of one payment | 7.4 | – | 3.7 | 5.1 |
| Checking a block of 512 | 20 | – | 15 | 9.1 |
| Checking a block of 1,536 | 43 | – | 36 | 18 |

The first two columns of these tables give the price of the split. It multiplies the upload by 1.56 and the merging by 1.4. It adds a fifth to the total proving, 210 ms against 176, and leaves the wait after approval as it is. The cell design merges fastest, but its tower is neither hiding nor history-free, so its 10.5 ms buys less.

In the sealed-cell design, a block with one bare payment needs no prover, and is checked in 2.4 ms. The runs up to our largest block, of 1,536 payments, use at most 4.6 GB of memory.

The note tree has depth 48 here, and the specification lets it grow to 52. At the test depth of 57 ($d=24$), P takes no longer and grows to 44,411 bytes. The provers and the verifier that we time need AVX-512, and B.13 describes a second verifier that is portable.

### G.2 Spread of the timings

Sizes and counts of hash calls are exact. Times are not. Within one series the least time lies up to about a sixth below the median, as with 30 ms against 35 for P and 160 against 175 for Au. Separate series differ by up to a tenth. For Au, [the series for the ML-DSA option](../../code/systems/sealed-cell-design/mldsa-option.out) has 171 ms and [the ledger's](../../code/systems/sealed-cell-design/ledger/bench.out) 167, and [the hash-node prototype's](../../code/systems/hash-node-design/prototype/times/cell.out) has 74 ms for the cell design's proof, against 72 in G.1. So ratios between columns are good to about a tenth. Blocks of more than 512 payments were merged once.

The joined variant is a wallet step and a benchmark of the tower, and no ledger rule admits it. Its tower uses the shapes of the hash-node design, whose first level takes 64 proofs in a step.

### G.3 What is unequal between the columns

The designs do not all do the same job, and G.1 should be read with these differences in mind. Appendix C of [the hash-node design](hash-node-design.md) compares the cell and hash-node designs with [the lattice-node design](lattice-node-design.md).

**Features.** All the columns check the 16 kB preimage-proof signature. The cell design's proof holds two signature checks, where Au holds one. But it cannot be made before the signature, and it hides no threshold above two. The hash-node design has evolving nullifiers, and can lift a proof to a newer anchor.

**Old notes.** With evolving nullifiers, a wallet has to show that an old note is still unspent. The hash-node design does up to 13 epochs of that work for each payment, in two proofs before the approval. No column includes padding or waiting for privacy.

**Joint transactions.** The hash-node design has two joint flows, and the table shows the cheaper one, with one cell. Its two parties share that cell, and its time for joining includes the joiner's own part and facts. Each sealed-cell party owns a cell, and the time for joining covers only the merging of finished authority proofs.

**Test ledgers.** The sealed-cell ledger has an ideal signature for transparent items, the stub identifiers of A.11 and a toy-sized nullifier trie. The hash-node ledger runs short epochs with trees of full depth, leaves off its ML-DSA circuits, and starts its block checks from parsed bodies.

### G.4 Wallet proofs and their variants

A shape trades proving time for bytes. The table shows the shapes that we chose, in bold, beside some of their neighbors. *Calls* are the hash calls in the proof's own circuit, and the *capacity* is the most that its shape can hold. *Verifier calls* are the hash calls that a parent circuit spends on the proof and its statement.

| Proof | Calls / capacity | Bytes | Verifier calls | Proving, ms | Proving with AVX-512 alone, ms | Check, ms |
| --- | --- | --- | --- | --- | --- | --- |
| **P** | 158 / 167 | 42,883 | 1,095 | 35 | 58 | 0.41 |
| P, faster | 158 / 167 | 48,899 | 1,229 | 16 | 26 | 0.44 |
| P, smaller | 158 / 175 | 40,547 | 1,034 | 64 | 107 | 0.39 |
| **Au, for any $c\le 32$** | 2,214 / 2,239 | 71,443 | 1,621 | 175 | 345 | 2.1 |
| Au, faster | 2,358 / 2,367 | 78,363 | 1,765 | 127 | 242 | 1.5 |
| Au, smaller | 2,124 / 2,175 | 67,179 | 1,531 | 230 | 458 | 1.7 |
| Au in $2^{11}$ blocks, for $c\le 8$ | 1,962 / 1,983 | 62,995 | 1,453 | 266 | 492 | 1.5 |
| Au in $2^{11}$ blocks, for $c\le 16$ | 1,933 / 1,983 | 60,211 | 1,396 | 384 | 751 | 1.5 |
| **Joined variant** | 2,405 / 2,431 | 73,091 | 1,655 | 176 | 337 | 1.9 |

The [counts](../../code/systems/sealed-cell-design/wallet-proofs/counts.out) and [times](../../code/systems/sealed-cell-design/wallet-proofs/times.out) are measured, and so are the times [with AVX-512 alone](../../code/systems/sealed-cell-design/wallet-proofs/times-no-gfni.out), run without GFNI or wide carry-less multiplication. Proving includes the prover's check of its output. With AVX-512 alone, checking takes 0.56 ms for P and 3.3 ms for Au. Three rows are for registries with no joint transactions. In $2^{11}$ blocks there is no room for Arr, and J has no room for two of the faster Au.

Bytes are hard to save. P can be made twice as fast for 14% more bytes, but nearly doubling its time saves only 5%. Fitting Au into $2^{11}$ blocks, of one hash call each, saves 12–16% of its bytes. It takes 1.5 to 2.2 times as long, and leaves room for fewer cells.

**The price of the split.** P and Au together take 2,716 verifier calls, 1.64 times the joined variant's 1,655. Each further cell adds one P, so a transaction of 32 cells has 1.44 MB of proofs and takes 1.3 s. In a joined design, further cells would add no bytes, and by our count about one step for every one to three cells.

**The price of hiding the quorum.** An Au with no child and two signature checks would take about 800 hash calls: the 466 of its application and the 338 of a second Signer (A.3). It would fit the cell design's shape, which has 59 kB and 1,393 verifier calls. Against that, the hidden child costs 12 kB, 228 verifier calls, an accumulator and 2.4 times the proving time.

**Chains.** A quorum or a join is a chain of proofs, each of which costs roughly as much as Au (A.3). A 2-of-3 quorum takes two proofs, and so do four single accounts. A 7-of-15 quorum takes four, and a 15-of-15 quorum twelve. Joining two parties takes three proofs, and joining eight takes fifteen. So the proving times of G.1 grow with the number of signers and of parties, which is a leak (item 12 of C.5). With AVX-512 alone, the three quorums take 0.68, 1.4 and 4.0 s, and the two joins 0.87 and 4.2 s.

**The ML-DSA option.** A.3 gives a circuit that checks a standard ML-DSA-87 signature, which takes 7,219 bytes with its key. For a single signer, one step checks the signature, a second hides the first, and an idle Au closes the chain. [That takes](../../code/systems/sealed-cell-design/mldsa-option.out) 0.6 s, a 2-of-3 quorum takes 1.0 s, and a 10-of-15 quorum 4.2 s. With AVX-512 alone they take 1.2, 1.9 and 7.7 s. The ranks allow thresholds up to 10, or up to 5 for a party to a joint transaction.

Everyone pays something for the option, since all wallets use the same Au. P does not change, but Au grows by 17 hash calls and 144 bytes. With the preimage-proof signature it then takes 6% longer to prove, and 4 ms to check, which is about twice the usual check. The prototype runs the option only in the wallet's proofs, outside the tower and the ledger, and these figures are for those proofs. The attacks of Appendix I run on the registry without the option, and the option's first step has [six attacks](../../code/shared/sealed-cells/mldsa/tests/behind.rs) of its own, run on the relation without a proof.

### G.5 The tower and the registry

The tower does its bulk work in *wide* steps, which prove many hash calls cheaply and have large proofs. The step `wx` proves forty times as many calls as Au in three times as long, but its object takes 355 kB. So the tower ends by shrinking its result, through a *small* step, a hiding step and the seal. A *release* is the object of the hiding step `rel`, which can be handed to a stranger and merged again.

| Step | Job | Children | Hash calls | Object, bytes | Time, s |
| --- | --- | --- | --- | --- | --- |
| `wx` | First level, wide | 32 P and 32 Au | 89,167 | 354,787 | 0.53 |
| `ws` | First level, wide | 8 P and 8 Au | 22,390 | 354,787 | 0.29 |
| `wp` | First level, wide | 64 P | 70,367 | 354,787 | 0.43 |
| `wm` | Merging, wide | 8 wide | 61,063 | 354,787 | 0.53 |
| `wc` | Reordering, wide | 4 wide | 77,693 | 354,787 | 0.57 |
| `wa` | Reordering, wide | 8 releases | 43,743 | 354,787 | 0.37 |
| `dr` | First level, small | 2 P and 2 Au | 5,696 | 130,579 | 0.18 |
| `da` | Reordering, small | 4 releases | 7,985 | 130,579 | 0.17 |
| `dn` | From wide to small | 1 wide | 7,746 | 130,579 | 0.20 |
| `rel`, `top` | Hiding | 1 small | 2,873 | 70,739 | 0.33 |
| `seal` | Sealing | `top` | 1,746 | 60,019 | 0.20 |

The [counts](../../code/systems/sealed-cell-design/tower/counts.out) are exact. The [times](../../code/systems/sealed-cell-design/tower/bench.out) in this section are medians on distinct payments with real wallet proofs, after a first pass that fills the caches.

#### The cost of a payment

Most of the work is at the first level, where every P and Au is verified in a circuit. The next table is for a block of 512 payments, taken in the order in which they arrived.

| Per payment | Sealed-cell, one cell | Sealed-cell, two cells | Joined variant | Cell design |
| --- | --- | --- | --- | --- |
| Hash calls at the first level | 2,786 | 3,886 | 1,661 | 1,397 |
| The check on receipt and the first level, ms | 19.2 | 26.5 | 12.6 | 8.4 |
| From there to the seal, ms | 4.6 | 5.7 | 3.9 | 2.1 |
| Total, ms | 23.9 | 32.2 | 16.5 | 10.5 |

A one-cell payment costs 1.4 times as much as in the joined variant, and 2.3 times as much as in the cell design. The calls for two cells [add](../../code/systems/sealed-cell-design/costs.out) a slot of `wp` to those for one. About 2% of the calls in `wx` go to Bind (A.3), the extra hash that fixes an Au child's claims before the fold. The joined variant folds no P, and needs no Bind.

Shrinking a wide object to a seal takes 0.73 s, however many payments it covers. So the cost of a payment falls steeply as the block grows, and levels off at a few hundred payments. These times start from checked proofs in sorted order, and include the seal.

| Payments in the block | 1 | 4 | 16 | 64 | 512 | 1,024 | 1,536 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Time per payment, ms | 729 | 257 | 78 | 35 | 21 | 20 | 20 |

So a full range seal, which covers 1,024 payments, takes 20 core-seconds. The prover of the wide steps needs GFNI and wide carry-less multiplication.

A block prover whose list of transactions changes need not start again. From at most four wide objects that it has kept, a new seal takes 1.3 s, as measured at 16 and 64 payments. Merging two releases into one, or dropping part of a release and hiding that it was dropped, takes 0.5 s up to 64 cells and 0.9 s up to 1,024. A *cut*, which drops a part and leaves its digest showing, takes no proof.

#### How far it scales

At its starting depth the note tree admits 16,376 cells per block, which is 218 payments per second. At its greatest depth it admits about 3,500 per second, and [a dry run of the planner](../../code/systems/sealed-cell-design/tower/plans.out) finds merges for a block of that size. The largest block that we have sealed has 1,536 payments.

At 50,000 payments per second we would need a deeper tree, and far more proving. Each of the two seals would cover 1.9 million cells. In a dry run, sorted single proofs still fit the ranks, since they reach shape D at rank 29. But at 600,000 cells the planner already finds no plan from cached inner objects, so it would prove every block template afresh. At 20 ms per payment, that takes about 75,000 core-seconds.

#### Loading the registry

Deciding an accumulator needs the constraint matrices of the circuits that may lie under it. A wallet or a relay needs only the wallet circuits, with the digests of the other twelve to compare against $\mathrm{reg}$. Setting these up takes 0.26 s and 73 MB, and the start-up tests take 0.24 s. Checking a seal or a release needs every circuit, whose set-up takes 4.6 s and 646 MB, and the tests 2.3 s. Each such check then takes 7–10 ms.

### G.6 Bytes

This section counts what the chain stores, what relays carry and what a restoring wallet reads. A payment has one cell unless we say otherwise.

#### Bodies

Let $\ell$ be the length of the KEM ciphertext. By A.2, a cell takes 192 bytes of the core and $592+\ell$ of the envelope. A transaction adds 2 bytes to the core, 1 for the token and 4 for the expiry (A.11). So a body with $c$ cells takes

```math
7+(784+\ell)\,c
```

bytes, or 64 more after a fee bump. A wallet that scans at level S (A.6) skips the memo and a few other fields, and reads a *stream* of $264+\ell$ bytes per payment.

|  | Plain ML-KEM (MK) | Padded ML-KEM (MKs) | Diversified (D87) | Diversified (L34) |
| --- | --- | --- | --- | --- |
| Ciphertext $\ell$, bytes | 1,616 | 1,736 | 2,384 | 1,488 |
| Address, bytes | 1,667 | 1,667 | 2,563 | 1,507 |
| Body with one cell, bytes | 2,407 | 2,527 | 3,175 | 2,279 |
| Each further cell, bytes | 2,400 | 2,520 | 3,168 | 2,272 |
| Stream per payment, bytes | 1,880 | 2,000 | 2,648 | 1,752 |
| Bodies per day at 100 payments per second, GB | 20.8 | 21.8 | 27.4 | 19.7 |

The ML-KEM columns are for ML-KEM-1024. On ML-KEM-768, the plain form would have a ciphertext of 1,136 bytes, an address of 1,283 and a body of 1,927. On ML-KEM-512 they would take 816, 899 and 1,607. The padded form would need new constants, since its code in A.6 is written for 11-bit compression and these two sets compress to 10 bits.

#### Proofs in a block

A block's *evidence* does not depend on the KEM. It consists of at most two seals, bare proofs up to a weight of 80, and one byte per transaction to say which of these covers it. The evidence for one sealed payment takes 60,024 bytes, and for 1,536 only 61,559. A seal in every block adds up to 69 MB per day, or 25 GB per year.

Bare proofs can cost far more. One bare payment has 114,335 bytes of evidence, 36 to 50 times its body. Sixteen in every block make 1.83 MB per block, or 0.77 TB per year, and no byte limit counts them. They cost the miner no proving, so below 0.21 payments per second they are its cheapest honest choice. A range seal can replace them later, but it is optional and unpaid. Until someone makes one, archives and replaying nodes carry these bytes.

#### The load on relays

Only single transactions are gossiped, and under L34 each takes 116,619 bytes: the body as encoded (A.11) and the proofs. So every miner and relay receives 11.7 MB per second at 100 payments per second, or 1.0 TB per day. At 3,500 it receives 408 MB per second. The fetch budgets of A.9 allow up to four times the honest load.

At 100 payments per second a block weighs 37,500. With that as the cap $B_w$, a full mempool holds 14 GB, and merging a block takes about 175 core-seconds at 23.3 ms per payment. These loads are about twice the cell design's. The joined variant would lower them, with 73 kB of proofs, and give up [signing and proving in either order](../../goals.md#r6).

#### Restoring a wallet

A year of chain at 100 payments per second has $3.15\times 10^9$ cells, and 7–10 TB of bodies. A restoring wallet tries every cell under 8 account indices. The table uses the times of D.3, with AVX2.

|  | MK | MKs | D87 | L34 |
| --- | --- | --- | --- | --- |
| Time per cell, ms | 0.42 | 0.52 | 3.5 | 0.60 |
| Core-days per year of chain | 15 | 19 | 127 | 22 |

The ML-KEM columns are for form S. Of the four columns, only L34 falls under the quantum part of Theorem P (C.4). MK in form K does too, and [takes](../../code/systems/sealed-cell-design/scan_tables.out) about 29, 77 or 325 core-days with the three libraries of D.3.

The table counts only the scan. A wallet that also validates every block adds about 0.9 core-days, scaled from the block checks of G.1. The nullifier trie adds [at most 2.6](../../code/systems/sealed-cell-design/pruning/table.out), which is a holder's whole work in year 10 with the trie in memory (E.5).

#### The worst case

These figures assume that a cell pays for a weight of 5, as it does in a one-cell transaction. But the weight is $2c+3+n_X$, and the cells of a transaction share the 3 that pays for Au. With 32 cells, each pays only $67/32\approx 2.09$. So someone who fills blocks with large transactions can multiply the chain's growth, and the work of every restore, by 2.2 to 2.4. $B_w$ is a parameter, so the table takes two values, under padded ML-KEM.

| $B_w$ | One-cell payments per block | Most cells per block | Their bodies per year | Restoring a year of them |
| --- | --- | --- | --- | --- |
| 400 | 80 | 191 | 0.2 TB | 12 core-hours |
| 37,500 | 7,500 | 16,376, the note tree's limit | 17 TB | 41 core-days |

At the smaller cap, filling every block costs 460,800 fee units per day. A miner fills the spare room in its own blocks for nothing. So the chain can reach this size however light the honest load. A restoring wallet reads all of this filler, since by default it starts from genesis.

Filler can also slow a miner's rivals. At the larger cap, a miner can seal 41 MB of transactions that nobody else has seen. We compute that they take 3.3 s per hop at 100 Mbit per second, and that their nullifiers take each rival 0.7–1.2 s of work on the trie (E.5). The specification accepts this price. It has no rule for relaying blocks and no byte cap on a whole block. Nor does it let the header's nullifier root lag by one block, which would let a rival put off work on the trie. Appendix H says why it does not cap the cells at $B_w/5$.

### G.7 The cost on a device

The 12 ms of G.1 is the time of the signer on x86. [The cell design](cell-design.md) uses the same signature, and its signer runs as firmware on an emulated Cortex-M4. [Runs of the firmware](../../code/signing/one-call-device-signatures/device/rules.out) test rules SR1 to SR5 (A.1). It derives its keys and masks as the cell design's prototype does, and has neither the calls nor the screens of A.8. Under the randomness rule of A.1, the 8.6 kB of masks come from cSHAKE256, at 64 Keccak permutations a draw.

**Signing.** [The signer takes](../../code/signing/one-call-device-signatures/device/cycles.out) 70 million cycles on average, with no wait states, and 20 kB of RAM. It branches on no secret and indexes no table by one. With a multiplier of fixed latency, its time follows the nonces and challenges, which the signature shows, and one approval in a hundred takes 9 million more. The count covers both passes of the signer, the second being its guard against faults. It includes 3 million cycles for the digest of the signer's 71 kB of code, a share that grows in proportion to the firmware. Each signature is 15,944 bytes long. The KEM's self-test (A.6) is not counted. For L34, B.10 of the cell design estimates its prototype's form of the test at over 5 billion cycles.

**Large transactions.** The device releases one signature for each account, so its reply holds at most four, or 64 kB. A request with 32 cells and their addresses [takes](../../code/systems/sealed-cell-design/ledger/flows.out) 132–194 kB, depending on the KEM. A.8 asks that such a request, and an account of 15 members, fit on the device by being streamed. The prototype's software model reads them in that way.

**Payees.** For each payee, the device checks the address's fingerprint, and recomputes the seed, the ciphertext, the note, the memo and the payer's record (device rule A3). We count the Keccak permutations and number-theoretic transforms in that whole check.

- Plain ML-KEM takes [46 permutations](../../code/systems/cell-design/scan.out), that of $\mathrm{Ex}$ included, beside one encapsulation. From FIPS 203 we compute that the encapsulation takes about 70 more, for about 115 permutations and 9 transforms. On the emulator [an encapsulation takes](../../code/shared/mldsa-signer/totals.out) 1.4 million cycles.
- Padded ML-KEM adds 4 permutations and the padding code.
- L34 takes 139 permutations and 12 transforms, as counted in B.4 of [the cell design](cell-design.md). The ciphertext accounts for 100 of the permutations.
- D87 takes about 500 permutations and 22 transforms, by [its defining text](../../code/delivery/lwe-diversified-addresses/d87.txt). The matrix alone is 54 kB of hash output, or 400 permutations, which a small device must stream.

### G.8 The single-proof variant

How much of this design survives without the split? To find out, we put the signature checks back into each cell's proof, as in the cell design, and kept the pinned blocks, the fee gates, the nullifier root and the history-free seal. The result takes 837 hash calls, only 11 more than the cell design's proof. For one cell it is much cheaper than P and Au together. Its trouble is with quorums of more than two.

The variant is a benchmark, with no proof of soundness or privacy. It runs outside the ledger. Its measurements are for one-cell transactions and sealed blocks of them, and figures for more cells are computed.

#### The proof

Each cell has one hiding proof, which has rank 0 and no child, and keeps the trapdoor branch. Each of its two actions runs one Signer (A.3), so a cell checks at most two signatures. A larger quorum is spread over several cells, which pass the Signer's state along in the link, beside the running sum $u$. That state says how many more signatures the policy needs ($\mathrm{need}$), and the least *seat*, or position in its list of keys, that may still sign ($\mathrm{last}$).

The proof for cell $i$ is P with the following changes.

- It does not open $\mathrm{rk}$. The field stays on the wire as a signed nonce, from which labels and dummies are derived, so the body keeps its size.
- Its fact $d_i$ also holds $m_0$, $m_1$, $m_2$ and $2^i$. A one-hot vector picks the class $k$, and a signer signs $`\mathrm{msg}=\mathrm{KH}_{\mathrm{msg}}(m_k,[\mathrm{mask}])`$ for a mask of cells, as in A.3.
- The signed link is $`\mathrm{lk}_i=\mathrm{Com}_{\mathrm{lk}}(\mathrm{KH}_{\mathrm{ls}}(u,[\mathrm{open},\mathrm{need},\mathrm{last},k,\mathrm{mask}],\mathrm{pol}))`$. Here $\mathrm{ls}$ is a new key name, and $\mathrm{open}$ marks a mask of cells that is in progress.
- Cell $i$ is in the mask. It must be the mask's lowest cell when the mask opens, and its highest when the mask closes.
- After each action's Signer, the action's policy $`\mathrm{pol}_j`$ equals the state's $\mathrm{pol}$, which is not $Z$. A mask closes only if $\mathrm{need}=0$, and the last cell closes its mask.

Like P, it does without the cell design's 16-byte salt, since seals have no cuts.

Against the cell design, making $\mathrm{pol}$ a commitment (A.2) adds 4 hash calls, the gates 3, the hash of the state 2, the pinned blocks 1 and the statement $\mathrm{St}$ 2, and the message saves 1. The nullifier root adds none, being only a consensus rule. The cell design's shape holds 831 calls, so the variant takes the next larger one. In the format of A.3, less the domain byte, that shape is `10,50,1,1,8,1,232,6,12,41,20,4,12,16,14/50,387,3`. It has 132.5 bits by the formula of B.13.

The tower has a single lane, and uses the steps `wp`, `wm`, `wc`, `dn`, `top` and `seal` without further tuning. Here `wp` takes 89,821 calls for 64 cells. There is no first level for small blocks, since `dr` needs an Au.

#### Costs

The table is for one cell. Its times come from the runs of G.1.

|  | Cell design | Single-proof variant | Sealed-cell |
| --- | --- | --- | --- |
| Hash calls | 826 | 837 | 158 + 2,214 |
| Proofs, bytes | 59,216 | 59,347 | 114,326 |
| Verifier calls | 1,393 | 1,399 | 2,716 |
| Proving, ms | 72 | 72 | 35 + 175 |
| Of that, after approval, ms | 72 | 72 | 175 |
| Check, ms | 0.73 | 0.72 | 2.5 |
| Merging, per payment in a block of 512, ms | 10.5 | 11.9 | 23.9 |
| Block proof, bytes | 59,580 | 59,995 | 60,019 |
| The block proof is history-free | No | Yes | Yes |

For one cell, then, the split takes 2.9 times as long to prove and 3.5 times as long to check. It takes 1.9 times the bytes, and twice as long to merge. The variant also beats the joined one on each of these costs.

The advantage fades as transactions grow, because every cell pays for two signature checks, whether or not it uses them. The variant takes $72c$ ms and the split $175+35c$, and the two meet between four and five cells. So do the bytes, and the verifier calls meet between five and six. At 32 cells we compute 2.3 s and 1.9 MB for the variant, against 1.3 s and 1.44 MB.

On one core, the waits after approval meet between two and three cells, and the variant's cells can also be proved in parallel. So for a small payment the split is no quicker for the user, even though P is made early. What the split buys is separate provers, hidden quorums and cheap further cells.

#### Quorums above two

The signatures cover the links, and the links now depend on who signs. Take a 7-of-15 account, which needs four cells, and a transaction that was built for seats 0 to 6. The first cell checks seats 0 and 1, so the link after it commits to $\mathrm{last}=2$. If seat 1 is away and seat 7 signs instead, the first cell must check seats 0 and 2. It ends with $\mathrm{last}=3$, which does not open the link, and an honest quorum is refused. The same would happen to a 2-of-3 account in a transaction of two or more cells. We see two repairs.

**Fix a range of seats for each cell.** Let the circuit raise $\mathrm{last}$ before it writes the link. The signed links still fix how many signatures each cell checks, but in place of the last signer, a link names only a boundary between one cell's seats and the next one's. This takes no hash calls.

Any quorum with $t\le 2$ now works, since both checks fit in the first cell. Larger quorums stay restricted. With boundaries at seats 4, 8 and 12, a 7-of-15 quorum must take two seats from each of the first three ranges and one from the last. That admits $\binom{4}{2}^3\cdot 3=648$ of its 6,435 quorums, as [a run of the relation](../../code/shared/sealed-cells/authority/tests/variants.rs) on all of them confirms, and seats 0 to 6 are not among them. For 3-of-5, the best boundary admits 6 quorums of 10.

One absent member can then force a new Build, with a new txid and every approval given again. At worst this comes 8,242 blocks into a slow signing, so it hurts most the very accounts that the slow classes are meant to serve. The digest $V$ behind Build's randomness (A.7) must also hash the boundaries and the layout of the signature checks. Otherwise replayed randomness would commit to two states under one commitment mask.

**Move the state to a second link, which is not signed.** This would take 5 more hash calls, in the same shape, and $32(c-1)$ bytes under the authorization digest. Now any quorum works, but for $c>1$ a txid no longer fixes what its proofs say.

- Whoever holds the witnesses and signatures, such as the host, a clone or a delegate, can make new links. A seal over one version of the transaction does not cover another.
- Relay rule R1, the caches and the order of bare proofs need an id for each version.
- The mask of each new link must hash the signatures and states, as the value $e$ does in Prove of [the cell design's specification](cell-specification.md). The parties to a joint transaction must pass these masks across their borders.
- Every transaction with $c>1$ must carry the second link, or else it shows that $t>2$. And two versions of a transaction show that it was proved again.

So the variant hides thresholds up to two at no cost. A larger threshold needs $c\ge t/2$ and one of these repairs, unless every cell is given more signature checks.

#### What is kept, lost and gained

The variant keeps the signed height, the hidden class, expiry without a clock, the nullifier root and the history-free seal. It keeps the wire format, the signed message, the wallet and relay rules, and spending from up to four single accounts. A fee bump should still need no proof, since the token is outside the fact and the gates are those of P. Unless the second link is used, a txid still has one statement.

It loses the following.

- **Either order.** The device signs first, and its signatures wait in the session until block $h$ exists. After a reorganization through the anchor, proving again needs those signatures and takes 72 ms per cell, against 35 ms for P.
- **Separate provers.** One delegate sees the notes, the policy, the signers and the class. The proving key $\mathrm{pak}$ (A.6) alone proves nothing.
- **Hidden quorums above two.** They show in the number of cells, and pay a weight of 2 for each. We compute 0.29 s and 237 kB for 7-of-15, against 0.73 s and 114 kB with the split. The payer and address proofs of A.6 would show $t$ in the same way, and would need links between their shadow cells, which A.6 does not define.
- **Arbitrary masks of cells.** A mask must be an interval, and device rule A1 must test this. Joint transactions use intervals already.
- **Seeing a peer's authority first.** In A.7, the parties to a joint transaction verify Au before they hand over any cell. Here a peer's authority can be checked only together with its cells.
- **A value proof free of signatures.** Supply integrity rests on a circuit of 837 calls instead of 158, and any change or bug in the signature check touches it. The ML-DSA option, which needs a hidden child, goes too.

In return, wallets need no child, fold, accumulator or pad. Joint transactions need no J or Arr, which saves the joiner's 0.5–2.3 s for two to eight parties. The 21 ranks of wallet recursion go, so the seal's rank falls from 39 to 18. And for a node that checks a transaction's own proofs, spend authority would cross one layer of the heuristic instead of 22 (B.5), although the signature's own step remains.

Against the cell design, the variant gives up proving again at a later anchor, the hidden deadline, and the moving price under a hidden cap. It takes its wire format and its device, wallet and relay rules from this page. The cell design's Lean proofs, and Theorems 2 and 5 of [its specification](cell-specification.md), do not carry over.

## Appendix H. Alternatives

Most rules of Appendix A have a natural alternative. This appendix says in brief what goes wrong with each, and what our choice costs. The reasons are arguments from the rules, and not theorems.

### Proofs and keys

- **Evolving nullifiers,** as in [the hash-node design](hash-node-design.md), would keep [unrevealed nullifiers looking random](../../goals.md#r16), where a static one links a dropped try to its retry. But that design takes 0.59 s to prove a payment from old notes (G.1), and its supply integrity crosses 256 layers of recursion, against 19 here (B.0).
- **One proof with a hidden child** saves bytes and merging, as the joined variant shows. It puts the wallet's recursion under supply integrity, which then crosses 40 to 49 layers (B.5).
- **A tower slot for P that tests only the rank** would admit Au0, which also has rank 0. The root of an authority circuit would then enter the value lane unwrapped, so the slot tests the id as well.
- **A greatest class $\mathrm{kmax}$ outside the key path** could be raised by anyone who holds a shared account's description.
- **A faster batch prover,** [across wallets](../recursion/cross-prover-batching.md), has a bound of about 53 bits from collision resistance alone. It takes only proofs with no child, which rules out Au.
- **Lifts and cuts in a seal** would let it survive a member that expires or is mined elsewhere. But lifts make facts read their context, and cuts show how the seal was merged. Without them the block prover seals again after each tip, and a block found meanwhile carries only bare proofs (F.6).

### Joint transactions

Joint transactions only batch payments, and they account for 9 of the 40 layers under spend authority.

- **Proving in series,** each party extending the proof of the one before, needs no J or Arr. But peers can then read a threshold off the clock, and the parties must share the ranks, so that sixteen get one step each.
- **Opening a peer's cell at the draft** does not stop the peer from underpaying or redirecting the payment, and gives whoever asks the nullifier, value, memo and address before anyone has approved.
- **Paying a peer's fee** would make the whole fee the limit on what leaves a device unnamed, and the host would in effect choose that limit. So nobody can sponsor another party's cells.
- **A private class for each party** could be probed with no approval, by proposing a distant height. So joint transactions use class 0, and cannot wait for a slow quorum.

### Heights and expiry

| Alternative | Why not |
| --- | --- |
| A public expiry with no pinned block | A lying host can post-date without limit. |
| A hidden deadline, as in the cell and hash-node designs | A restored wallet, a payee or a co-signer cannot be [certain when a payment has expired](../../goals.md#z30). |
| Signing the anchor's own hash | Signing, proving and relay must then fit between the anchor and the expiry, which locks out slow quorums. |
| An unsigned anchor, lifted later | The facts would read their context. Our price is that a payment cannot be [proved again without a new signature](../../goals.md#r7) at a later anchor. |
| Only classes 0 and 1 | A quorum that needs more than 1,266 blocks is locked out forever (A.8). Our price is that on an account of class 2, a repeat that does not name its first try can pay twice for up to a week. |
| Class 0 for every single account | A lone signer in cold storage would have 82 blocks at most (A.8). So the single account at index 7 may use class 1. |
| Class 0 whenever there are transparent items | Slow quorums could not leave the shielded pool. So only transparent inputs force class 0. |
| Sending a post-dated payment as soon as its block arrives | The timing would mark slow accounts (C.8). |
| Proving P again unattended after a shallow reorganization | Whether the host did so would tell, with no approval, whether an input came from the dropped blocks. |
| A slow shared account with $2t\le n$ | Two disjoint quorums could pay one debt a week apart. With $2t>n$ any two quorums share a signer, but that signer may be malicious or have lost its log, and no claim rests on it. |

### Fees

- **A moving price under a hidden cap,** or a fact for each rung, needs a new proof to [raise the fee after signing](../../goals.md#r8). A gate changes neither the statement nor any aggregate that holds it, but a bump shows that output 0 is real change worth at least the rung.
- **No reserve for the bump.** Whether a wallet could bump would then depend on the values of its inputs. Someone who both pays the wallet and is paid by it can use that bit to link two of its addresses. Dropping the reserve silently when funds are short shows the same bit, so rule W1 refuses unless the request waives it.
- **Weights above the bare allowance** would let a transaction sit in mempools that no miner can carry bare, which makes censoring free. A cheap form of this attack remains near weight 80 (K1 of F.9).
- **No fee exponent** would stop every bid at the second rung. With it, a flood at a high $e$ outbids every bump of a default fee (K2 of F.9).
- **A cap of $B_w/5$ cells in a block** would remove the worst case of G.6. But transactions of 32 cells, at weight 67 each, could then fill a block while paying for 42% of its weight.

### Retries

F.4 says what each clause of A.7 prevents. The following alternatives are tempting, and are left out.

- **Trusting the disk, with no test at co-signers.** A rolled-back disk gives a false "not paid", and plans from other members go unchecked.
- **Letting the entries of one payment leave the log separately.** Even a retry that names the payment can then pay twice, on an intact host.
- **Testing other parties' inputs against the wallet's locks.** A refusal then tells a peer whether the wallet owns a nullifier.
- **Dropping the builder's session when a signer refuses.** Any member who is asked can then veto a quorum.
- **Releasing a payment unattended from disk.** After a rollback, this sends a payment that was canceled.
- **Building from a server's scan (level D) or an old cache record.** A new request then steps around a locked note, and both tries can be mined.

### Delivery

- **A full ciphertext on first contact and a short tag afterwards** needs two kinds of cell, and we want [all transactions to have one shape](../../goals.md#r45). The price is 2.3–3.2 kB per cell, and a scan of every cell. D.9 and D.10 treat thinner scans.
- **Letting consensus forget old ciphertexts** would make a block's validity change with its depth, so that nodes split and restores get stuck (D.7).
- **A shorter padding that rejects some ciphertexts,** such as the 1,658 bytes of Kemeleon against our 1,688 (D.2). One value of each 5-bit coefficient has 105 preimages where the others have 104, and rejecting to even this out alone fails with probability $1-(1-1/3329)^{256}=7.4\%$. The wallet would then draw a new $\mathrm{rk}$, which shows peers and provers which cells pay.

### Relay

- **How long an evicted key is barred.** With no bar, an almost unpaid flood reuses each key at once (K1 of F.9). A bar until expiry delays a restored wallet's retry, which marks it on chain, and one that outlives the expiry blocks honest retries. So rule R2 bars for 8 tips and never past expiry.
- **Who passes the bar.** Comparing $e$ with $e$ alone would let one key enter three times at the top priority within a bar, as $e$ rises from 0 to 2 and tokens make up the rest. So rule R2 compares with $e+j$. A token that raises the priority must lift the bar on its own txid, or bumps stop working.
- **Who offers an evicted payment again.** If only the user does, a cheap flood makes payments expire (F.10). A wallet that offers on fresh connections shows a spy the origin, and one that offers until expiry marks retries. An entry node that offers from a store of its clients' transactions has that store flushed by decoys, and keeps a lost host's try alive against its retry. Rule R6 still names the entry node.
- **Fetching first from the peer that has used least** would let junk on renewed connections starve large transactions for free. **Serving the oldest first** in a tie loses nearly every payment to a large stock of decoys (F.7).
- **Asking suppliers in turn** lets the first stall a block, and **taking the heaviest seal** lets a supplier crowd out the miner's list.

### Pruning

- **Proved updates,** as in the cell design, let miners prune too. They need a holder and a prover, whom nobody pays, and rest on the recursion heuristic, where the nullifier root needs only a hash (E.2).
- **Paths that travel with each transaction** also let miners prune. Asking a holder for them leaks the nullifier and the origin, and fees would pay a holder to keep the set and not to serve it.
- **A second trie at a new branch** would let a joining node accept a second spend of a note.

## Appendix I. The prototype and its tests

The theorems concern the specification, and the timings come from [a Rust prototype](../../code/shared/sealed-cells/). This appendix says how much of the specification the prototype implements, and how we tested it. All runs are on x86, with no device, disk store or network, and [the code's README](../../code/systems/sealed-cell-design/README.md) lists them.

### Tests

A bad transaction can be refused for the wrong reason. So the prototype names each of its checks, and each *attack* is meant to lose against it and to win once its named check is deleted. Many runs use *ideal* proofs, which replace the proof system by a direct check of the witness.

**Wallet proofs.** The applications of P, Au0, Au, J and Arr have 91 named checks. To *force* an attack is to make the prover run on its false witness anyway. All [118 attacks](../../code/systems/sealed-cell-design/wallet-proofs/attacks.out) are refused, both by the relation and as forced real proofs, and all are accepted once their check is deleted. They cover 83 checks. Each of the other eight is implied by the remaining 90, given true children, so it can be deleted alone but not always together with another. A second version of the relations, written on plain integers with ideal signatures, agrees on 200,000 mutated cases.

**The tower.** [Its tests](../../code/systems/sealed-cell-design/tower/README.md) seal random lists from random histories of arrivals, releases and cuts, and attack each named check of the applications, the slots and the receipt of objects. On real proofs they reach all twelve steps, and refuse altered bytes, forced witnesses and an altered matrix in any circuit. [All pass](../../code/systems/sealed-cell-design/tower/tests.out). B.13 has the tests of the proof system.

**Ledger, device, wallet and mempool.** [Honest histories](../../code/systems/sealed-cell-design/ledger/flows.out) on real proofs are accepted under each of the four KEMs: quorums up to 15-of-15, all three classes, 32 cells, fee bumps, joint transactions of up to 16 parties, reorganizations, range seals, disclosures and restores. Under L34 they include a new branch with a deeper tree. All [278 attacks](../../code/systems/sealed-cell-design/ledger/attacks.out) are refused on ideal proofs and win once their checks are deleted. All but one also [run through the real provers](../../code/systems/sealed-cell-design/ledger/forced.out), and none wins. They use a toy KEM. Eight of the 232 named checks have no attack here, and serve the rules of [the standard-parts design](standard-parts-design.md), which the same code runs. [A second implementation](../../code/systems/sealed-cell-design/ledger/second.out) of the keys, notes, identifiers and facts agrees with the first. The ledger runs the start-up tests before it makes or checks a real proof, and they [stop each planted fault](../../code/systems/sealed-cell-design/ledger/start.out).

[A fuzz test](../../code/systems/sealed-cell-design/ledger/fuzz.out) of 400 random histories on ideal proofs, with joint transactions, retries, lost logs and reorganizations, finds no violation, and a pruned node follows each of them. Paying twice counts as a violation only with the log intact, and 60 requests are paid twice after a lost log. It is a blunt test, which notices 10 of 88 deletions within 40 histories.

**The KEMs.** Each instance has [attacks on its checks](../../code/shared/sealed-cells/kem/tests.out), and refuses a change to any bit of a ciphertext. Our ML-KEM code agrees with three other implementations and with [NIST's test vectors](../../code/shared/sealed-cells/kem/cross.out). D.5 has more on the two wrappers.

**Other parts.** The nullifier trie is tested in memory, against a plain set (E.6). The wallet and relay rules are also run in separate models (F.3, F.7 and F.10), which test the text and not the prototype. B.9 says which constraints the constraint checker reads.

### What is stubbed or missing

Transparent value is a stub with an ideal signature, as are the ids of headers and transactions. The runs use builds that include the hooks for deleting a check. Outside the circuits and Check, such a deletion does not change $\mathrm{reg}$. Without those hooks, a build has a different $\mathrm{reg}$. The hook that leaks a seed is in both. A.11 lists the other departures.

The following parts are specified and not implemented.

- **Consensus:** proof of work, fork choice, header sync, the mark for invalid blocks, and a change of KEM at a new branch.
- **Pruning:** the pruned node's fork rule, joining, what holders keep and serve, and the requests for a block's paths.
- **The device:** generating, importing and wiping a seed, updates, dwell times, escaping host text, and faults.
- **The wallet:** labels, delays, re-offers, cache records, checksums, the levels of reading with their servers, the rules on work and on birthdays, and builds with no cell. In a joint transaction the agreement is not run as messages.
- **Relay:** staged offers, fetching, serving, suppliers, the walk of rule R7 that adds bare transactions, and the mempool for transactions with no cells.

## Appendix J. Related work

Notes, note commitments and static nullifiers follow Zerocash, by [Ben-Sasson et al.](https://eprint.iacr.org/2014/349), and its successors Sapling and Orchard. Actions come from Orchard, and so does the rule that a new note's $\rho$ is the nullifier published beside it. Eight of the design's other mechanisms have close relatives too.

**1. Separate proofs for value and spend authority.** The commitment $\mathrm{rk}$ does the job of the rerandomized spend key of Sapling and Orchard, and the hidden child does that of threshold signing under such a key, which [Gouvêa and Komlo](https://eprint.iacr.org/2024/436) build from FROST. The closest construction is Zexe, by [Bowe et al.](https://eprint.iacr.org/2018/962), which splits its relation in two. One half verifies the proofs of users' predicates, and the other makes all the remaining checks. They are tied by a commitment to the predicates' identities and one to the data that the predicates see. Zexe also supports threshold transactions, and delegates proving by means of randomizable signatures.

[Khaburzaniya, Chalkias, Lewi and Malvai](https://eprint.iacr.org/2021/1048) make a hash-based $t$-of-$`n`$ signature by checking one-time signatures inside a STARK, much as Au checks a quorum. [Chalkias et al.](https://eprint.iacr.org/2025/921) hide an account's whole policy behind a proof, and the threshold signatures of [Boneh and Komlo](https://eprint.iacr.org/2022/1636) hide the signers from everyone but the holder of a tracing key.

The other way to replace a rerandomized key is to find a post-quantum signature that has one. [Eaton, Stebila and Stracovsky](https://eprint.iacr.org/2021/963) blind the keys of several schemes, Dilithium and Picnic among them, and [Balumuri, Eaton and Lamontagne](https://eprint.iacr.org/2024/945) give a general method for MPC-in-the-head signatures.

**2. Fee gates.** Bitcoin has several techniques and proposals for raising a fee after signing: ladders of pre-signed versions, anchor outputs and fee sponsorship. With hash-based keys, [Mateos](https://eprint.iacr.org/2026/374) raises a fee by signing again at another position in a Merkle tree. A gate needs no second signature and keeps the transaction's id. In Shielded CSV, by [Nick, Eagen and Linus](https://eprint.iacr.org/2025/068), it is the fee's recipient that is left open, and a publisher appends its own address after signing.

**3. The pinned block.** [Gaži, Kiayias and Russell](https://eprint.iacr.org/2018/248) describe *context-sensitive* transactions, which include a recent block hash and so cannot be copied to a chain that lacks that block. In Winkle, by [Azouvi, Danezis and Nikolaenko](https://eprint.iacr.org/2019/1440), users sign the previous block's hash to protect the chain from long-range attacks. We use such a hash to bound the age of an approval, and hide which of three blocks was signed. Our window of heights resembles that of Vault, by [Leung, Suhl, Gilad and Zeldovich](https://eprint.iacr.org/2018/269), whose transactions name the first and last block in which they may appear. In Zcash, [ZIP 203](https://zips.z.cash/zip-0203) gives a transaction a last height, by default 40 blocks ahead at 75 s per block. [Stifter, Judmayer, Schindler and Weippl](https://eprint.iacr.org/2021/1182) study the other side of the idea: a transaction that can tell which fork it is on can help a payer to double spend.

**4. Facts that read no context, and the history-free seal.** A fact says the same thing in every merge and block, so the seal's statement depends only on the set of transactions. Tachyon's set commitments and the deferred claims of zkVMs are in the same spirit. The closest protocol is Snarktor, by [Garoffolo, Kaidalov and Oliynykov](https://eprint.iacr.org/2024/099), in which strangers merge proofs on a schedule and handle overlaps by disabling a subtree that has already been submitted. [Daix-Moreux and Zhang](https://eprint.iacr.org/2026/634) fold users' private transactions into one block proof, and [Nguyen et al.](https://eprint.iacr.org/2024/416) build a SNARK by folding uniform pieces of a computation up a tree.

**5. Padded ML-KEM.** Kemeleon, by [Günther, Stebila and Veitch](https://eprint.iacr.org/2024/1086), encodes ML-KEM keys and ciphertexts as uniform-looking strings, for obfuscated key exchange. The encoding in their paper rejects some ciphertexts. Their Internet-Draft, *Kemeleon Encodings*, has a variant that, like ours (D.2), rejects none.

**6. The nullifier root.** We follow the model of [Reyzin, Meshkov, Chepurnoy and Ivanov](https://eprint.iacr.org/2016/994), in which miners hold the state and other validators check paths against its root. Our paths travel beside the block, and count toward no identifier or fee. Utreexo, by [Dryja](https://eprint.iacr.org/2019/611), replaces Bitcoin's set of unspent outputs by a hash-based accumulator, and [Bailey and Sankagiri](https://eprint.iacr.org/2021/340) shorten such proofs by keeping recent outputs together. Vault's nodes each hold one shard, and check Merkle paths under a root in the header.

[Christ and Bonneau](https://eprint.iacr.org/2022/1478) prove that a stateless ledger must either keep a large global state or make its users update their proofs often, by a counting argument akin to Proposition 12 of E.4. [Abusalah, Anthoine, Avitabile and Giunta](https://eprint.iacr.org/2025/1558) prove related lower bounds for short accumulators. Bonsai, by [O'Grady, Meier and Policharla](https://eprint.iacr.org/2026/1987), uses accounts, so that validators store no nullifiers at all.

**7. The log of pending approvals.** Wallets commonly keep a set of pending transactions, let them expire, and replace them by conflicting ones. Our rule combines these. A retry that names an entry of the log either spends one of that entry's inputs, or waits until its own pinned block has reached the entry's expiry. Claim WP of F.2 proves that the two tries cannot both be mined, within the limits stated there. Cavefish, by [Kiayias et al.](https://eprint.iacr.org/2026/217), has a related setting. Its light client signs a transaction that a service provider has built and that the client sees only blinded, and a variant lets it ask several providers.

**8. Weights and relay rules.** Zcash's [ZIP 317](https://zips.z.cash/zip-0317) charges per action, and counts transparent items by the larger of the inputs' and the outputs' sizes, much as our $n_X$ does. Its block templates pick at random, with a weight that follows the fee and stops at four times the default, which is the cap in our priority. [ZIP 401](https://zips.z.cash/zip-0401) evicts at random, more often the large and the underpaying, and remembers evicted txids, for 60 minutes by default. Rule R2 adds the bar on keys, and rule R7 orders by bid with no such cap.

## Appendix K. An option: supply integrity with no oracle in a circuit

Our bound on supply integrity uses the recursion heuristic 19 times (B.5). Can this one property do without it?

[The oracle-free variant](end-to-end-theorem.md) of the cell design shows a way. Its validators derive every Fiat–Shamir challenge themselves, so no circuit computes a random oracle. Our whole design cannot move there, because Au verifies a child proof, and so computes that proof's challenges (B.6). But supply integrity needs only the witnesses of P. So we can move P alone, leave Au under the tower, and seal the two kinds of proof separately. The new difficulty is that P and Au then use different hashes, and can no longer open the same commitment. A 120-byte *bridge* ties them together instead, by a counting argument.

This appendix describes that option, and calls the design of Appendix A the *base design*. With random oracles, and given assumptions on the layout of P and of its seals, we prove the bridge and the two seals sound. Given also correct circuits and the undo cost of K.1, we bound supply integrity on one branch. For a registry of the authority lane that meets the lemmas of B.11, which K.6 leaves open, we also bound spend authority there, under the recursion heuristic and one more heuristic step (K.4). Privacy has a sketch. All the results are for classical attackers ([Chapter 12](../../12-quantum-proofs.md) says how far such proofs carry over to quantum ones). As on the variant's page, bits in this appendix are where a bound reaches 1/2, unless we say otherwise.

### K.1 The oracle-free variant

Here is what we need of [the variant](end-to-end-theorem.md), whose page has the details. [A companion page](ledger-theorem-no-oracle.md) has a general form of its theorem.

**Two roles for hashes.** Circuits compute a fixed function $h$, so in this appendix $h$ is never a height. It is TurboSHAKE256, the hash of [Bertoni et al.](https://eprint.iacr.org/2023/342) on twelve rounds of Keccak, or SHAKE256, on 24. One call of $h$ is one permutation, and reads four 32-byte slots, a 51-bit word and a 5-bit tag. We write $`h_{\mathrm{ow}}`$ for $h$ under the tag $\mathrm{ow}$.

Two other functions are modeled as random oracles and appear in no circuit. $G$ is built from SHA-2, in `expand_message_xmd`, and from BLAKE2b. It is not the $G$ of A.1. The seals use $G'$, which is [BLAKE3 under fixed public keys](hash-modes.md).

**Stubs and bodies.** A cell's proof has four rounds, each of which ends in a truncated digest under $h$. The digests $d_1,\ldots,d_4$ are the proof's *stub*. The stub goes on chain, and validators derive the four challenges from it with $G$. The rest of the proof is its *body*, which is the meaning of that word in this appendix. Check tests a body against its challenges.

**Wide values and ports.** The proof's Merkle trees use $h$, so an extractor cannot read them from the attacker's oracle queries. It has to rewind, which roughly squares the work. Any value on which the argument compares two extracted witnesses therefore has 64 bytes.

To keep most of these wide values off the chain, a body carries them in the clear, as *ports*, hashed under $d_1$. The block prover proves equations on the ports, called *ties*. The tie TN says that a nullifier on chain is the 32-byte hash of a *wide nullifier* in the body. The tie TL says that neighboring cells agree on the link between them, and that the two ends of a transaction have their public values.

**Seals.** A seal, which that page calls a block proof, proves that many bodies pass Check and satisfy their ties. Its extractor, the *reader*, recovers them all from the log of oracle queries, without rewinding. There are four kinds of evidence for a body.

- B is the bare body itself.
- L is the *long seal*, which builds all its own trees from an oracle (K.4).
- K is [the short seal](../short-proofs/short-block-proof.md). Its inner trees use $h$, and an addition called the *keel* makes the prover show the bodies to the oracle anyway. Cells can be cut from it after it is made.
- K0 is the short seal without cuts.

**Parameter sets.** The 100-, 112-, 120- and 124-bit sets fix the lengths of the digests and the bits of grinding. The weakest set that any branch admits decides the bound on supply integrity. We use *long digests*, which need only ordinary collision resistance of $h$ and its truncations. As the variant does, we take the work for a collision to be half the birthday level.

**Authorization.** The variant authorizes a spend by a *key proof*, in which the device proves that it knows its key, or by a hidden signature. We need neither, since Au does that job.

**Time.** The *main run* is the game as played once, before any rewinding. It takes time $T$ and makes $Q\le T$ queries, and we write $p=2^{-256}$. All bodies are known by time $T'=T+T_v$ under B and L, or $T'=2T+T_v$ under K0, where $T_v$ counts the steps of the validator and the reader. We assume consensus caps that keep $T_v$ negligible beside $T$, for every figure in the table of K.4. We also take over Assumption (undo cost) from the variant's Appendix B. A rerun, with its undoing and the reader's work on it, costs one unit of time for each challenge query of P after the fork point, and two for each other step of any party.

### K.2 The bridge, and what the option gives

In the option, P becomes a proof of the variant's kind, for a relation of 79 calls of $h$. Au still opens the BLAKE3 commitment $\mathrm{rk}$ to the two policies. How can P show that it speaks of the same policies, with no BLAKE3 in P and no Keccak in Au?

Suppose first that the shared secret is a single bit $z$. The wallet draws a short seed $\alpha$ and stretches it with $h$ into a long pad $\pi$. It commits to both $z$ and $\pi$ in $\mathrm{rk}$. The oracle then turns $\mathrm{rk}$ into a random string $\omega$ as long as the pad, and the wallet publishes

```math
y=\pi+z\omega.
```

Au opens $\mathrm{rk}$ and checks this equation on the bit and the pad that it finds there. P checks it on its own bit, and on a pad that it stretches from a seed. Validators compute $\omega$, so each circuit needs only its own hash.

To get away with the other bit, P's prover would need a seed that stretches to $\pi+\omega$. But $\pi$ was fixed before $\omega$ was drawn, so $\pi+\omega$ is uniform. There are far fewer seeds than pads, and almost certainly no such seed *exists*. That is the form of [Naor](https://doi.org/10.1007/bf00196774)'s 1991 commitment from a pseudorandom generator, and the same counting proof. It suits an extractor that rewinds, because no amount of extra work can find what does not exist. Meanwhile the pad hides $z$, as long as $h$ is pseudorandom and $\mathrm{rk}$ hides.

For two 32-byte policies, the product $z\omega$ becomes a random linear map of $z$ (K.3). With a 32-byte seed, a cheating prover has $2^{768}$ choices. A 120-byte $y$ has $2^{960}$ values, which leaves a probability of $2^{-192}$ for each $\mathrm{rk}$ that the prover tries.

**The gain.** The variant's argument then covers inflation, double spending and *faerie gold*, in which two credited notes share a nullifier. We estimate 113, 121 and 123 bits for the 112-, 120- and 124-bit sets, with no recursion, folding or simulation trapdoor in the argument (Theorem SO of K.4). This holds on one branch, for nodes that have checked the chain from genesis, and it assumes correct circuits, the undo cost and the two assumptions of K.4.

**The price.** A payment takes 427 to 452 more bytes on chain before seals, about a fifth of its 2,279 bytes with L34. A block's evidence, and the time to check it, now grow with traffic. P takes three to five times as long to prove, and value proofs can no longer be merged in stages (K.5). Spend authority still rests on the recursion heuristic, with one more use of an oracle in a circuit, and gets fewer bits than in the base design at every set. The option avoids the leaks of the variant's key proofs. But its value seals are not zero knowledge, so the bodies and ports of mined cells count as public. Statistical hiding is lost, and so are the quantum bounds.

The option has to be chosen at genesis (Proposition W of K.4). Its key version, addresses and enrollments all differ from the base design's.

### K.3 Changes to the specification

Pinned blocks, masks of cells, the device's screen, signatures and the rules for the log all stay. The device signs as before, but it needs Keccak and SHA-512 beside BLAKE3 to recompute its notes. Au, J, the tower, which keeps only its authority lane, and the relay rules need changes, and K.6 lists those that we leave open.

The format of P, the rule that derives its challenges, Check, the seals and the parameter sets are the variant's (Appendices A to C and E of [its page](end-to-end-theorem.md)). So is the way to prove membership: a path ends at one of 512 nodes of the note tree, and $\mathrm{tab}$ is the public table of those nodes at the anchor.

#### Fixed at genesis

The number of rounds of $h$ is fixed, at 12 or 24. The derivations $F$, $\mathrm{H2}$ and $\mathrm{Ex}$ of A.1 no longer use Keccak. They use `expand_message_xmd` with SHA-512, also where they enter a policy, its leaf 15 and the matrix of $\mathrm{Com}$.

Notes are hashed with $h$. In the formulas, a 64-byte input fills two slots, and the word follows a semicolon.

| Value | Definition | Bytes |
| --- | --- | --- |
| Policy | $\mathrm{pol}$, as in A.2, and opaque to P | 32 |
| Owner | $`\mathrm{ow}=h_{\mathrm{ow}}(\mathrm{nk},0,\mathrm{pol},0)`$ | 64 |
| Address key | $`\mathrm{pk}=h_{\mathrm{pk}}(\mathrm{bl},0,\mathrm{ow})`$ | 64 |
| Note commitment and note key | $`(\mathrm{cm},\mathrm{ck})=h_{\mathrm{cm}}(\mathrm{rcm},\rho,\mathrm{pk};v)`$ | 64 and 32 |
| Leaf | $`\lambda=h_{\mathrm{lam}}(\mathrm{cm},[w_2,w_3,0,0],0;\mathrm{amt})`$ | 64 |
| The note's nullifier secret | $`\mathrm{kx}=h_{\mathrm{kx}}(\mathrm{bl},\mathrm{ck})`$ | 32 |
| Wide nullifier | $`\mathrm{nfw}=h_{\mathrm{nfw}}(\mathrm{nk},\mathrm{kx},\lambda)`$ | 64 |
| Nullifier | $`\mathrm{nf}=h_{\mathrm{nf}}(\mathrm{nfw})`$ | 32 |

The note key $\mathrm{ck}$ is unrelated to the randomness key of A.1. Each output has a leaf of its own, with one tag for each mode of A.2. The tree's inner nodes and empty nodes also have 64 bytes, and each kind has its own tag. The address and the envelope's field $\mathrm{out}$ grow by 32 bytes.

Genesis also fixes a limit of $2^{24}$ blocks, and the weakest set admitted. Everything below is chosen per branch.

#### The wire

A cell has two nullifiers, two 64-byte commitments, $\mathrm{rk}$ and the 120-byte $y$. Its first digest is $`\mathrm{B2}(\mathrm{B2}(\mathrm{nf}_0,\mathrm{nf}_1,\mathrm{cm}_0,\mathrm{cm}_1),\mathrm{rk},y)`$. Links become ports, so they leave the wire, and like all ports they are unsigned. In place of $`\mathrm{lk}_0`$, a transaction has one 32-byte *gate digest* $\mathrm{fg}$, which is a core field under the sighash. A token holds $j$, a seed and the other gate, which now has 64 bytes.

Each cell also has exactly one stub. Stubs are evidence, committed with their stamp and in no identifier. So a txid still has one statement, and a second proof of that statement invalidates nothing. Stubs do not count toward the byte cap on evidence, which would otherwise limit the number of cells in a block.

#### The bridge

Let $\mathbb{F}=\mathrm{GF}(2^{192})$ be the tower's field. Pack the cell's two policies and a zero word as $`z=(\mathrm{pol}_0,\mathrm{pol}_1,0)\in\mathbb{F}^3`$. With $r$ the randomness of Build (A.7) and $i$ the cell's index, the mask $s$ comes from $F(r;\mathrm{rk},i)$, and the 32-byte seed is $`\alpha=F(r;\mathrm{al},i,\mathrm{pol}_0,\mathrm{pol}_1,s)`$. The pad $\pi\in\mathbb{F}^5$ is the first 120 bytes of $`h_{\mathrm{br}}(\alpha,0,0,0;0)`$. Then

```math
\mathrm{rk}=\mathrm{Com}_{\mathrm{rk}}(\mathrm{KH}_{\mathrm{rk}}(\mathrm{pol}_0,\mathrm{pol}_1,\pi);s),\qquad(k,\omega_0,\ldots,\omega_6)=G(\mathrm{om};\mathrm{rk}),
```

```math
y_l=\pi_l+\sum_{w<3}\omega_{l+w}z_w\quad(0\le l<5),\qquad\nu=G(\mathrm{nu};\mathrm{rk},y).
```

The $\omega_j$ and $\nu$ lie in $\mathbb{F}$. The value $k$ is the first 32 bytes of the oracle's answer, and stands for $\mathrm{rk}$ and $\omega$ in P's statement. So $k$ is not a class here, and $\alpha$ is not the constant of A.1.

The same pad under two values of $\omega$ would leak $z$. That is why $\alpha$ hashes $z$ and $s$: a seed then determines $\mathrm{rk}$, and so $\omega$. A prover is given $\mathrm{rk}$, and recomputes $(k,\omega,y)$ before it starts to prove. Devices sign $y$ without testing it.

Au's prover gets every pair $(\mathrm{rk},y)$. So do the parties who draft a joint transaction, and they test each pair against its cell's digest. A link on the border between two parties travels as its running sum $u$ and its salt, which is $F(r;\mathrm{lk},i)$ under the owner's $r$.

#### The value proof

The statement of P consists of the circuit id, the words $[i,c,\mathrm{out}]$, the nullifiers, the commitments, a 32-byte name of $\mathrm{tab}$ (K.4), $\mathrm{fg}$, $k$ and $y$. For $i>0$, $\mathrm{fg}$ is the constant for gates of amount 0 and salt 0. There are six ports: $`\mathrm{nfw}_0`$, $`\mathrm{nfw}_1`$, $g_1$, $g_2$, $`\mathrm{lk}_{\mathrm{in}}`$ and $`\mathrm{lk}_{\mathrm{out}}`$. The relation checks the following.

- The inputs, outputs and running sum satisfy clauses S1, S2, O and B of A.3, with the hashes above.
- Each link is $`\mathrm{lk}=h_{\mathrm{lk}}(\mathrm{salt},[u])`$.
- Each gate is $`g_j=h_{\mathrm{g}}(\mathrm{sg}_j,[a_j])`$, with $`a_j\le v'_0`$. In the relation $`\mathrm{sg}_j`$ is a free 32-byte witness. Validators and devices set it to $`G(\mathrm{gate};\mathrm{seed}_j)`$.
- The five equations for $y$ hold, on the inputs' policies and on the pad of a witness $\alpha$. Their coefficients come from the public $\omega$. The top word of $z$ is wired to 0, here and in Au, and so are the other slots and the word of $`h_{\mathrm{br}}`$.

The ties are TN, TL and the *gate tie*. The ends of TL are the public links for the sums $2^{62}-\mathrm{out}$ and $2^{62}$. The gate tie says that $\mathrm{fg}$ is $`h_{\mathrm{fg}}(g_1,g_2)`$, under a fixed word and truncated to 32 bytes.

The relation has no sighash, simulation trapdoor or $\mathrm{Com}$. Each action takes 7 calls and a path of 30 levels, and the links, gates and bridge take 5. That makes $2(7+30)+5=79$ calls, against 84 in the variant. Each further level of a block's tree adds two, so the greatest depth that A.4 allows would take 87.

#### The authority proof

Au tests one random combination of the five equations, with the powers of $\nu$ as weights. For each cell, validators compute

```math
\gamma_w=\sum_l\nu^l\omega_{l+w},\qquad\bar y=\sum_l\nu^ly_l
```

outside the circuit. Slot $i$ of the list under the digest $R$ (A.3) becomes the 152 bytes $(\mathrm{rk},\nu,\gamma_0,\gamma_1,\gamma_2,\bar y)$, or zero for an absent cell. The list is hashed in five chunks, which needs a second key. The step that closes a mask of cells opens each $\mathrm{rk}$ to policies $z'$ and a pad $\pi'$, and tests that

```math
\sum_l\nu^l\pi'_l+\sum_w\gamma_wz'_w=\bar y.
```

Au's application [grows](../../code/systems/sealed-cell-design/wallet-proofs/counts.out) from 466 hash calls to 593, and the whole circuit from 2,214 to 2,375.

#### Consensus rule C3

Each transaction now has two stamps. Its *authority stamp* is a bare Au, or a tower seal on the authority lane. Its *value stamp* is one of the following.

- Kind B, which is its $c$ bodies. A block may have at most two such cells.
- A seal over whole transactions, in order of txid and with no cuts. Each branch admits one kind, K0 or L.

Kind K is not allowed, because it leaks information about the bodies that were cut from it. Consensus caps the bytes of evidence, at values that we leave open, subject to the assumption on $T_v$ in K.1.

A range seal replaces only bare authority proofs. Value stamps and stubs are kept forever, and every node that Theorem SO covers checks them. If a range seal could replace them too, a node that syncs from genesis would read no value evidence for that range, and creating value would cost only the work of 128 blocks.

#### Smaller changes

No nullifier is zero. The inputs of $G'$ avoid the lengths that Au hashes under witnessed keys, or else $G'$ is BLAKE2b, as in the wider variant of Appendix C of [the variant's page](end-to-end-theorem.md).

We have only an outline for *shadow cells*, the unmined cells that prove who paid or who owns an address (A.6). They use the variant's tables, kind B, a constant $\mathrm{fg}$ and a pair $(\mathrm{rk},y)$ of their own. The leaf of an ADDR shadow is marked as in A.6.

### K.4 Theorems

The argument for supply integrity has three stages. A seal's reader turns the seal into bodies, rewinding turns a body into a witness, and Theorem S of B.2 takes over from the witnesses. The bridge is needed only for spend authority.

P's statement refers to two long objects by 32-byte *names*, which validators compute. The name of $\mathrm{tab}$ is the value of $G$ on a tag, the table and the hash of the anchor block. The value $k$ names $\mathrm{rk}$, and so $\omega$. A run is *clashing* if a new name equals an earlier name or a field of an earlier query, counting queries to $G'$, as in Section 3(a) and (b) of [the supplement on extraction](ledger-theorem-extractor.md). On any other run, the log fixes what a name stands for before the name is used.

#### The assumption on P

P is built on the *row proof* of [cross-prover batching](../recursion/cross-prover-batching.md), Section D. That proof commits to polynomials, its rows, by their values at $\ell$ points, and opens one column of values in each of $t$ *strata* of the points. The verifier checks four identities at each opened point, and one closing equation, called (V0). The variant proves the soundness of such a proof for its own relation, given a correct circuit. We assume the same of our relation's layout.

From here to Theorem SO, letters other than $G$, $G'$, $h$, $\kappa$, $p$, $T$, $Q$, $k$ and $\omega$ are local.

**Assumption (value proof).** P is the row proof with $\ell=2^{16}$ columns, $m=256$, $r=93$ and $t$ strata of sizes $n_1,\ldots,n_t$. It is compiled as in Definition 2 of [the companion page](ledger-theorem-no-oracle.md), with the adjustments in Section 3 of [the supplement](ledger-theorem-extractor.md). Its instance is the statement, $\mathrm{tab}$, $\omega$ and the six ports. The 79-call relation of K.3 has a layout in the row proof's gates and glue equations, whose coefficients are functions of the statement, $\mathrm{tab}$ and $\omega$, and whose constant terms are affine in the bits of the ports. For this layout, properties (1) and (2) of Appendix B of [the variant's page](end-to-end-theorem.md) hold with lead $d=2m+2r$, and with round errors at most $2^{-146}$, $2^{-117.2}$, $2^{-115.3}$ and

```math
\varepsilon_4=\Big(\frac{767+r}{t}\Big)^t\Big/\prod_qn_q.
```

At 24 rounds, $r=95$ and the first three errors are at most $2^{-135.7}$, $2^{-116.9}$ and $2^{-115.2}$.

The two properties say that an accepted proof determines a witness unless a challenge was lucky, and that the witness can be decoded from any columns among which the good outnumber the bad by $d$. The strata are the subtrees at nodes $t$ to $2t-1$ of the proof's Merkle tree, in heap order. The four sets take $t=14$, 16, 17 and 18, which gives $-\log_2\varepsilon_4=86.8$, 100.0, 105.7 and 111.5, before the grinding of Appendix C there. [The prototype's layout](../../code/systems/sealed-cell-design/supply-option/value.h) has 563 rows, or 1,059 at 24 rounds, and on it the row proof's formulas for the errors [stay within these bounds](../../code/systems/sealed-cell-design/supply-option/round_errors.out).

#### The long seal

The long seal adapts the variant's long block proof (Appendix E there) to one proof per slot and the ties of K.3. The block prover commits to a table $\mathrm{In}$ of the inputs of all the Keccak calls that check the bodies. The table of their outputs is $\mathrm{Out}$. Checking a body then comes down to two kinds of constraint on these tables. A *fixed* constraint has the same coefficients in every slot, while those of a *weighted* constraint depend on the slot's statement and challenges.

The protocol squeezes all of this into one linear claim. Step 1 takes in the weighted constraints, step 2 the links, and step 3 the fixed constraints. Step 4 proves the claim. The front end of step 1, and the calls, layers and opening of step 4, are those of [cross-prover batching](../recursion/cross-prover-batching.md), Section E. We write $\mathbb{K}=\mathrm{GF}(2^{128})$, a tilde for a multilinear extension, and $\mathrm{eq}$ for the extension of the equality test.

A seal has $n=2^a$ slots, with $5\le a\le 12$. The *real* slots hold the cells of whole transactions in order, which the verifier tests. The others repeat the *record* of slot 0, meaning its statement and stub. For each slot, $\mathrm{In}$ holds the calls of Check, the two calls of TN, the call of the gate tie, and unused calls. All of the seal's trees and challenges use $G'$, with 256-bit values and one chained query for each round of challenges. Outside the circuit, the verifier derives $\mathrm{tab}$, $\omega$ and the challenges of every stub, and tests them.

*Step 0.* The first query holds the kind, the id, $n$, the number of real slots, all parameters of the shape, all records and the root of $\mathrm{In}$.

*Step 1.* Run the front end for row proofs, with a first challenge of total degree $a+2$. But let its quadratic rounds bind only the index of the entry within a slot, and stop there. This leaves a claim $v=\sum_iA(i)B(i)$ over the slots $i$. The verifier knows $A$, and $B(i)$ is a linear form in the bits of slot $i$, the same for all slots.

*Step 2.* Read a link as four elements of $\mathbb{K}$, and draw $(\lambda,\rho,\vartheta,\mu)\in\mathbb{K}^{1+a+1+4}$. We give a slot's outgoing link and the next slot's incoming link the same weight, so that equal links cancel. Put $`W_{\mathrm{out}}(i)=\mathrm{eq}(\rho,i)`$. Put $`W_{\mathrm{in}}(i)=\vartheta\,\mathrm{eq}(\rho,i)`$ if slot $i$ holds the first cell of a transaction, and $`W_{\mathrm{in}}(i)=\mathrm{eq}(\rho,i-1)`$ otherwise. Both weights are 0 off the real slots.

What should remain are the public end links of TL. So let $v_0$ be the sum of $`W_{\mathrm{in}}(i)\langle\mu,\mathrm{start}_i\rangle`$ over first cells and of $`W_{\mathrm{out}}(i)\langle\mu,\mathrm{end}_i\rangle`$ over last cells. The claim is

```math
\lambda v+v_0=\sum_i\Big(\lambda A(i)B(i)+W_{\mathrm{in}}(i)\langle\mu,\mathrm{lk}_{\mathrm{in}}(i)\rangle+W_{\mathrm{out}}(i)\langle\mu,\mathrm{lk}_{\mathrm{out}}(i)\rangle\Big).
```

Then $a$ quadratic sumcheck rounds bind $i$ to a point $\zeta$. The prover sends the extensions at $\zeta$ of $B$, $`\langle\mu,\mathrm{lk}_{\mathrm{in}}\rangle`$ and $`\langle\mu,\mathrm{lk}_{\mathrm{out}}\rangle`$. The verifier computes those of $A$, $`W_{\mathrm{in}}`$ and $`W_{\mathrm{out}}`$, and checks the last claim.

*Step 3.* Draw $(\chi_1,\chi_2,\chi_3,\xi)$. Weight the three sent values by the $\chi_j$. Fold the $N$ packed fixed constraints at $\zeta$, and weight them by $\xi,\ldots,\xi^N$. The sum is one linear claim on $\mathrm{In}$ and $\mathrm{Out}$, folded at $\zeta$.

*Step 4.* Prove that claim by the calls, layers and opening.

The prover grinds 5 bits at the first challenges of steps 1 and 2, $\lceil\log_2(N+2)\rceil$ at step 3, 2 in the cubic rounds, and 1 at every other challenge of steps 1 and 2.

**Assumption (seal circuit).**

(i) Every slot has the same calls. Suppose that the fixed constraints of a slot hold, with constant terms from its record, and so do its weighted constraints, which are the path equations, the four identities at each opened point and (V0). Then its calls parse as a body that passes Check, TN and the gate tie, and whose link ports $`\mathrm{lk}_{\mathrm{in}}(i)`$ and $`\mathrm{lk}_{\mathrm{out}}(i)`$ are fixed linear maps of the slot's bits. The weighted constraints have the form that the front end takes, with weights computed from the statement, $\mathrm{tab}$, $\omega$ and the challenges. Ports enter them only in the constant term of (V0), as further entries.

(ii) For L, the step on calls and Lemmas 6 and 7 of [cross-prover batching](../recursion/cross-prover-batching.md) hold at every shape that the branch admits, with its number of calls and its three to five levels. Their error is at most $2^{-128}$ per challenge, after grinding.

(iii) For K0, at every shape that the branch admits, the hypotheses of Theorem S of [the short block proof](../short-proofs/short-block-proof.md) hold for all rounds other than steps 1 to 3. Fixed constraints set each sponge capacity that a body reads to 0 or to its value in the previous call's $\mathrm{Out}$.

**Theorem (long seal).** Assume (i) and (ii), and let $G$ and $G'$ be independent random oracles, neither of them programmed. Let the queries of the main run, including those of validators, total $Q$ blocks of 64 bytes. The reader takes level 0 of the commitment to $\mathrm{In}$ from the log of $G'$, and decodes it uniquely. Consider the event that the run is not clashing, some seal L is accepted, and the reader does not return bodies for its real slots that pass Check, TN, TL and the gate tie. Its probability is at most

```math
\kappa=Q\,2^{-128}+4Q^2p.
```

*Proof.* We first show that the interactive protocol is round-by-round sound for a fixed instance. If level 0 has no unique decoding, only the challenges of the opening can help the prover, by Lemma 7 of [cross-prover batching](../recursion/cross-prover-batching.md). Otherwise, take the true values to be those of the decoded $\mathrm{In}$. Let $E(i,w)$ be the error of fixed constraint $w$ in slot $i$. Call a state *doomed* if a check has failed or one of the following holds.

- (a) Up to step 3: the table $E$, folded at the coordinates of $\zeta$ drawn so far, is nonzero.
- (b) Before step 1: a weighted constraint is false.
- (c) A pending claim or sent value of step 1 is false.
- (d) Before step 2: an equation of TL is false.
- (e) From step 2 on: the running claim or a pending sent value is false.

By (i), if the reader's output fails, then (a), (b) or (d) holds at the start. A doomed last state is rejected. So it remains to bound the probability that a challenge ends the doom. At each challenge we follow just one reason that holds, so its error is the largest error of a single reason, and errors do not add.

*Step 1* does not touch (a) or (d). It takes (b) to (c) and then keeps (c), as in the proof of Lemma 5 there, with degrees $a+2$, 3, 2 and 2. That proof survives our two changes. A port's term is just part of the error of (V0), and a round on a bit of the entry index has degree 2 whether or not $i$ is bound.

*Step 2.* Let $e$ be the error of $v$. Put $`o_i=\mathrm{lk}_{\mathrm{out}}(i)+\mathrm{end}_i`$ at a last cell, and $`o_i=\mathrm{lk}_{\mathrm{out}}(i)+\mathrm{lk}_{\mathrm{in}}(i+1)`$ elsewhere. Put $`f_i=\mathrm{lk}_{\mathrm{in}}(i)+\mathrm{start}_i`$ at a first cell, and $f_i=0$ elsewhere. The real slots are whole transactions in order, so TL says exactly that all the $o_i$ and $f_i$ vanish. After the first challenge, the error of the claim is

```math
\lambda e+\sum_{i\text{ real}}\mathrm{eq}(\rho,i)\,\langle\mu,\,o_i+\vartheta f_i\rangle.
```

The polynomials $\lambda$, $\mathrm{eq}(\rho,i)\mu_w$ and $`\vartheta\,\mathrm{eq}(\rho,i)\mu_w`$ are linearly independent. So under (c) or (d) this error is a nonzero polynomial in the challenge, of degree at most $a+2$. Each sumcheck round then ends (e) for at most two challenges, and (a) for at most one. A false claim that passes the last check has a false sent value.

*Step 3.* Fixed linear maps commute with the fold at $\zeta$. So if the sent values have errors $\delta_j$, the error of the new claim is

```math
\sum_j\chi_j\delta_j+\sum_{w=1}^N\xi^w\tilde E(\zeta,w).
```

Under (a) or (e) this is a nonzero polynomial of degree at most $N$. With the grinding above, each challenge of steps 1 to 3 therefore has error at most $2^{-128}$, and (ii) covers step 4.

Now make the protocol non-interactive. Following Section 3(b) of [the supplement on extraction](ledger-theorem-extractor.md), condition on the whole of $G$. This makes the challenges of each value proof a function of its id, statement and stub. On a run that is not clashing, the log before a seal's first query fixes $\mathrm{tab}$ and $\omega$. So the instance is fixed before each answer of $G'$, and the proof of Theorem E of [cross-prover batching](../recursion/cross-prover-batching.md) applies. It excludes a fresh tree or chain value that equals an earlier value or field, at a cost below $4Q^2p$, and charges $2^{-128}$ for each query that draws a challenge. ∎

#### The short seal

The short seal keeps steps 1 to 3, and is about a seventh of the size at 1,024 cells (K.5).

**Lemma (keeled seal without cuts).** Assume (i) and (iii). Let K0 be the batch proof of Part A of [the short block proof](../short-proofs/short-block-proof.md), with $6\le a\le 13$ and no cuts. Its front end is steps 1 to 3 above, with the first challenge ground as in Theorem S there, and its inner trees use $h$. The records in its first query also hold the first 32 bytes of each value proof's last oracle answer. Let the queries to $G$ and $G'$, including those of validators, total $Q$ blocks of 64 bytes. Then, on runs that are not clashing, the reader of that Theorem S returns bodies as in Theorem (long seal), except with probability $\kappa$ equal to the bound of that Theorem S. For the many seals of a chain, Theorem E there extends the bound: each quantity takes its worst value over the shapes that the branch admits, and the keel's codes have rate at least 1/64. The bound comes from rewinding, so it has terms in $1/W$, for the work $W$ of a collision on 64 bytes of $h$, and its $T_1$ is $T'$. Its round errors include, before grinding, the degrees $a+2\le 15$, 3, 2 and $N$, each divided by $\vert\mathbb{K}\vert$.

*Proof.* K0 is that page's batch proof for a package of one wallet proof. Steps 1 to 3 are the front end of its Section B.2 for a single type, so Lemma (front end and layers) there gives the round errors. Its ties T1 and T3 are TN and TL. The gate tie, like T1, is one call on copies of ports with part of its output public, and so is a set of fixed constraints. By (i) and (iii), a table that meets the constraints spells bodies that pass Check and these ties, which is what the proof of Theorem S takes from Assumption (row form).

One thing differs: the instance also holds $\omega$. That proof forks the attacker at the seal's first query, and needs the instance to be fixed there. Call a continuation useful only if it is also not clashing, which the log decides. The records are fields of the first query. So on a useful continuation, the names of $\mathrm{tab}$ and the values $k$ were answered before it, and each has one preimage in the history of the fork. The same holds for each value proof's last answer, and through the links in its chain of queries for the earlier ones, unless an answer was guessed or two collide. The term $4Q^2p$ of that theorem pays for this. So the history fixes $\mathrm{tab}$, $\omega$ and the challenges of every slot, and the rest of the proof applies as written. ∎

#### Supply integrity

The attacker plays everyone, and holds all seeds. The judge is a node that has checked the chain from genesis. It may be a *holder*, which keeps every nullifier, and has replayed the chain (A.5). Or it may be a pruned node that has never been 1,280 blocks behind, since genesis or since its own replay, whatever it is shown of the nullifier trie. A node that joins from a snapshot relies on proof of work, and is not covered.

Win is the event that such a node accepts a chain, and the attacker shows inflation on it (the event S′ of B.2), a double spend (I2), or faerie gold, which is one nullifier for two credited leaves (I6a). The attacker stops there, and all that follows is about that one chain.

We first do the accounting, given witnesses. Take a chain that passes the rules outside circuits and files no nullifier twice, a body for each cell, with ports that meet TN, TL and the gate tie, and a witness for each cell on its own statement, $\mathrm{tab}$, $\omega$ and ports. Collect the calls of $h$ that validators, bodies, the attacker's openings and the witnesses make. A call is *clear* if it is known without the witnesses. A *wide collision* is a pair of distinct calls that agree on the first 64 bytes of output. A *narrow collision* is a pair of distinct clear calls that give the same $\mathrm{nf}$ or the same $\mathrm{fg}$.

**Lemma SW (supply, given witnesses).** If there is neither a wide nor a narrow collision, then Lemmas N and L and Theorem S of B.2 hold, with S′.

*Proof.* An *opening* is here either one that the attacker shows or the spent note in a witness. Each step below compares two calls, and finds them equal or finds a collision.

*Names.* Take two openings of one $\mathrm{nf}$. The wide nullifier of a witness is its port, which is clear, and TN hashes it to $\mathrm{nf}$. So the two $\mathrm{nfw}$ are equal, or there is a narrow collision. The values $\mathrm{nfw}$, $\lambda$, $\mathrm{cm}$, $\mathrm{pk}$ and $\mathrm{ow}$ all have 64 bytes, and following them down fixes the leaf with its mode and $\mathrm{amt}$, then $(\mathrm{rcm},\rho,\mathrm{pk},v)$, $(\mathrm{bl},\mathrm{ow})$ and $(\mathrm{nk},\mathrm{pol})$. Conversely, two openings of one $\lambda$ agree on these values in the same way. Then $\mathrm{ck}$, $\mathrm{kx}$, $\mathrm{nfw}$ and $\mathrm{nf}$ are functions of them, so the 32-byte values $\mathrm{ck}$ and $\mathrm{kx}$ are never compared. This is Lemma N(a).

*Distinct leaves.* Validators compute the leaves. Two equal leaves have one tag and one input. If they are mints, they have the same height and rank. If they are proved outputs, they have one $\mathrm{cm}$, which the witnesses of their two creators open alike. By clause O the common $\rho$ is then filed twice. This is Lemma N(b).

*Links and gates.* By TL, the outgoing link of a cell is the incoming link of the next, and the two witnesses open it to the same sum. At the ends, a witness and the validator open the public links alike, to $2^{62}-\mathrm{out}$ and $2^{62}$. So the sum that enters a cell is below $2^{63}$, by induction from the first cell and clause B, and every step is exact as in Lemma L. If $j>0$, the token's pair of gates and the ports $(g_1,g_2)$ of cell 0 both hash to $\mathrm{fg}$, and both are clear. So they are equal, and the validator and the witness open the 64-byte $g_j$ alike. Hence $`\mathrm{rung}_j=a_j\le v'_0`$.

*Membership.* Let an input have $\mathrm{val}\ne 0$. Its path ends at an entry of $\mathrm{tab}$, which validators computed from the note tree at the anchor. Descend from there, comparing the witness's calls with theirs. The depth is fixed, and inner nodes, empty nodes and leaves have different tags. So the path ends at a leaf that an earlier block appended.

*Supply.* Value a proved leaf at $v'-\mathrm{amt}\ge 0$ by its creator's witness, and a mint at its public amount. Any opening of the leaf has the validator's mode and $\mathrm{amt}$, and opens $\mathrm{cm}$ as the creator did, so it has this value. Call a leaf *spent* if the path of an input of nonzero value ends there. Two such inputs would have one nullifier, so each leaf is spent at most once. By the step on links, rule C5 keeps the pool equal to the value of the leaves that are not spent. A leaf that the attacker opens with an unfiled nullifier is not spent, since its spender would have filed that nullifier. An input of value zero files the nullifier of no leaf or, by *Names*, of a leaf worth zero. The accounting for the transparent pool and the coinbase is that of B.2, and reads no witness. ∎

Let $b_i$ be the grinding bits of round $i$ of P, $\varepsilon_i$ its error, $W_i$ the work for a collision of $d_i$, and $W$ the work for a wide collision. Take $\delta_0=0.1$, $M=812$ and $\eta=0.03$, which serve in Lemma 2 of the variant's Appendix B for all four sets, at 12 and at 24 rounds. Put $c_1=(\ell+1)/\delta_0$, $c_2=c_3=0$, $c_4=1/\delta_0+(M+1)/(1-\eta)^2$ and

```math
\mathrm{Alloc}=T\max_i\frac{\varepsilon_i}{2^{b_i}}+\frac{2T^2}{3}\max_i\frac{1}{2^{b_i}}\Big(\frac{1}{W_i}+\frac{c_i}{W}\Big).
```

**Theorem SO (supply integrity).** Fix one branch, with long digests, and model $G$ and $G'$ as random oracles. Assume that the new circuits are correct (FC), so that their constraints imply the relations and the code follows the text. Take Assumptions (value proof) and (seal circuit), and the undo cost of K.1. Let $T\ge 2^{64}$ and $T_v\le 2^{-13}T$, and let decoding one witness take at most $2^{40}$ steps. Then

```math
\Pr[\mathrm{Win}]\le\kappa+2.25\,T^2p+\mathrm{CRcut}(\mathrm{nf},\mathrm{fg};T')+\mathrm{CR}(\mathrm{KH}_{\mathrm{nr}};T)+(1+2^{-10})\,\mathrm{Alloc}.
```

The five terms are as follows.

- $\kappa$ is the seal's error, from the two results above. It is 0 for kind B.
- $`2.25\,T^2p`$ pays for a clashing run and for queries out of order.
- $\mathrm{CRcut}$ is the probability of finding a narrow collision in time $T'$.
- $`\mathrm{CR}(\mathrm{KH}_{\mathrm{nr}};T)`$ is the probability of a collision or a zero output under the nullifier root's key. A zero output would allow a double spend, and collision resistance alone does not exclude it. That key belongs to $G'$, so the term is at most $(T^2/2+T)p$.
- $\mathrm{Alloc}$ is the price of extraction: a lucky challenge, or a collision found by rewinding.

*Proof.* We apply Theorem 4 in Appendix B of [the variant's page](end-to-end-theorem.md), with P as the only type of proof and every $K_i=1$.

*Forget spend authority.* Delete the authority stamp, the pinned blocks and the signatures from the rules of validity. Win only grows. The attacker runs the devices itself, no oracle is programmed, and no remaining relation evaluates $G$ or $G'$.

*Events of the main run.* Exclude four events. The trie's calls have a collision or a zero output. The run is clashing, or an accepted stub's queries were not first asked in order, which Section 3(a) and (d) of [the supplement](ledger-theorem-extractor.md) and Appendix C of [the companion page](ledger-theorem-no-oracle.md) charge at $`2.25\,T^2p`$. The run is not clashing and a reader fails. Or the clear calls, known by time $T'$, have a narrow collision. These are the first four terms. Let Win′ be Win without them.

Outside the first three, every cell of the chain has exactly one body, sent bare or read from its seal, and the ports meet the ties. By Theorem 9 of our Appendix E for a pruned node, and by rule C4 for a holder, no nullifier is filed twice. So the cells have distinct statements, and no two share a query. Each first query came after the queries that name its $\mathrm{tab}$ and $\omega$, so the log at that query fixes the validator's values of both. We take these proofs as the *used* ones, in the main run and in every rerun, and a run that has one of the three events, or does not end in Win, has none, which the finder can test. By Assumption (value proof), they have properties (1) and (2).

*Any witnesses give a collision.* On Win′, take any witnesses for the used proofs. Lemma SW rules out Win unless there is a wide collision. Its two calls are clear or lie in at most two witnesses. This is the hypothesis of Theorem 4, and no key is extracted, so $H=0$. With $N_i$ and $\Theta_i$ as there, and $`\Lambda_i=1/W_i+c_i/W`$, it gives

```math
\Pr[\mathrm{Win}']\le\sum_i\varepsilon_iN_i+\sum_i\Lambda_i\Theta_i+\sum_i\frac{T'}{W_i}+\frac{T'}{\delta_0W}+\frac{T'+t'}{(1-\eta)^2W}.
```

*Pricing.* A query belongs to one round, and is a fork point with probability $2^{-b_i}$ whatever the past. So $\sum_i2^{b_i}N_i\le T+T_v$, counting the validator's queries. Reading $T+T_v$ for $T$, here and below, costs a share below $2.1\cdot 2^{-13}$ of Alloc, and we set it aside. This bounds the first sum by the first term of Alloc.

A rerun from a fork point is distributed as the rest of the main run. So $\Theta_i$ is the mean, over main runs, of the cost of the rest summed over their fork points of round $i$. On a run with $n$ challenge queries of P, the rest after query $j$ costs at most $(n-j)+2(T-n)+2T_v$, by the undo cost. The last part adds at most $2TT_v\Lambda$ below, a share $3\cdot 2^{-13}$ of the bound, and we set it aside. Let $X_j$ be $\Lambda_i$ if query $j$ is a fork point of round $i$, and 0 otherwise. Its mean $`\bar X_j`$ given the past is at most $\Lambda=\max_i2^{-b_i}\Lambda_i$. With $`\bar X_j`$ for $X_j$, the sum is at most $\Lambda(n^2/2+2n(T-n))\le 2T^2\Lambda/3$ on every run. The difference is $`\sum_j(X_j-\bar X_j)(2T-j)-n\sum_j(X_j-\bar X_j)`$. Its first part has mean 0. The sum in its second part ends a martingale of variance at most $2^bT\Lambda^2$, for $b=\max_ib_i\le 21$, so that part has mean at most $T\Lambda(2^bT)^{1/2}$ in size, as in Lemma 10 of the supplement. That is below $2^{-20}$ of $2T^2\Lambda/3$.

The last three terms are linear in $T$. We have $T'\le 3T$, and the decoding time $t'$ is at most $2^{40}T$, against $c_4(1-\eta)^2>822$ and $b_4\le 21$. For $T\ge 2^{64}$ the last term is at most $1.5\cdot 2^{-3}/822$ of the second term of Alloc, up to a factor $1+2^{-38}$, and the other two are below $2^{-38}$ of it. So they sum to less than $2^{-12}$ of it. The four shares add up to less than $2^{-10}$. ∎

The table [evaluates this bound](../../code/systems/sealed-cell-design/supply_option.py) for ideal oracles, and rounds bits down. Its figures are estimates, because they take the round errors of the two assumptions as given. They are the same at 24 rounds.

| Set | 100-bit | 112-bit | 120-bit | 124-bit |
| --- | --- | --- | --- | --- |
| Stub, in bytes | 187 | 211 | 227 | 236 |
| Bits under L | 101.2 | 113.2 | 121.1 | 123.9 |
| Bits under K0 | 101.1 | 113.1 | 121.0 | 123.0 |
| K0, where the bound reaches 1 | 101.6 | 113.7 | 121.6 | 123.9 |
| K0, where it reaches $2^{-20}$ | 84.7 | 96.8 | 103.7 | 104.1 |
| K0, at 8 units per rerun step in place of 2 | 100.3 | 112.3 | 120.3 | 122.9 |

With the recursion heuristic, the base design has 125.0 classical bits where its bound reaches 1/2, and 107.7 where it reaches $2^{-20}$ (B.5). So at the 124-bit set under K0, doing without the heuristic costs 2 to 4 bits.

Most of that gap is a difference of pricing. B.5 takes all hashes as random oracles, so a collision on 32 bytes costs about $T^2p/2$ there. The table charges $T'/2^{127}$ for each of $\mathrm{nf}$, $\mathrm{fg}$ and the nullifier root. Charging $(T^2/2+T)p$ for the root raises the 123.0 to 123.4. The other two collisions are also events of one run, and the success-bound reading of [the companion page](ledger-theorem-no-oracle.md), which assumes more of $h$ than a level, charges about $`(T')^2p/2`$ for each. With both changes [we compute](../../code/systems/sealed-cell-design/supply_option.out) 124.5 and 106.9 bits, and the gap is below 1 bit.

For the first three sets, digest lengths and grinding are those of the spend proof S in Appendix C of [the companion page](ledger-theorem-no-oracle.md), column Level. In these sets the largest term is a collision on a stub's digest, found by rewinding. The 124-bit set has four digests of 59 bytes, and there the 32-byte values weigh more. After grinding, the challenges of L are sized for 128 bits, and those of K0 for 106, 118, 128 and 128. For K0 we take the errors of [the variant's larger seal](../../code/systems/end-to-end-theorem/short_block.py), at its worst size.

Stronger readings of collision resistance allow shorter stubs. Under the two in Section 7 of the companion page, its Appendix C gives the spend proof 184 and 114 bytes at a target of 112 bits.

#### The bridge and spend authority

The next lemma is the argument of K.2 in full. It speaks of *every* witness of P, and not just of those that someone can find, so it does not matter how long a witness takes to extract.

**Lemma EQ (the two proofs have equal policies).** Let $G$ and $`\mathrm{KH}_{\mathrm{rk}}`$ be random oracles, and let $`h_{\mathrm{br}}`$ be any function that is independent of $G$. In a run of time $T$ with $Q$ queries, the following holds except with probability $`5Q\,2^{-192}+3T^2p`$. If the run opens $\mathrm{rk}$ to a pair $(z',\pi')$ that passes Au's test on $(\mathrm{rk},y)$, then every $(z,\alpha)$ that meets P's constraints on $y$ has $z=z'$.

*Proof.* Let $H$ be the $5\times 3$ matrix $`(\omega_{l+w})`$, so that P's constraints say $y=Hz+\pi$ for the pad $\pi$ of $\alpha$. Draw $\omega$ at the first query to $G$ that holds $\mathrm{rk}$. Exclude collisions of $`\mathrm{KH}_{\mathrm{rk}}`$, and preimages that are found after their value has been used. An opening takes two calls, on 184 and on 128 bytes, which their lengths keep apart. The outer input fixes the mask and so the inner value, and we count that as a use. All this costs $3T^2p$, with inputs charged by their blocks. Then $\mathrm{rk}$ has only one opening in the run, and it was logged before $\omega$ was drawn.

So the vector $e=y+Hz'+\pi'$ is fixed when $\nu$ is drawn. Au's test says that $\sum_l\nu^le_l=0$, and if $e\ne 0$ this holds for at most 4 of the $2^{192}$ values of $\nu$. Excluding them, we have $y=Hz'+\pi'$.

A pair $(z,\alpha)$ then meets P's constraints only if $H(z+z')=\pi+\pi'$. For $z\ne z'$, the left side is uniform on $\mathbb{F}^5$. To see this, take the last $w$ with $`z_w\ne z'_w`$. Entry $l$ is a nonzero multiple of $`\omega_{l+w}`$, plus terms in earlier $\omega_j$, and no earlier entry involves $`\omega_{l+w}`$. So a pair with $z\ne z'$ works with probability $2^{-960}$. There are fewer than $2^{768}$ such pairs, so one of them works with probability at most $2^{-192}$. Summing both errors over the $Q$ queries gives $`5Q\,2^{-192}`$. ∎

Au computes $`\mathrm{KH}_{\mathrm{rk}}`$ in its circuit, so treating it as an oracle is one more use of the random-oracle heuristic. The base design treats its keys fc and fp in the same way (A.1, B.11). With only collision resistance, the proof would have to rewind at $\omega$. It would then pay a term of about $T^2/W$ for a 32-byte value, with $W=2^{127}$, which reaches 1/2 at $2^{63}$. So in this option the theorems of B.3 no longer follow from collisions and one forgery alone, even given witnesses.

For spend authority we read the games $G_l$ of B.4 and B.11 with three changes. The only items are $b$-items. The chain that the attacker outputs keeps its stubs and value stamps, and the core checks them. And the core answers the queries to $G$ and $G'$, whose keys E4 now separates from all others. In the meaning of PART (B.1), slot $i$ of $R$ holds the validator's $(\mathrm{rk},\nu,\gamma,\bar y)$, and $\mathrm{rk}$ opens to a pair $(z',\pi')$ that passes Au's test and whose two policies are Met.

**Theorem AO (spend authority).** Take the hypotheses of Theorem SO, and a registry for the authority lane, with $L$ ranks, for which Lemmas Q(b), X and Fo of B.11 hold. Assume the recursion heuristic for these games at each rank, the hypotheses under which B.5 bounds brk and Forge, and one more heuristic step, with loss $`\delta_{\mathrm{rk}}`$, that makes $`\mathrm{KH}_{\mathrm{rk}}`$ a random oracle in the bottom game. Let $`T^{*}`$ be $T+Lnt_X$, including the work of the devices, and let the undo cost hold for the attacker of that last game. Then the event forms of Theorems A, B, M(a), M(e) and R(a) and of Corollary G have probability at most the sum of $`\delta_{\mathrm{rk}}`$ and the bounds of Theorem T3, Lemma EQ and Theorem SO, all at time $`T^{*}`$. For Theorems B and M(a) and Corollary G, add the term $e_X$ of Theorem T4, and keep the hypothesis of B.3 on the device's table.

*Proof.* The core calls no proof or fold key. So the proof of Theorem T2 applies, and leaves an attacker of time $`T^{*}`$ that outputs brk or wins $`G_{-1}`$. The reductions are straight-line programs, and their work is part of this attacker's time, in the main run and in every rerun below. A win of $`G_{-1}`$ shows the event, the chain with its value stamps, and for each $b$-item a tree of nodes. Let Forge be the event that a signature in these nodes verifies under an honest key on a message that is not in the log. It and brk are events of this one run, and we bound them as in Theorem T3. So is the event $E_X$ of B.11, which costs $e_X$. Only Theorems B and M(a) and Corollary G read transparent inputs, and for the other results we take $E_X$ to be empty.

Let $E$ be the event that the attacker wins $`G_{-1}`$ with none of the three. The run decides it, so the last heuristic step applies to it. From here $`\mathrm{KH}_{\mathrm{rk}}`$ is an oracle. Exclude the failure of Lemma EQ and the four events in the proof of Theorem SO, with the devices' calls of $h$ counted as clear. Let $E'$ be what remains. We need no forgery any more, so a finder holds all the seeds and runs the devices and the oracles itself.

On $E'$, take any witnesses for the used proofs, and suppose that there is no wide collision. Then Lemma SW holds, with the devices' openings among the openings. By Lemma Q(b), the counted masks are disjoint and cover the cells of each item. Let cell $i$ lie in the counted mask $K$. The step that counts $K$ opens $`\mathrm{rk}_i`$ to a pair $(z',\pi')$ that passes Au's test on the validator's $(\mathrm{rk},y)$. The witness of cell $i$ meets P's constraints on $y$, so by Lemma EQ its two policies are those of $z'$. This replaces the one step of B.3 in which $d_i$ and $b$ open $`\mathrm{rk}_i`$ alike. The proofs of B.3 use the value facts otherwise only through Lemmas N and L and clause O. For a fee bump, the device's gates and the token's both hash to $\mathrm{fg}$, which the sighash covers, so they are equal as in Lemma SW. Hence the proof of Theorem T3 goes through. Theorem M(a) follows from Theorem A, since leaves, nullifiers, pool and fee still depend only on signed fields and on $j$. For M(e), two witnesses open one $\mathrm{cm}$ alike, as in the step on distinct leaves. This rules out the event, against $E$.

So on $E'$ any witnesses give a wide collision, and at most two of them hold its calls. The variant's Theorem 4 asks only that $E'$ be an event of the main run, and not that a finder can test it. A finder must still tell which proofs are used. So in their definition, in the proof of Theorem SO, we read $E$ for Win: a run outside $E$, or with one of the first three events there, has none. A finder that holds the seeds can test $E$, and the test counts in $T_v$. The theorem then applies as in that proof, at time $`T^{*}`$. ∎

This follows Theorem 9 of [the variant](end-to-end-theorem.md), on hidden signatures, with extraction from Au in place of an encrypted signature. At $L=40$ and under K0, [we estimate](../../code/systems/sealed-cell-design/supply_option.py) 113.1, 120.9 and 122.7 bits for the 112-, 120- and 124-bit sets, against 124.4 for the base design (B.5), all where the bound reaches 1/2.

Theorem T4 of B.11 carries over, with this bound for $`\mathrm{Adv}_A`$, since the rest of its proof reads only headers and approvals. Theorems T, R(b) and R(c) of B.3 are open for the option (K.6), and Theorem AO does not cover parts (b) to (d) of Theorem M.

#### Why it is a choice at genesis

One might hope to run both kinds of value proof side by side, or to switch later. But a pool is only as sound as the weakest evidence that it has ever accepted.

**Proposition W (the weakest evidence decides).** Let some branch admit cells into the same note tree on other evidence. In the game of Theorem SO, take a chain whose pool equals the value of the leaves that are not spent, and let the attacker get a transaction accepted there, on that evidence, whose outputs it can open, as notes of K.3 within the ranges of clause S1, to $\Delta>0$ more than the balance allows. Let it hold openings of all the leaves that it makes. Then, barring a wide or a narrow collision, it shows S′ on every extension of the chain by cells that have witnesses. It can also spend those outputs under P, with a true witness.

*Proof.* Rule C5 moves the pool by public amounts, so after that transaction the leaves that are not spent are worth $\Delta$ more than the pool. Cells with witnesses keep this difference, by the step on links in Lemma SW. The attacker plays everyone, and opens these leaves. The outputs are leaves of the tree like any other, so clauses S1 and S2 hold for them. ∎

So a bound on supply integrity must also bound forgery of the other evidence, and needs whatever that rests on. Nor can the base design's 32-byte formats be kept. With them, the bound in Section 7 of [the companion page](ledger-theorem-no-oracle.md) guarantees only 63 bits of supply integrity.

#### A sketch of privacy

The argument would follow Appendix C. Au is simulated as there. P is simulated by programming $G$, with no trapdoor, and we assume that the row proof's zero knowledge (Theorem D2 of [cross-prover batching](../recursion/cross-prover-batching.md)) holds for the new layout. Lemma CH of C.2 hides the contents of $\mathrm{rk}$, and then $h$, as a PRF under $\alpha$, makes $y$ look uniform. The values $\mathrm{cm}$, $\mathrm{pk}$, $\mathrm{ow}$ and $\mathrm{nfw}$ and the other ports also rely on $h$ as a PRF, with keys placed behind known input slots, as in Appendix C of [the variant's page](end-to-end-theorem.md). The seals K0 and L are functions of their inputs, open only mined bodies, and drop nothing.

Even so, privacy is weaker than in the base design.

- The bridge binds the policies statistically, so it cannot hide them statistically. Accounts are unlinkable only as long as $h$ is a PRF.
- A stub identifies the copy of a proof that was mined, and keeps a trace of its prover's randomness on chain, for every cell and forever. The base design has this only for its few bare proofs, which range seals replace.
- The online bound of C.9 has a term for spend authority, which becomes the weaker bound of Theorem AO.
- At 24 rounds, $h$ and the KEM's own hashes share one permutation, which circuits now compute, while M0 of C.2 takes those hashes as oracles.

### K.5 Cost

[A prototype](../../code/systems/sealed-cell-design/supply-option/) has P, with its ports, ties and half of the bridge, and both seals. It [refuses 29 false witnesses](../../code/systems/sealed-cell-design/supply-option/values.out), each at a named check, [proves Au and P](../../code/systems/sealed-cell-design/supply-option/bridge.out) on the same $\mathrm{rk}$ and $y$, and [refuses faults planted](../../code/systems/sealed-cell-design/supply-option/faults.out) in seals, records and bodies. The first of these outputs also has the sizes of P. It runs on generated transactions, outside the ledger prototype. Its keys and salts are random, and Au keeps the base design's matrix for $\mathrm{Com}$. [Times](../../code/systems/sealed-cell-design/supply-option/times.out) are for one core. For the option's provers they are means, because grinding varies.

| One cell | Base design | 112-bit set | 124-bit set | 112-bit set, 24 rounds |
| --- | --- | --- | --- | --- |
| On-chain bytes, before seals | 2,279 with L34 | 427 more | 452 more | 427 more |
| Size of P | 43 kB | 49 kB | 53 kB | 65 kB |
| Proofs uploaded | 114 kB | 122 kB | 126 kB | 138 kB |
| Proving P | 35 ms | 99 ms | 183 ms | 170 ms |
| A relay's check of P | 0.4 ms | 0.5 ms | 0.5 ms | 0.8 ms |

The 427 bytes are 64 for the wider commitments, 32 for the field $\mathrm{out}$, 120 for $y$ and 211 for the stub. Each further cell saves its link, and so adds 395. A fee bump adds 32 bytes and a mint 64. A scan reads 64 to 96 more bytes per cell, or 216 at level B of A.6. Provers, joiners and PAYER disclosures also need $\mathrm{tab}$, which takes 33 kB.

The bridge takes Au from 71 kB to 73 kB, and [leaves its proving time](../../code/systems/sealed-cell-design/wallet-proofs/times.out) as it is. The slower P can still be made while the user is approving, unless it has to wait for its anchor block, as in a post-dated payment. For 32 cells, proving takes 3–6 s.

The value seal is quick to make in large batches. The next table is for the 112-bit set on twelve rounds, unless it says otherwise. Proving includes the check of the bodies, and checking a seal includes deriving every stub's challenges and the bridge's values.

| Seal | Cells | Size | Proving, per cell | Checking the seal |
| --- | --- | --- | --- | --- |
| K0 | 64 | 62 kB | 5.5 ms | 0.03 s |
| K0 | 256 | 71 kB | 3.0 ms | 0.06 s |
| K0 | 1,024 | 88 kB | 2.1 ms | 0.21 s |
| K0 | 2,048 | 94 kB | 1.9 ms | 0.40 s |
| K0 | 4,096 | 99 kB | 1.8 ms | 0.78 s |
| K0, 124-bit set | 1,024 | 97 kB | 2.4 ms | 0.21 s |
| K0, 24 rounds | 1,024 | 114 kB | 3.6 ms | 0.24 s |
| L | 1,024 | 615 kB | 1.5 ms | 0.20 s |

From these figures [we compute](../../code/systems/sealed-cell-design/supply-option/costs.out) the cost of a whole block, for the 112-bit set under K0. At one payment per second a block has 75 cells, and its value seal takes 65 kB. With its share of that, a payment grows by 1,289 bytes. That adds 42% to its bytes in the base design with L34, where we also count its share of the seal. At 100 per second the seal is shared more widely, and a payment grows by 453 bytes, or 20%.

But the evidence no longer has a fixed size. Where the base design has one 60 kB seal, a block has 141 kB of seals and stubs at one payment per second. At 100 per second it has 1.84 MB, with seals of 4,096 cells, and 1.6 MB of that is stubs. The whole comes to 0.77 TB per year, to be kept forever. Checking such a block's value seals takes 1.6 s. The 124-bit set, with seals of 1,024 cells, needs 2.6 MB per block.

Nor can sealing reuse earlier work. After a conflict, a new tip or a new block template, every block prover seals again from the bodies. At 100 payments per second that means holding 368 MB of bodies, and spending 15 core-seconds, with 8 GB of memory for each seal in progress. The tower can instead pick again from proofs that it has already merged, in 1.3 s (G.5).

### K.6 Limits and related work

K.3 changes the values, the proofs and rule C3. It is not a complete set of consensus rules, the Lean of B.9 does not model it, and it leaves these points open.

- **Large transactions need a block prover.** Kind B covers two cells per block, so a transaction with $c\ge 3$ must be sealed by someone who holds all its bodies. Theorems R(b) and R(c) of B.3 would have to assume one. R(b) also needs $y$ to be right, and the other parties of a joint transaction to use the agreed border links.
- **Shadow cells** have only the outline in K.3, so Theorem T has no counterpart.
- **Stamps and the tower.** The bytes that name two stamps, the caps on evidence and the relay rule for two seals over different sets are not fixed, and without the caps the worst case has no price. The registry of the authority lane is open too. It needs a first level for Au alone, and fixes the $L$ of Theorem AO.
- **P's randomness** must come from fresh bytes and the caller's hedge, as in A.1 and A.7, and needs a rule of its own.
- **Further leaks.** Mined stubs show which cells were proved again, and so can show the border between two masks of cells or two delegates. Someone who gives each peer a different copy of a proof learns which supplier serves which miner, and a delegate can leave a weak mark in a stub. Each cell's prover learns $i$, $c$ and the amount $\mathrm{out}$, and whoever gets $\alpha$ or $\pi$ learns both policies.

The bridge takes 152 bytes per cell, counting $\mathrm{rk}$, and one more heuristic step. One hash on both sides would avoid it, at a price. If $\mathrm{rk}$ were a 64-byte call of $h$, the tie would need only collision resistance, but each step of Au would evaluate Keccak 32 times. If P computed BLAKE3, then $\mathrm{rk}$ would be either a 32-byte digest under rewinding or an oracle in P's circuit.

Showing that two proof systems hold the same secret is a well-studied problem. [Chase, Ganesh and Mohassel](https://eprint.iacr.org/2016/583) and [Frigo and shelat](https://eprint.iacr.org/2024/2010) solve it with a one-time MAC. The MAC $ax+b$ in Section 3.4 of Frigo and shelat has the form of our $y$. Both of their proofs commit to the secret and to the prover's share of the key before the verifier's share is drawn. Our P commits after $\omega$ is drawn, which is why its pad comes from a short seed and $y$ is longer than all of P's choices together. [Agrawal, Ganesh and Mohassel](https://eprint.iacr.org/2018/557) compose Sigma protocols with SNARKs non-interactively. [Campanelli, Fiore and Querol](https://eprint.iacr.org/2019/142) use a shared commitment, and [Alghazwi, Bontekoe, Visscher and Turkmen](https://eprint.iacr.org/2024/1209) extend that to secrets spread over several provers. [Fiore et al.](https://eprint.iacr.org/2016/985), in their Section 5.2, tie data to its digest by a universal hash whose key comes from a random oracle, as our $\omega$ does. The variant's two-round key proof also uses a masked linear form.
