# The hash-node design: Tachyon's architecture on hash-based recursion

In [Tachyon](../../01-tachyon.md), a proof has a long life after it is made. Strangers can merge it with others, take the result apart again, and move it to a newer state of the chain. How much of this survives if the proofs are built from a hash function alone? Here we try it with BLAKE3, and most of it does. By default the only lattice part is a KEM, which delivers notes to their payees.

One idea carries the design. Every statement is a *fact*, a leaf in a Merkle tree, and a proof says that all the facts under a root are true. To merge two proofs is to join their trees, and to take one apart is to keep some of the leaves. Each wallet proof verifies one hidden *child* proof and borrows facts from it. Whatever is irregular about a payment, such as old notes or extra signers, goes into the child, so that all wallet proofs have one shape.

[Our prototype](../../code/systems/hash-node-design/prototype/) proves a payment from recent notes in roughly 0.2 s on a single core. The resulting proof is 71 kB and mergeable, while a block's proof is 60 kB. [Tachyon's proofs](../../conventions.md#tachyons-sizes) are considerably smaller: 6.2 kB from a wallet, and 17.7 kB for up to about 1,800 merged payments.

Given the witnesses of the accepted proofs, we prove on paper that no value is created and no note is spent without its owner's signature, unless someone has found a hash collision or preimage. That witnesses can be extracted through the recursion is an assumption, as is usual. We also prove, under conditions on the proof system, that a wallet proof made with true randomness hides its child statistically, whatever the hash. Privacy of the whole system is a sketch, for wallets that hold at most 64 notes.

Besides size, the main losses are these. Our bound on the depth of recursion stops strangers from *rerandomizing* a proof into one that cannot be linked to it, and limits which merges, unmerges and moves can be passed on before they reach a block. Some proving always follows the signature. Validators must sort the published values every few days, where Tachyon leaves that kind of work to services. And wallets must scan the chain to find their payments.

Appendix A is the specification, Appendix B has the theorems and the parts of the prototype, and Appendices C to E have measurements, open problems and the reasons for design choices. [The code](../../code/systems/hash-node-design/) has the prototype and the scripts behind the figures.

## How it works

### A payment is five facts

Suppose that Alice spends notes worth 5 and 4, pays 6 to a shop, and sets 3 aside for change and the fee. Two inputs, a payee and change make our *reference payment*. The body of the transaction lists four *descriptors*, which are 32-byte commitments: one to each spend, one to the output, and one to the *fee slot* that holds the 3. Each spend or output is an *action*, and publishes two *tachygrams*. These are two nullifiers for a spend, and a note commitment and a pad for an output, and all of them look alike.

The payment is valid if five statements are true.

- Three *action facts* each say that a descriptor is a valid spend or output with this pair of tachygrams.
- The *fee fact* says that the fee is within the cap that Alice signed, and that the change note holds the rest of the 3.
- The *bundle fact* says that every descriptor is signed for and that the values balance: $5+4=6+3$. A real payment also pays a small fixed fee, which is a public term in this sum. The fee slot pays only the adjustable part.

Each fact is named by a hash of its public arguments, so a validator can compute all five from the body. A block carries a *stamp*, a proof for the root of the tree over its payments' facts. The validator hashes its way to that root and checks the proof. No value commitments, randomized keys or signatures appear in the shielded part of a transaction.

The signature is checked inside the proof. It comes from Alice's *device*, which holds the seed and signs on the user's *approval*, while an untrusted computer, the *host*, does the rest of the proving. By default the device uses [the preimage-proof signature](../signing/one-call-device-signatures.md), a 16 kB proof that it knows a BLAKE3 preimage. One approved payment can be proved several times, with different expiry heights or fees, and we call each such instance a *version*.

### Merging, cutting and lifting

Each fact is true by itself, so any collection of true facts is true as well. That makes the operations on proofs simple.

To *merge*, a recursive step verifies several proofs and hashes their roots into one. We measure circuits in *hash calls*, each of which is one BLAKE3 compression, and a merge costs about 1,630 for each wallet proof. Our widest step takes 64 proofs at once.

To drop a payment from an aggregate, anyone can replace it by its digest. This *cut* needs no proof, but it shows, so we allow it only off chain. A hidden unmerge takes a new proof, with a hidden Merkle path to each payment that stays.

A spend is proved against an *anchor*, a digest of the chain's state, and its fact stays true at every later anchor. Each anchor commits to the 256 before it. So to *lift* a proof to a newer anchor takes only a Merkle path from the old one, about 10 hash calls within a merge.

The shape of the tree would still show who merged what. So the last merge sorts the payments by transaction id, for 21 hash calls each (Section BA.1). A zero-knowledge step, the *top*, then hides the proofs beneath it, and a last public step, the *seal*, shrinks the result into the block proof.

### Old notes

In Tachyon a note has a different nullifier in each *epoch*, here 4,096 blocks of 75 s, or 3.6 days, so that validators can forget old nullifiers ([Chapter 5](../../05-sets.md)). A spend publishes the nullifiers for its own epoch and the next, and validators compare them with recent ones. For the earlier epochs of the note's life, the wallet must prove that its nullifier was not published.

So when an epoch has closed, validators sort its values into an *epoch tree*, whose leaves are the gaps between neighbors. If the values were 3, 8 and 20, then $(8,20)$ is a leaf, and a path to it shows that 11 is absent. We call one such check a *read*. It costs 34 hash calls on a chain sized for 100 transactions per second, and 42 on one sized for 50,000. A note that is a year old needs about a hundred reads.

### One hidden child

A proof that contained those reads would show the note's age by its size. The same goes for a second signer, or for a second payer. So these become facts too, of private kinds that never reach the chain: that a note is unspent through some epoch, that a key signed, or that one payer's share sums to a masked value. The wallet proves them in advance, in as many steps as it needs. Its last step verifies one child, *imports* facts from the child's tree by hidden paths, derives the public facts from them, and exports a new tree. That step is zero-knowledge, and its proof is what the wallet *releases*, or hands to strangers.

![A hidden child and a fresh witness go into a wallet proof. An aggregator merges, lifts and sorts such proofs, a hiding step and a seal make the block proof, and validators check it and sort each epoch's values.](figures/hash-node-design-1.svg)

Say that Alice's two notes are a year old. The wallet *syncs* in the background, keeping proofs of their history, and before the approval two more proofs turn these into one "unspent" fact per note. After the approval it makes one proof of about 2,350 hash calls. Of these, 1,750 go to the child and 330 to the device's signature, and the rest to the notes, descriptors and fee. Bob, who spends notes of the current epoch, has no use for a child. Bob's wallet verifies an empty proof, called NULL, in its place. Both releases come from the same circuit, and their bytes hide which kind of child lay inside. Alice's does take longer to make, and we return to that below.

Payers who share a transaction, or *co-payers*, use private facts to hide their shares from each other, apart from what the total and the success of each stage reveal (Theorem J2, for classical attackers). Among that theorem's hypotheses, the users compare a digest of their session, and no co-payer delegates its proving to another or shares its account's keys with one. Each pair agrees on a random pad, which one adds to its share and the other subtracts, and both commit to it. The step that joins the shares reads these commitments as a $16\times16$ matrix that is symmetric by its wiring, so the pads cancel unless someone has found a collision or a preimage of zero (Lemma Pad).

The child accounts for three quarters of the circuit. Yet of the ways we know, it is the cheapest that hides a note's age with no trusted party, registration or leak, and lets a wallet *heal* within weeks. Healing here means that after a version is broadcast and never mined, a later spend of the same notes carries unrelated nullifiers. In Section E.2 we show, in a model of lookups, that a short proof that heals and has one shape for all ages needs a checkpoint of some kind, though not that it must be a child, and we work out what the alternatives cost.

### Hiding the accumulator

Zero knowledge alone would not hide the child. Verifying a proof ends with evaluating the circuit's constraint matrices at a random point, and a recursive step puts this off. It takes the values on trust, and a sumcheck, the *fold*, combines them with the claims that the child had put off. The result is a single claim, the *accumulator*, which travels with the proof and is checked outside the circuit. Its evaluation point consists of the fold's challenges, so anyone who holds the child could recompute the point and recognize it.

To stop this, the prover commits to random pads before the fold's first challenge, then adds one pad to each coordinate of the point. The overhead is 23 hash calls. It follows from Lemma F″ that, regardless of the hash, the point is then uniform to within a Kullback–Leibler divergence of $2^{-256}$, and that the fold remains sound when its hashes are random oracles. The commitment cannot be dropped: a prover free to pick a pad late would be picking the challenge. Section B.5 walks through how such a prover gets a false claim accepted, and [a test](../../code/shared/cell-prototype/step/tests/step.rs) does the same with the checks on the commitment deleted.

### Ranks

If a proof may verify another of its own kind, nothing says that the chain of children ever ends. So each proof carries a public *rank* from 0 to 255, and its children must rank strictly lower. The rank also enters the keys of its Fiat–Shamir hash. Given correct circuits, the depth is then at most 255. Given also distinct keys and the rules of Section A.1 that keep the uses of the hash apart, no circuit computes the hash that makes its own challenges (Theorem R).

A rank could betray how much work lies beneath it. So a proof that leaves its maker has a rank that is fixed by its public part: its type, and a payment's fee or an aggregate's size. Section B.4 shows that the ranks leave room for each workflow, within the sizes that Theorem R(c) lists.

The price is that a released proof cannot be the child of another with the same public part, which would have the same rank. That is how a stranger would rerandomize it. Ranks also restrict merging. An aggregate of $n\le 2{,}048$ payments, counting cuts, has the *grade* $\lfloor\log_2 n\rfloor$, which fixes its rank. A merge can be relayed only if it reaches a higher grade than its children. Any other merge, and a lift or hidden unmerge by itself, must go straight into a block.

We call these rules the *ranked profile*. The *cyclic profile* allows equal ranks. It restores free merging, and a stranger rerandomizes a wallet proof in 0.20 s. But that extraction ever ends is then an assumption, and we have no numerical bound.

## What it keeps of Tachyon

We read the design against [our list of Tachyon's goals](../../goals.md).

**Signing and proving in either order** holds in part. Action and fee facts do not depend on the signature, and the bundle fact does not depend on the anchor, expiry or fee. So different parties can prove them, in either order, and a stranger can join the results. But a proof always follows the approval, where Tachyon needs only signatures. A slow approval can also expire: for a single owner, [the probability](../../code/systems/hash-node-design/windows.out) is 25% if 20 minutes pass between laying out the payment and choosing its anchor.

**Fees and expiry can change without a new signature.** By default a wallet renews a payment once, for 64 more blocks. For this it needs the signatures that it kept, or in a joint payment the help of every co-payer. It can raise the fee by two steps, except in a version's last 32 blocks.

**Thresholds and co-payers do not show in a proof's bytes.** A shared account can have up to 15 keys, and a transaction up to 16 payers, or 15 if they make a payment in common.

**Merge history is hidden within a stamp.** A block may carry several stamps, and then shows how its payments are split among them.

**A dropped version heals** after two epochs, as far as the chain shows.

**The device keeps only its seed,** and no counter. Given one-wayness of keyed BLAKE3, Theorem A of [the signature's analysis](../signing/preimage-proof-signature.md) covers $2^{64}$ signatures per key, made without faults. The last proposition of Section B.5 carries this over to our keys and our use of BLAKE3, in an oracle model, for two ways of deriving the signer's randomness, if each session on the device acts as one call and the chain does not admit ML-DSA-87.

**The host's files are only a cache,** as far as funds go. The seed recovers them, as long as somebody archives the chain, which no rule pays for. A shared account also needs a backup of its description, which lists its members and holds a secret from each (Section A.9.1). Retries do need a log, without which a user can pay twice (Section A.9.4), and renewals need a session file. Losing state can also cost privacy: in the mempool, toward a service that helps with sync, or when the host holds more than 64 notes.

**Discovery without scanning** is lost, and so are short addresses. Tachyon finds payments by private retrieval on tags. Here each payment carries a KEM ciphertext, which every wallet tries to decrypt. The default is [our diversified KEM](../delivery/lwe-diversified-addresses.md), with the Gaussian parameter set L34. Standard ML-KEM-1024 can take its place, in a wrapper that brings its ciphertext to 1,616 bytes, 128 more than ours. A wallet's addresses then fall into eight groups, linkable within each.

## What it costs

Two of the [other designs](../../11-designs.md) are useful for comparison. The [lattice-node design](lattice-node-design.md) proves the same facts using Module-SIS folding, and comparing with it isolates what the choice of proof system costs. The [cell design](cell-design.md) runs our prover but assembles each transaction from identical two-action cells, with static nullifiers and no child. It measures what the flexibility costs us. Our timings are of prototypes of the three on one core of a Xeon 8375C, and the two hash-based provers use the same tuned kernels, without which the cell design's wallet takes 0.11 s. [A script](../../code/systems/hash-node-design/compare.py) collects their outputs for comparison (Appendix C). Repeated runs differ by up to about an eighth, and none of the times counts the delays that privacy calls for.

![Six bar charts compare the three designs. In the order hash-node, lattice-node, cell, wallet proving takes 194, 204 and 74 ms for new notes and 590, 232 and 74 ms for old ones, and aggregation takes 16, 82 and 10 ms per payment in a block of 512.](figures/hash-node-design-2.svg)

Against lattices, hashes tie on a payment from new notes and give proofs a quarter of the size. They aggregate a block of 512 payments about 5 times faster, where the lattice-node figure is computed from the times of its steps. But each extra step here is a whole proof, of about 0.2 s or more. Old notes, thresholds, joins, lifts, unmerges and blocks of one payment are about 1.5 to 4.7 times slower. The last steps of a block have a large fixed cost, so our cost per payment falls as blocks grow, from 34 ms at 64 payments to 15 ms at 1,536, while the lattice-node cost barely changes.

The cell design is cheaper in every chart. Our wallet takes 2.6 times as long, or 8.0 times for old notes, and our wallet proof takes 3.0 times as long to check, though our block proof for 1,536 payments checks in half the time. Aggregation takes 1.5 times as long in bulk, and about 4 times for a block of one payment. That is the price of either order, lifts, healing, large hidden thresholds, and pruning that needs nobody to hold an index of old nullifiers.

| On one core | Hash-node | Lattice-node | Cell |
| --- | --- | --- | --- |
| Proving after the approval | 0.19 s | 0.16 s | 0.07 s |
| A 2-of-3 payment | 0.39 s | 0.26 s | One proof |
| A change of fee | 0.19 s | 0.20 s | A new proof |
| A stranger joins proof and signature | 0.60 s | 0.23 s | Not possible |
| Two co-payers: the one who sends; the one who joins | 0.38 s; 1.2 s | 0.43 s; 0.76 s | One proof each, in turn |
| Merging and lifting two small aggregates | 0.50 s | 0.27 s | No lift |
| A hidden unmerge, or a lift alone | 0.9–1.0 s from 512 payments, into a block only | 0.20–0.21 s | A visible cut is free |
| Block proof | 60 kB | 84 kB | 60 kB |
| Checking a block of 1,536 payments | 18 ms | 79 ms, plus recording its values | 36 ms |
| Body, with ciphertext and memo | 2,453 bytes | 2,454 bytes | 2,250 bytes, computed |

The bulk of a body goes to the KEM ciphertext (1,488 bytes) and the memo (528). [We count](../../conventions.md#tachyons-sizes) Tachyon's body at 0.7 to 0.9 kB with neither of them. With memos of the same length, [ours is](../../code/systems/hash-node-design/loads.out) 1.7 to 2.0 times as large.

The workloads of the three are not quite equal. The cell design's proof includes two signature checks, and ours includes one. At payment time our wallet performs up to 13 epochs of reads, a cost the lattice-node wallet has already met during syncing. Our device must prove too. It does so twice and compares the results to defend against faults. [The two runs use](../../code/signing/one-call-device-signatures/device/cycles.out) 70 million cycles on an emulated Cortex-M4. The lattice-node device signs on ML-DSA's lattice with a Poseidon challenge. Two runs of its full approval are estimated to cost it 53 to 90 million, not counting a self-test and the KEM. See Appendix C for the other differences.

### With a standard signature

A chain can choose at genesis to admit ML-DSA-87, which relieves the device of proving. Verifying the signature becomes an additional private fact, and the proof therefore does not reveal the scheme, though an address reveals it to payers. A payment from new notes then needs three proofs and 0.61 s, or 1.2 s for 2-of-3. If keys share one matrix seed, these fall to 0.56 s and 1.1 s. With such keys the figures are 0.44 s and 0.62 s in the lattice-node design.

Everyone pays for the option, whether they use it or not. Checking one proof takes 1.6 times as long with standard keys and 2.0 times with a shared seed, checking and merging together take 1.3 and 1.5 times as long, the waits for privacy grow, and the ranks must run to 281. The new circuits also evaluate Keccak. Our privacy theorem treats cSHAKE256 as an oracle that no circuit evaluates, so it then covers no user at all.

### Keeping a wallet in sync

The figures in this section and the next are for 100 transactions per second. One script computes [the sizes](../../code/systems/hash-node-design/loads.out), and another prices [the steps of sync](../../code/systems/hash-node-design/sync_costs.out) at the prototype's times.

A wallet needs a path in every epoch tree for each of its notes, and asking for one would reveal a nullifier. In the default mode, called W, it asks for none. It knows its future nullifiers, so as blocks stream by it keeps the values nearest to each. When the epoch has closed, it downloads one level of the tree, the same 1.9 MB for everyone, and rebuilds its own paths. It must also buffer the open epoch, 3.9 GB, because a note that arrives in mid-epoch needs values that have already gone by.

Proving a year's reads takes 3.2 to 4.9 s for up to eight notes. Keeping up to four of them ready to spend in every epoch raises this to 49 s. The lattice-node design takes 3.7 s per note if it catches up once, and 12 s if it stays online. To hide how many notes it has, our wallet pads its work to 64 notes, and then spends 51 s per year on proofs and paths, and 68 s on filtering the stream for its 128 targets.

In the other mode, called C, the wallet asks a *sync service* for its paths. The service then learns how many notes the wallet asks about, decoys included, and for which epochs. It can recognize a repeated session, and after a dropped version it can link a session to a transaction (Section A.8).

Both modes come on top of the scan, which reads 21.2 GB per day. With L34, [we compute](../../code/systems/hash-node-design/scan_and_spam.out) that its trial decryptions take 7 core-minutes per day for each account, far more than the sync. A wallet that is restored, or that loses its paths, must read 5.7 to 7.7 TB for each year since its birthday, which is genesis unless the user wrote down a later one. An upgrade of the trees forces the same.

### Running the network

Validators sort for 11 s per epoch and keep up to 12.4 GB. In the lattice-node design they keep 7.9 GB, or about as much as ours if they too do the sorting. Sync services and upgrades need every epoch's full list of values, 0.4 TB per year, which no rule pays anyone to keep. Aggregates save proving but not traffic, since every payment is also relayed with its own proof. So relays take in 7.4 MB per second and keep about 10 GB of proofs on average.

A stamp has no cuts, so each new block invalidates the proof that a miner had prepared. For a block of 7,500 payments, we compute that making it again takes 3.9 core-seconds. The lattice-node prototype takes 0.53 s for each of the five stamps that such a block needs, and the cell design needs no new proof. Each second of this delay forces about 1.3% of blocks to go without shielded payments, and the miner of the last block has a head start. Miners also have a reason to split a block, since a second stamp for a few late payments takes only 0.7 s.

The epoch-tree depth in our specification limits the load to 209 transactions per second. Figures for 50,000 are extrapolated with deeper trees, and the other limits on that rate are discussed in Appendix D.

## What we can prove

The theorems in Appendix B are proved on paper, or sketched where we say so. Some of the results they build on are proved in Lean, and we point out three of these at the place where each comes in.

### Given witnesses

Suppose first that each accepted proof comes with its witness, and so does each child beneath it. Then no value is created, no note is spent twice and no payment is mined after its signed deadline, unless a hash collision or a preimage of a fixed constant turns up among the values hashed (Sections B.2 and B.3). For these three properties the hash is keyed BLAKE3. *Spend authority*, that only approved spends pass, also needs an unforgeable signature and collision resistance of BLAKE2b.

These arguments exhibit the collision, preimage or forgery directly, so they apply to classical and quantum attackers alike. The generic cost of a collision is $2^{128}$ classical queries or about $2^{85}$ quantum ones.

Theorem B then bounds what one approval can cost by what the device's screen showed. It also relies on cSHAKE256, a KEM that rarely fails, honest firmware and a user who checks the screen. None of our theorems reaches across a network upgrade, or shows that an attestation or a disclosure is sound (Section B.8).

### Through the recursion

We assume that [keyed BLAKE3 acts as a random oracle](hash-modes.md). But a circuit that verifies a proof must compute that hash, which takes us out of the random-oracle model. [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) show that the model has no succinct arguments for computations that query the oracle, and [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) attack a protocol through a circuit that computes its own challenge hash.

So we rely on the *random-oracle heuristic*, that an oracle can be replaced by a hash that a circuit computes. Ranks let us apply it one key at a time: treat the highest rank's hash as an oracle, extract the children, and repeat. That makes 256 heuristic steps, where the cell design has 13. Since even a wallet proof has a child, a relay that checks one already depends on the heuristic. The device's signature adds one more step, and assumes that keyed BLAKE3 is one-way in its key.

Theorem T grants those steps, and shows, for a chain that does not admit ML-DSA-87, that their losses add up rather than multiply. It treats the fold's hashes as oracles too, and it makes three assumptions about the proof system: that every party runs the same byte-level verifier (BV), that the circuits are correct (FC), and that each round has soundness error at most $2^{-132}$ (RBR). One more heuristic step (IM) leads to an ideal model, in which [we can compute the bound](../../code/systems/hash-node-design/bounds.py) (Section B.5). On this page, *bits* are $\log_2$ of the attacker's work at which a bound reaches 1. The table counts payments of the reference size.

| Bits of the bound on creating value | Counting queries | Counting input length |
| --- | --- | --- |
| $2^{40}$ payments, classical | 120 | 123 |
| $2^{40}$ payments, quantum | 58 | 60 |
| $2^{48}$ payments, quantum | 44 | 51.5 |

The last column charges the attacker for each 64 bytes of certain long hash inputs, which needs the heuristic to cover inputs that share a prefix. At 50,000 transactions per second, $2^{40}$ payments take 255 days. At that volume the 256 ranks cost little: counting queries, the cell design has 122 classical and 62.8 quantum bits. But at $2^{48}$ payments it still has 62 quantum bits, against our 44.

Our bound is also less good at small probabilities. With $2^{40}$ payments it reaches $2^{-20}$ at $2^{104}$ classical or $2^{20}$ quantum queries, against $2^{108}$ and $2^{43}$ for the cell design. The classical bound never falls below about $2^{-39}$, nor the quantum bound below about $2^{-35}$. If $2^{30}$ wallets scan every payment and that counts as honest work, the quantum figures at $2^{40}$ payments become 57 and 60 bits (Section B.5). To reach 128 bits against quantum attackers, the same calculation needs a round error of $2^{-270}$ and digests of 400 to 408 bits, which is more than our wide shapes and BLAKE3 give (Section B.7).

The [round errors are computed](../../code/systems/hash-node-design/shapes/) from a theorem in [the standard-parts design](standard-parts-design.md), itself built on the correlated-agreement bound of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056). For one round we depend on another result of ours. Every proof's last level uses a *pin*: the prover answers early, and that answer selects one candidate from a list. The pin is analyzed in Theorem 1 of [the seeded polynomial pin](../short-proofs/seeded-polynomial-pin.md), which has a Lean proof for monomial bases (`SeededPinCounts.pin_sharp`). Theorem A of [the pinned last level](../recursion/pinned-folding-level.md) applies it to these proofs, on paper. For the same protocol, the published Johnson bound guarantees less. By our computation, it leaves that level's query round with 79 to 81 bits instead of 132, and the weakest round with 39 to 42 bits for the two similar parameter sets in Section 8 of [our study of polynomial multipliers](../short-proofs/reed-solomon-polynomial-multipliers.md). More queries can take the pin's place. [We compute](../../code/systems/hash-node-design/shapes/search.out) that at 132 bits a wallet proof is then 20% larger and a block proof 18% larger, and a join over two such proofs needs a larger shape.

The zero-knowledge circuits have a *simulation trapdoor*, in the manner of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010): they accept any root from a prover who knows a BLAKE3 preimage of zero. Nobody generates such a secret, since the target is a public constant. The privacy theorem assumes that a preimage exists, and gives it to the simulator. Theorem T assumes that nobody can find one, since whoever did could forge proofs.

### Privacy

A release is within statistical distance $2^{-117}$ of a distribution that depends only on its public part, and $2^{40}$ releases together are within $2^{-97}$ (Theorem P0). This holds for every hash, and against an unbounded observer who holds the child. It follows that an honest block prover's stamp hides how it was merged, if no step refuses a job because of a private depth or rank, which we assume (Theorem H).

For Theorem P0, the prover must be free of faults, and the underlying interactive proof must have two properties: perfect witness indistinguishability (PWI), and uniformity of each committed leaf (U). Section B.6 obtains them from [our study of statistical unlinkability](../zero-knowledge/unlinkable-reproofs.md) and its adaptations to our proofs. Two steps of the argument in that study have [Lean](../../lean/zero-knowledge/statistical-unlinkability/) proofs: the bound for a single leaf (`HashProofs.leaf_hiding_toeplitz`), and how far the compiled prover lies from a distribution that does not depend on the witness (`HashProofs.CompileCore.compilation_theorem`).

Condition (C) is required as well: whenever the checks outside a step's circuit pass, that circuit is satisfied. If (C) did not hold, a malicious child could cause a prover to fail, and the failure would be observable. Assuming BV, Appendix B establishes (C) for circuits compiled gate by gate from the verifier and the applications, if each is a fixed sequence of gates and every gate gets inputs in its domain. Assumption IMP is that the code compiles its circuits in this way.

Finally, the theorem requires 23 to 42 MB of truly random bits for each proof. Our timings rely on seeded randomness instead, which brings an extra assumption: that the generator behind it is pseudorandom. If a wallet proof's 23 MB is read from the operating system and used, a payment slows to 0.27 s. The operating system's generator is itself pseudorandom, so this figure does not account for generating truly random bits.

Theorem P, on the whole system, is a sketch, because its game is not shown to refuse every pair of histories that could be told apart trivially. It covers classical attackers, valid chains and the preimage-proof signature, under wallet rules that differ in a few points from Appendix A (Section BP.8). It treats BLAKE3 as a pseudorandom function, and cSHAKE256, BLAKE2b and the other hashes that no circuit computes as random oracles. It relies on the KEM to hide payees, the contents of notes and links between parties. It assumes that no value of a commitment has probability far above $2^{-256}$. With the $2^{-128}$ that collision resistance alone would give, the bound is $2^{-26}$ at best, and in some cases nearly vacuous. It also assumes that time shows nothing, that no step refuses and that wallets follow its rules, and the prototype meets none of these three. Upgrades, what retries reveal, adaptive corruption and hosts with more than 64 notes lie outside it.

### Time shows what bytes hide

Thresholds, the signature scheme and the number and age of notes all change how long a wallet proves. So our rules pad sync to 64 notes, and have the wallet finish all the work that needs no anchor before it chooses one, so that the anchor's age does not measure that work. Even so, time leaks in at least three ways.

First, an observer who knows when a payment was requested sees the delay, unless every wallet waits as long as the slowest. The slowest is a wallet with old notes and 15 signers. For a payment of the reference size approved in one piece, [our tally](../../code/systems/hash-node-design/waits.py) is 16 proofs, or 3.5 s; covering one approved in three parts requires 9.9 s. The largest transaction, with 240 descriptors approved in 16 parts, needs 60 s. For ML-DSA-87, where each signature requires two dedicated proofs (Section BM.1), the three figures rise to 9 s, 27 s and 160 s.

Second, a host with more than 64 notes shows their number and age by its timing. A merchant will have more, and anyone can push a wallet past the limit with small gifts. That costs about 325 fee units, where the reference payment pays 4, and it costs a miner less.

Third, a shared account's approval lasts longer than a single owner's, so it can be released at moments when a single owner's could not. If $d$ blocks pass between laying out a payment and choosing its anchor, a relay that knows $d$ can recognize shared custody in $d$ cases out of 64 (Appendix D).

## The prototype

[The prototype](../../code/systems/hash-node-design/prototype/) implements the circuits of Section A.5 and the aggregation steps. It also has a test ledger that includes a relay pool, a wallet and a signing device. It mines payments carrying real proofs, and these exercise spends from old and new notes, signing and proving in either order, thresholds, up to eight co-payers, 60 cells, fee changes, renewals, merges with lifts, and ML-DSA-87. Each of its checks is named, which lets a test remove it. For most checks there is an attack that the unmodified code refuses and that succeeds once the checks guarding against it are removed. The attacks on the ledger, relay, wallet and device use a stand-in for the proof system, and those on the wallet's circuits also run on the real prover in small shapes. Appendix C reports random searches over witnesses and over reorganizations, which turned up neither a false fact nor a double spend.

The prototype does not implement the waits that privacy requires, nor sessions, retries or upgrades. Its transparent pool, which holds the public coins, is a placeholder (Section A.12). The code does not run in constant time. It requires AVX-512, and aggregation requires GFNI in addition. Without GFNI a payment takes 0.36 s. Check is implemented a second time, portably, and in [a test](../../code/systems/hash-node-design/prototype/circuits/tests/second_check.rs) the two implementations agree on full-size proofs and on altered ones, for the registry without the ML-DSA circuits. This agreement is evidence for BV, though BV itself is still an assumption.

Two of the tests show why the specification has the rules that it does.

**A signer's key can leak from two of its builds.** Every signature opens a portion of a masked encoding of the key. The masks are derived with a secret key from three inputs: the message, a digest of the firmware and some random bits. If the digest covered just part of the firmware and the random bits came from the host, two different builds could share a digest, and on the same message with the same bits they would use the same masks. Should the builds differ in a way that alters the challenges, their signatures open the encoding at different positions, and the two signatures taken together expose the key. [The test](../../code/shared/cell-prototype/sigrows/src/one_call_tests.rs) extracts the key from two builds whose first nonces differ. Under Section A.6, the digest covers all of the firmware and the device draws its own bits. These two rules are the defenses described on [the signature's page](../signing/one-call-device-signatures.md), and either one is enough to stop the test.

**An edit to the key derivation can hide payments.** An address identifies its derivations with a single byte. A release that changes a derivation without changing that byte leaves old addresses payable, yet the payments can no longer be found from the same seed. For this reason Section A.9.1 freezes the text of every derivation permanently, and before starting, a wallet checks its derivations against a test vector. [An edited wallet](../../code/systems/hash-node-design/prototype/ledger/tests/device.rs) with that check removed fails to find any of its funds.

The biggest open problems lie in the rules surrounding the proofs. The timing rules are not settled, and time leaks in at least the three ways described above. Gifts can fill up a host's disk and hold up its spending. Retries need a log, and are proved to exclude only the attempts that they name, and only within one branch, with no waiver and for hosts that read whole bodies. If a retry spends neither an input of an attempt nor a note that descends from one, the proof covers only chains that keep the block on which the retry was built (Section A.9.4). The rules for other repeats and for cancels have no theorem. The rules for relay are unproved, and we have no bound on traffic or liveness: a miner that does not produce proofs relies on suppliers who are not paid, and a single conflicting payment can leave it with only one of them (Section A.10 and Appendix D).

## Related work

Notes, commitments and nullifiers come from Zerocash, by [Ben-Sasson et al.](https://eprint.iacr.org/2014/349), and from Sapling and Orchard. Pairs of tachygrams, evolving nullifiers and stamps are Tachyon's, and our transaction identifiers and fee units follow Zcash.

[Goyal](https://eprint.iacr.org/2024/737) introduces batch arguments that can be privately mutated after they are made. One mutation keeps a subset of the statements, as our hidden unmerge does. [Garoffolo, Kaidalov and Oliynykov](https://eprint.iacr.org/2024/099) aggregate recursive proofs in a decentralized network, and [Papamanthou et al.](https://eprint.iacr.org/2024/493) use recursion to make updatable batch proofs for Merkle trees. [Nick, Eagen and Linus](https://eprint.iacr.org/2025/068), [Daix-Moreux and Zhang](https://eprint.iacr.org/2026/634), and [O'Grady, Meier and Policharla](https://eprint.iacr.org/2026/1987) take other routes to private payments at scale. Trees of statements, cuts, sorted trees and pairwise masks are standard techniques.

Within these notes, Section 5 of [our study of statistical unlinkability](../zero-knowledge/unlinkable-reproofs.md) pads a fold's challenges in the same way, and the rank is a form of the public clock in its Proposition D.5. The [sealed-cell design](sealed-cell-design.md) has facts that depend on no context, and its Appendix J lists related work on them.

## Appendix A. Specification

This appendix gives the rules for the ledger, the wallet and the device. It takes the proof system, the signatures and the KEM from other pages, and treats the rules of the transparent pool as assumptions. Section A.11 lists everything that is assumed.

A pair of figures "a / b" is for the small and large parameter sets, sized for 100 and 50,000 transactions per second. The tags [E1] to [E10] mark the wallet rules that the privacy theorem assumes, which Section BP.8 lists. Sizes and loads are computed by [a script](../../code/systems/hash-node-design/loads.py).

### A.0 Glossary

| Term | Meaning |
| --- | --- |
| tachygram | A 32-byte value shown on chain: a note commitment $\mathsf{cm}$, a pad or a nullifier $\mathsf{nf}$. Its kind is hidden. |
| descriptor, $a$ | A signed 32-byte commitment to the type, value, account and identifier of one spend, output or fee slot. |
| cell; position | A cell is four descriptors, and a transaction has $c$ cells. Descriptor $i$ of cell $j$ has position $4j+i$. |
| version | A signed body together with its unsigned part: the expiry height $x$, the tachygram pairs, the fee and the change commitment. |
| epoch | A span of $E$ blocks. A version's epoch, which fixes its nullifiers, is read from its expiry: $e=\lfloor x/E\rfloor$. |
| fact | A digest under the key $`K_{\mathsf{st}}`$ that names a statement true by itself. The public kinds are $d$ (action), $f$ (fee) and $b$ (bundle). The private kinds concern a note's history (NOTE, NS), signatures (SIG, OK) and balance (WALK, PART). |
| object | A proof that the root of a tree of facts is true, with its header. A stamp is the object that a block carries. |
| step; application | A step makes one proof. Its application is the relation that it runs on its children's roots. |
| shape | The parameters of a proof, which fix its size and its verifier. A shape is *hiding* (zero-knowledge) or *plain*. |
| hand-off | An object that one party passes to another on the way to a version. |
| anchor, $\mathsf{anc}$; $W$ | A digest of the ledger's state after a block. It holds $W$, a Merkle tree over a ring of the 256 anchors before it. |
| $`\mathsf{Base}_j`$ | The values recorded for epoch $j$. |
| $r_j$; $s_j$; $T_j$ | The append-only tree of $`\mathsf{Base}_j`$; its epoch tree; the *epoch chain*, a hash chain over $s_0,\ldots,s_j$. |
| $X$ | A transaction's items in the transparent pool, which show amounts and addresses. Their rules and their post-quantum signature are assumed (compare rules XL1 to XL5 in Section 7 of [the registry design](registry-specification.md)). |
| host; device | Untrusted wallet software, whose state is a cache; a signer that holds only a seed. |
| $\mathsf{CH}$ | The chain that a wallet has read. |

| Constant | Meaning |
| --- | --- |
| $E=4{,}096$ | Blocks in an epoch |
| $G=128$ | Blocks in the life of a version |
| $\mathsf{fin}=128$ | The depth at which a block is final |
| $\mathsf{cl}(j)=(j+1)E-1$ | The height at which epoch $j$ closes |
| $\mathsf{rd}(j)=\mathsf{cl}(j)+E/2$ | The height from which wallets read its epoch tree |
| $`\mathsf{MAX}<2^{51}`$ | The largest value |
| $`b_{\min}`$ | The fee unit (Section A.9.3) |
| $Z$; $\mathsf{max}=2^{256}-1$ | The zero digest; the greatest digest |

Digests have 32 bytes and words have 64 bits, and $[\ldots]$ is a list of words. The value that a transaction takes out of the pool, apart from its adjustable fee, is $\mathsf{vbal}$. The letter $k$ is a note's nullifier key or, beside an anchor, the open epoch, and $\mathsf{kn}$ is the key that delivers a note. Other short names may be local to their section.

A few names are used before they are defined: $\mathsf{vid}$ (rule K0); $\mathsf{hk}$, $\mathsf{vs}$, $\mathsf{nk}$, $\mathsf{bl}$, $\mathsf{ver}$ and $\mathsf{dv}$ (Section A.9.1); DK, Open, $\mathsf{rcm}$, $\mathsf{ho}$ and $\mathsf{hp}$ (Section A.9.2); and $V$ (Section A.9.3).

### A.1 Hashes, proofs and objects

#### Hashes

Some functions are computed only outside the circuit. $\mathsf{B2}$ is personalized BLAKE2b-256. $\mathsf{H2}$ and $\mathsf{Gh}$ are cSHAKE256 under distinct customization strings. $F(\mathsf{key};\mathsf{tag},x)$ is $\mathsf{H2}$ used as a PRF, with as much output as is needed and with its inputs encoded injectively. Every use has its own tag, except for $\mathsf{bl}$, and the tag names the network $\mathsf{net}$. SIV is deterministic authenticated encryption.

Circuits compute BLAKE3, and only through its public interface, as in [the cell design's standard mode](cell-standard-blake3-mode.md). Each purpose $g$ has a public key $K_g$, the output of `derive_key("pq shielded " || net || g, "")`, and $`\mathsf{KH}_g`$ is BLAKE3's `keyed_hash` under $K_g$. An input of $\ell$ bytes costs $\lceil\ell/64\rceil$ hash calls, plus one parent call for each further chunk of 1,024 bytes. $`\mathsf{XOF}_{\mathsf{key}}(w,j)`$ is the keyed extendable output on the words $w$ and one byte $j$, under a key that is part of the witness.

Three rules keep the uses apart.

- Two kinds of value that may meet at one position share a key, and differ in length or in a fixed word. Elsewhere the position fixes the function.
- Inputs to the hashes of proofs, folds and signatures are a whole number of words, and inputs under a witnessed key never are. So a prover cannot reach those hashes by offering their keys as a witness.
- The chunk counter, length and flags are constants of the circuit. There are two exceptions: the nonce of the preimage-proof signature, which is checked to be below $2^{32}$, and the second XOF block number of a nullifier's mask in Sync, which a proved bit sets to 0 or 2.

#### Commitments

A commitment to a 32-byte message $m$, with a 96-byte mask $s$, costs two hash calls:

```math
\mathsf{Com}_g(m;s)=\mathsf{KH}_g\big((m\oplus\mathsf{Tm}\,s)\Vert s\big),\qquad(\mathsf{Tm}\,s)_q=\sum_i\alpha_{q+i}\,s_i.
```

The sum is over $\mathrm{GF}(2^{64})$, and $\alpha$ is 15 constant words taken from $\mathsf{H2}(\mathsf{tag},\mathsf{net})$. A matrix like $\mathsf{Tm}$, whose entries depend only on $q+i$, is a *Hankel* matrix. The input to the hash determines $m$ and $s$, so the commitment binds unless there is a collision. With a uniform mask it hides statistically, for any fixed hash and almost every $\alpha$, by Lemma C of [the standard mode](cell-standard-blake3-mode.md). A mask serves one message.

A 32-byte secret $x$ is expanded outside the circuit into a 32-byte key $x'$ and a 96-byte mask $s_x$:

```math
\mathsf{Ex}(x)=\mathsf{H2}(\text{tag of its kind},\mathsf{net},\text{hash mode},\lvert s\rvert;\ x)=(x',s_x).
```

Circuits take both parts as witnesses. Devices, provers, peers, verifiers and the procedure Open read the 32-byte values $\mathsf{nk}$, $\mathsf{bl}$ and $\mathsf{rcm}$, and apply $\mathsf{Ex}$ themselves.

#### The registry

The proof system is [the hiding binary-field IOP](../zero-knowledge/hiding-binary-iop.md), with its [pinned](../recursion/pinned-folding-level.md) and [wide](../short-proofs/wide-aggregation-level.md) shapes. Appendix G of [the standard-parts design](standard-parts-design.md) gives the rounds of its verifier. The byte format is left to an implementation, and the theorems use the verifier through Assumption BV (Section B.5).

A *registry*, numbered $\mathsf{gen}$, is a table of circuits. For each circuit id it gives a shape, a band of permitted ranks, the ids that each child slot accepts, and an application. One function $\mathsf{Mx}$ lists all the constraint matrices. The *circuit digest* $\mathsf{reg}$ is $\mathsf{B2}$ of $\mathsf{gen}$, the table, the shapes, $\mathsf{Mx}$ and the flag $\mathsf{cyc}$ that selects the cyclic profile. It is a fixed constant, the target of the simulation trapdoor is $Z$, and a new $\mathsf{reg}$ takes a new $\mathsf{gen}$.

Every shape has round-by-round error at most $2^{-132}$, and every released id except the seal has a hiding shape.

| Shape | Kind | Use |
| --- | --- | --- |
| C | Hiding | Private steps and hand-offs |
| R | Hiding | Versions. In the prototype R is C, and one id, `pay`, serves both. |
| B | Plain, never released | The join `j` over two children of shape C, with Fin fused into it, and the sync steps `flat`, `mg` and `tail` |
| M | Plain, never released | Checking an ML-DSA signature |
| W; D | Plain | Aggregation: the wide steps, and the descent from them |
| A | Hiding | Released aggregates, and a second id, `top`, at rank 254 |
| S | Plain | The seal, a public and deterministic step whose only possible child is `top` |

#### Objects and steps

An object is a tuple $(\mathsf{id},\mathsf{rank},\mathsf{root},\mathsf{acc},\mathsf{proof})$, and the statement of its proof is

```math
\mathsf{St}=\mathsf{KH}_{\mathsf{agg}}([\mathsf{id},\mathsf{rank}],\mathsf{reg},\mathsf{root},\mathsf{acc}).
```

The root is never sent, since the receiver computes it. The accumulator $\mathsf{acc}$ is a point and a value, and claims one evaluation of the multilinear extension of $\mathsf{Mx}$. A step without children has the constant accumulator $(0,\mathsf{Mx}(0))$.

**Check** tests that an object is well formed and that the registry's table admits its id and rank. It then verifies the proof on $\mathsf{St}$, and *decides* the accumulator by making the evaluation outside the circuit. If the registry lists the ML-DSA circuits, an accumulator has a second value. Every role must then decide both, and supply integrity depends on it. Check is deterministic, with no private randomness and no further test of admission.

**A step** does the following in its circuit.

1. For each child, it picks an id by a hidden one-hot vector, among ids that share a shape and an accumulator format. It tests that the child's rank is below its own. It recomputes the child's $\mathsf{St}$ under the same $\mathsf{reg}$ and verifies the child's proof on it, taking the two matrix evaluations as *hints* from the prover.
2. It tests that its own rank lies in its band.
3. It folds all the hints and the children's accumulators into a new accumulator, by a batched sumcheck.
4. It runs its application on the children's roots. The output is its own root.

A child's verifier is never switched off. An unused child slot holds NULL, which is any valid object with the id `null`, rank 0 and root $Z$. Each prover makes its own NULL and never sends it. Wide steps repeat a child instead, and `tail` takes a fixed sync object (Section BS.3).

**A hiding step** has a hiding shape and two additions. The first is the *padded fold*. The prover draws pads $p$, a fresh $4\times8$ Hankel key $T'$, a shift $k'$ and a 64-byte salt $s$, and commits to the pads by

```math
d'=\mathsf{KH}_{\mathsf{fc}}\big((\mathsf{KH}_{\mathsf{fp}}(p)+k'+T's)\Vert s\big).
```

The fold's transcript absorbs $(T',k',d')$ with the claims, before the challenge that batches them. The challenge of round $i$ is then the transcript's value plus $p_i$.

The second addition is the *trapdoor branch*. The circuit accepts if the root is the application's output, or if the witness holds a 64-byte $`s^*`$ with $`\mathsf{KH}_{\mathsf{td}}(s^*)=Z`$.

#### Proof hashes

The keys of a proof's own hashes depend on its rank, which is what separates one rank's oracle from the next.

| Use | Definition |
| --- | --- |
| Proof keys | $(K_m,K_t)$ are 64 bytes of output from `derive_key`, on a context string and $[\mathsf{gen},\mathsf{shape},\mathsf{rank}]$. |
| Fold key | It is derived from $[\mathsf{gen},\mathsf{id},\mathsf{rank}]$ under another tag. Proof keys and fold keys of every class, the keys $K_g$ and the signature's keys are checked to be distinct. |
| Classes | Each use xors a constant into its key, for its class: leaf, node height, root, transcript step or fold step. |
| Leaf | $`\mathsf{KH}_m(y,w)`$, where $y$ is the leaf's data and the word $w$ names the tree and the index. |
| Hiding leaf | $`\mathsf{KH}_m(s,y+Ts,w)`$, with an 8-word salt $s$. Each proof has one Hankel key $T$, which is absorbed with the first root. |
| Node; root | $`\mathsf{KH}_m(l,r)`$; $`\mathsf{KH}_m`$ of all the top pairs. |
| Transcript and fold | The first state is $\mathsf{reg}$, and each next state is $\mathsf{KH}$ of the state and at most 124 words. A transcript or fold has at most 1,023 steps, and the challenges of a round are disjoint words of the first 32 XOF blocks of the last step. A grinding nonce goes in the message, and the prover takes the least that works. |

#### The prover's randomness

A prover hedges against a bad generator by hashing in a secret of its own and everything that it is about to prove. Its 32-byte *proof seed* is

```math
\mathsf{H2}\big(\text{OS bytes},\ \mathsf{Gh}(\text{hedge key},\text{fresh bytes},\mathsf{view},\tau),\ \mathsf{reg},\ \text{build digest},\ \mathsf{id},\ \mathsf{rank},\ \mathsf{root},\ \text{digest of witness and children},\ \text{attempt}\big).
```

Here the OS bytes come from the operating system, and $\mathsf{view}$ is the step's whole request and session. The hedge key is defined in Section A.9.1, and the session tag $\tau$ in Section A.8. A generator, BLAKE3 keyed by the seed, expands it into masks, salts and pads. Randomness is never reused.

[E8] A step whose object is in the rank table, which ends this section, uses the whole formula, and so does `top`. The other steps put $\tau$ in place of the OS bytes and the fresh bytes, and keep everything else. A party with no cache has no $\tau$, and keeps the OS bytes and fresh bytes.

A plain step that aborts tries again. Attempt $`i<8`$ takes, at every level, the least nonce from $i\cdot2^{40}$ upward, so a seal shows $i$.

A prover tests its tables against $\mathsf{reg}$ when it starts. The caller of a step runs Check on every child. Before it releases an object, a seal included, the maker runs the whole of Check on it.

#### Rules for circuits

Whoever writes a circuit must:

- absorb Merkle roots, and never a carried hash state;
- wire in the constant bit, length and flags of every hash block;
- prove that every selector is a bit;
- decompose all 64 bits of each challenge word that is used;
- keep the sequence of hash calls independent of values; and
- commit to every nonlinear wire.

The last rule bears on the attack of [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118), whose target leaves a circuit's inner layers uncommitted. The optional ML-DSA circuits do have one uncommitted layer, in their argument for products (Sections E.5 and E.10 of [the standard-parts design](standard-parts-design.md)).

#### Trees of facts

A tree of facts is hashed under the single key $`K_{\mathsf{st}}`$, and $Z$ is the empty tree. There are two kinds of inner node. The node $\mathsf{sn}(l,r)$ joins two subtrees, and hashes exactly 64 bytes. The node $`\mathsf{at}(t,\mathsf{anc})=\mathsf{KH}_{\mathsf{st}}([1],t,\mathsf{anc})`$ attaches an anchor to a subtree. The input of an $\mathsf{at}$ node or a fact is never 64 bytes long, and it starts with a word whose low byte is its kind.

| Kind | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Name | $\mathsf{at}$ | $d$ | $f$ | $b$ | NOTE | NS | SIG | OK | WALK | PART |

A tree is *true* in a context $P$, which is an anchor or "none", by four rules. The empty tree $Z$ is true. The node $\mathsf{sn}(l,r)$ is true if both $l$ and $r$ are. The node $\mathsf{at}(t,\mathsf{anc})$ is true if $t$ is true at $\mathsf{anc}$. A fact is true if its statement holds at $P$. An object's root is read in the context "none", where spends are false, so a true spend always sits under an anchor.

To *import* a value from a child, a step climbs from it to the child's root. The path has some $\mathsf{sn}$ steps, at most one $\mathsf{at}$ node, and then more $\mathsf{sn}$ steps, and each $\mathsf{sn}$ step can be switched off by a hidden selector. If the path passes $\mathsf{at}(\cdot,\mathsf{anc}')$, the *lift test* requires that $\mathsf{anc}'$ be the step's own anchor $\mathsf{anc}$, or that a path of depth 8 lead from $\mathsf{anc}'$ to the $W$ of $\mathsf{anc}$.

An import is *opaque* unless the step recomputes it as a fact of a kind other than $d$. An opaque import could contain a spend, so if it passed an $\mathsf{at}$ node, it may be exported only under $\mathsf{at}(\cdot,\mathsf{anc})$, and only with the lift test. Otherwise a spend proved at an invented anchor could be moved to a real one ([Section E.3](#the-lift-test)).

Paths in $r_j$, $s_j$, the suffix trees and the tree over their roots, $W$ and the key tree $\mathsf{kr}$ of Section A.2 have constant depth. Where several fields are packed into one word, they are range-checked both where the word is made and where it is read.

#### Ranks

A rank is public, so besides bounding the depth, these rules must keep it from showing how an object was made. They define the ranked profile. The cyclic profile also lets a child have its parent's rank.

Each circuit id of Sections A.5 and A.6 has a band of ranks.

| Ids | Band |
| --- | --- |
| `null` | 0 |
| `flat`, `mg` and `tail` | 1–54 |
| `arr` | 1–184 |
| `j`, `pay`, `cell2`, `co`, `sigf` and the optional `ml` and `mlw` | 56–184 |
| The steps of shapes W and D | 185–253 |
| `rel`; `top`; `seal` | 193–243; 254; 255 |

A step that stays with its maker takes the least rank in its band that exceeds its children's. An object that leaves its maker has the one id and rank that this *rank table* gives, and the receiver tests both by equality, though only the test on a stamp is a consensus rule. The receiver also runs Check, on a root that it computes from the chain, its session and its request. Hand-offs travel on a secret, authenticated link.

| Object | Id | Rank |
| --- | --- | --- |
| Inside an account, or to its provers: the inputs' NOTEs; a finished OK; an unpadded PART, or a delegated $f$ or $b$; the account's facts $d$ with their WALK | `arr` | 55; 72; 84; 93 |
| A co-payer's padded PART | `co` | 94 |
| The fact $b$, sent to the co-payers | `arr` | 102 |
| Any other hand-off of $b$, $f$ or facts $d$, or a union of these that one party proves | `pay` | 103 |
| A version | `pay` | $`168+4\,\mathsf{rg}`$ |
| An aggregate of $2\le n\le2^{11}$ versions, counting cuts | `rel` | $188+5\lfloor\log_2n\rfloor$ |
| A stamp | `seal` | $\mathsf{TOP}=255$ |

A version's *rung* is $\mathsf{rg}=\min\big(4,\lfloor\log_2(1+\lfloor\mathsf{fee}/\varphi_0\rfloor)\rfloor\big)$, where $\varphi_0$ is the standard fixed fee of Section A.9.3. So the fees $0$, $\varphi_0$ and $3\varphi_0$, which default wallets use, are on rungs 0, 1 and 2.

A version's object can therefore be the child of a version on a higher rung, but not of one on the same or a lower rung, such as a plain renewal. An aggregator or miner can still splice its facts into such a version, within the signed deadline and cap, so no wallet rule relies on this limit.

An object passed inside an account is either consumed or forwarded as it is, in which case its bytes link the two hops. Until an OK is finished, raw signatures travel in its place. A hand-off that unites $b$ with other facts is never proved over a received $b$, though a version may be. Nothing merges over a stamp.

With the ML-DSA circuits, the ranks 72, 84, 94, 102 and 103 rise by 30, and those from 168 up rise by 26, in the rank table and in the bands, so that $\mathsf{TOP}=281$.

### A.2 Values and facts

**Accounts.** An account has a *policy*, that any $t$ of its $n$ members must sign with the scheme $\mathsf{alg}$, where $1\le t\le n\le15$. Each member has a key digest $\mathsf{kd}$ (Section A.6) and a 32-byte [upgrade word](../../conventions.md#terms) $\mathsf{uw}$, which is reserved for a later change of scheme.

The key tree $\mathsf{kr}$ is binary, of depth 4, and its levels are hashed under the keys $`\mathsf{pn}_0`$ to $`\mathsf{pn}_3`$. Leaf $`i<n`$ is $`\mathsf{KH}_{\mathsf{pl}}(\mathsf{kd}_i,\mathsf{uw}_i)`$, with the $`\mathsf{kd}_i`$ strictly increasing. The other leaves are $`\mathsf{KH}_{\mathsf{pl}}(F(\mathsf{vs};\mathsf{fill},i))`$, whose 32-byte inputs are too short to pass for a member's. The account key $\mathsf{ak}$ names the policy, $\mathsf{ow}$ adds the account's nullifier secret $\mathsf{nk}$, and an address's $\mathsf{pk}$ adds that address's blind $\mathsf{bl}$:

```math
\mathsf{ak}=\mathsf{KH}_{\mathsf{pol}}([\mathsf{alg},t],\mathsf{kr}),\qquad\mathsf{ow}=\mathsf{Com}_{\mathsf{ow}}(\mathsf{KH}_{\mathsf{ow}}(\mathsf{nk}',\mathsf{ak});s_{\mathsf{nk}}),\qquad\mathsf{pk}=\mathsf{Com}_{\mathsf{pk}}(\mathsf{KH}_{\mathsf{pk}}(\mathsf{ow},\mathsf{bl}');s_{\mathsf{bl}}).
```

**Tachygrams.** Commitments, pads and nullifiers must look alike, so they and the descriptors share the one key $`K_{\mathsf{cm}}`$ ([Section E.3](#one-key-for-tachygrams)). It is meant wherever $\mathsf{KH}$ or $\mathsf{Com}$ has no subscript. Every outer input has 128 bytes, and the inner inputs differ in length or in their last word.

| Value | Definition | Inner input |
| --- | --- | --- |
| Commitment to a note of value $v$ | $\mathsf{cm}=\mathsf{Com}(\mathsf{KH}([\mathsf{kind},v],\psi,\mathsf{rcm}',\mathsf{pk});s)$ | 112 bytes |
| Pad | $`\mathsf{pad}=\mathsf{Com}(\mathsf{KH}(\mathsf{au},\mathsf{rnd},[2]);s_{\mathsf{pad}})`$, with three words in $\mathsf{rnd}$ | 64 bytes |
| Nullifier for epoch $j$ | $`\mathsf{nf}_j=\mathsf{Com}(\lambda;\ \text{a mask for }j)`$, where $\lambda=\mathsf{KH}(\mathsf{cm},[e_0,0,0,1])$ | 64 bytes |
| Descriptor | $a=\mathsf{Com}(\mathsf{KH}([y,v],\mathsf{au},\mathsf{id});s_a)$ | 80 bytes |

A commitment's kind is 0 for an output, with $\psi=\mathsf{pad}$; 1 for the change, with $\psi=a_F$, the fee slot's descriptor; and 2 for a newly minted note. A *note* is a pair $(\mathsf{cm},e_0)$, where $e_0$ is the epoch of the version or mint that created it. All its nullifiers commit to the same $\lambda$, and only the mask evolves. The mask for epoch $j$ is the 96 bytes from offset $96(j\bmod2)$ of $`\mathsf{XOF}_k([\lfloor j/2\rfloor],3)`$, under the 32-byte nullifier key

```math
k=\mathsf{XOF}_{\mathsf{nk}'}(\lambda,0)\oplus\mathsf{XOF}_{\mathsf{rcm}'}(\lambda,1)\oplus\mathsf{XOF}_{\mathsf{bl}'}(\lambda,2).
```

**Descriptors.** A descriptor holds what every version of a payment shares, which is why one signature serves them all. For a spend or fee slot, that includes the hidden *deadline* $\mathsf{dl}$, the last height at which a version may be mined.

| Type | $y$ | $v$ | $\mathsf{id}$ |
| --- | --- | --- | --- |
| Spend | 1 | The note's value | $`\mathsf{KH}_{\mathsf{id}}(\lambda,[\mathsf{dl}],\theta_0)`$, with a 24-byte secret $\theta_0$ |
| Output | 2 | The note's value | $\mathsf{cm}$ |
| Fee slot | 3 | $w$, for change and fee together | $`\mathsf{fo}=\mathsf{KH}_{\mathsf{fo}}(\mathsf{rcm}',\mathsf{pk},\mathsf{kF},[\mathsf{cap},\mathsf{dl}])`$ |

For a spend, $\mathsf{au}$ is the note's $\mathsf{ak}$. Otherwise it is the $\mathsf{ak}$ of the account that approves the descriptor, and a host with no device uses a throwaway key. The change commitment $`\mathsf{cm}_F`$ has the value $w-\mathsf{fee}$ and the mask $`\mathsf{XOF}_{\mathsf{kF}}(a_F,[\mathsf{fee},x],4)`$, so the signed fee slot determines it for every fee and expiry.

The remaining masks are derived outside the circuit. A note has $(\mathsf{rcm}',s)=\mathsf{Ex}(\mathsf{rcm})$. The fee slot applies $\mathsf{Ex}$ under its own tag, and takes words 0 to 3 of the mask as $\mathsf{kF}$. Each position has a 32-byte secret $\theta$, which gives $s_a=\mathsf{H2}(\theta;\text{inner digest})$ and $`(\mathsf{rnd},s_{\mathsf{pad}})=\mathsf{H2}(\theta;\mathsf{pad},\mathsf{au})`$, as uses of $\mathsf{Ex}$ with a tag each.

**What is signed.** The list $`L=(a_0,\ldots,a_{4c-2},a_F)`$ has $n_1=4c\le240$ descriptors. Its digest is $D=D_c$, where $D_0=Z$ and $D_j$ is $`\mathsf{KH}_D`$ of $`D_{j-1}`$ and the four descriptors of cell $j-1$. One approval covers a set of positions, its *mask*, which is written in 240 bits with position $4j+i$ at bit $4(c-1-j)+i$. A device signs $\mathsf{msg}$, and all the approvals of a transaction share $M$:

```math
\mathsf{msg}=\mathsf{KH}_{\mathsf{msg}}(m,\mathsf{mask},\mathsf{com},[\mathsf{flo}]),\qquad M=\mathsf{KH}_{\mathsf{sc}}(m,\mathsf{com},[\mathsf{flo}]).
```

Here $m$ is the *sighash*, a digest of the signed body (Section A.3), and $\mathsf{com}$ and $\mathsf{flo}$ are terms agreed between co-payers (Section A.7).

**Public facts.** A fact's digest is $`\mathsf{KH}_{\mathsf{st}}`$ of its arguments. Sums of values are taken modulo $2^{64}$, with $\mathsf{vbal}$ in two's complement.

| Fact | Arguments |
| --- | --- |
| Action, $d_i$ | $`[2+2^8x],a_i,\mathsf{tg}_0,\mathsf{tg}_1`$, with the pair of position $i$ |
| Fee, $f$ | $`[3+2^8x,\mathsf{fee}],a_F,\mathsf{cm}_F`$ |
| Bundle, $b$ | $[4+2^8n_1,\mathsf{vbal}],m,D$ |

Each says that its values open as above, and that the following holds.

- *A spend* $d$, at the anchor $P$. The pair is $`(\mathsf{nf}_e,\mathsf{nf}_{e+1})`$, with $e_0\le e$, $v\le\mathsf{MAX}$ and $`0\le\mathsf{dl}-x<2E`$. The note's $\mathsf{cm}$ was recorded in $`\mathsf{Base}_{e_0}`$ at or before $P$, and $`\mathsf{nf}_j\notin\mathsf{Base}_j`$ for $e_0\le j\le e-2$.
- *An output* $d$. The pair is $(\mathsf{cm},\mathsf{pad})$, where $\mathsf{cm}$ has kind 0 and $\psi=\mathsf{pad}$, and $v\le\mathsf{MAX}$.
- *The fee* $f$. We have $0\le\mathsf{fee}\le\mathsf{cap}\le w\le\mathsf{MAX}$ and $`0\le\mathsf{dl}-x<2E`$.
- *The bundle* $b$. The list under $D$ splits into masks. Each position opens with an $\mathsf{au}\ne Z$ whose policy is met, by $t$ distinct leaves that sign the $\mathsf{msg}$ of that position's mask. The last position, and no other, is the fee slot. Spends less outputs less $w$ equals $\mathsf{vbal}$.

Only a spend depends on $P$, and it stays true at later anchors. With the optional suffix trees of rule K5, a spend or a NOTE excludes $`\mathsf{nf}_{e_0}`$ only from the values recorded from the sub-period of $\mathsf{cm}$ on (Section B.1).

A version's facts form a fixed tree. The four facts of a cell make a *quad*, $\mathsf{sn}(\mathsf{sn}(\cdot,\cdot),\mathsf{sn}(\cdot,\cdot))$, with $f$ last in the last cell. The *chain of quads* is $p_0=Z$ and $`p_j=\mathsf{sn}(p_{j-1},\text{quad of cell }j-1)`$, and the *version digest* is $\mathsf{vd}=\mathsf{sn}(p_c,b)$.

**Private facts.** These record work in progress toward a spend or a bundle.

| Fact | Arguments |
| --- | --- |
| NOTE | $[5+2^8e_0+2^{32}\mathsf{te}],\lambda,k,T$ |
| NS | $`[6+2^8a+2^{32}\mathsf{te}],\lambda,k,\mathsf{KH}_{\mathsf{tt}}(T^0,T)`$ |
| SIG | $[7+2^8\mathsf{alg}],\mathsf{kd},\mathsf{msg}$ |
| OK | $`[8+2^8\mathsf{need}+2^{16}\mathsf{last}],\mathsf{msg},\mathsf{ak}_1,\ldots,\mathsf{ak}_4`$ |
| WALK | $`[9+2^8\mathsf{pos}+2^{16}\mathsf{cnt},\mathsf{val}],D,\mathsf{cov},\mathsf{ak}_1,\ldots,\mathsf{ak}_4`$ |
| PART | $[10+2^8n_1+2^{16}\mathsf{cnt}+2^{24}p,z],\mathsf{cov},M,D,\mathsf{row}$ |

The first two are proved with no anchor in sight, so they are conditional on $T$ being a true value of the epoch chain. Call $T$ a *link* if it is an output of $`\mathsf{KH}_{\mathsf{ec}}`$, the hash that extends that chain.

- NOTE says that a note exists and is unspent before epoch $\mathsf{te}$. Here $\mathsf{te}>e_0$, $T$ is a link, and $\lambda$ opens to $(\mathsf{cm},e_0)$ with $\mathsf{cm}\ne Z$. If $`T=T_{\mathsf{te}-1}`$, then $`\mathsf{cm}\in\mathsf{Base}_{e_0}`$, and $`\mathsf{nf}_j\notin\mathsf{Base}_j`$ for $`e_0\le j<\mathsf{te}`$.
- NS says that it is not spent from epoch $a$ until $\mathsf{te}$. Here $a\le\mathsf{te}$, and either $T$ is a link, or $T=T^0$ and $a=\mathsf{te}$. If $`T=T_{\mathsf{te}-1}`$, then $`T^0=T_{a-1}`$, and $`\mathsf{nf}_j\notin\mathsf{Base}_j`$ for $`a\le j<\mathsf{te}`$.
- SIG says that there is a valid signature on $\mathsf{msg}$ under $\mathsf{kd}$.
- OK says that the nonzero policies among $`\mathsf{ak}_2,\ldots,\mathsf{ak}_4`$ are met on $\mathsf{msg}$, and that $`\mathsf{ak}_1`$ lacks $\mathsf{need}$ more signers, whose leaves must have indices of at least $\mathsf{last}$.
- WALK says that the first $\mathsf{pos}$ descriptors hash to $D$, and that $\mathsf{cnt}$ of them, the set $\mathsf{cov}$, open under $`\mathsf{ak}_1,\ldots,\mathsf{ak}_4`$ with the signed sum $\mathsf{val}$.
- PART says that some finished and approved walks, on disjoint sets that make up $\mathsf{cov}$, have the sum $z$. If $p>0$, then $z$ includes the pads of party $p-1$, to which $\mathsf{row}$ commits.

### A.3 Bodies and identifiers

A body has an *effecting* part, which is signed and fixes the txid, and a *mutable* part, in which the versions of a payment differ. It holds no proof, so merging removes nothing from it.

| Section | Fields | Bytes |
| --- | --- | --- |
| Effecting core | $\mathsf{vbal}$, $c$, $L$ | 137, and 128 for each further cell |
| Effecting delivery slot, one per cell | The headers $\mathsf{ho}$ and $\mathsf{hp}$ (8 bytes each), the KEM ciphertext $\mathsf{ct}$, the sender's record $\mathsf{out}$ (48) and the memo $\mathsf{mem}$ (528) | 592 plus the ciphertext |
| Mutable | $4c-1$ ordered pairs $`(\mathsf{tg}_0,\mathsf{tg}_1)`$, $\mathsf{fee}$, $`\mathsf{cm}_F`$, $x$ | 236, and 256 for each further cell |

So the reference payment, with its five facts and seven tachygrams, takes 373 bytes and one delivery slot. Every 32-byte string is a canonical encoding.

**Identifiers.** The txid and the sighash $m$ are trees of $\mathsf{B2}$ digests over $X$, the effecting part and the id of the *branch*, the set of rules in force between two network upgrades. The branch fixes $\mathsf{reg}$, DK, $E$ and $G$. A delivery slot enters in two halves, as $\mathsf{B2}(\mathsf{B2}(\mathsf{ho}),\mathsf{B2}(\mathsf{hp},\mathsf{B2}(\mathsf{ct}),\mathsf{out},\mathsf{mem}))$. The only hash type is ALL, and a transparent input is named by the output that it spends. None of txid, $m$ and $\mathsf{vid}$ hashes a proof.

**Stamps and cuts.** A stamp is the height of an anchor and an object. Stamps are ordered by their least txid. If a block has several, then one byte per version, in txid order, names that version's stamp. The header commits to the stamps, their number and these bytes.

Cuts appear only in relay messages. Each takes 36 bytes, for a 32-bit position and a digest, and they come with a 32-bit count. Their positions rise, and lie below the total $n$ of live versions and cuts. Nothing authenticates $n$ beyond its grade.

**Positions.** A delivery slot serves only two positions of its cell, so wallets follow a fixed layout.

- Position $4j+2$, served by $\mathsf{hp}$, can pay a payee or hold an *own* output, one that returns to the payer.
- Position $4j+3$, served by $\mathsf{ho}$, can hold an own output. In the last cell it holds $a_F$.
- Positions $4j$ and $4j+1$ are *label positions*, from whose descriptors the sender derives secrets (Section A.9.2). They hold spends or *dummies*, which are outputs of value zero.

Spends fill the label positions first, and then any others. A label position belongs to the mask that uses it. So a mask that pays a payee of its own or holds $a_F$, and has no spend, adds a dummy. The fee slot serves as change for one mask and account, and each other mask or account that keeps change adds an own output. With $s$ spends (counting such dummies), $p$ payees and $o$ own outputs, the number of cells is

```math
c=\left\lceil\max\left(p,\ \frac{p+o+1}{2},\ \frac{s+p+o+1}{4}\right)\right\rceil.
```

The layout is meant to let one version show its accounts and co-payers only through the room that these own outputs and dummies take, and a policy's $t$ and $n$ not at all. Several versions can show more. A payment that is built again shows positions to whoever saw the dead version. A release that expires more than 64 blocks after the first shows a long deadline, which suggests a shared account or a joint payment. The time of a first release can show the same (Appendix D).

### A.4 Consensus

Validators have three jobs. They check the stamps (rules K0 to K3), catch the double spends that are too recent for a proof to exclude (rule K4), and record values for later proofs (rule K5). Rules K6 to K8 cover transparent coins, mints and upgrades.

Here $t$ is the height of the block. The genesis block lies in epoch 0, and $T_j=r_j=Z$ for $`j<0`$. We assume that no reorganization is deeper than 128 blocks. Undoing a block restores the frontiers of the $r_j$, the ring $W$, the epoch chain, the anchor, the pool's balance and the sets of rule K4.

**K0 (blocks).** A version's id is $\mathsf{vid}=\mathsf{B2}(\text{txid},\text{mutable part})$, and relays keep one valid authorization of $X$ for each $\mathsf{vid}$. Its wtxid is the pair of its txid and $\mathsf{B2}(\text{mutable part},\text{authorization of }X)$. The txids in a block are distinct.

A header commits to all the wtxids, the stamps, the anchor after the previous block, and a digest of the *stream*, which is the part of a block that a scanning wallet needs. That digest is $\mathsf{B2}$ of two $\mathsf{B2}$ digests over the versions with $c>0$, in block order. The first is over their mutable parts, each after a byte that holds its $c$, and then a zero byte and the mints. The second is over $a_F$, $`a_{4c-4}`$ and the fields $\mathsf{ho}$, $\mathsf{hp}$ and $\mathsf{ct}$ of every cell. Without the counts, versions of one and two cells would also parse as two and one, and a server could hide nullifiers from a wallet that reads the stream.

Each branch limits a block's bytes, stamps included. A block has at most 4 / 255 stamps, with at most $2^{18}$ / $2^{24}$ bytes between them, and by policy just one if that fits. An epoch's values must fit in a tree of depth $\mathsf{dg}=28$ / $36$, so the number that one block adds to one epoch is at most

```math
\min\left(2^{\mathsf{tier}},\ \left\lfloor\frac{2^{\mathsf{dg}}-2^{16}-1}{E+191}\right\rfloor\right),
```

where $\mathsf{tier}=16$ / $24$. That is 62,600 / 16,029,720. In the small parameter set, an epoch at this cap takes up to 8.6 GB.

**K1 (form and proof).** A body must serialize back to its own bytes, with minimal size prefixes. It has $1\le c\le60$ cells and exactly $c$ delivery slots of the branch's lengths, or else $c=0$ and no shielded part. The list $L$ has no repeats, $\lvert\mathsf{vbal}\rvert$ and $\mathsf{fee}$ are at most $\mathsf{MAX}$, $`0\le x<2^{32}-E`$, and no tachygram is $Z$ or $\mathsf{max}$.

Each version lies in exactly one stamp, and a stamp covers between 1 and $2^{18}$ versions, a constant of the branch. The validator computes their version digests, orders them by txid, and builds the left-packed $\mathsf{sn}$ tree over them, in which an unpaired value moves up a level. It runs Check with the id `seal`, the rank $\mathsf{TOP}$ and the root $\mathsf{at}(\text{tree},\mathsf{anc})$. A stamp has no cuts, because the place of a cut brackets its txid, which would link it to a later version of the same payment.

**K2 (anchors).** A stamp's anchor is that of one of the two greatest heights $h$ with $8\mid h$ and $H\le h\le t-11$, where $H$ is the height of genesis or of the last reset (rule K8). At genesis only, the first anchor counts as $h=-8$, and may be used from $t=0$. So a new note cannot be spent for 11 to 18 blocks.

**K3 (expiry).** A version must have $64\mid x+1$ and $`x-G<t\le x`$, and its branch id must be that of height $t$. So versions of epoch $j$ are accepted only at heights in $`[\mathsf{cl}(j-1)-G+2,\ \mathsf{cl}(j)]`$. In every branch that a device lists, $\mathsf{dl}$ is a height and $x\le\mathsf{dl}$.

**K4 (recent values).** Validators keep two sets, $\mathsf{Fwd}$ and $\mathsf{Bw}$. They take a block version by version and position by position, with $`\mathsf{cm}_F`$ last in its version and the mints last in the block. For a version of epoch $j$, they do both of the following before they move to the next position.

1. They test that $`\mathsf{tg}_0`$, $`\mathsf{tg}_1`$ and $`\mathsf{cm}_F`$ are not in $\mathsf{Fwd}$, and that $`\mathsf{tg}_1`$ is not in $\mathsf{Bw}$.
2. They add $`\mathsf{tg}_1`$ and $`\mathsf{cm}_F`$ to $\mathsf{Fwd}$ through height $\mathsf{cl}(j+1)$, and $`\mathsf{tg}_0`$ to $\mathsf{Bw}$ through height $\mathsf{cl}(j-1)$. Entries are stored for 128 more blocks, to allow an undo.

Say that a note is spent in epoch 7, showing $`(\mathsf{nf}_7,\mathsf{nf}_8)`$. A second spend in epoch 7 or 8 shows $`\mathsf{nf}_8`$ again, and $\mathsf{Fwd}$ catches it. A version of epoch 7 can be mined just before epoch 6 closes (rule K3), so the second spend might belong to epoch 6. But then its $`\mathsf{tg}_1`$ is $`\mathsf{nf}_7`$, and $\mathsf{Bw}$ catches it. From epoch 9 on, it would have to prove that $`\mathsf{nf}_7\notin\mathsf{Base}_7`$.

**K5 (trees).** The values $`\mathsf{tg}_0`$ and $`\mathsf{cm}_F`$ and the mints of epoch $j$ form $`\mathsf{Base}_j`$. Nothing enters it that was not proved or recomputed by the validator.

- *The append-only tree* $r_j$ takes them in block order. It is binary, under $`\mathsf{KH}_{\mathsf{nt}}`$, and its empty leaves are $Z$ and are hashed like any others. Each block has a subtree of depth $\mathsf{tier}$, which 13 more levels place at the *slot* $t-\mathsf{cl}(j-1)+190$, whatever $G$ is. So its depth is $\mathsf{dr}=29$ / $37$.
- *The epoch tree* $s_j$ sorts them, as $`0=y_0\le y_1\le\cdots\le y_n\le y_{n+1}=\mathsf{max}`$. Its leaves are $`\mathsf{KH}_{\mathsf{gl}}`$ of each gap $`(y_i,y_{i+1})`$, then of $(0,0)$ as padding, and last of $(\mathsf{max},\mathsf{aux})$. Its nodes use $`\mathsf{KH}_{\mathsf{gn}}`$, and its depth is always $\mathsf{dg}$. The last leaf lets a wallet prove an old note's birth, since $\mathsf{aux}$ is $`\mathsf{KH}_{\mathsf{gx}}`$ of the final $r_j$ and a suffix root, which by default is $Z$.
- *Suffix trees* are an option that shrinks a wallet's buffer ([Section E.3](#the-birth-epoch)). The branch fixes a number $\mathsf{sx}$, which is 0 by default and otherwise at least 3. The top $\mathsf{sx}$ bits of a slot name its *sub-period*. Suffix tree $u$ has the form of an epoch tree with $\mathsf{aux}=Z$, and lists the values from sub-period $u$ on. The suffix root is that of a $`\mathsf{KH}_{\mathsf{gx}}`$ tree over all $2^{\mathsf{sx}}$ of them.
- *The epoch chain* grows at the start of block $\mathsf{cl}(j)+E/4$, by $`T_j=\mathsf{KH}_{\mathsf{ec}}(T_{j-1},s_j)`$. That block's header carries $s_j$ and, for upgrades, a $\mathsf{B2}$ digest $`\mathsf{lf}_j`$ of the list of values with the heights at which they were recorded.

Every block ends by computing its anchor,

```math
\mathsf{anc}=\mathsf{KH}_{\mathsf{ep}}\big([k],T_{k-1},T_{k-2},r_{k-1},r_k,r_{k+1},W,\mathsf{B2}(t,\mathsf{Pool})\big).
```

Here $k$ is the least epoch that has not closed, $Z$ stands in for $`T_{k-1}`$ until it exists, and $\mathsf{Pool}$ is the balance of rule K6. The ring $W$ is a $`\mathsf{KH}_{\mathsf{wn}}`$ tree of depth 8 over the 256 blocks before, with the anchor of block $h$ at leaf $(h+1)\bmod256$. The first anchor hashes $[0]$, six copies of $Z$ and $\mathsf{B2}(\text{branch})$, and sits at leaf 0.

**K6 (balance).** The transparent pool's rules hold on $X$, except that its inputs need not cover its outputs. For every transaction but the coinbase, with sums over the integers:

- The *fixed fee* $\varphi=\mathsf{vbal}+(\text{inputs of }X)-(\text{outputs of }X)$ is at least 0, and the miner gets $\varphi+\mathsf{fee}$.
- There is at least one input and one output, and a shielded part counts as both. If $c=0$, then $\mathsf{vbal}=\mathsf{fee}=0$.
- If there is no transparent input, then $\mathsf{vbal}+\mathsf{fee}>0$, and the transparent lock time and expiry are 0. This forces a spend, which keeps a txid from being mined twice (Theorem O).
- Every signature digest, $m$ included, covers the effecting digests and the amounts and scripts of all the transparent coins spent, for any $c$. If $c>0$, only the hash type ALL verifies.

The shielded balance $\mathsf{Pool}$ gains each mint and loses each $\mathsf{vbal}+\mathsf{fee}$, and must be at least 0 at the end of a block.

**K7 (mints).** A coinbase has $c=0$ and at most 16 mints $(\mathsf{pk},\mathsf{dv},v)$, with $`0<v\le\mathsf{MAX}`$. They are effecting data and part of the stream, and count as coinbase outputs against the subsidy and fees. The validator computes the commitment of mint $i$, with kind 2, $\psi=\mathsf{B2}(t,i,v,\mathsf{pk})$ and $(\mathsf{rcm}',s)=\mathsf{Ex}(\mathsf{H2}(t,i,\mathsf{pk},v))$. Its epoch is $\lfloor t/E\rfloor$, and rules K4 and K5 treat it like $`\mathsf{cm}_F`$.

**K8 (upgrades).** A later circuit must keep every note spendable at its value, under its nullifiers $`\mathsf{nf}_j`$ and no others. Every $\mathsf{alg}$ once listed stays verifiable, and no tag is reassigned.

- *Fixed for the life of the pool* are $E$ and the map from heights to epochs; the keys for $\mathsf{pl}$, $\mathsf{pn}$, $\mathsf{pol}$, $\mathsf{ow}$, $\mathsf{pk}$ and $\mathsf{cm}$, with their layouts; $\mathsf{Tm}$, $\mathsf{Ex}$, $k$ and the XOFs; the numbers $\mathsf{alg}$ and the $\mathsf{kd}$ of each; and the distribution of virtual notes (Section A.8).
- *The trees* may change their keys ($\mathsf{nt}$, $\mathsf{gl}$, $\mathsf{gn}$, $\mathsf{gx}$, $\mathsf{ec}$) or $\mathsf{sx}$, or grow deeper. Validators then fetch the lists of values and heights from archives, and accept them exactly when they give the old $r_j$, $s_j$, $T_j$ and $`\mathsf{lf}_j`$. They recompute the epoch chain and the open $r_j$, and never pad an old root ([Section E.3](#an-upgrade-that-deepens-the-trees) shows why). Wallets lose their paths and must scan again.
- *A reset* goes with such a change, and with any change to $`K_{\mathsf{ep}}`$, $`K_{\mathsf{wn}}`$ or the depth of $W$. At a height $H$ with $8\mid H$, the ring is emptied, and rule K2 admits no earlier anchor. The old trees, chain and ring are kept for 128 blocks. Blocks $H$ to $H+10$ carry no version, and by default *Build*, the wallet's procedure for laying out a payment (Section A.9.3), waits as long.
- *The life of a version* may be any $G$ from 112 to 144 with $8\mid G$. These are the values for which rule K3 and the relays accept every default release, bump and renewal, as [a test at every tip](../../code/systems/hash-node-design/windows.py) shows. After $G$ falls to $G'$, Builds wait $G-G'$ blocks, so that the default expiry does not fall. The sieve width $\mathsf{sw}\le16$ of Section A.8 is also a constant of the branch.
- *A new* $\mathsf{reg}$, which a change of $`K_{\mathsf{st}}`$ also needs, voids caches and pending objects but nothing public, and wallets prove again from their exclusion paths. It is published in advance, with any new epoch chain, or else default Builds resume at a height that the branch sets. The branch id is not hashed into $\mathsf{reg}$.

Pending versions die at every upgrade, since $m$ names the branch. A change of DK voids all addresses.

**What is stored.** A validator keeps recent anchors, the frontiers, the ring, $\mathsf{Fwd}$, $\mathsf{Bw}$ and its undo data. It keeps $`\mathsf{Base}_j`$, at 32 bytes per value, until height $\mathsf{cl}(j)+E/4+128$. Full nodes also keep and serve level $\mathsf{sw}$ of every epoch tree and suffix tree. The rest is left to unpaid archives. Mode C and upgrades need whole lists of values, and a wallet that has lost its state needs the bodies or the stream from its birthday on. At 100 transactions per second, we compute 7.7 TB of bodies or 5.7 TB of stream per year.

A new validator need not read the whole chain. If $k$ is the least open epoch 128 blocks below the tip, it needs the headers; the mutable parts and mints from height $\mathsf{cl}(k-2)-G+2$, for the largest $G$ in that range; the opening of the anchor 128 blocks below the tip, and the 256 anchors before it; the pool's balance; the lists at level $\mathsf{sw}$, which it tests against the epoch chain; the bodies in the last 128 blocks; and the transparent pool's state.

Section BS.2 sketches an option, CERT, in which anyone may post $s_j$ with a proof, and validators do not sort. It needs its own registry and $\mathsf{sx}=0$, and every Build then waits for an unpaid party's post.

### A.5 Steps

Every version ends in the application Pay, which is all that a small payment from recent notes needs. The other wallet applications prepare facts for it to import.

| Task | Application (id) | Children |
| --- | --- | --- |
| The last cell, fee, last signer and balance; most hand-offs | Pay (`pay`) | One of shape C |
| Earlier cells, with their walk | Cell, registered doubled as Cell2 (`cell2`) | One of shape C |
| Further signers | Sig, within Co; SigF (`sigf`) | One of shape C; none |
| A co-payer's part | Co (`co`), which runs Sig, Part and Mix | One of shape C |
| A union; closing and assembling a joint payment | The join (`j`), with an optional Fin, which runs Close and Asm | Two of shape C, one of which may be NULL |
| Exporting chosen facts from a plain step | Pick (`arr`) | One `j` or `tail` |
| The history of a wallet's notes | Sync (Section A.5.4) | Up to two |
| Merging, lifting, sorting and hidden unmerging | $\mathsf{agg}$ (Section A.5.5) | 1 to 64 |

In Sections A.5.1 to A.5.3, sums are modulo $2^{64}$ and comparisons are unsigned. Whatever a step *may* do is chosen by hidden selectors, which are proved to be bits, and whatever is not computed is a free witness. A step that has an anchor opens it into the fields of rule K5, and it is never $Z$. The child's root is $Z$ for NULL and in SigF.

Appendix C counts each application's hash calls.

#### A.5.1 Gadgets

**Imports.** To import a value at depth $\ell$, a step climbs $\ell$ $\mathsf{sn}$ steps from it, with no $\mathsf{at}$ node. If the import is on, one of the $\ell+1$ values must be the child's root. The depth is 5 unless we give another. To import a *source* $t$, the step imports $\mathsf{at}(t,\mathsf{anc}')$. To *lift* that source, it also applies the lift test to $\mathsf{anc}'$.

**Keep** exports a new fact beside what remains of the child. It starts from the child's root, and may open the value that it holds as $\mathsf{sn}(l,r)$ and go on with $l$, which drops a fact that has been used. It may do so twice in Sig, Part and Mix, once in Cell and Asm, and never in Close. It exports $\mathsf{sn}(u,\text{new})$, where $u$ is the result or $Z$.

**Act** proves one action, and uses the same hash calls for a spend as for an output. It always computes a descriptor $a$ with $`y\in\{1,2\}`$, a commitment $\mathsf{cm}$ on the same $v$, a digest $`\Lambda=\mathsf{KH}_{\mathsf{cm}}([l_0,\ldots,l_6,y])`$ of seven free words, and a nullifier key from $\Lambda$. It sets $`\mathsf{tg}_1=\mathsf{Com}(\Lambda;s_1)`$, for a free mask $s_1$, and computes $d$. The last word $y$ lets $\Lambda$ be a spend's $\lambda$ or the inner digest of an output's pad.

Wherever a step computes a descriptor, it tests $v\le\mathsf{MAX}$. Wherever it has an expiry, it tests $`x<2^{32}`$ and computes $e$. If the action is switched off, only $a$ is used. Otherwise Act makes these tests.

- *An output* has kind 0, $(l_0,\ldots,l_3)=\mathsf{au}$, $`\psi=\mathsf{tg}_1`$ and $`\mathsf{id}=\mathsf{tg}_0=\mathsf{cm}`$.
- *A spend* has $(l_0,\ldots,l_6)=(\mathsf{cm},e_0,0,0)$, with $`e_0<2^{20}`$ and $e_0\le e$. The $\mathsf{pk}$ in $\mathsf{cm}$ is recomputed from $\mathsf{au}$, $\mathsf{nk}$ and $\mathsf{bl}$. The mask $s_1$ is that of epoch $e+1$, and $`\mathsf{tg}_0=\mathsf{nf}_e`$. The $\mathsf{id}$ is that of a spend of $\Lambda$, and $`\mathsf{dl}-x<2E`$.
- *A spend of a new note* selects exactly one of the anchor's three trees $r_j$, and no other action selects any. It tests $e_0=j$ and $e\le e_0+1$, and $\mathsf{cm}$ climbs all $\mathsf{dr}$ levels to that root.
- *A spend of an old note* selects one of the anchor's two values $T_j$, and tests $T=T_j\ne Z$, $\mathsf{te}=j+1$ and $e\le\mathsf{te}+1$. It imports $\mathrm{NOTE}(e_0,\mathsf{te},\Lambda,k,T)$ at depth $\mathsf{dr}$. That path reuses the hash calls of a new note's path, under the key $`K_{\mathsf{st}}`$. The test $`\mathsf{te}<2^{20}`$ is on in every Act.

**Fee** computes a descriptor with $y=3$, and $`\mathsf{cm}_F`$ and $f$. If it is on, it tests $\mathsf{id}=\mathsf{fo}$, $\mathsf{fee}\le\mathsf{cap}\le w$ and $`\mathsf{dl}-x<2E`$. If it is off, only the descriptor is used.

**Walk** passes over the list $L$, one cell at a time, and adds up the positions that it opens. Its state is that of an imported WALK with the same four account keys, or else is zero, and in both cases $`\mathsf{pos},\mathsf{cnt}<256`$. For each cell it tests $\mathsf{pos}\le236$, adds 4 to $\mathsf{pos}$, hashes the four descriptors into $D$, and shifts four bits into the 256-bit $\mathsf{cov}$ to say which are opened. An opened position must have a nonzero $\mathsf{au}$ among the four keys. It adds 1 to $\mathsf{cnt}$, and its $v$ is added to $\mathsf{val}$ for a spend and subtracted otherwise.

**Signer** counts one signature toward a policy. Its state is that of an imported OK on the same $\mathsf{msg}$, or else is zero. It always tests $`\mathsf{need},\mathsf{last},\mathsf{alg}<256`$ and $`t<16`$. If it is on, it does the following.

1. It shows that $`\mathsf{KH}_{\mathsf{pl}}(\mathsf{kd},\mathsf{uw})`$ is leaf $i$ of $\mathsf{kr}$, and computes the $\mathsf{ak}$ of $(\mathsf{alg},t,\mathsf{kr})$.
2. If $\mathsf{need}=0$, it may start a new policy. It then sets $\mathsf{need}=t$ and $\mathsf{last}=0$, and pushes $\mathsf{ak}$ on the front of the four keys, dropping the last. If it starts none, it tests $`\mathsf{ak}=\mathsf{ak}_1`$.
3. It tests $\mathsf{need}\ge1$ and $\mathsf{last}\le i$, subtracts 1 from $\mathsf{need}$, and sets $\mathsf{last}=i+1$. So no member counts twice.
4. It either imports $\mathrm{SIG}(\mathsf{alg},\mathsf{kd},\mathsf{msg})$, or, if it has a signature check, tests that the check's scheme, key and message are these three.

A signature check is never switched off. An idle one verifies a public filler signature. The packed words of an exported WALK or PART are range-checked again.

#### A.5.2 The wallet's applications

**Pay** has an anchor and an expiry, three Acts, a Fee, and a Signer with a signature check, followed by a Walk on the Signer's keys. It exports a tree in the shape of a version,

```math
\mathsf{at}\big(\mathsf{sn}(\mathsf{sn}(\mathsf{prev},\ \text{quad}),\ b),\ \mathsf{anc}\big),
```

or else the entry $b$ alone. It may take parts from a source of the same shape, whose parts we mark with a prime. That one ability gives signing and proving in either order, changes of fee and lifts.

- The chain $\mathsf{prev}$ is $\mathsf{prev}'$, or $\mathsf{sn}(\mathsf{prev}',\text{quad}')$, or $Z$.
- Each of the quad's four entries is the new fact of its Act or Fee if that is on, and otherwise the source's entry or $Z$.
- Pay computes a digest $b$ on free arguments, with $`n_1<256`$, and uses it on one of three grounds, or else puts $Z$ there. It may equal $b'$. It may be imported, by the path that would otherwise serve a SIG. Or it may be proved, which we call *Join*.

In a Join, the Walk opens Pay's four descriptors. Then $\mathsf{need}=0$, $\mathsf{msg}$ is that of $(m,\mathsf{cov},\mathsf{com},\mathsf{flo})$, $\mathsf{pos}=\mathsf{cnt}=n_1$, $\mathsf{val}=\mathsf{vbal}$, and $b$ has the walk's $D$. The source is imported if any part of it is used, and lifted if any part other than $b'$ is.

**Cell** adds a quad to a chain, which is $Z$ or the left subtree of a lifted source. It has four Acts, and each entry of the quad is the Act's $d$, or $Z$ if that is off. It also walks one cell, under free account keys, where each opened descriptor must be its Act's. So it never opens a fee slot. It applies Keep to $`\mathsf{sn}\big(\mathsf{at}(\mathsf{sn}(\text{new chain},Z),\mathsf{anc}),\ \mathrm{WALK}\big)`$.

**Sig**$`(n,n')`$ runs $n$ Signers that have a signature check and $n'$ that do not, and applies Keep to the OK. SigF is $\mathrm{Sig}(4,0)$ with no child.

The next four serve payments with several masks (Section A.7). Part, Mix and Close compute $M$ from $(m,\mathsf{com},\mathsf{flo})$, and use the same $m$ in $\mathsf{msg}$ and $b$.

**Part**$`(n)`$ walks the next 1 to $n$ cells, recomputing the descriptors that it opens. Its unused cells come last and leave the state alone, though their tests on opened positions still apply. It may import an OK on the $\mathsf{msg}$ of $(m,\mathsf{cov},\mathsf{com},\mathsf{flo})$, and it tests $`\mathsf{flo}<2^{52}`$. It then applies Keep to the WALK, or it *finishes*, and applies Keep to an unpadded PART with $n_1=\mathsf{pos}$, $z=\mathsf{val}$, $p=0$ and $\mathsf{row}=Z$.

Every position that a Part step opens has the type $`y\in\{1,2\}`$, except the last position of the last cell that a finishing step uses, which has $y=3$. A finishing step tests that $\mathsf{cnt}\ge1$, that the OK has $\mathsf{need}=0$ and the walk's four keys, and that the floor of Section A.7 is met.

**Mix**$`(n)`$ imports 1 to $n$ unpadded PARTs that have the same $`n_1<256`$, $M$ and $D$, disjoint sets $\mathsf{cov}$, and $`1\le\mathsf{cnt}<256`$ each. It adds up their $\mathsf{cnt}$, $z$ and $\mathsf{cov}$. If the total $\mathsf{cnt}$ is $n_1$, it may output $b$, whose $\mathsf{vbal}$ is the total $z$ before any pads. Otherwise it outputs the combined PART. It exports its output bare or by Keep.

Mix may pad that PART for one party $p$, in a stage called *Edge*. For each $`q<16`$, an edge is off, with the tag $g_q=Z$, or on, with $`g_q=\mathsf{Com}_{\mathsf{ed}}(u_q;s_q)`$. An edge that is on adds word 0 of $u_q$ to $z$ if $q\ge p$, and subtracts it otherwise. The padded PART holds $p+1$ and $`\mathsf{row}=\mathsf{KH}_{\mathsf{row}}(g_0,\ldots,g_{15})`$. With no party, all edges are off.

**Close** takes 120 free tags, wired as a symmetric $16\times16$ matrix with a zero diagonal. For each $`i<16`$, it either imports party $i$'s padded PART at depth 6, with $i+1$ as its field $p$ and the hash of row $i$ as its $\mathsf{row}$, or tests that row $i$ is all $Z$. It tests and adds up their other fields as Mix does, requires a total $\mathsf{cnt}=n_1\ge1$, and applies Keep to $b$.

**Asm**$`(n)`$ assembles the parties' facts in the order of $L$. It lifts up to four sources, imported at depth 6, and fills each of $4n$ entries with $Z$ or with a value at depth at most 8 in one of them. It adds any of the resulting $n$ quads to a chain, which it takes as Cell does, and applies Keep to $\mathsf{at}(\mathsf{sn}(\text{new chain},Z),\mathsf{anc})$.

**Pick** fills each of eight entries with $Z$ or with an opaque import at depth $\min(\mathsf{dr},32)$. It exports the binary $\mathsf{sn}$ tree over them, or the first alone, or the child's whole root.

Some applications are registered only as stages of one circuit. Cell2 is Cell twice. Co is $\mathrm{Sig}(1,1)$, then $\mathrm{Part}(6)$, then $\mathrm{Mix}(4)$. Fin is Close and then $\mathrm{Asm}(4)$, and runs inside `j`, on the $\mathsf{sn}$ of the two children's roots or on the first root alone. Each stage treats the root of the one before as its child's. A skipped stage passes that root on, and its constraints stay in force, except for the demands that Mix have a part and that Close have a part and a full count.

#### A.5.3 Layouts

Imports have bounded depth, so an honest prover must keep its facts near the root. Nothing here bears on soundness. Each step drops what it has consumed, and a chain of steps keeps the one layout

```math
\mathsf{sn}\Big(\mathsf{sn}\big(\mathsf{sn}(\text{cache},\ \mathsf{sn}(\mathsf{at}(\cdots),\mathrm{WALK})),\ \mathrm{OK}\big),\ \text{a SIG or a joined object}\Big).
```

For every $c$, $t$ and number of policies, the $\mathsf{at}$ node, WALK, OK, SIG and $b$ then lie at depth at most 4. A NOTE lies 3 deeper than it does in the cache, so a depth of $\mathsf{dr}-3$ there is enough. Masks that are merged one by one lie at depth at most 3. More than two are proved side by side, and merged four at a time.

In a joint payment, Close can reach 64 objects and uses at most 16. A hand-off packs at most 19 facts $d$, and $f$ besides. There is room for 16 such objects beside $b$, or 32 if $b$ is joined last. Each Asm step takes at most four cells and four objects. So assembly needs $\lceil c/4\rceil$ steps at best and $c$ at worst, when owners are interleaved. If each party's positions are contiguous, $o$ objects need at most $c/4+o/3+1$ steps. Two parties in one cell need none.

#### A.5.4 Sync

Sync follows notes through the epochs. It is one circuit over at most eight *registers* $(\mathsf{te},T,\lambda,k,e_0,\mathsf{kind},T^0)$, each of which holds a NOTE or NS in the making. It has six operations.

| Operation | Effect on a register |
| --- | --- |
| Load | Imports a NOTE or NS, by $\mathsf{sn}$ steps only. |
| Open | Starts an empty NS, with $a=\mathsf{te}$ and $T^0=T$. |
| Init | Starts a NOTE at $\mathsf{te}=e_0+1$, and refuses the kind NS. |
| Read | Computes $`\mathsf{nf}_{\mathsf{te}}`$, and takes a leaf with $`\mathsf{lo}<\mathsf{nf}_{\mathsf{te}}<\mathsf{hi}`$, strictly and on all 256 bits. It climbs $\mathsf{dg}$ levels to a root $s$, replaces $T$ by $`\mathsf{KH}_{\mathsf{ec}}(T,s)`$, and adds 1 to $\mathsf{te}$. |
| Absorb | Appends an NS that has the register's $(\lambda,k)$, with $a=\mathsf{te}$ and $T^0=T$. |
| Export | Makes it a fact. A register that is not exported is dropped. |

An init proves a note's birth. It opens $`T=\mathsf{KH}_{\mathsf{ec}}(T',s)`$, follows the all-ones path in $s$ to $(\mathsf{max},\mathsf{aux})$, and opens $\mathsf{aux}$ to a tree $r$ and the suffix root. It shows that $\mathsf{cm}\ne Z$ has a path of depth $\mathsf{dr}$ in $r$, and computes $\lambda$. It then excludes $`\mathsf{nf}_{e_0}`$ from $s$ or, if $\mathsf{sx}>0$, from the suffix tree of the sub-period of $\mathsf{cm}$. An init costs 94 / 118 hash calls, and $\mathsf{sx}$ more with suffix trees. A read costs $\mathsf{dg}+6$, which is 34 / 42.

Each operation selects at most one register, which it reads and writes. To be exported, a register must have had an odd number of loads, opens and inits, so at least one. Load, absorb and export test $`e_0,\mathsf{te}<2^{20}`$. The $\mathsf{sn}$ tree of the exported facts is a *cache page*, and the step's root is $\mathsf{sn}(\text{page},u)$, where $u$ is $Z$, the child's root, or in `mg` the $\mathsf{sn}$ node over both children's roots.

Three ids arrange these operations, for a *unit* of $\mathsf{un}$ epochs (Section A.8).

- `flat` has no child. It opens eight registers and makes $\mathsf{un}$ reads in each.
- `mg` has two children. It merges their pages, or keeps both.
- `tail` has one child. For each of four notes it runs an init, an absorb from depth at most 25, and $\mathsf{un}-1$ reads.

#### A.5.5 Aggregation

One application, $\mathsf{agg}$, merges, lifts and sorts. It opens each child's root as $\mathsf{at}(t_i,c_i)$ and applies the lift test to $c_i$, in the form given in Section BA.1. It joins the $t_i$ in a tree $u$, each node of which is $\mathsf{sn}(l,r)$ or, by a hidden bit, just $l$. It exports $\mathsf{at}(u,\mathsf{anc})$.

The sorting form, *Canon*, also has a list of values. Each climbs a fixed number of $\mathsf{sn}$ steps, and a one-hot vector picks a point of that climb, possibly its start, which must equal $u$. Canon joins these values in a tree of the same kind, and exports it in place of $u$. The verifier fixes their order and the tree's shape, by computing the root for itself. Idle children and values repeat a real one. A list of more than 2,048 is sorted in slices, by one Canon step each over the same eight children, and the slices are merged in order.

Section BA.2 lists the ids, with the children and the number of values that each accepts. The steps of shapes W and D stay with their maker, who finishes with `rel` for an aggregate, or with `top` and `seal` for a stamp.

### A.6 Spend authority

Circuits see a signature scheme only through a key digest and a verifier, so any scheme will do that meets these requirements.

- Its signer keeps only a seed. It is unforgeable under chosen messages with many users, with no limit on signatures below $2^{64}$.
- It has a binding 32-byte key digest $\mathsf{kd}$ and a fixed verifier circuit $\mathsf{Vf}$. It uses no proof key or fold key, and none of $`K_{\mathsf{fp}}`$, $`K_{\mathsf{fc}}`$ and $`K_{\mathsf{agg}}`$.
- Its keys are hashes of the seed, the path and the fixed text of $\mathsf{ver}$ (Section A.9.1), and never of the build. Its randomness also hashes the build digest, the message, $\mathsf{ak}$, and 256 bits that the device draws. The seed enters only $\mathsf{H2}$ and one call for transparent keys.
- On a given branch, $\mathsf{alg}$ fixes the parameter set. A replacement for $\mathsf{Vf}$ keeps the text and function that make keys, and puts an unused set id into all its proof keys and randomness.

**The preimage-proof signature** ($\mathsf{alg}=\mathrm{AP}$) is the default. Its $\mathsf{kd}$ is BLAKE3's `keyed_hash` of a fixed 60-byte block under the spend key $\mathsf{ask}$, and the device proves that it knows $\mathsf{ask}$. It follows rules A1 to A8 of [its analysis](../signing/preimage-proof-signature.md), which we write AP1 to AP8 to tell them from the device's rules in Section A.9.6. Its keys and randomness take one of the two derivations that end Section B.5, and $\mathsf{ver}$ says which. It uses that page's tighter set, for a round error of $2^{-132}$: 24 queries, and grinding of 10, 5, 7, 4 and finally 8 bits. The build digest covers the whole firmware, and the signature's hashes have their own keys for each parameter set, height and step. Through BLAKE3's public interface a signature check costs 330 hash calls, where that page counts 266.

**ML-DSA-87** is an option that a chain takes at genesis and carries in every later registry. The chain chooses one of two classes. Class F has standard keys. Class S, which has its own $\mathsf{alg}$, departs from FIPS 204's key generation in sharing one matrix seed $\rho$, and rests on Assumption $\mathrm{MU_S}$ (Section A.11). Both use the standard Sign and Verify in pure mode, on $\mathsf{msg}$, and the context is a fixed 5-byte tag followed by a zero.

- The key digest of Section BM.2 hashes the expanded public key, with a text that names $\rho$, the context and the layout. That text and the map from public keys to key words are fixed by a test vector, and never computed from the build. At enrollment, hosts recompute each member's $\mathsf{kd}$ from its public key, and in class S test that the key names the shared $\rho$.
- The seed of key generation is $\xi=\mathsf{H2}(\text{seed};\mathsf{path},\text{text})$, where this text names the parameter set, class, $\rho$, context, network key and layout. Keys sign only in APPROVE (rule A7 of Section A.9.6) and ATTEST.
- A signature's randomness is $\mathsf{H2}$ of a secret that belongs to the key, the build digest, $\mathsf{kd}$, $\mathsf{ak}$, $\mathsf{msg}$, fresh bytes, the device's 256 bits and the attempt's number.
- The signer runs Verify before it releases a signature. If SampleInBall needs more than 128 bytes of SHAKE output for its positions, the circuit has no witness, and it signs again.

The step `ml` checks one such signature: 11 Keccak permutations, SampleInBall, the norm, the hint's weight and the ring equation. It exports $\mathsf{sn}(\text{child's root},\mathrm{SIG})$, and since it is plain, it stays on the host. The step `mlw`, of shape C, hides it and is also private, and Pay or Sig imports the SIG. Sections BM.1 to BM.3 describe the circuit and the second accumulator value that it forces on every object.

**Thresholds.** A $t$-of-$`n`$ approval is $t$ hidden signatures, with no shared key and no rounds of signing. Since $\mathsf{msg}$ omits $\mathsf{ak}$, up to four policies can be met on one message.

**Either order.** The facts $d$ and $f$ never read $m$ or a signature, and $b$ never reads the anchor, expiry, pairs or fee. After the approval, the host runs the signer steps and Pay, or it releases $b$ for anyone to join to the rest. A renewal runs Pay again on the kept signatures or on $b$, and a rise in the fee to a higher rung runs it on the version's object (Section A.9.5). A joint renewal needs new facts $d$ from every party.

### A.7 Balance and co-payers

A WALK adds up values and needs no signature. It becomes an approved sum when it meets an OK that has $\mathsf{need}=0$, the same account keys and the walk's mask in its message. If one mask covers the whole list, Join does this within Pay, and tests nothing about $\mathsf{com}$ and $\mathsf{flo}$. Otherwise Part does it for each mask. A party merges its own masks unpadded, Edge adds all its pads at once, and Close cancels the parties' pads to give $b$. That $b$ is exported again through Pay before anyone but the parties sees it.

**The floor.** Co-payers may make payments in common, at the set of positions $\mathsf{com}$. Say that Alice and Bob each put in 6 toward a common payment of 10. Their shares are hidden, so a third party could take the spare 2 unnoticed. The *floor* prevents this, by barring every mask but $\mathsf{com}$ from taking out more than it puts in. The fee payer alone may gain, by at most $\mathsf{flo}-1$, and $\mathsf{flo}=0$ switches the rule off. So a finished walk must have $\mathsf{flo}=0$, or $\mathsf{cov}=\mathsf{com}$, or

```math
\mathsf{val}+\beta\,(\mathsf{flo}-1)<2^{63},
```

where $\mathsf{val}$ is taken before any pads, and $\beta$ is 1 if the step opens $a_F$ and 0 otherwise. Modulo $2^{64}$, this is a test of the sign bit. Theorem J1 says what it guarantees.

**A joint session** has $\mathsf{np}\le16$ parties, or 15 with a common payment, and lives in memory or in a throwaway file. Each party sends four times: a hello, a draft, its padded PART, and last its facts $d$. The first two exchanges agree on the transaction and give each pair of parties a key, from which they derive their pad.

The parameters $\mathsf{par}$ are the network, the branch id and the parameter text of Section A.9.1. The layout $\mathsf{lay}$ holds $\mathsf{np}$, $c$, the owner of every position, $\mathsf{com}$ and the party that makes it, $\mathsf{flo}$, $\mathsf{vbal}$, $X$, $\mathsf{dl}$, and a height $h_0$ with its block's hash.

[E3] The session's KEM, which $\mathsf{par}$ names, is the branch's DK under a key that is made for this session. From party $p$ to party $q$, its label is $\mathsf{B2}(\mathsf{sid},p,q)$, under a personalization of its own. The shared key is $\mathsf{Gh}(\mathsf{note};\mu,\text{label},\mathsf{dv},0)$. If decapsulation rejects, party $q$ takes the rejection key $F(r_0;\mathsf{rej},\text{label},\mathsf{ct})$ in its place.

**Hello** runs only on an act of the user, who states a net contribution. Before it reads anything private, it tests that $h_0$ is in $\mathsf{CH}$ and is one of the party's two newest default anchor heights (Section A.9.3), and that $\mathsf{dl}$ is the default for $h_0$. It chooses its inputs under the older of the two heights. It answers after a fixed time, though its answer shows whether the party can fund its contribution. It refuses unless:

- the party owns its label positions, and one party owns both $4c-4$ and $4c-1$;
- its inputs were recorded by $h_0$, and the wait of Section A.8 is over for the epoch $\lfloor\mathsf{dl}/E\rfloor$, whatever the inputs;
- each of its masks meets the floor; and
- the layout has at most 16 masks, counting $\mathsf{com}$, and needs at most 25 Asm steps when facts $d$ travel 19 to an object and $b$ is joined last.

Hello then hashes its whole view. The digest $V_0$ is $\mathsf{H2}$ of $\mathsf{par}$; $\mathsf{lay}$; $\mathsf{com}$ with its addresses, values and texts [E9]; $X$; the request id that it names, which is none for a first Build [E10]; the bit of rule Y3 (Section A.9.4); its positions; $p$; the fields of $V$; and its signers' indices. Its keys are every hedge key and a fresh $z$, and its secret, which stays in memory, is

```math
r_0=\bigoplus_{\mathsf{key}}F\big(\mathsf{key};\ \mathsf{role},\ F(\cdot\,;\mathsf{id})\text{ of each other key},\ V_0\big).
```

The word $\mathsf{role}$ names the place of a key, which is its account or $z$, and orders the identifiers of the others. Hello derives $(\mathsf{dt},\mathsf{dv})=F(r_0;\mathsf{kg})$, of which only the KEM reads $\mathsf{dt}$, and sends the 32-byte nonce $F(r_0;\mathsf{n})$ with $`(\mathsf{dv},\mathsf{sg},\mathsf{ek}_p)`$ [E3]. The session is the record $(r_0,\mathsf{par},\mathsf{lay},p,\text{plan})$, which is written once. Every later call recomputes $\mathsf{sid}$ and the party's own draft from it, and refuses under another $\mathsf{par}$. A session file answers as the record would for one stored $\mathsf{sid}$, or refuses. Any edit needs a new Hello, and a Hello after an approval is a retry (Section A.9.4).

**Draft** refuses unless the roster of hellos has $\mathsf{np}$ entries, with distinct nonces, distinct valid keys $\mathsf{ek}$, and the party's own hello at seat $p$. It sets $\mathsf{sid}=\mathsf{H2}(\mathsf{par},\mathsf{lay},\text{all the hellos, whole})$, and runs Build with $r=F(r_0;\mathsf{draft},\mathsf{sid})$. It sends its descriptors and the digests of its halves of delivery slots. To each peer $q$ it encapsulates a key $`K_{pq}`$, on a uniform canonical seed $\mu$ made from $F(F(r;\mathsf{glue});\mathsf{enc},q)$. The drafts fix $\mathsf{ctx}=\mathsf{H2}(\mathsf{sid},\mathsf{reg},\text{all the drafts})$, and with it $m$.

Before approving, each user compares all 32 bytes of $\mathsf{Gh}(\mathsf{show};\mathsf{sid})$ with every other co-payer, by some channel other than the session's relay. The maker of $\mathsf{com}$ derives its throwaway seed, $\theta$, $\mu_s$ and $\mathsf{out}$ as $F(F(r_0;\mathsf{com},\mathsf{sid});\mathsf{tag},\text{position})$ [E9]. It opens $\mathsf{com}$ to the parties on private links, and their hosts test it as a device would, by rule A5 of Section A.9.6.

**Gate** is local. It recomputes $m$ and $\mathsf{ctx}$, and refuses unless the party's own draft is the one received, the planned signatures verify for each of its masks, and every draft is complete. The edge between $p$ and $q$ is then $`(u_q,s_q)=k_{pq}(\mathsf{ed})`$, of 32 and 96 bytes, where

```math
k_{pq}(l)=F(K_{pq};\mathsf{ctx},p,q,l)\oplus F(K_{qp};\mathsf{ctx},q,p,l).
```

The party with the lower index in $\mathsf{lay}$ adds the pad.

**Release** needs block $h_0$ in $\mathsf{CH}$, and takes no input but the session and the drafts. It merges all the party's masks, with $\mathsf{com}$ for its maker, and adds an edge to every peer. Only that PART leaves, with its 16 tags in the clear. A party that runs Close uses its own released PART.

A party makes its fourth send only once $b$ has verified. It then releases its pairs, its halves of delivery slots and its facts $d$. The owner of the fee slot adds $f$, the fee, $`\mathsf{cm}_F`$ and the transparent signatures, and the maker of $\mathsf{com}$ adds its facts $d$. These must be at the anchor and default expiry $x\le\mathsf{dl}$ of one of the party's two newest default anchor heights $h\ge h_0$, and none of its inputs may have been spent. To renew, every party repeats this send.

### A.8 Sync

Sync gets a wallet the *exclusion path* of each $`\mathsf{nf}_j`$, which is its gap leaf in $s_j$ with the path to the root, and turns these into proofs. The rules aim to make what a wallet reads, and how long it takes, independent of its notes.

There is plenty of time. No version that shows $`\mathsf{nf}_j`$ is mined after $\mathsf{cl}(j)$, and another 4,043 blocks pass before a default Build needs that epoch. So nothing about $s_j$ is read or sent before the height $\mathsf{rd}(j)$.

Every wallet reads headers and whole bodies, or else the stream, in which case fetching a memo leaks. What it reads depends only on its range of heights and its mode. A scan starts at $\mathsf{cl}(j-1)-G+2$, for a $j$ with $\mathsf{cl}(j-1)$ below the wallet's birthday, and earlier epoch trees are not read. A new note's path in its append-only tree comes from the stream and the frontier at the start of the range.

**Mode W (whole-range sync)** is the default. Full nodes serve the level of each epoch tree whose nodes cover $2^{\mathsf{sw}}$ leaves, and that list gives the top of every path. The bottom depends only on the neighbors of $`\mathsf{nf}_j`$ in sorted order. So for each live note (defined below) and epoch, the wallet keeps a *sieve*: the number of values below the target $`\mathsf{nf}_j`$, and the $2^{\mathsf{sw}}$ nearest on each side.

- A sieve is registered before it is fed the first block of its epoch, or for $`\mathsf{nf}_{e_0}`$ the first block of the note's sub-period. It is dropped when the note's spend is 128 blocks deep. The targets are padded to a fixed number $\mathsf{Mn}$, and the padding is treated like the rest.
- For notes that have yet to arrive, the wallet buffers the values of the open sub-period and of the $G$ blocks before an epoch. That is the whole epoch if $\mathsf{sx}=0$, and otherwise about $2/2^{\mathsf{sx}}$ of it, plus 128 blocks.
- The buffer and sieves take only blocks whose stream digest matches, at a steady pace, 128 blocks behind the tip. If $\mathsf{sx}>0$, a longer lag serves as the buffer. It is $128+\max(2^{13-\mathsf{sx}},G)$ blocks, capped at the height $\mathsf{cl}(j)+128$.
- At $\mathsf{rd}(j)$ the wallet reads the whole list for the epoch tree and for every suffix tree. A tree over $n$ values, as counted from the stream, must have exactly $`\lceil(n+1)/2^{\mathsf{sw}}\rceil<2^{\mathsf{dg}-\mathsf{sw}}`$ digests. The wallet recomputes the padding, the all-ones path and $\mathsf{aux}$, from the suffix roots and the $r_j$ of its own scan. It accepts if the result is $s_j$, and gives the $T_j$ in the header's anchor. If $\mathsf{sx}=0$, it may instead compute $s_j$ from its buffer.
- It keeps the exclusion path of each live note that is unspent at $\mathsf{rd}(j)-128$. That is 99 / 126 kB per note per year, beside 2.8 / 3.6 kB for the evidence that an init needs.

**Mode C (service sync)** is an option that the user must choose. The wallet sends a service one list per live note, of its $`\mathsf{nf}_j`$ for the epochs being read, with the lists sorted by their first value. It mixes in decoys, called *virtual notes*. They derive from $\mathsf{vs}$, so hosts that hold less than $\mathsf{sak}$ (Section A.9.1) do not use this mode.

- [E2] Virtual note $i$ takes seven words, a key $k$ and heights of birth and death from $F(\mathsf{vs};\mathsf{virt},\mathsf{net},\mathsf{ver},\text{fixed text of the distribution},i)$. This omits the branch id, the id of DK, $\mathsf{reg}$, $\mathsf{Mn}$ and $\mathsf{un}$, so that an upgrade does not expose the decoys by changing them. Its $\lambda$ is $`\mathsf{KH}_{\mathsf{cm}}(\text{the words},[3])`$, and its nullifiers are made as usual. It is listed while $`\text{birth}\le\mathsf{tip}-128<\text{death}`$.
- No request names a $\mathsf{cm}$ or a suffix tree. So exclusion at $e_0$ uses the whole epoch tree, and every client reads and tests the all-ones path and the suffix root.
- The answer is an exclusion path for each value. How the lists are split among requests depends only on the range.
- The wallet tests every path, and reaches one verdict on them all.

The service still sees the ranges and the number of lists. It can recognize a repeated session, and link a session to a dropped version that showed one of its values. It can test whether an address is the client's by sending it a gift. And a client that widens its range, or starts to keep dust, marks out its virtual notes.

**Live notes.** A note is *live* if the host holds it, it has no spend that is 128 blocks deep, and it is worth more than the *dust floor*, which is the $`b_{\min}`$ of the branch that recorded it. Smaller notes are shown apart and never spent, unless a setting, "keep dust", makes them live. Notes are ordered by value and then by position in the chain, and of two notes of one value the earlier is the greater.

Every live note keeps its exclusion paths and the evidence of its birth for life, with no quota. A path is kept only if its gap contains the nullifier and its root links to $T_j$, and the evidence only if an init passes outside the circuit. An epoch is taken whole or not at all, and a session *settles* at the height that it reached, even if it refused something.

A host that runs out of room says so, and stops making default Builds. The user may then narrow the live notes to a *band* in the order by value and then position. A bound on value alone would not do, since gifts can all have one value. Notes that the scan credits as own outputs or change stay live, as do the inputs and heirs of logged entries (Section A.9.4). The rest are shown apart and lose their paths. Narrowing reads nothing, but it shows. A note becomes live at a host only at its birth or in a restore, and a host proves a spend only of a live note. So moving or widening the band, or changing "keep dust", takes a restore.

**Caches.** A host keeps one cache of proofs, in $\mathsf{Mn}/8$ cache pages of eight registers, which hold only NS facts. Section BS.3 explains the schedule, and Lemma K there shows that if the host has room for all its exclusion paths and has set no band, the choice of notes that hold registers affects only time.

- A new note opens an empty NS at $e_0+1$. It takes a free register, or else that of the least note by value and position, if it is greater. So a gift of equal value evicts nothing. A register is freed when its note's spend is 128 blocks deep.
- Epochs are grouped, from genesis, in units of $\mathsf{un}=13$ / $10$. When a unit ends, every page proves it with `flat`, and merges its ranges as a binary counter carries. A session ends by merging each page's prefixes and joining the pages, all with `mg`.
- An input is *old* if $e_0$ is below the epoch $b$ at which the cache has settled. During Build, before the anchor and expiry are drawn, *Ready* makes the old inputs' NOTEs, by a chain of one `tail` for every four and then `arr`. It does so whatever the expiry, and again if $b$ rises before the draw.
- An input with no register is first proved from its paths in a throwaway cache, before $h$ and $\mathsf{dl}$ are fixed. Build then starts afresh, and keeps that cache in case it must run again.
- To *rebuild the cache* is to prove the first $\mathsf{Mn}$ live notes from their paths, taking the greatest first in the order by value and position. This follows a new $\mathsf{reg}$, a loss of objects or a change of prover, or an act of the user.
- A host puts at most 64 spends in a version. It gives a delegated prover at most 32 inputs, in one object of rank 55, since Pick exports eight pages of four NOTEs. Both limits count new inputs too, so that a refusal shows no age.
- Cache pages are not hiding. They stay with their prover, who sees which notes a Build asks for. Only outputs of `arr` leave, each for one account, and delegated sync is per account.

Paths and sieves carry one label, which holds the height, the block hash, $\mathsf{sw}$, $\mathsf{sx}$, the dust setting, the band and the targets. Objects also carry $(\mathsf{reg},\mathsf{un},\mathsf{Mn})$. If the objects are void, the host rebuilds the cache and reads nothing. If paths or sieves are lost, or a note turns up that the scan did not find, it restores from the start of its scan.

[E8] Every session, with notes or without, renews the *session tag* $\tau$ that hedges the prover's randomness. The new tag is $\mathsf{H2}$ of the old one, OS bytes, fresh bytes, $\mathsf{reg}$, the mode, the branch, the session's start and end, the block hash, $\mathsf{sw}$, $\mathsf{Mn}$, $\mathsf{un}$, $T$ and a digest of the answers. It is kept outside the labels, and a missing tag is drawn afresh.

**The wait.** A wallet that could pay as soon as its own work was done would show how much work it had. So every wallet waits by a fixed schedule, in which $\mathsf{Mn}\le64$, $\mathsf{un}$ and the time $\mathsf{ts}$ of one step are constants of the branch. Section BS.3 gives the formula, and sketches why it hides up to $\mathsf{Mn}$ live notes in mode W.

1. Build, and every proof of a version, wait until $s_j$ has been served for all $j\le e-2$. Both modes wait for the full nodes' lists. Mode W waits until it has accepted them, and mode C also waits for its verdict.
2. They then wait $\mathsf{ts}$ for each step that the cache's schedule calls for over the range just read, with the counter started at epoch 0 wherever the scan began. For each epoch read, they add the time of $`2\,\mathsf{Mn}`$ paths and one padded pass of the sieves, with a sieve for every sub-period in use. If the objects are void, they add the steps from epoch 0 to where the cache last settled. The cache's height advances only when this time is up.
3. An unattended Build allows $`(\min(c,\mathsf{Mn}/4)+1)\,\mathsf{ts}`$ for Ready. A renewal's `tail` steps end before the tip reaches $x-14$.
4. After the steps that need no anchor (Section A.9.5), the wallet draws $h$ and $x$. If epoch $e-2$ is then unread, it reads it and repeats, whatever its inputs.

Payers can push a host past $\mathsf{Mn}$ live notes, at a cost of about $`5\,b_{\min}`$ for each, or about $`b_{\min}`$ for a miner. Its memory, its disk, its work on paths and the time of Ready then show the number and age of its notes, and it falls outside our claim of privacy.

### A.9 Keys, delivery, wallet and device

The ledger does not enforce these rules. They say how a wallet whose files may be lost receives, finds and makes payments, and how the device checks a payment that an untrusted host has laid out.

#### A.9.1 Keys

Every key is static, so there is no counter to lose. An account is described by

```math
\mathsf{ZA}=(\mathsf{net},\mathsf{ver},\mathsf{kind},\mathsf{idx},t,\mathsf{members}).
```

The *account version* $\mathsf{ver}$ names a text that is fixed forever. It gives the signature algorithm $\mathsf{alg}$, with its parameter set, matrix seed and context string, and also the key tree, hash mode, tags and derivations. This text, the KEM's text and the derivations below make up the *parameter text*. A host refuses to start unless its derivations reproduce a test vector that belongs to $\mathsf{ver}$. The index $\mathsf{idx}$ has 32 bytes. An account is either *shared*, or *single* with $t=n=1$ and $`\mathsf{idx}<64`$.

Each of the $n$ members is a triple $(\mathsf{kd},\mathsf{uw},\mathsf{vb})$. These values are all distinct, and the key digests $\mathsf{kd}$ rise. A member derives its keys, here and in Sections A.2 and A.6, from its seed and $\mathsf{path}=(\mathsf{net},\mathsf{ver},\mathsf{alg},\mathsf{kind},\mathsf{idx},t,n)$. The upgrade word $\mathsf{uw}=\mathsf{H2}(\mathsf{seed};\mathsf{uw},\mathsf{path})$ counts as one of the member's keys. The *view bytes* are $\mathsf{vb}=\mathsf{H2}(\mathsf{seed};\mathsf{view},\mathsf{path})$, where a shared account also hashes $t$ and all its members' keys.

| Key | Definition |
| --- | --- |
| Account id | $\mathsf{H2}(\mathsf{acc};\mathsf{ZA})$ |
| View seed; view root | $\mathsf{vs}=\mathsf{H2}(\mathsf{view};\mathsf{ZA})$; $\mathsf{vr}=F(\mathsf{vs};\mathsf{vr})$ |
| Nullifier secret | $\mathsf{nk}=\mathsf{H2}(F(\mathsf{vs};\mathsf{nk}),\mathsf{ak})$ |
| Incoming, change and outgoing keys | $\mathsf{iv},\mathsf{chg},\mathsf{ovk}=F(\mathsf{vr};\mathsf{tag})$, each under its own tag |
| Address key of own outputs | $`\mathsf{pk}_0`$, made as in Section A.2 from $\mathsf{ow}$ and the blind $F(\mathsf{chg};\mathsf{bl},\mathsf{ow})$ |
| Diversifier and detection keys | $\mathsf{dk},\mathsf{dt}=F(\mathsf{iv};\mathsf{tag},\mathsf{ow})$ |
| KEM secret | $\mathsf{sd}=F(\mathsf{dt};\mathsf{kem},\text{DK id})$ |
| Hedge key | $\mathsf{hk}=\mathsf{H2}(\mathsf{seed};\mathsf{hedge},\text{account id})$ |

The *DK id* names the KEM. It is one byte in an address, and in derivations it is $\mathsf{H2}$ of that byte, the KEM's text and its tables.

**Levels.** A host holds an account at one of several levels, and each gives those below it. Under the seed comes $\mathsf{sak}$, which is $\mathsf{ZA}$ with the members' public keys, and then the full viewing key $\mathsf{fvk}=(\mathsf{ak},\mathsf{nk},\mathsf{vr})$. That gives four separate levels: the proving key $\mathsf{pak}=(\mathsf{ak},\mathsf{nk})$, the pair $(\mathsf{ovk},\mathsf{ak})$ [E5], the pair $(\mathsf{chg},\mathsf{ow})$, and the incoming viewing key $\mathsf{ivk}=(\mathsf{net},\mathsf{ver},\mathsf{ow},\mathsf{iv})$. The last gives the addresses and the detection key $\mathsf{dtk}=\mathsf{dt}$.

**Hedge keys** enter a host's randomness, and a restore never needs them. A host without $\mathsf{hk}$ uses $F(\mathsf{vs};\mathsf{hedge})$. A host below $\mathsf{sak}$, and any prover or aggregator, stores a secret of its own, and draws a new one if it is lost. A step over several accounts, or on the host's cache, hashes all the hedge keys held, in sorted order.

**Enrollment.** ENROL creates a shared account of $n\ge2$ members. Its index hashes a 32-byte nonce from each, so nobody keeps a count of indices:

```math
\mathsf{idx}=\mathsf{H2}(\mathsf{enrol};\mathsf{pe},\text{sorted nonces}),\qquad\mathsf{pe}=(\mathsf{net},\mathsf{ver},t,n,\text{text}).
```

The text names the members and includes its length. The device does the following in one session, and starts again after any abort or change.

1. It reads $\mathsf{pe}$ and 32 fresh bytes from the host, and shows $\mathsf{pe}$ with "view all" and "1 of 2".
2. On approval it draws $z$ and sends its nonce, $\mathsf{H2}(\mathsf{seed};\mathsf{en},z,\text{host's bytes},\mathsf{pe})$.
3. It reads the nonces. If there are $n$ distinct ones, its own among them, it releases the member's keys, and otherwise a single failure.
4. It reads the list of members' keys, shows $\mathsf{pe}$ with "view all" and "2 of 2", and on a second approval releases $\mathsf{vb}$.

Outside ENROL, a shared member that is not in the host's $\mathsf{ZA}$ leaves the device only by an EXPORT marked "rebuild: view all". It goes to a host in the user's hands, which checks the account id. The $n$ seeds with their banners (Section A.9.6) rebuild $\mathsf{ZA}$, but seeds alone do not, so a shared account needs this further backup. A restore scans 8 single indices of every $\mathsf{ver}$ in one pass, and more if the user asks. Hosts warn above those 8.

**Addresses** derive from $\mathsf{ivk}$ and any 16-byte *diversifier* $\mathsf{dv}$. A wallet takes the default $F(\mathsf{dk};\mathsf{dflt},\text{DK id})$, or draws $F(\mathsf{dk};\mathsf{rnd},\text{DK id},\text{fresh bytes})$, or takes $F(\mathsf{dk};\mathsf{num},\text{DK id},\text{index})$ for an 8-byte index, which comes from the request and never from disk. Then

```math
\mathsf{bl}=F\big(F(\mathsf{dk};\mathsf{bk},\text{DK id},\mathsf{dv});\mathsf{bl},\mathsf{ow}\big),\qquad\mathsf{sg}=F(\mathsf{dt};\mathsf{sg},\text{DK id},\mathsf{dv}),
```

```math
\mathsf{body}=\big(\mathsf{ver},\mathsf{net},\text{DK id},\mathsf{dv},\mathsf{sg},\mathsf{Addr}(\mathsf{sd},\mathsf{dv},\mathsf{sg})\big).
```

The blind $\mathsf{bl}$ gives $\mathsf{pk}$, and the *fingerprint* is the 32 bytes $\mathsf{fp}=\mathsf{Gh}(\mathsf{au};\mathsf{pk},\mathsf{body})$, where $\mathsf{au}$ is just a tag, as in the cell design. The address is $\mathsf{pk}$, $\mathsf{body}$ and the first 16 bytes of $\mathsf{fp}$, and its short form $\mathsf{adr}$ leaves out $\mathsf{body}$. It is *payable* if those 16 bytes check, the network is ours, and the branch lists its $\mathsf{ver}$ and DK id. An ML-KEM key must also pass the check of FIPS 203. Addresses have no date, limit on their index or directory. They show $\mathsf{ver}$, and so the signature algorithm, to payers.

#### A.9.2 Delivery

A payee must be able to find a note, with its secrets, from its keys and the chain alone. So each cell has a *delivery slot*. It holds a KEM ciphertext $\mathsf{ct}$, two headers $\mathsf{hp}$ and $\mathsf{ho}$ that hide values, the payer's own record $\mathsf{out}$, and a memo $\mathsf{mem}$.

**The KEM.** Each branch has one [diversified labeled KEM](../delivery/cell-labeled-kem.md), called DK. All of an account's addresses share the secret $\mathsf{sd}$, and a ciphertext is bound to a *label* $\mathsf{ad}$.

- $\mathsf{Addr}(\mathsf{sd},\mathsf{dv},\mathsf{sg})$ is an address's public key $\mathsf{ek}$.
- $\mathsf{Enc}(\mathsf{dv},\mathsf{sg},\mathsf{ek},\mu,\mathsf{ad})$ is a ciphertext of fixed length, deterministic in a canonically encoded seed $\mu$.
- $\mathsf{Dec}(\mathsf{sd},\mathsf{ct},\mathsf{ad})$ returns $(\mathsf{dv},\mu)$, or rejects if re-encryption does not give $\mathsf{ct}$.
- $\mathsf{Lab}(\mu,\mathsf{ct},\mathsf{ad})$ returns $\mathsf{dv}$.
- $\mathsf{Fill}$ makes a filler ciphertext from random bytes.

We require a small failure rate, constant work, and no counter or limit on use. Even beside decryption oracles, a ciphertext and its note key must look like filler and a uniform key, and addresses must show only whether they share $\mathsf{ek}$. Beside a given $\mathsf{cm}$, a pair $(\mathsf{ct},\mathsf{ad})$ must belong to only one $(\mathsf{dv},\mathsf{sg},\mathsf{ek})$.

| KEM | Ciphertext, bytes | Address, bytes |
| --- | --- | --- |
| [Our diversified KEM](../delivery/lwe-diversified-addresses.md) on Module-LWE, with a Gaussian set (L34) | 1,488 | 1,507 |
| Wrapped ML-KEM-1024, with 8 classes of address (MK) | 1,616 | 1,667 |
| [The diversified KEM's eight-sample set](../delivery/lwe-diversified-addresses.md) (D87) | 2,384 | 2,563 |

With L34, a host refuses to generate keys or encapsulate until the self-test in Appendix A.3 of [the cell design](cell-design.md) has passed. A device encapsulates too (rule A2), but keeps no record of a pass. We take its firmware to be trusted and free of faults (Section A.9.6), so it does not run the test in a session. The test is run instead, with its slower forms, on each release of the firmware and each processor that runs it. A device that is trusted less repeats the quick form in every session, as the cell design's does.

**Notes.** An output's label is $\mathsf{B2}$ of its pad, and the fee slot's is $`\mathsf{B2}(a_{4c-4})`$ under another personalization. So the descriptors fix the labels, and the approval covers them.

A note of value $v$ is made from a *note key* $\mathsf{kn}$, with $\mathsf{rcm}=F(\mathsf{kn};\mathsf{rcm},\mathsf{pk},v,\psi)$. Its header is the 51 bits of $v$ and 13 zero bits, xored with $F(\mathsf{kn};\mathsf{pad},\mathsf{cm})$. Its memo is a text, padded injectively to 512 bytes and encrypted by SIV under $F(\mathsf{kn};\mathsf{mem})$, with $(\mathsf{ad},\mathsf{cm})$ as associated data. The procedure Open unmasks the header, requires the zero bits and recomputes $\mathsf{cm}$. Credit for a note ignores $\mathsf{out}$ and $\mathsf{mem}$, and a memo that fails its tag shows no text.

A *payment* takes its secrets from the outgoing key, so that the payer can find it again. Let $l$ be one of the payer's own label positions. Then

```math
\theta=F(\mathsf{ovk};\mathsf{th},a_l,\text{position},\mathsf{fs}),\qquad\mu_s=F(\mathsf{ovk};\mathsf{seed},\text{DK id},\mathsf{ad},\mathsf{adr},\mathsf{fs}),
```

```math
\mathsf{kn}=\mathsf{Gh}(\mathsf{note};\mu_s,\mathsf{ad},\mathsf{dv},\mathsf{pk}),\qquad\mathsf{out}=\mathsf{adr}\oplus F(\mathsf{ovk};\mathsf{out},\mathsf{ad},\mathsf{cm},\mathsf{fs}),
```

and $\mathsf{ct}$ is $\mathsf{Enc}$ on the seed $\mu_s$. To keep a record, the payer sets $\mathsf{fs}=0$. To keep none, it derives $\mathsf{fs}$ from the randomness $r$ of Section A.9.3.

An *own output* goes to $`\mathsf{pk}_0`$, with $\mathsf{kn}=F(\mathsf{chg};\mathsf{note},\mathsf{ad})$, an empty text, and filler for $\mathsf{ct}$ and $\mathsf{out}$. Idle positions $4j+2$ and $4j+3$ hold own outputs of value 0, which are never synced or sent to a service. [E6] A dummy's $\mathsf{rcm}$ and $\mathsf{pk}$ are $F(r;\cdot)$, with masks from $\mathsf{Ex}$, and unused headers, records and memos are filler.

The *fee slot* holds the change. Its $\mathsf{kn}$ is that of an own output, its $\mathsf{rcm}$ is $`F(\mathsf{kn};\mathsf{rcmF},\mathsf{pk}_0,w)`$, and the last $\mathsf{ho}$ is $[w]\oplus F(\mathsf{kn};\mathsf{pad},\mathsf{ad})$. The wallet credits $w-\mathsf{fee}$ exactly when $`\mathsf{cm}_F`$ recomputes. With several accounts, $w$ is the lesser of the change and the input of the slot's account, and $\mathsf{cap}$ follows from $w$. The remaining change fills one own output for each other account, up to that account's input.

**Scanning.** A wallet runs these trials on each cell of each validated block. A version in the mempool counts only as advice, and only if it passes rules K1 to K4 at the next height, and Check.

| Trial | What it does |
| --- | --- |
| In | With $\mathsf{ivk}$, runs $\mathsf{Dec}$, derives $\mathsf{pk}$ from $\mathsf{dv}$, and runs Open at $\mathsf{hp}$. It recognizes a mint by deriving $\mathsf{pk}$ from its $\mathsf{dv}$. |
| Own | With $(\mathsf{chg},\mathsf{ow})$, opens own outputs at $\mathsf{hp}$ and $\mathsf{ho}$. |
| Out | With $\mathsf{ovk}$, unmasks $\mathsf{adr}$, derives $\mu_s$, $\mathsf{dv}$ and $\mathsf{kn}$, and runs Open. |
| Sent | Holds if Out opens, $v>0$, and the pad recomputes from $\theta$ for some label position. |
| Spent | Holds if some $`\mathsf{nf}_j`$ of a held note occurs, tested on all of $`\mathsf{Base}_j`$ [E7]. |

The stream is enough for In, Own and Spent, which find all shielded funds. Out and Sent need whole bodies, and so do the seen entries of Section A.9.4 and rule Y1's test of pay descriptors. Credit is keyed by $(\mathsf{cm},e_0)$. The trial In runs under the KEM and the payable account versions of the block's branch, and the others under every account version. No $\mathsf{ver}$ or DK id ever leaves a wallet's table.

What a wallet downloads must not depend on what it finds. So the range, time and level of its downloads (whole bodies by default) depend only on its birthday, its cache height, the tip and a fixed setting. It takes all of the mempool or none. The *birthday* is height 0 unless the user enters one that was written down with the seed or banner, and no host infers it. Trials take constant work. Neither they nor the work on hits may cause traffic or delay a download, and no cap counts hits. No request carries a nullifier, position or txid, except to fetch a memo or in mode C. Optionally, a scan server holds $\mathsf{dtk}$.

**Disclosure.** The pair $(\mathsf{pk},\mathsf{kn})$ opens one output. An address with $\mu_s$ proves delivery if the address is payable, its fingerprint is one that the payee showed, $\mathsf{ct}$ and $\mathsf{kn}$ recompute, and Open accepts. ATTEST (Section A.9.6) makes proofs about payers and addresses.

**What a host keeps.** Apart from the proofs of Section A.8, a host has one *cache record* for each account, key level, birthday, download level and server, and parameter text. It holds a block hash and a function of the keys and the chain, which includes every transaction with an own input, output or transparent item. Transparent inputs need whole bodies. A record is checksummed and checked against headers, and has undo data for $\mathsf{fin}$ blocks. It is rewound to its newest block in $\mathsf{CH}$, counts as absent if it is bad, and is never overwritten from a chain of less work. One range of blocks, starting at the lowest usable record, serves all the host's accounts.

The log of Section A.9.4 is *advice*: any part of it may be lost, and it steers no download. A request's entries and sessions are deleted together, at their greatest $\mathsf{dl}+\mathsf{fin}$. An entry for a payment with no record drops its payees at $\mathsf{dl}$.

#### A.9.3 Build and defaults

Build turns a request into a *plan*, a payment laid out for approval. Its random choices all come from one value $r$, which hashes the whole intent, so a host that replays its random bytes does not reuse them for a different payment.

Build takes the accounts, their hedge keys, $\mathsf{CH}$, the request, the advice and fresh bytes $z$. The chain must have been read without gaps from the birthday, and the accounts must fit one call of APPROVE (Section A.9.6). The branch is that of the next block. Rules Y1 to Y4 of Section A.9.4 come first. Build then takes the fewest live notes (Section A.8) from those recorded by the anchor's block $h$, the greatest first in the order by value and then position, skipping the inputs of pending entries.

The *intent* $V$ is $\mathsf{H2}$ of:

- the branch id, the parameter text, the text of Build, $E$, $G$ and the hash of block $h$;
- every $\mathsf{ZA}$, the inputs $(\mathsf{cm},e_0)$, the request id that is named, the cancel bit and the bit of rule Y3;
- the masks, the account of the item at each position [E10], $\mathsf{com}$, $\mathsf{flo}$, $\mathsf{cap}$ and $\mathsf{dl}$;
- each payment's address, value and text, and whether it keeps a record;
- the change, $c$, $X$, and the transaction's lock time and expiry field (which is not $x$); and
- in a joint session, the layout and the nonces.

Then $r=\mathsf{Gh}(\mathsf{hedge};z,\text{every hedge key},V)$. From $F(r;\mathsf{tag},\text{position})$ come $\theta_0$, every $\theta$ not defined above, dummies, filler, $\mathsf{fs}$ and the order of the positions, which is uniform among the layouts that fit.

An own output has value only if its account has a real or transparent input here, and the owner's other accounts are paid by address. A payment is named in the mask that funds it. The lock time is 0, and so is the expiry field, except with transparent keys from another seed (Section A.9.6). Any change to the effecting data or the masks needs a new Build. The values $z$ and $r$, a prover's randomness, and any session for a payment with no record are never written to disk.

**Defaults.** Wallets share their defaults, so that these say little about who made a version.

- The anchor is that of block $h=8\lfloor(\mathsf{tip}-10)/8\rfloor$, and $x$ is the greatest value up to $h+G$ that rule K3 allows.
- The hidden deadline is $\mathsf{dl}=x+64$, for the $x$ of Build. It is $x+1{,}152$ for shared accounts, in joint sessions, or if the user asks. Hosts refuse $\mathsf{dl}\ge\mathsf{tip}+G+2E$, and never renew past $\mathsf{dl}$. As advice only, approvals unknown to a host may be live for $G+2E+128$ blocks.
- The fixed fee $\varphi$, paid through $\mathsf{vbal}$, is $`\varphi_0=(4c+\mathsf{nX})\,b_{\min}`$. The branch fixes the fee unit $`b_{\min}`$, and a rule that counts the units $\mathsf{nX}$ of $X$ from its sizes.
- The adjustable fee starts at 0, and its next two rungs (Section A.1) are $\varphi_0$ and $3\varphi_0$. For every kind of account, $\mathsf{cap}$ is the highest of the three that is at most $w$.

At a tip of 1,000, for example, $h=984$ and $x=1{,}087$. A single account has $\mathsf{dl}=1{,}151$, which leaves room for one later expiry.

A *bump* takes the fee to the next rung and keeps $x$. It needs an act of the user, and it shows. A *renewal* moves to a later $x$ and keeps the rung in the log (Section A.9.4), unless a bump rides on it. It happens once after the first release, at the tip in $[x-11,x-7]$ that $F(\theta_F;\mathsf{renew},x)$ selects, where $\theta_F$ is the fee slot's $\theta$. In a joint session it is called by the *holder* of $a_F$, the host that built that descriptor [E4].

So that every payment can be renewed, a first release needs $x+64\le\mathsf{dl}$, and otherwise Build runs again. With the default deadline, a single account's approval therefore dies if the default $x$ moves before the wallet draws its anchor (Section A.9.5). If $d\le64$ blocks pass between Build and the draw, this has probability $d/64$.

Whatever the account, no default release has an $x$ more than 64 above the least $x$ of any version of its txid that the host has released or read. Lone facts and other hand-offs do not count, and a later $x$ needs an act of the user. The holder of $a_F$ makes this test, and it alone releases, after logging $x$. So a delegated prover hands it each version's object, as does a *joiner*, who unites facts that others proved.

#### A.9.4 Retries

A payment may seem stuck, and the user may pay again from other notes. Should both be mined, the debt is settled twice, and no consensus rule objects. A retry is therefore *tied* to the first attempt: it spends one of the same notes, and at most one of the two can then be mined. The finer points handle the cases where that note is gone or another host made the attempt. The proposition closing this section states what the rules achieve.

**Entries.** A host logs each attempt as an *entry*, which is *empty* if it was built with no input. It holds:

- the request id, which is $F(r;\mathsf{rq})$ of the request's first build, and five bits: cancel, seen, sent, no record and unread output;
- the accounts, payees, txid, $a_F$, the descriptors of its mask, and its inputs, shielded and transparent; and
- the branch, the block hash, $h$, $\mathsf{dl}$, the greatest $x$ proved or read, and the least $x$ and highest rung of a version released or read.

Every signer's host logs the entry before APPROVE, on an act of its user, who is shown $\mathsf{dl}$ and the inputs. The host first runs the device's rules A1, A2 and A4 itself, and recomputes each input's $\lambda$ and each $\psi=\mathsf{pad}$. It checks that block $h$ is in $\mathsf{CH}$, that $h\le\mathsf{tip}-10$ and $\mathsf{dl}>\mathsf{tip}$, and that $`x\le\mathsf{dl}<x+2E`$ for the default $x$ of $h$. A deadline above the default needs an act of the user. In one atomic step with the logging, the host names entries afresh and reruns rules Y1 to Y4. A failure means a new Build. Each APPROVE writes its own copy of the entry. A copy is deleted early only if it is neither joint nor built here on a shared account, the device refused, no signature exists, and nothing was sent or read.

**What the rules see.** They read only the cache records, at own positions and transparent inputs, and the entries of the accounts in view. These are the accounts of the plan and of the named entries and, unless the plan is shared, joint or received, the owner's single accounts. A position is *logged* if it is in a logged mask under its txid. It is *own* if it is logged, its $`\mathsf{tg}_0`$ is the $`\mathsf{nf}_e`$ of a held note, or Sent opens it. The trial Own alone only gives credit. A version with an own transparent input is own too.

A version counts as read only if it is mined, or admitted as in Section A.10, by rules K1 to K4 and Check. If it has an own position but no logged txid, perhaps because a copy of the wallet made it, it becomes a *seen* entry. One that was read in a block is seen until it is $\mathsf{fin}$ deep. A seen entry is never empty, and has $\mathsf{dl}=x+2E-1$ and $h=x-2E-G$ for the least $x$ read. Its id is $F(\mathsf{vr};\mathsf{sid},\text{txid})$, which a request that names it adopts, and all the entries named join one id. Its inputs are skipped up to the greatest $x$ read, and after that are spent first. No entry's $h$ is above the tip.

**States.** An entry is *executed* if $\mathsf{CH}$ holds its txid. A wallet that reads only the stream looks instead for one version with its $a_F$, an input's nullifier and the $\mathsf{cm}$ of every logged pay position, and this is the only use of a peer's $a_F$. Otherwise the entry is *dead* at Build's $h$ if $\mathsf{dl}\le h$, its branch ends by $h$, or some $`\mathsf{nf}_j`$ of an input is a $`\mathsf{tg}_0`$ by $h$. A spent transparent input does not make it dead. Any other entry is *pending*.

An *heir* of an entry is a live note made by a transaction that spent one of its inputs or heirs. It must be at a logged descriptor of the logged txid, or be the $`\mathsf{cm}_F`$ of a transaction whose position $4c-4$ is own. An entry is *tied* if the new build spends one of its inputs or heirs.

A retry, like every rerun of Build, *names* all the entries of its request, apart from cancels. A received plan names only entries of its own accounts. It names a logged id only if the user confirms, having been shown the payees that differ.

**Y1 (already paid).** Refuse if a named entry is executed, or $\mathsf{CH}$ holds one of its logged pay descriptors. Refuse too unless its accounts have been read from their birthday or from its $\mathsf{dl}-2E-G$ (for a seen entry, from its $h$).

**Y2 (tie).** Spend all unspent inputs of the named entries, pending or not, that $\mathsf{CH}$ holds in the plan's accounts, taking notes only if they are live and were recorded by block $h$. If they do not fit, spend the first of each entry, in the order of positions and then of $X$. For an entry with none, spend its first unspent heir in those accounts by position, pending or not, waiting until block $h$ covers it. Unless the user waives it, wait while such a note is an input of a live version of an entry that is not named. Once $\mathsf{dl}\le h$ the user may skip all this, which counts as a waiver unless this host built the entry on single accounts. Then add notes as needed. Wait while a named entry is pending, not tied and not empty.

**Y3 (delegates).** If a named entry is neither tied, nor empty, nor dead at $h-\mathsf{fin}$, no host hands a signature or witness to a delegated prover. The plan and its sessions hold this bit and the hash of block $h$, and a rerun that sets the bit fails.

**Y4 (likely repeats).** This rule runs on every payment request, though only on entries if the wallet does not read whole bodies. It looks at pending entries that are not tied, at spenders of named inputs, and at *recent* transactions. These have an own position or own transparent input, and lie above the lesser of $h-G-1{,}152$ and the least named $h$. Refuse if:

- any of the three pays an $\mathsf{adr}$ or transparent script of the request or of a named entry;
- on a retry, such an entry or spender, or a recent transaction above the least named $h$, has an output that is neither read nor in $X$;
- on a retry, a spender is not an entry, or is a seen one;
- a seen entry is pending and not tied; or
- a cancel that is not dead has the request's id, or spends a named input or heir.

The payees of executed entries are read until $\mathsf{dl}$. Every hit is shown, and the user may waive those shown. An unattended host may waive a class of hits by a setting, though never a hit on a spender of a named input, and it then skips no seen input.

**Canceling.** A cancel pays no one. It has its request's id, and names all of that request's pending entries and no other, also when it is built again. It spends what rule Y2 finds, never waits, and shows the entries that are not tied and any that are executed. A prover can hold it off until $\mathsf{dl}$. Conversely, a co-signer can invalidate a pending version, by replaying its dummy or own descriptor under another approval.

**Proving.** The procedure Prove turns an approved plan into a version. It stops if $\mathsf{CH}$ holds any $`\mathsf{nf}_j`$ of an input or spends a transparent input, if $h$ is below Build's, or if the log holds a later entry of the same id, not a seen one, with another txid. It waits until the tip is 15 below the greatest $x$ proved or read for a tied entry. It runs Build again if Build's block has left $\mathsf{CH}$, the next block is outside the branch of $m$, or $x>\mathsf{dl}$. It tests and writes the log in one step, and gives a delegate no $\mathsf{hk}$, $\mathsf{ct}$ or $\mathsf{mem}$. Logging an entry drops the other sessions that it names, and logging a cancel also drops those to which it is tied.

**What a retry excludes.** The next result uses the theorems of Section B.3. Call an account *own* if the host holds it and devices sign for it, and a txid *approved* if a device signed a mask of it for an own account.

**Proposition (retries).** Take one branch, and give every valid chain, and every object that the host has checked, the hypotheses of Theorems F and O, and of Theorem B for the own accounts, with no collision within or between $\mathsf{H2}$ (and so $F$) and $\mathsf{Gh}$, in the sense that Theorem B gives. Let every approved plan come from a host that follows Sections A.3, A.7, A.9.2 and A.9.3 and reads whole bodies, though its files may be lost, copied or rolled back, and its random bytes replayed. Suppose that these hosts put no fee slot, and no output to an own account, under a key of their own, and that no joint session, named by $(r_0,\mathsf{sid})$, has two approved txids. Let the build $\mathcal{B}$, on a host that logs and reads its entries as this section says, pass rules Y1 and Y2 at block $h$ of $\mathsf{CH}$, with no waiver, and name an entry $\mathcal{A}$ that is not empty and has another txid. Let $\mathcal{B}$ not be a cancel.

- (a) If $\mathcal{A}$ is tied, no valid chain holds both txids.
- (b) Otherwise no valid chain that holds block $h$ of $\mathsf{CH}$ holds the txid of $\mathcal{A}$.

*Proof.* We use two facts. First, a txid fixes $L$ and $X$, and each descriptor has one opening. So every version of a txid spends the same notes and transparent coins, and a chain spends each of these once (Theorems D and O).

Second, two approved plans that have a descriptor or pad in common at own positions have the same txid. Equal descriptors have equal masks $s_a$, and equal pads have equal $`(\mathsf{rnd},s_{\mathsf{pad}})`$, so the two positions have the same $\theta$. For a payment, $\theta$ fixes a label descriptor $a_l$ of the same mask, and we pass to that position. Every other $\theta$ at an own position is a value of $F(r;\cdot)$, since the positions of $\mathsf{com}$ are under a throwaway key. So the plans share $r$. Outside a joint session $r$ fixes $V$, and the plan is a function of $V$ and $r$. In a joint session $r$ fixes $(r_0,\mathsf{sid})$, and the hypothesis applies.

(a) Let a chain $C$ hold the txid of $\mathcal{B}$. If $\mathcal{B}$ spends an input of $\mathcal{A}$, the first fact is enough. Otherwise it spends an heir $n$, made in $\mathsf{CH}$ by a transaction $\mathcal{T}$. We show that $C$ holds the txid of $\mathcal{T}$. As in Theorem S, $n$ is a created note of $C$, made by some transaction $\mathcal{T}'$, and its $\mathsf{cm}$ fixes its kind and $\psi$.

If $n$ is at a logged descriptor, then $\mathcal{T}$ is a plan of the host's, and $\psi$ is its pad, made with an own $\mathsf{au}$. If $n$ is the $`\mathsf{cm}_F`$ of $\mathcal{T}$, position $4c-4$ is logged or shows the nullifier of a held note, since Sent opens no label position. By Theorem A(a), $\mathcal{T}$ is again such a plan. The party that owns $4c-4$ owns the fee slot, so $\psi=a_F$ has an own $\mathsf{au}$. In both cases $\mathcal{T}'$ shows $\psi$, as a pad or in $L$. Theorem A makes $\mathcal{T}'$ approved, with $\psi$ at an own position, and the second fact gives it the txid of $\mathcal{T}$. The fee and expiry of the versions play no part.

So $C$ holds a transaction that spends an input of $\mathcal{A}$ or an older heir. By induction it holds the txid of a transaction of $\mathsf{CH}$ that spends an input of $\mathcal{A}$. Rule Y1 says that this txid is not that of $\mathcal{A}$, and the first fact applies.

(b) By rules Y1 and Y2, $\mathcal{A}$ is not executed and is dead at $h$, and its branch has not ended. Suppose that $\mathsf{dl}\le h$. A logged entry with an input has a spend or $a_F$ in its mask (rule A3), so its versions are mined at heights above $\mathsf{dl}-2E-G$ and at most $\mathsf{dl}$ (Theorem Y, rule K3, and the bound $`\mathsf{dl}-x<2E`$ in a spend or fee fact). For a seen entry, the fee fact puts every expiry within $2E-1$ of the $x$ that was read, so the heights lie above its $h$ and are at most its $\mathsf{dl}$. The host has read that range in $\mathsf{CH}$, and a chain through block $h$ shares it. Suppose instead that a nullifier of an input is a $`\mathsf{tg}_0`$ by $h$. Then another txid has spent that note in the shared blocks (Theorem U), and the first fact applies. ∎

Hence an entry that is not empty and is dead at $h-\mathsf{fin}$ is never mined. A later death, by contrast, can be undone by a reorganization that drops block $h$. Rule Y3 and the tests of Prove then confine the facts of $\mathcal{B}$ to anchors descending from block $h$, and clause (iii) of Theorem V assumes that no party can move them elsewhere. The proposition protects only a retry that names the first attempt. If the log is lost, only the seen entries and rule Y4 remain.

#### A.9.5 Release rules and views

A proof's bytes hide its history, but its type, its anchor and its timing could still show it. These rules aim to make them the same for everyone.

**What leaves a party.** Only the types in the rank table leave, each at its id and rank. A hand-off has no kept child root and no cut, and a hand-off of facts $d$ carries the default anchor. Wallets never merge or seal their own versions, and `ml` objects never leave the host. Nor do the keys of an edge, so no delegate runs Edge.

NOTE and NS, which show $k$, stay among the account's hosts and provers, as do caches, OK, WALK and an unpadded PART. Pick re-exports them at their fixed ranks, with only the named facts, and with one account per object. A prover without $\mathsf{nk}'$ gets such an object or no child. Links within an account are keyed from $\mathsf{hk}$ or $\mathsf{fvk}$, and chains of steps keep the layouts of Section A.5.3.

**The order of work.** Build fixes $\mathsf{dl}$. The wallet then finishes every step that needs no anchor: caches and their joins, SIG, OK, PART and $b$. For more than one cell, a prover that makes all the facts of a version joins $b$ and the NOTEs in one object, which stays with it. Only then does it *draw* $h$ and $x$. Facts proved earlier are used if they carry that $h$ and $x$, and otherwise are proved again, with no new approval. What remains for $c=1$ is Pay. For more cells it is the earlier cells, proved over that object, and Pay, in $\lceil(c-1)/2\rceil+1$ steps. This work is padded to a fixed time for each $c$, of under 8 blocks. So signing and proving in either order makes the parties independent, but does not shorten the delay. Answers with a PART, facts $d$ or an attestation leave a fixed time after the last approval, or after $b$ arrives.

Renewals and bumps go the same way. The holder of $a_F$ makes a bump from the newest version's object, with no new $d$ and no fourth send (Section A.7). It lifts to the newest $h\le\mathsf{tip}-10$ with $8\mid h$ whose default is still $x$, and that counts as the default anchor here. It first tests that the object's anchor is in $\mathsf{CH}$, at a height $h'\le h$ with $8\mid h'$ whose default is $x$, and it takes the next rung above the object's fee. With fewer than 32 blocks left, a bump rides on the renewal or is not made. A joiner lifts to its own default $h$ before its last Pay, and the fourth send is repeated if $x$ is not the default for that $h$. In a renewal, all parties keep the $h$ of the call.

A *session file* holds the openings, the signatures or a proof of $b$, and the newest version's object. If it is lost, Build runs again.

**Who sees what.** The builder, the co-signers' hosts and a delegated prover of the whole of Pay hold $\theta_F$, and that prover sees $m$ and all the openings. They can renew up to $\mathsf{dl}$ and bump up to $\mathsf{cap}$. Viewers, and the provers of spends and of earlier signatures, lack $\theta_F$ if the host's randomness is fresh or $\mathsf{hk}$ is hidden. That they then cannot renew or bump rests on Theorem V, which is partly a sketch and partly assumed. A prover of signatures sees all $t$ keys with their indices, $\mathsf{ak}$ and $m$, and can link every txid that it serves. The link to the device shows $\lambda$, and so the spent $\mathsf{cm}$.

#### A.9.6 Device

The host may lie, so the device recomputes every descriptor that it signs for, and shows the user where the money goes. Suppose that a host spends 9 of the user's money, pays 6 to a shop, and diverts the other 3 to an output that it does not show the device. Fees aside, the screen says that 9 go in, 6 go to the shop and nothing is kept, which leaves a *rest* of 3. The user must take that rest as gone. Theorem B turns such a screen into a bound on the loss.

The device stores a seed of 256 uniform bits, and generating, importing or wiping it starts on the device. No derived value or refusal reaches the host before the user acts. The firmware is trusted and free of faults. It reads a request once, as a stream, computes over exact integers, pages no memory to the host, and shows the host's text escaped and marked. Its append-only table lists networks, and branch ids with their constants, payable account versions, DK id and dust floor.

A *reference* names an account. For a single account the device reads nothing more. For a shared one the host supplies $\mathsf{ZA}$, which must be well formed and list the device's own member. The account's *banner* shows $\mathsf{net}$, $\mathsf{ver}$, the kind, $\mathsf{idx}$, $t$ of $n$, the member's seat and the account id. A shared $\mathsf{idx}$ appears only in SHOW and EXPORT, and is written down with the banner.

- SHOW displays a reference's banner and $\mathsf{ZA}$. Given also a branch, it displays the fingerprint of an address, if that is payable. Either the host gives $\mathsf{dv}$, or the device draws it, marks it as new and releases it on approval.
- EXPORT releases on approval one of the levels of Section A.9.1, from $\mathsf{sak}$ to $\mathsf{dtk}$. With $\mathsf{sak}$ it adds $\mathsf{hk}$.
- An EXPORT marked "rebuild: view all" needs $n\ge2$ and $\mathsf{idx}\ge64$. It shows $\mathsf{net}$, $\mathsf{ver}$, $\mathsf{idx}$, $t$, $n$ and $\mathsf{H2}$ of any list of keys. It releases a shared member's keys, or $\mathsf{vb}$ for a list read before.

Spend keys sign only in APPROVE and ATTEST. Transparent keys sign elsewhere only if $c=0$, and the signing code then computes the empty digests itself.

**APPROVE** takes references, a transaction, a mask, $\mathsf{com}$, $\mathsf{flo}$, $\mathsf{dl}$ and the data for the openings. The references are one shared account, or up to four single accounts of this seed. For each, the device keeps two sums, $\mathsf{in}$ and $\mathsf{kept}$. Write $u=4c-1$ for the position of the fee slot.

**A1 (frame).** The references share a network, and the branch id, $\mathsf{ver}$ and $\mathsf{alg}$ are in the table. A shared reference has $n\ge2$ and $\mathsf{idx}\ge64$, and keys come from the seed and path. We require $1\le c\le60$, $`0<\mathsf{mask}<2^{4c}`$, $`\mathsf{com}<2^{4c}`$ and $`\mathsf{dl}<2^{32}`$, and $\mathsf{com}=0$ if $\mathsf{flo}=0$. Every $v$, $w$, $\mathsf{cap}$ and $\mathsf{flo}$ is at most $\mathsf{MAX}$, as are the running sums of transparent inputs and of transparent outputs. The device recomputes $m$. For this it reads $\mathsf{vbal}$, $L$ and $X$ in full. It reads whole, and at its index, every half of a delivery slot that serves a pay, own or fee position of the mask or of $\mathsf{com}$. It reads everything else as digests.

**A2 (openings).** Every position $i$ in the mask has a declared type and reference, and every reference occurs. The device recomputes the descriptor, with the reference's $\mathsf{ak}$ as $\mathsf{au}$, and checks that it equals $L[i]$.

| Type | Position | What is recomputed | Effect |
| --- | --- | --- | --- |
| Spend | $`i<u`$ | A descriptor with $y=1$, from $(\lambda,\mathsf{dl},\theta_0,s_a,v)$ | Adds $v$ to $\mathsf{in}$ |
| Dummy | $`i<u`$ | A descriptor with $y=2$ and $v=0$ | None |
| Pay | $4j+2$ | $\theta$, from a label position in the mask; $\psi=\mathsf{pad}$ from $\theta$; the label; then $\mu_s$, $\mathsf{ct}$, $\mathsf{kn}$, $\mathsf{rcm}$, $\mathsf{cm}$, $\mathsf{hp}$, $\mathsf{out}$ and $\mathsf{mem}$ | Is *named* on the screen |
| Own | $4j+2$ or $4j+3$, below $u$ | $\psi=\mathsf{pad}$ from $\theta$; $\mathsf{kn}$, $\mathsf{rcm}$, $\mathsf{cm}$ and its header | Adds $v$ to $\mathsf{kept}$ |
| Fee | $u$, which takes no other type | $\mathsf{kn}$, $\mathsf{rcm}$, $\mathsf{kF}$, $\mathsf{fo}$ with $\mathsf{dl}$, and $\mathsf{ho}$ | Adds $w-\mathsf{cap}$ to $\mathsf{kept}$ |

A payment needs a payable address and a text of at most 510 bytes, and $\mathsf{Enc}$ must succeed. The fee slot needs $u-3$ in the mask and $\mathsf{cap}\le w$, and $\mathsf{cap}=0$ if $u$ is not in the mask. The sum $\mathsf{kept}$ counts only values above the dust floor, the branch's $`b_{\min}`$. The host supplies $\lambda$, $\theta_0$, a spend's $s_a$, a dummy's id, $\mathsf{fs}$ and every $\theta$ but a payment's.

**A3 (transparent items).** Suppose that $u$ is in the mask. The lock time and expiry field must be 0, and every transparent output must have an address script, and is named. If there are transparent inputs, the reference of $u$ must be single, and each input must be a single-key input at that account's index, with a change flag and address index that the host gives. They are added to that reference's $\mathsf{in}$, shown apart and signed. The value $\varphi\ge0$ is shown as the fixed fee. Anything else is refused. If $u$ is not in the mask, $X$ is neither counted nor signed, and $\varphi$ counts as 0. If the rest is then positive, $\mathsf{vbal}$ and every transparent output are shown, marked "not only for you".

**A4 (several accounts).** With several references, $\mathsf{kept}\le\mathsf{in}$ for each.

**A5 (co-payers).** If $\mathsf{flo}\ne0$, there must be no transparent input, the mask and $\mathsf{com}$ must be disjoint, and the mask's net value must meet the floor of Section A.7. Every position in $\mathsf{com}$ has the form $4j+2$. The device recomputes it as a payment, from a given address, canonical $\mu_s$, $\theta$, $\mathsf{au}$, $\psi$, $v$ and text of at most 510 bytes. Here $\mathsf{Enc}$ must succeed, but $\mathsf{out}$ is not checked. The line is marked "made, not only for you; its maker can prove this payment". Every transparent output must have an address script and is shown, and $\mathsf{vbal}$ less their sum is shown as $\varphi$, though rule A6 subtracts $\varphi$ only if $u$ is in the mask. The screen says that the rest goes only to these lines, the transparent outputs, $\varphi$ and, up to $\mathsf{flo}-1$, the fee payer.

**A6 (screen).** For each reference the screen shows the banner, $\mathsf{in}$, $\mathsf{kept}$ with its count of notes, and the named lines. A line gives the fingerprint or transparent address in full, the value and the text, and says "no sent record" if $\mathsf{fs}\ne0$. Then come $\varphi$, a "fee up to" $\mathsf{cap}$ more, and

```math
\mathsf{rest}=\mathsf{in}-\mathsf{kept}-\mathsf{named}-\varphi-\mathsf{cap}.
```

A *dust line* gives the part of the rest that is own value at or under the dust floor. An honest Build leaves at most $w-\mathsf{cap}$ there, or one such change per party. Last come the branch id, "valid to height $\mathsf{dl}$" with a date (or "no deadline" if the mask holds neither a spend nor $u$), the lines of $\mathsf{com}$, $\mathsf{flo}-1$, $m$ and $\mathsf{msg}$.

**A7 (approval and signing).** The device runs one session at a time, from idle and with its memory cleared. A button press counts only if it begins, in this session, after its page has been shown whole for a fixed time with the buttons up. This also holds for EXPORT, ENROL, SHOW and ATTEST.

The device first reads the references, the scope of the approval, $c$, the branch id and the number $K$ of named lines. That number includes the transparent outputs, and is checked at the end. Named lines may be paged, each marked "$`k`$ of $K$, not signed". Reads and pauses follow only the declared types. A failed check blanks the later pages, and is reported once, at the end, after a button press. The closing pages repeat the banners, and hold all other lines and the sum and count of the named ones. Signing takes another gesture. The device then draws and fixes its randomness, reads nothing more from the host, and runs twice from the seed, with the checks of rule AP8 (Section A.6). If the runs agree, it releases a signature on $\mathsf{msg}$ for each reference, and one for each transparent input of rule A3.

**The user's duties.** A screen protects only a user who checks it.

- **U0.** Compare every banner with the one written down, and check an old one before writing down a new account.
- **U1.** Approve only if the whole screen is acceptable by itself. Each approval may pay, and spend its whole cap, until $\mathsf{dl}$ is 128 deep in a view other than the host's. Refuse a $\mathsf{dl}$ more than $G+1{,}152$ above a tip read elsewhere, except at the user's own request. Co-signers compare $\mathsf{msg}$ and the named lines.
- **U2.** Before the first use of a shared account, all members run SHOW, compare the account id, $t$ of $n$ and their seats, and keep a checked copy of $\mathsf{ZA}$.
- **U3.** Compare fingerprints and transparent addresses in full with the payee's, and not through the host. A payee attributes a payment by a $\mathsf{dv}$ marked as new, or by a memo from a checked body. The subject and text of an ATTEST come from the verifier, and name it.
- **U4.** Keep the seed, the banner and a shared $\mathsf{ZA}$. Approve a rebuild only against the seed's own banner. Repeat duty U2 whenever a banner is written anew. A seed that ran outside a conforming device counts as leaked.

With $\mathsf{flo}=0$ a positive rest is gone, and is accepted only as a dust line at or under the dust floor. With $\mathsf{flo}\ne0$ it is accepted only if the lines of $\mathsf{com}$ together are exactly this deal (payees, text and total), there is no transparent output, and $\varphi$ and $\mathsf{flo}-1$ are the agreed fees. Screens are never netted against each other, and two approvals that show the same $m$ can both take effect. More kept notes than references are accepted only if the user asked for them.

Transparent keys from another seed need $a_F$ under a host's key, and an expiry field equal to $\mathsf{dl}$. That is visible, so there $\mathsf{dl}=x+1{,}152$ for every kind of account, and never more.

**ATTEST** proves control of a payment or an address. It runs the payment circuit on a made-up list $L'$ of descriptors, under a digest that is no transaction's sighash. It takes a reference, a kind, a subject, a 32-byte $\nu$ from the verifier, and a text. The device says "not a payment", and signs with a full mask, $\mathsf{com}=\mathsf{flo}=0$ and

```math
m'=\mathsf{B2}(\mathsf{attest};\text{branch id},\text{kind},\text{subject},\nu,L',\text{text}).
```

[E1] The list comes from Build, whose $V$ is $\mathsf{H2}$, under the tag $\mathsf{attest}$, of the branch id, the parameter text, the text of Build, $\mathsf{ZA}$, the kind, the subject, $\nu$ and the text. Ids, $\mathsf{rcm}$ and $\mathsf{kF}$ are $F(r;\cdot)$, and no label is used. Zero outputs with fresh ids pad the list to a cell, and the host supplies the $\theta$ of each added descriptor. The object is Pay in shape C, at the hand-off rank 103. There are two kinds.

*PAYER* has the subject $(\text{txid},i,a_i)$. The device recomputes $a_i$ as a payment of the reference with $\mathsf{fs}=0$, and shows it. The list holds $a_i$, a spend descriptor of the same value and a fee descriptor of value 0, both under $\mathsf{ak}$ with fresh ids, and $\mathsf{vbal}=0$. The verifier checks the bundle fact $b'$, with $L'[0]=a_i=L[i]$ in the mined txid, where $i$ is the position at which it opened its own note. This shows control of that position's $\mathsf{au}$, and not who funded it. For a payment in common only its maker has that control, so the terms of refund and delivery go in that payment's text, and take precedence over PAYER.

*ADDR* has as its subject the fingerprint for a given $\mathsf{dv}$. It spends an imaginary note $`\mathsf{cm}^*`$ to that address's $\mathsf{pk}$, of kind 0 and value 1, with $(\mathsf{rcm},\psi)=\mathsf{Gh}(\nu,\text{subject},\text{text})$. The list holds this spend and a fee slot, with $\mathsf{dl}=w=\mathsf{cap}=0$. The anchor has $k=0$, an $r_0$ over the one leaf $`\mathsf{cm}^*`$, and $\mathsf{Gh}(\nu)$ as its last field, and its $T$, its other $r$ and its $W$ are $Z$. Also $x=0$, $\mathsf{vbal}=1$ and the fee is 0. The verifier checks the whole root of the version: three facts $d$, $f'$ and $b'$.

### A.10 Relay and aggregation

Each version is relayed along with its individual proof, letting a miner fall back on it. Aggregates serve purely as a cache, cutting proving work but not traffic. These rules belong to policy, not to consensus. No theorem on safety assumes them, but Theorem P(c), on privacy, assumes honest relays, aggregators and miners, and an honest maker of the block proof, who keeps its inner steps to itself. We have no bound on stalls, liveness, fetches or messages.

**Versions.** A message is one body, its anchor and its own object, at the id and rank of the rank table. Before it consults any cache, a relay tests the sizes, the rank and the rung, that $8\mid h$, and that $x$ is the default for $h$. It admits the version if:

- it passes Check, rules K1 to K4 and K6, and the relay policy on $X$, at the next height;
- its transparent inputs are mined, and $\varphi\ge\varphi_0$;
- $h$ is at least 10 deep and at least 24 blocks remain before $x$, unless the version is returning after a reorganization; and
- every record that shares a tachygram, $a_F$ or a transparent input with it yields.

An admitted version leaves a *record*, which lasts until its $x$ even if the version is displaced or evicted. A record *yields* to the same txid on a higher rung, with the same or a later $x$. It also yields to a later $x$ once it has fewer than 12 blocks left, or 16 for another txid, though not to a lower rung while its version is pooled.

Eviction draws versions in proportion to the bytes of body and object, divided by $\varphi+\mathsf{fee}$, and an evicted version returns only if there is room. A version that fails only on time is held or sent again. A record goes when a block kills its version. An object is kept while it is pooled and for 18 blocks more. At 100 transactions per second we compute 9.6 GB of mined objects, and 10.3 GB with those that wait (Appendix D).

The rules for versions have open faults of liveness. An attacker with many identities can stall a $\mathsf{vid}$, though not a renewal's, which is unpredictable without $\mathsf{kF}$ because $x$ enters the mask of $`\mathsf{cm}_F`$. The peers that a relay has chosen to fetch from can stall versions. An evicted version is barred by its own record. A relay's limits count versions and not cells. And a cancel loses to a renewal that is already being held.

**Aggregates** are pulled and not gossiped, and they admit or evict no version. A message holds sorted $\mathsf{vid}$ values, cuts, an anchor and an object, with $n\le2{,}048$ positions. The listed versions fill the positions that are not cuts, in txid order, and the tree over the positions is that of rule K1. A receiver refuses a message that lists a version outside its pool. The object's *name* is its id, its rank and the root that the receiver computes from the message. Anyone can turn a dead version into a cut for free, and a merge takes any anchors in $W$.

But live versions can be cut too, so one proof could be sent as $n/2$ different messages. To stop this, a receiver first restores every cut that equals the $\mathsf{vd}$ of a pooled version. It then takes an object with a new name exactly when it has the id and rank that the rank table gives for $n$, it passes Check, the live versions, restored ones included, rise strictly in txid, at least half of the positions are live, the anchor's height is at least $x-255$ for every live $x$, and at least 64 of the live versions are in no aggregate that it holds of the same or a higher grade. So no aggregate of fewer than 64 versions is relayed. Without the test of order, one pooled version sent as many cuts would count once for each. For a name that it holds, the receiver makes only that test and the test of the rank for $n$, and a list with more live versions replaces the one that it has. Failures are cached by name, $n$ and bytes, and charged to the sender.

A *planner* chooses what to merge. It takes an aggregate only if that adds at least 64 wanted versions and half of its positions, or adds a version whose own object the planner lacks. It drops block proofs and anchors outside $W$, and merges low ranks first. It computes depth and rank before it proves, and uses the versions' own objects if they would not fit: a tree's depth, plus 3 for each merge above it, must not exceed the depth of Canon's slots (Theorem R(c)). Hand-offs of $b$, $f$ or facts $d$ go directly to their joiner.

**Makers** of aggregates and block proofs take the default anchor of Section A.9.3, which is the newest that rule K2 admits in the next block, whatever the anchors of the children. They hedge their randomness with a secret key, keep their inner steps to themselves, and drop dead versions by Canon. After a reorganization they merge again from the kept objects, and a version that only its miner held is sent again by its wallet.

Hence a miner rebuilds its block proof at every new tip, through the steps `wc`, `dn`, `top` and `seal` (Section BA.2). [Computed from the prototype's timings](../../code/systems/hash-node-design/compare.out), this costs 1.4 core-seconds for up to 2,048 versions, and 3.9 for 7,500. Each second of this delay forces around 1.3% of blocks, which arrive every 75 s, to carry no version. The miner that found the latest block can start early. A second stamp on at most four versions is quick, at 0.7 s, and this gives makers a motive to place late versions in such a stamp.

A block proof needs the wide prover, which in the prototype needs AVX-512 and GFNI. A miner without that prover takes block proofs whole, and no rule pays their suppliers. It can take several only if it assigns their lists itself, since otherwise one conflict leaves it with a single supplier.

### A.11 Assumptions

The arguments given witnesses need few of the assumptions below. Most enter with extraction through the recursion, or with privacy.

**Hashes**

- Under public keys, nobody finds a collision of keyed BLAKE3, or a preimage of $Z$ or $\mathsf{max}$. Supply integrity and spend authority rest on this, and spend authority also needs collision resistance of $\mathsf{B2}$. BLAKE3's designers target 128 bits, and we assume this for these keyed calls. Against quantum attackers we assume the generic cost of a collision, about $2^{85}$ queries.
- Keyed BLAKE3 is a PRF, for the masks of nullifiers and $`\mathsf{cm}_F`$, for randomness, and for the key of the preimage-proof signature. We assume this also for many users, for quantum attackers and above 128 bits, as in Section 5 of [the standard mode](cell-standard-blake3-mode.md).
- $\mathsf{KH}$ acts as an oracle on a value that is never shown. This hides dead cuts at relays, and $\theta_0$ in Theorem V(ii).
- **M0.** Beside the concrete BLAKE3, the hashes $\mathsf{H2}$, $\mathsf{Gh}$ and $\mathsf{B2}$, the header hash and the call for transparent keys are random oracles that no circuit evaluates. Masks, keys and identifiers rest on this. The ML-DSA circuits evaluate Keccak, so with them M0 fails, and the privacy results that use it cover no user.
- For privacy, the greatest probability $\mu$ of any one value of a commitment is about $2^{-256}$. Collision resistance gives only about $2^{-128}$, at which the bound is $2^{-26}$, or all but vacuous if a $\mathsf{pk}$ is hidden. The hash terms of Section BP.7 have numerical values only in its ideal model M.

**Soundness** (Section B.5)

- **BV, FC, RBR.** One byte-level verifier serves every role, the circuits are correct, and every shape has the stated round-by-round error.
- **FOLD.** The fold in the circuit is sound.
- **IH.** The random-oracle heuristic holds at each of the 256 ranks (282 with the ML-DSA circuits), as in [the tower theorem](../recursion/tower-theorem.md). To count attacks by input length, it must also cover long inputs, such as those of Merkle roots, that share a prefix.
- **IM.** A similar step leads to the model in which we count bits, as in Section 2 of [the quantum tower theorem](../quantum-proofs/tower-quantum-theorem.md).
- **TD.** The preimage that is the simulation trapdoor is hard to find.

**Hiding** (Sections B.6 and BP.1)

- **TD′, EC.** That preimage exists, and so does a public valid input for each id and rank that travels, and for `top`.
- **(C), IMP.** On every valid input the honest assignment satisfies the step's circuit, for all pads. Appendix B proves this, given BV, for circuits that are compiled from well-formed gate programs, and Assumption IMP is that the code realizes them.
- **(PWI), (U).** The interactive proof is perfectly witness-indistinguishable, and its leaves are uniform. Section B.6 takes these from [our study of statistical unlinkability](../zero-knowledge/unlinkable-reproofs.md) and its adaptations.
- A step aborts with probability at most $\mathsf{ab}$, and two hiding runs give the same string with probability at most $`P_{\mathsf{obj}}`$.
- **VAL, SYM, CLK, FIT, SID.** Chains are valid, wallets follow the rules of Section BP.8 and use their values only as Section BP.2 describes, time shows nothing, no step refuses on private data within the limits LIM of Section BP.2, and co-payers compare their session id.

**Signatures, delivery and people**

- The signature is unforgeable. For the preimage-proof signature, this takes one more heuristic step, one-wayness of its key map (OW in [its analysis](../signing/preimage-proof-signature.md)), and the last proposition of Section B.5, which takes atomic sessions on the device and a registry without the ML-DSA circuits. For ML-DSA-87 it is the claim of FIPS 204.
- $\mathrm{MU_S}$, for class S only. ML-DSA-87 stays unforgeable for many users who share the matrix seed $\rho$, with the concrete SHAKE.
- Clauses (ii) and (iii) of Theorem V, on who can make further versions of a payment, are assumed.
- The KEM meets the requirements of Section A.9.2, and SIV is secure authenticated encryption. The secrecy of notes, memos and links between parties rests on them.
- The rules for transparent items hold (rule K6), and their signatures are unforgeable. This protects transparent inputs, and keeps a txid that has one from being mined twice.
- Unpaid archives exist, for a restore. The firmware is honest and users keep duties U0 to U4, for spend authority.

### A.12 Limits of the specification

This section sets no rule.

1. Within one branch, the defaults and the bounds that rule K8 places on $G$ are tested at every tip. Retries that name their entries are covered by the proposition of Section A.9.4, whose hypotheses include one branch, no waiver, and hosts that read whole bodies and put no fee slot or own output under a key of their own. What rule Y3 achieves rests on clause (iii) of Theorem V, which is assumed. For rule Y4, cancels, Prove's 15-block wait, relay and the reset of rule K8, there is no theorem.
2. The rules differ from those of [the lattice-node design](lattice-node-design.md) in several details. Among them, $\mathsf{msg}$ is signed without $\mathsf{ak}$, and $\mathsf{dl}-x$ is below $2E$, where that design has 2,048.
3. The bound for ENROL is proved for classical attackers, under the hypotheses of the enrollment lemma in Section BP.4.
4. Where we tie a retry to its inputs, rule TK of the lattice-node design makes the pad a token that can be mined only once. Here a pad would then repeat, with the same message and mask. It is open whether that fits Theorem P and Lemma C of [the standard mode](cell-standard-blake3-mode.md).
5. The privacy theorem (Theorem P) is a sketch, for wallet rules that differ from this text in six points. Section BP.8 lists them, and sketches the extension under further hypotheses.
6. Beyond $\mathsf{Mn}$ live notes on a host, funds stay spendable, at 64 notes per version. A host without room must go band by band, with a restore for each. But time, memory and disk then show the number and age of the notes. So 65 gifts, at about $`325\,b_{\min}`$, put a host outside the privacy theorem, and enough of them can stall it (Appendix D).
7. The values of $\mathsf{Mn}$, $\mathsf{ts}$, $\mathsf{un}$, $\mathsf{sw}$, $`b_{\min}`$ and $\mathsf{nX}$ are parameters, as are the paddings, the byte limits and the distribution of virtual notes. So are tags and byte formats, for which the prototype makes one choice.
8. **The prototype departs from this text.** These departures bear on a figure or a theorem.
   - *Ledger.* It uses a placeholder for $X$, with an ideal signature, and implements no upgrades. The timed blocks use the intervals as specified. The complete list of payments is mined with real proofs at $E=32$ and $G=8$, with the remaining intervals reduced in scale, and also at the specified intervals with a stand-in for the proof system. The background values used to fill those blocks come without proofs. Validators store every value and sort as they apply a block.
   - *Proofs.* The digest $\mathsf{reg}$ is computed on every start-up and never compared with a constant. The relay pool has no peer layer, and it discards an object as soon as its version is mined. Its planner tests ranks before it proves, but finds a tree that is too deep only when a step refuses.
   - *Randomness.* The step hashes the inputs that Section A.1 lists, in the two forms of rule E8. But hosts and aggregators pass it no hedge key, fresh bytes, view or session tag, so hiding steps depend solely on the bytes from the OS.
   - *Keys and device.* The signer follows derivation (b) of Section B.5, and the firmware's digest is that of the running program's file, without the libraries that it loads. Builds that differ only in a library are kept apart only by the bits that the device draws. If that source is stuck, they sign one message with the same masks, which reveals the key when the library alters the challenges. An ML-DSA signature hashes no fresh bytes from the host, and hosts take a member's key digest from its device. The device implements rules A1 to A6, two runs and the ENROL derivations, but not SHOW, EXPORT, ATTEST, the other checks of rule AP8, or the sessions and pages of rule A7.
   - *Wallet.* There is no log, and there are no retries, session files, renewal tips, bands or labels on the sync state. Joint payments run without Hello, Draft and Gate, and the keys between co-payers are taken from the KEM under a different label. The wallet does not follow rules E1 to E5, E7 or E9. It has no session tag for rule E8 and no $V_0$ for rule E10.
   - *Time.* Waits and paddings are calculated but never performed, and none of the code runs in constant time. The ledger's wallet draws $h$ and $x$ ahead of the steps that do not require an anchor. The order of Section A.9.5 is executed in a separate workflow.

## Appendix B. Theorems and proofs

The main theorems (Sections B.0 to B.8) and the privacy theorem (BP) come first. The other four parts describe the prototype, with the lemmas that each piece needs: the recursive step, sync (BS), aggregation (BA) and ML-DSA-87 signatures (BM).

### The main theorems

Throughout there is one chain and one branch, so $\mathsf{reg}$, $E$ and the trees are fixed.

#### B.0 Results

**Given witnesses** (Sections B.2 and B.3), every fact of every accepted version is true (Theorem F). Single spend, supply integrity of the shielded pool, uniqueness of notes and deadlines follow (Theorems D, S, U and Y). These can fail only through a collision of keyed BLAKE3 or a preimage of a fixed constant, each under a single public key. Spend authority (Theorem A) also needs the signature and $\mathsf{B2}$. The bound on loss per approval (Theorem B) adds honest firmware and the user's duties, and its parts on finding outputs again exclude collisions within or between $\mathsf{H2}$ and $\mathsf{Gh}$, and need a KEM that rarely fails, with the hashes that derive its keys and randomness read as oracles.

**Through the recursion** (Sections B.4 and B.5), for a registry without the ML-DSA circuits, ranks bound the depth by 255 if the circuits are correct (Theorem R). The price is that a release cannot be proved again with the same public part, and Lemma Id shows what that costs. Theorem T then extracts in a straight line, as [the cell design's transfer theorem](cell-transfer-bounds.md) does. Because even a wallet proof has hidden children beneath it, the theorem takes one heuristic step for each rank, 256 in place of 13, besides those for the signature and the fold. Granting these steps, BV, FC, RBR and IM, we compute 120.0 classical and 58.4 quantum bits for supply integrity at $2^{40}$ cells, or 123.3 and 60.2 if IH covers shared prefixes. The classical bound never falls below about $2^{-39}$, nor the quantum bound below about $2^{-35}$. These figures leave scanning out of the honest work.

**For privacy** (Section B.6), a release is statistically close to a distribution that its public part fixes. This holds for every hash, given true randomness, no faults, (C), (PWI) and (U) (Theorem P0). A step could still refuse on private data, through a depth, a rank or the abort of an inner step, and we assume that none does. An honestly made stamp then hides its history (Theorem H), though several stamps show their partition. In a body, descriptors, pads and note commitments are hidden in model M0 by Lemma C of [the standard mode](cell-standard-blake3-mode.md), while nullifiers and $`\mathsf{cm}_F`$ also need the PRF. Theorem P, which is a sketch, puts these together, with a simulator that uses the trapdoor branch.

#### B.1 Model

The proofs of Sections B.2 and B.3 repeat one move: two parties have computed the same digest, so they hashed the same input. We gather the ways in which this can fail into one event, and then argue as if the hash were injective.

**The event Col** occurs if the inputs evaluated by validators, honest parties or steps include:

- two with the same output under the same public key of $\mathsf{KH}$;
- one with the output $Z$ under the key for $\mathsf{st}$, $\mathsf{cm}$, $\mathsf{ep}$, $\mathsf{ec}$, $\mathsf{nt}$, $\mathsf{wn}$, $D$ or $\mathsf{ed}$, or with the output $\mathsf{max}$ under $`K_{\mathsf{cm}}`$; or
- a collision of $\mathsf{B2}$, with the personalization read as part of the input.

Preimages of $Z$ matter because $Z$ stands for whatever is absent: $`T_{-1}`$, an anchor's fields that are not yet recorded, empty leaves and unused slots of the ring.

Kinds of value that can meet at one position differ in length or in a fixed word (Sections A.1 and A.2). So outside Col, the digest there has one kind and one opening. Of the nullifier key $k$, and the masks of $`\mathsf{nf}_j`$ and $`\mathsf{cm}_F`$, we use only that they are functions of their arguments.

**The chain.** A version of epoch $j$ can be mined at the heights $`I_j=[\mathsf{cl}(j-1)-G+2,\ \mathsf{cl}(j)]`$, and we assume $G\le\min(192,E/2)$. An anchor is *canonical* if it is the chain's first anchor or that of one of its blocks. A *link* is an output of $`\mathsf{KH}_{\mathsf{ec}}`$, and it is canonical if it equals $T_j$ for some $j\ge0$.

**Facts** mean what Section A.2 says, and only a spend depends on its context $P$. A spend asserts three things: its *openings*, with its pair of nullifiers and its ranges; *inclusion*, that $\mathsf{cm}$ had been recorded in $`\mathsf{Base}_{e_0}`$ by $P$; and *exclusion*, that $`\mathsf{nf}_j\notin\mathsf{Base}_j`$ for $e_0\le j\le e-2$. It can be true only if $P$ is an output of $`\mathsf{KH}_{\mathsf{ep}}`$. A prover is free to invent an anchor, so if $P$ is not canonical, a spend asserts only its openings.

The facts about history are conditional in the same way. A NOTE or NS speaks about the chain only if its last link is $`T_{\mathsf{te}-1}`$.

With the optional suffix trees, exclusion at $j=e_0$ covers only the values recorded from some sub-period on. That sub-period is read from the path of $\mathsf{cm}$, and is no later than the one in which $\mathsf{cm}$ was recorded.

**Truth** is the least relation that obeys the four rules of Section A.1, with all their hashes evaluated. We write $P'\le P$ if $P'$ is "none", if $P'=P$, or if $P$ is opened under $`\mathsf{KH}_{\mathsf{ep}}`$ and $P'$ is a leaf under its $W$.

**A derivation** is a finite tree of steps, with their witnesses, in which no step uses the trapdoor branch. The context $P'$ of an import is the anchor of the $\mathsf{at}$ node on its path, or "none" if it passes no such node. Beyond recomputing digests, the steps of Section A.5 make nine checks on which the proofs rely.

- **H1.** If an opaque import has a context $P'$ other than "none", the nearest $\mathsf{at}$ node above it in the export has an anchor $\mathsf{anc}$ with $P'\le\mathsf{anc}$.
- **H2.** The same holds of a newly proved spend, and $\mathsf{anc}$ is opened.
- **H3.** Paths in $r_j$, $s_j$, the suffix trees and the $`\mathsf{KH}_{\mathsf{gx}}`$ tree over their roots, $W$ and $\mathsf{kr}$ have constant depth. A suffix tree is read only if $\mathsf{sx}>0$.
- **H4.** Packed words are range-checked where they are made and where they are read. Also $e=\lfloor x/E\rfloor$, $`0\le\mathsf{dl}-x<2E`$, and values are at most $\mathsf{MAX}$.
- **H5.** Let $k$ be the anchor's open epoch. For a new note, the choice of one of $`r_{k-1}`$, $r_k$ and $`r_{k+1}`$ fixes $e_0$, and $`e-e_0\in\{0,1\}`$. For an old note, $`k-\mathsf{te}\in\{0,1\}`$ picks $T$ from the anchor, $\mathsf{te}\ge e-1$ and $e_0\le e$, and the imported NOTE has the step's own $\lambda$, nullifier key and $e_0$.
- **H6.** Signers come at rising indices, and a new policy is opened only when $\mathsf{need}=0$. Also $t\ge1$, $\mathsf{au}\ne Z$, and each signature has the policy's $\mathsf{alg}$.
- **H7.** Parts are merged or closed only if they have equal $(M,D,n_1)$ and disjoint sets $\mathsf{cov}$ of positions. A finished part has $\mathsf{cnt}\ge1$, the counts add, and $b$ needs $\mathsf{cnt}=n_1=\mathsf{pos}\le240$.
- **H8.** Pads are handled as described before Lemma Pad.
- **H9.** An opened position has the fee slot's type $y=3$ if it is the last of the list. Otherwise it is a spend ($y=1$) or an output ($y=2$), a dummy being an output of value zero.

#### B.2 Trees of facts

Our goal in this section is that every fact under an accepted stamp is true. The first two lemmas tie a prover's paths to the real chain.

**Lemma W (canonical values open to the chain's data).** Outside Col, the following hold.

- (a) An opening of a canonical anchor has the chain's fields. A path of the constant depth under $r_j$, $s_j$, $W$, the suffix root of epoch $j$ or one of its suffix trees ends at the chain's leaf.
- (b) If $`\mathsf{KH}_{\mathsf{ec}}(T',s)=T_j`$, then $j\ge0$, $`T'=T_{j-1}`$ and $s=s_j$. No link equals a field that is not yet recorded.
- (c) If $P$ is canonical and $P'\le P$ is not "none", then $P'$ is $Z$ or a canonical anchor no later than $P$.

*Proof.* Compare the prover's hash calls with the validator's, level by level. Equal outputs under one key have equal inputs, and the depth says which call is the leaf. Unrecorded fields and $`T_{-1}`$ are $Z$, which no link equals. ∎

**Lemma G (gaps).** Let $s_j$ be the epoch tree of rule K5, on the list $`0=y_0\le y_1\le\cdots\le y_{n+1}=\mathsf{max}`$. Outside Col, if a leaf $(\mathsf{lo},\mathsf{hi})$ under $s_j$ has $`\mathsf{lo}<x<\mathsf{hi}`$, then $`x\notin\mathsf{Base}_j`$. The all-ones path leads to the last leaf $(\mathsf{max},\mathsf{aux})$, and so to the final $r_j$. An output of $`\mathsf{KH}_{\mathsf{cm}}`$ with a path to $r_j$ is in $`\mathsf{Base}_j`$, and was recorded at the height that the path names. Likewise, a gap around $x$ under suffix tree $u$ shows that $x$ is not among the values recorded from sub-period $u$ on.

*Proof.* By Lemma W(a), each path ends at one of the chain's leaves. The test $`\mathsf{lo}<\mathsf{hi}`$ excludes the padding $(0,0)$ and the last leaf, so $`(\mathsf{lo},\mathsf{hi})=(y_i,y_{i+1})`$ for some $i$. Every listed value is at most $y_i$ or at least $`y_{i+1}`$. A suffix tree has the same form. ∎

The next lemma says that truth passes down a tree, which justifies imports and cuts, and forward in time, which justifies lifts.

**Lemma N (inversion and monotonicity).** Outside Col, suppose that $y$ is true at $P$ and has been evaluated as an $\mathsf{sn}$ node, an $\mathsf{at}$ node or a fact. Then it is true by the rule for that kind, with those arguments. Also, if $y$ is true at $P'$ and $P'\le P$, then $y$ is true at $P$.

*Proof.* We have $y\ne Z$, so the rule that makes $y$ true exhibits an input under $`K_{\mathsf{st}}`$. This equals the evaluated input, whose length and first byte fix its kind.

For the second claim, only spends need an argument. A true spend makes $P'$ an output of $`\mathsf{KH}_{\mathsf{ep}}`$, so $P'$ is neither "none" nor $Z$, and $P$ is such an output too. If $P$ is canonical, then $P'$ is canonical and no later, by Lemma W(c). Inclusion stays true, and exclusion does not mention the anchor. ∎

The co-payers' pads pass through two stages. Edge takes an unpadded part with the sum $z$, a party $p$, and one bit for each party $q$. If the bit is on, the *tag* $g_q$ is $`\mathsf{Com}_{\mathsf{ed}}(u_q;s_q)`$, and word 0 of $u_q$ is added to $z$ when $p\le q$ and subtracted otherwise. If it is off, $g_q=Z$. Edge outputs the field $p+1$ and $`\mathsf{row}=\mathsf{KH}_{\mathsf{row}}(g_0,\ldots,g_{15})`$. Close then reads a matrix of tags that is symmetric by its wiring and has $Z$ on the diagonal. For each $i$, it either takes one padded part of the party $p=i$ whose $\mathsf{row}$ is the digest of row $i$, or requires row $i$ to be all $Z$.

**Lemma Pad (pads cancel).** Outside Col, the pads of the parts that Close takes sum to 0 modulo $2^{64}$.

*Proof.* A row that is matched with a part equals that part's tags. If the entry $`g_{pq}`$ is $Z$, no pad was used for it, since a commitment is never $Z$. This covers the diagonal. Otherwise neither row $p$ nor row $q$ is all $Z$, so each is matched with exactly one part. Both parts had their bit on, opened the tag to the same value, and used it with opposite signs. ∎

**Lemma I (steps preserve truth).** Outside Col, the root of every derivation is true in the context "none".

*Proof.* We use induction on the derivation. The root of NULL is $Z$, and a step that only joins or wraps exports its children's roots. Lemma N, applied down its path, makes each import true in its context. If the step recomputes the import, that fact holds on the step's own words (check H4). An export is built by $\mathsf{sn}$ and $\mathsf{at}$ from $Z$, children's roots, opaque imports and new facts. Opaque imports stay true by check H1 and Lemma N, which leaves the new facts.

- *History.* Init and each read move from $T$ to $`\mathsf{KH}_{\mathsf{ec}}(T,s)`$, show a gap under $s$, and count $\mathsf{te}$ up by one. Init also shows inclusion at $e_0$. If the last link is $`T_{\mathsf{te}-1}`$, then Lemma W(b), applied backward, makes each $s$ the tree of the epoch at which it was counted, and makes an imported $T$ canonical at its own $\mathsf{te}$. Lemma G then gives the claim of NOTE or NS. Absorbing an NS needs the same $(\lambda,k)$, and the same epoch and link where the two ranges meet. The later range shows that this link is canonical, and then the earlier range applies. Beside its page, a step keeps only its children's roots, which are true in the context "none".
- *Actions and fees.* The openings are recomputed. Let a spend's anchor be canonical. For a new note, Lemma W(a) makes $\mathsf{cm}\ne Z$ a leaf of $`r_{e_0}`$, and there is no epoch to exclude. For an old note, the picked field is a link, so it is $`T_{\mathsf{te}-1}`$ with $\mathsf{te}\ge e-1$. The NOTE fact gives inclusion and exclusion, since $\lambda$ fixes $(\mathsf{cm},e_0)$.
- *Signatures.* A SIG means that the signature check passed, so if $\mathsf{kd}$ is the digest of an honest key, the scheme's verifier accepts. Each OK keeps the invariant that the nonzero policies among $`\mathsf{ak}_2,\mathsf{ak}_3,\mathsf{ak}_4`$ are met, and that $`\mathsf{ak}_1`$ has $t-\mathsf{need}$ signers at rising indices below $\mathsf{last}$ (check H6). A filler leaf cannot pass for a key, since its length differs.
- *Balance.* In a WALK, $D$ chains $\mathsf{pos}$ positions from $Z$. The set $\mathsf{cov}$ holds the $\mathsf{cnt}$ positions that were opened, each with a nonzero $\mathsf{au}$ among the walk's policies, and $\mathsf{val}$ is their signed sum modulo $2^{64}$. An unpadded PART is a set of finished walks over one $D$, with disjoint $\mathsf{cov}$ and the sum $z$. Each of them meets the floor, and has an OK with $\mathsf{need}=0$ for its policies and the message on $(m,\mathsf{cov},\mathsf{com},\mathsf{flo})$, where $M$ fixes $m$, $\mathsf{com}$ and $\mathsf{flo}$.
- *Bundles.* The fact $b$ comes from one walk that covers every position, or from parts with $\mathsf{cnt}=\lvert\mathsf{cov}\rvert=n_1$, whose pads cancel by Lemma Pad. All the walks concern one list of descriptors. For $Z$ is no output of $`\mathsf{KH}_D`$, so chains with the same $D$ have the same length and the same entries.
- *Aggregation.* A wide merge opens each child's root as $\mathsf{at}(t_i,P_i)$ with $P_i\le\mathsf{anc}$, so the $\mathsf{sn}$ tree $u$ over the $t_i$ is true at $\mathsf{anc}$. Canon takes descendants of $u$ by $\mathsf{sn}$ steps, so any tree over them is true at $\mathsf{anc}$ too. Pick and Keep export the child's root or its descendants by $\mathsf{sn}$ steps. Both exports are true in the context "none".

Stages that are fused into one circuit compose. ∎

**Theorem F (accepted facts are true).** Suppose that every accepted stamp has a derivation, and that Col does not occur. Then the facts $d_i$, $f$ and $b$ of every accepted version hold at its stamp's anchor, on the arguments that the validator used. Cuts in the tree would not change this. Moreover, no value occurs twice in one $`\mathsf{Base}_j`$.

*Proof.* The validator evaluates $\mathsf{at}(\mathsf{tree},\mathsf{anc})$ down to these digests, taking any cuts as opaque words. Lemmas I and N give the first claim.

A value under $`K_{\mathsf{cm}}`$ has one kind and one opening, so a repeat is two nullifiers or two note commitments. Equal nullifiers have equal $\lambda$, and so equal $\mathsf{cm}$, $\mathsf{rcm}'$, $\mathsf{pk}$, $\mathsf{bl}'$, $\mathsf{ow}$, $\mathsf{nk}'$ and $k$. The two spends then have the same $`\mathsf{tg}_1`$. Equal commitments have the same kind and $\psi$, so they are two outputs with the same $`\mathsf{tg}_1`$, two change notes or two mints. In each case the set $\mathsf{Fwd}$ of rule K4, which rule K7 applies to mints, refuses the second throughout $I_j$. ∎

#### B.3 Given witnesses

From true facts we now derive what users care about. Every theorem in this section has the hypotheses of Theorem F.

##### The ledger

A spend in epoch $e$ shows $`(\mathsf{nf}_e,\mathsf{nf}_{e+1})`$. Two spends of one note in the same or neighboring epochs therefore share a value, which validators catch. If they lie further apart, the later one has proved that the earlier one did not happen.

**Theorem D (single spend).** No note $(\mathsf{cm},e_0)$ is named by two accepted spends.

*Proof.* As in Theorem F, the note fixes every $`\mathsf{nf}_j`$. Let the spends have the epochs $e_1$ and $e_2$, and be taken by validators in this order (rule K4), so that they are mined at heights $t_1\le t_2$.

- If $e_2=e_1$, they have the same $`\mathsf{tg}_1`$, which is in $\mathsf{Fwd}$.
- If $e_2=e_1+1$, the second's $`\mathsf{tg}_0`$ is the first's $`\mathsf{tg}_1`$, which stays in $\mathsf{Fwd}$ through $\mathsf{cl}(e_1+1)\ge t_2$.
- If $e_2=e_1-1$, the second's $`\mathsf{tg}_1`$ is the first's $`\mathsf{tg}_0`$, which stays in $\mathsf{Bw}$ through $\mathsf{cl}(e_1-1)\ge t_2$.
- If $e_2\le e_1-2$, then $`t_2\le\mathsf{cl}(e_1-2)<t_1`$, which is impossible.
- If $e_2\ge e_1+2$, then $`\mathsf{nf}_{e_1}\in\mathsf{Base}_{e_1}`$ and $e_0\le e_1\le e_2-2$, against exclusion. With suffix trees and $e_1=e_0$, the nullifier was recorded after the one occurrence of $\mathsf{cm}$, so it lies in the suffix that was read. ∎

**Theorem S (supply integrity).** After any prefix of the chain, the value minted, less the sum of $\mathsf{vbal}+\mathsf{fee}$ over the accepted versions, equals the value of the created notes that no accepted spend names.

*Proof.* The fact $b$ opens each descriptor in the same way as its $d_i$ or $f$. All terms of its sum are below $2^{51}$ in size, by those facts and rule K1, and $`241\cdot2^{51}<2^{59}`$. So the equation modulo $2^{64}$ holds over the integers: spends less outputs less $w$ equals $\mathsf{vbal}$. The change note holds $w-\mathsf{fee}$.

By inclusion, a spend names an earlier member of $`\mathsf{Base}_{e_0}`$. By Theorem F that member is a true nullifier, output, change note or mint, and its kind rules out a nullifier. So it is a created note, with the value that the spend claims. It occurs once by Theorem F, and is named once by Theorem D. ∎

**Theorem U (uniqueness).** Created notes have distinct $\lambda$, and a nullifier fixes its $\lambda$.

**Theorem Y (deadline and fee).** A version mined at height $t$ has $t\le x\le\mathsf{dl}$ and $\mathsf{fee}\le\mathsf{cap}$, for the deadlines and the cap in its descriptors. Its $`\mathsf{cm}_F`$ is the specified function of the fee, of $x$ and of the opening of $a_F$.

*Proof of both.* A nullifier commits to $\lambda$, which is a digest of $(\mathsf{cm},e_0)$, and by Theorem F no two created notes share that pair. Rule K3 gives $t\le x$. The rest of Theorem Y is what the facts $d$ and $f$ say, since a spend's $\mathsf{id}$ fixes its $\mathsf{dl}$, and the fee slot's $\mathsf{fo}$ fixes $\mathsf{cap}$, $\mathsf{dl}$ and the keys of the change note.

**Theorem O (once).** Given the rules of the transparent pool, a txid is mined at most once.

*Proof.* Through $\mathsf{B2}$, the txid fixes the list $L$ of descriptors, $\mathsf{vbal}$ and $X$. Suppose that it has no transparent input. By the equation of Theorem S and rule K6, its spends are worth at least $w+\mathsf{vbal}\ge\mathsf{fee}+\mathsf{vbal}>0$. So some descriptor is a spend. It has the same opening in every version, and hence the same $\lambda$, and Theorem D applies.

The other transactions, which include all those with $c=0$, have a transparent input or are a coinbase, which names its height. By induction on the height, each transparent coin is created once, and so spent once. ∎

##### The owner

An attacker need not take a note to harm its owner. Publishing its nullifier would freeze it, and publishing a value from a pending payment would block that payment. So the next theorem says that such values cannot appear at all without the account's signatures. An account's key $\mathsf{ak}$ is *honest* if it was made as in Sections A.2 and A.9.1, from distinct keys. A *mask* here is the set of positions that one approval covers.

**Theorem A (spend authority).** Let $\mathsf{ak}$ be honest, with the threshold $t$. Suppose that a mined transaction shows one of the following in $L$, in a pair, as $`\mathsf{cm}_F`$ or as a mint:

- (a) a nullifier of a note under $\mathsf{ak}$;
- (b) the $\mathsf{cm}$ or pad of an output, or the $`\mathsf{cm}_F`$ of a fee slot, made with $\mathsf{au}=\mathsf{ak}$; or
- (c) a descriptor with $\mathsf{au}=\mathsf{ak}$.

Then some position $i$ opens with $\mathsf{au}=\mathsf{ak}$, and $t$ distinct members have valid signatures on the message $\mathsf{msg}$ for the transaction's sighash $m$ and a mask that contains $i$. If fewer than $t$ keys have leaked, then one signature is a forgery, or a device showed this $m$, this mask and these openings.

*Proof.* In case (a), the value's kind makes its position a spend with the same $\lambda$, and so with the same $\mathsf{ow}$ and $\mathsf{ak}$. In case (b), equal commitments have the same kind and $\psi$. For an output, $\psi$ is the pad, which fixes $\mathsf{au}$. For a change note it is $a_F$, which is then itself in $L$. In case (c), the descriptor has only one opening.

The fact $b$ now gives the signatures. The hashes of the policy fix $\mathsf{alg}$, $t$ and the keys, while $\mathsf{msg}$ and $\mathsf{B2}$ fix $L$ and the mask. A device signs only in APPROVE and ATTEST, and what ATTEST signs is no sighash. In APPROVE the device opened every position of the mask (rule A2). Position $i$ has one opening, so the device opened it under $\mathsf{ak}$. An attacker therefore gains nothing from a key that is listed in two policies. ∎

So no nullifier of a note credited to an honest account is recorded without a signature, and until then a witness for spending it exists. The wallet of Section A.8 finds that witness for every live note, under the hypotheses of Lemma K(a) in Section BS.3. This leaves out dust, and notes that a full host has set aside, and the spend still needs a miner that proves.

A device cannot see the chain, and a host may ask it to approve one piece of a larger transaction. We still want the user to learn the worst case from the display alone. A *screen* is a run of APPROVE that released its signatures. By rule A6 it shows, for each account, the value $\mathsf{in}$ that goes in and the value $\mathsf{kept}$ that surely comes back. It splits the total difference into the named payments, the fixed fee $\varphi$, the cap on the adjustable fee, and a remainder $\mathsf{rest}$. As in Section A.9.6, $u$ is the position of the fee slot.

**Theorem B (loss per approval).** Take honest accounts, each with fewer than $t$ keys leaked, and the honest firmware and user's duties of Section A.9.6. Suppose that no signature is forged, under a spend key or a transparent key.

- (a) Each mask of a mined version that holds an honest $\mathsf{au}$ is the mask of a screen on the same $m$, $\mathsf{com}$ and $\mathsf{flo}$. We call that mask and screen *executed*. The executed masks of one txid are disjoint, and each runs once.
- (b) The types and values on an executed screen are true. If its mask holds a spend or $u$, the version is mined at a height at most $x\le\mathsf{dl}$. If it holds $u$, then $\mathsf{fee}\le\mathsf{cap}$.
- (c) In versions with $c>0$, an account's loss is at most its $\mathsf{in}-\mathsf{kept}$, summed over the executed masks. The loss is the value of its notes that are spent, and of the transparent inputs of each version whose executed mask holds $u$ under its $\mathsf{ak}$, less the notes credited to it. (Single accounts of one seed with the same $\mathsf{idx}$ share their transparent keys, so an input counts toward the account at $u$. When $c>0$, an input under these keys is spent only in a version whose executed mask holds $u$ under one of these accounts.)
- (d) In those versions, a set of accounts loses at most the sum of $\mathsf{named}+\varphi+\mathsf{cap}+\mathsf{rest}$ over the executed masks that name one of them, each read from any one of its screens. No output is named in two masks.

Suppose also that $\mathsf{H2}$ and $\mathsf{Gh}$ show no collision, within or between them. Here and in Section A.9.4, a collision is a pair of inputs that give the same key, mask or digest of 32 bytes or more, or the same seed $\mu_s$, which has 247 bits in L34 and D87. Shorter values, such as diversifiers, $\theta_0$ and the masks of headers, may repeat, and these proofs do not compare them.

- (e) The named, kept and common outputs are recorded with the $\mathsf{pk}$ and value that were shown. The scan's test In or Own opens them in every version, except with probability $q$ times the failure rate of DK, where $q$ bounds the seeds $\mu_s$ among which the host or the maker of $\mathsf{com}$ can choose. This bound is for one honestly made address, fixed before the seeds are tried, and reads the hashes that derive the KEM's keys and randomness as oracles. The rate is the mean $\delta$ for exact sampling, and a term that does not grow with $q$ comes on top. For $q$ quantum queries to the hash that gives the encryption randomness, the factor is $(2q+1)^2$ in place of $q$. The bound grows if the attacker can also pick the address, as a holder of $\mathsf{dt}$ can, or pick $\mathsf{dt}$, as a member of a shared account can (Theorem 2 of [our diversified KEM](../delivery/lwe-diversified-addresses.md), and Theorem C(b) of [the labeled KEM](../delivery/cell-labeled-kem.md) for MK).
- (f) For a wallet that reads whole bodies, Sent lists exactly the named pay positions that have a positive value and keep a record ($\mathsf{fs}=0$).

*Proof.* Part (a) follows from Theorems A and O and the fact $b$, since $\mathsf{msg}$ fixes $m$, the mask, $\mathsf{com}$ and $\mathsf{flo}$.

(b) Rule A2 recomputes every descriptor of the mask, whose one opening is shared with $d_i$ or $f$, and Theorem Y applies. A false $\lambda$ or dummy $\mathsf{id}$ from the host only makes $d_i$ unprovable.

(c) By Theorem A(a), each spend of the account's notes lies in an executed mask under its $\mathsf{ak}$, so it is counted in $\mathsf{in}$ at the value that $\mathsf{cm}$ binds. Own positions return their value, the fee slot returns $w-\mathsf{fee}\ge w-\mathsf{cap}$, and $\mathsf{kept}$ counts no more than this.

When $c>0$, an own transparent input is signed only by rule A7, with $u$ in the mask under a single account, and on a digest that covers the data of $m$ (rule K6). That call opened $a_F$ under the account's $\mathsf{ak}$. So by Theorem A(c), the executed mask that holds $u$ has a screen with the same $\mathsf{ak}$ at $u$. There rule A3 read the same $X$, and counted every input or refused. The amounts and $\varphi$ are bound by $m$.

(d) Summed over the accounts of a screen, $\mathsf{in}-\mathsf{kept}$ equals $\mathsf{named}+\varphi+\mathsf{cap}+\mathsf{rest}$. With several accounts, each account's term is nonnegative (rule A4), so a subset loses no more. The masks are disjoint, transparent outputs are named only in the mask that holds $u$, and (c) holds on each screen of a mask.

(e) The output fact makes $`\mathsf{tg}_0`$ the device's $\mathsf{cm}$ and $`\mathsf{tg}_1`$ its $\psi$, which fixes the label $\mathsf{ad}$. The sighash fixes the position, the ciphertext and the headers. So Dec returns $(\mathsf{dv},\mu_s)$, except with $q$ times the KEM's failure probability if the host or the maker of $\mathsf{com}$ can choose among $q$ seeds. For quantum queries, apply Lemma K2 of [the oracle lemmas](../quantum-proofs/quantum-oracle-kit.md) with the payee's key and address as its $z$. The fee fact gives $`\mathsf{cm}_F`$ from $(\mathsf{kF},a_F,\mathsf{fee},x)$, and its label $`a_{u-3}`$ is in $L$.

(f) A pad that recomputes under $\mathsf{ak}$ puts its position in an executed mask, by Theorem A(b). An output of positive value there has the type own or pay. Its $\mathsf{cm}$ binds $\mathsf{rcm}'$ and so $\mathsf{kn}$, which excludes own and fixes $\mu_s$, and with it $\mathsf{adr}$ and $\mathsf{fs}$. The short form $\mathsf{adr}$ holds only 16 bytes of the fingerprint, so it names a $\mathsf{body}$ only together with $\mathsf{ct}$. Conversely, rule A2 derives a pay position's $\theta$ from a label position, as Sent does. ∎

In part (e), $\delta$ is $2^{-278.6}$ for L34, $2^{-227}$ for D87, and the estimate of FIPS 203, $2^{-174.8}$, for MK. The quantum bound [reaches 1](../../code/systems/hash-node-design/volume.out) near $q=2^{138}$, $2^{112}$ and $2^{86}$. The fixed term is $2^{-192}$ for L34's sampler, $2^{-170}$ for D87's and $2^{-128.2}$ for its bad keys, and $2^{-177}$ for a ciphertext that two of MK's eight keys accept (Lemma X of [the KEM's quantum proofs](../delivery/delivery-kem-quantum.md)).

A screen's bound can be negative, when its account gains, but a user cannot set that against another screen. The theorem also does not promise that a payment arrives. A host that gets another approval can invalidate a pending version, by replaying its pad or descriptor.

Co-payers need more, since each approves a positive $\mathsf{rest}$ without seeing the others' positions. Say that two of them owe 10 in common. If one puts in 6, the floor stops anyone from keeping it: no other share may be negative, so the 6 can go only to the common payment and to the transparent outputs and fixed fee that were shown. The fee payer alone has an allowance, of $\mathsf{flo}-1$. Below, a bracket $[\ldots]$ around a condition is 1 if it holds and 0 otherwise, and $[u]$ says that a mask holds $u$.

**Theorem J1 (the floor).** Under the hypotheses of Theorem B, let an executed screen have $\mathsf{flo}\ne0$ and show common payments with the total $T_c$. Let $\mathsf{val}$ be a mask's spends, less its outputs, less $`[u]\,w`$. Then the common payments are made, and every mask other than $\mathsf{com}$ has $`\mathsf{val}\ge-[u]\,(\mathsf{flo}-1)`$. Any set $K$ of masks other than $\mathsf{com}$ has

```math
\sum_K\mathsf{val}\ \le\ T_c+\mathsf{vbal}+(\mathsf{flo}-1)\,[\text{no mask of }K\text{ holds }u].
```

Here $\mathsf{vbal}$ is the transparent outputs plus $\varphi$, as shown. On a screen, $`\mathsf{val}=\mathsf{rest}-\mathsf{dust}+[u]\,\mathsf{vbal}`$, where $\mathsf{dust}$ is the own value at or under the dust floor.

*Proof.* Rule A5 bars transparent inputs, so $\mathsf{vbal}\ge0$ is as stated. If $b$ comes from a single walk, its mask is full. Then $\mathsf{com}$, which is disjoint from it, is empty, and $\mathsf{val}=\mathsf{vbal}$.

Otherwise $M$ gives all parts the same $(\mathsf{com},\mathsf{flo})$, which each $\mathsf{msg}$ repeats. Since $\mathsf{flo}\ne0$, a finished walk has $\mathsf{cov}=\mathsf{com}$, or has $`\mathsf{val}+[u]\,(\mathsf{flo}-1)<2^{63}`$ modulo $2^{64}$. As $`\lvert\mathsf{val}\rvert<2^{59}`$ and $`\mathsf{flo}<2^{52}`$, this sum is a nonnegative integer. At most one mask equals $\mathsf{com}$, and it has $\mathsf{val}=-T_c$, because rule A5 opened each of its positions as a payment. All the values sum to $\mathsf{vbal}$, by Lemma Pad and Theorem S, and moving the masks outside $K$ to the right gives the inequality. The payments are made, with the $\mathsf{pk}$ and value that rule A5 recomputed, since each position of $\mathsf{com}$ is in $L$ and its output fact makes $`\mathsf{tg}_0`$ that $\mathsf{cm}$. Rules A2 and A6 give the last formula. ∎

The floor does not make the shares fair, since a party may put in nothing. A common payment also leaves no record in Sent, and only its maker can prove having paid it.

Last, validators take a quarter of an epoch to record an epoch tree, and we check that this never strands an honest wallet.

**Lemma (delay).** Let $E\ge512$, and let $T_j$ be recorded at the height $\mathsf{cl}(j)+E/4$. Take a default Build, with the anchor height $`h<x\le h+G`$, whose wallet has read each epoch tree from its height $\mathsf{rd}(j)$. Then the anchor holds the link that the wallet's old notes need.

*Proof.* The open epoch is $k=\lfloor(h+1)/E\rfloor$, and $`e\in\{k,k+1\}`$. If $e=k$, then $`\mathsf{te}\in\{k-1,k\}`$. The link $`T_{k-2}`$ is always recorded. We have $\mathsf{te}=k$ only for $h\ge\mathsf{rd}(k-1)-63$, counting the anchor's lag even for a change of fee, and this exceeds $\mathsf{cl}(k-1)+E/4$. If $e=k+1$, then $h\ge\mathsf{cl}(k)-G+1\ge\mathsf{rd}(k-1)$, so $\mathsf{te}=k$ and $`T_{k-1}`$ is recorded. Each $T_j$ depends only on blocks that are 128 deep when it is recorded. ∎

#### B.4 Ranks

Theorem F took a finite derivation as given. In the ranked profile, ranks make sure that the descent from a stamp ends. Each step tests that its children rank below it and that its own rank lies in its band, and whatever leaves its maker has the one id and rank that the table of Section A.1 assigns. The highest rank is $\mathsf{TOP}=255$, or 281 with the ML-DSA circuits.

**Theorem R (ranks).** Fix one registry, whose number $\mathsf{gen}$ no other registry shares.

- (a) Given correct circuits (FC, in Section B.5), the depth is at most $\mathsf{TOP}$. Suppose also that the proof keys of every class, the fold keys, the keys $K_g$ and the signature's keys are distinct, and that no input under a witnessed key is a whole number of words. Then no circuit evaluates a hash under its own proof keys.
- (b) The id and rank of an object that leaves its maker are a function of its type and public part, and a receiver's test of them reads nothing else.

*Proof.* Ranks fall from parent to child. A circuit hashes under its children's proof keys, which are derived from $(\mathsf{gen},\mathsf{shape},\mathsf{rank})$ at lower ranks, under fold keys, the $K_g$ and the signature's keys, and under witnessed keys, whose inputs have other lengths than those of a proof. Part (b) is how the table is defined. ∎

[A program](../../code/systems/hash-node-design/prototype/circuits/src/bin/keys.rs) confirms that the prototype's registry has no repeats among its [8.7 million](../../code/systems/hash-node-design/prototype/sizes.out) proof, fold, domain and signature keys.

Fixed ranks also cap the number of steps between two hand-offs, and part (c) states that honest workflows stay under that cap.

**Theorem R(c) (room for each workflow).** With the layouts of Section A.5.3, the gaps between the table's ranks leave room for:

- sync over 8,192 epochs for up to 64 notes, and 64 old inputs per host;
- thresholds that sum to 15 within a mask;
- 60 cells, 16 masks with $\mathsf{com}$, merged four at a time, and 16 parties whose layout needs at most 25 Asm steps;
- a change of fee to a higher rung, and an aggregate made from versions;
- a merge, lift or hidden unmerge into a higher grade, through up to 64 wide objects; and
- a block proof made by a chain of 11 steps, over up to $2^{18}$ versions, or over up to 512 wide objects if one of their trees is deeper than 8.

*Proof.* We follow the longest chain of steps below each fixed rank. A join and the hiding step above it, `j` and `arr`, take two ranks. So gathering $2^i$ objects in a binary tree takes $2i$ ranks, and Close or Asm runs inside the last join.

| Object | Longest chain below it | Least rank | Fixed rank |
| --- | --- | --- | --- |
| NOTEs | A page's last prefix, at most 19 (Lemma K); three `mg` that join pages; 16 tails; `arr` | At most 39 | 55 |
| A finished OK | 15 steps `co` above the NOTEs, one signer each; a join | 72 | 72 |
| An unpadded PART | 10 steps `co` above the OK, six cells each; a join | 84 | 84 |
| Facts $d$ with their WALK | A join of two objects of NOTEs; 30 steps `cell2`; a join | 89 | 93 |
| A padded PART | Twice, gather four PARTs and run Mix | 94 | 94 |
| $b$, and $b$ exported again | Gather 16 padded PARTs, with Close; then Pay | 102; 103 | 102; 103 |
| A version | Gather 32 hand-offs, with the first Asm; 24 more Asm steps; a join with $b$; Pay | 164 | 168 |
| The next rung | A join; Pay | 3 more | 4 more |
| An aggregate from versions | `wr`, `wm`, `wc`, `dn`, `rel` above rank 184 | 189 | 193 |
| The next grade | `wa`, `wm`, `wc`, `dn`, `rel` | 5 more | 5 more |
| `top` | `wa` above rank 243; three `wm`; `wc`; three `wm` over the slices; `dn`; `top` | 253 | 254 |

Section A.5.3 gives the depths of the wallet's imports, Lemma K those of sync, and Section BA.2 those of Canon's slots. With the ML-DSA circuits, each signature adds `ml` and `mlw` and each `co` imports two, so a finished OK needs rank 95 and has 102. The later gaps are the same, except that a version has no rank to spare. [A script](../../code/systems/hash-node-design/ranks.py) builds these chains and tests every step against its band and slots. ∎

The limit on thresholds is enforced by APPROVE, which admits one shared account or four single ones, and not by a circuit. Hello refuses a layout that needs more Asm steps, by a public test. A block proof also needs all its anchors to lie within $W$. And the depth of each tree, plus 3 for each merge above it, must not exceed the depth of Canon's slots. So the planner of Section A.10 computes depths and ranks before it proves, and falls back on the versions' own objects. We have no bound on how long the making of a block proof can stall.

Fewer ranks would cut the number of heuristic steps but add little in bits. If tighter layouts halved the 200 ranks above sync, the Section B.5 bound on supply integrity, counted by length, would move from 123.3 classical and 60.2 quantum bits to 123.8 and 60.7, and at $2^{48}$ cells from 51.5 quantum bits to 54.9.

##### What ranks forbid

An object that has left its maker cannot be rerandomized, so a hand-off is either consumed by its receiver or forwarded with the same bytes. Ranks also forbid relaying a merge, lift or hidden unmerge within a grade, relaying an aggregate of more than 2,048 payments, and merging over a block's stamp. And from a version's object alone, a wallet cannot renew, lower the fee, or raise it within a rung, where the last rung holds every fee from $15\varphi_0$ up. It needs the session's signatures or its proof of $b$, or after a restore a new approval. An aggregator or miner can still splice such versions together, within $\mathsf{dl}$ and $\mathsf{cap}$, so no wallet rule relies on this last limit.

An honest proof loses little by not being rerandomized, since it is already as random as a stranger could make it. Theorem P0 (Section B.6) puts it within a small statistical distance $\varepsilon/2$ of a distribution $`D^*`$ that its public part fixes.

**Lemma Id (doing without rerandomization).** Take the cyclic profile, under the hypotheses of Theorem P0. Let $o$ be an honest release, and let $\mathsf{Id}(o)$ be an honest rerandomization of it: a hiding step over $o$ with the same public part. Sending $o$ in place of $\mathsf{Id}(o)$ changes a view that does not hold $o$ by at most $\varepsilon$. To a view that holds $o$ it adds one bit: that two messages with the same public part also have the same bytes.

*Proof.* Theorem P0 holds in both profiles, since the theorem that it cites allows any rule on children, and (C) is read with the profile's test of ranks. So each is within $\varepsilon/2$ of the distribution $`D^*`$ for that public part. ∎

The public part already names the versions. So rerandomizing is needed only to clean an object whose maker chose its randomness, and any later hiding step does that too. A party's release cleans what its delegates proved, and the next aggregate or the top cleans a release. The seal, being deterministic, cleans nothing.

##### Two variants

**The cyclic profile** allows all that the ranks forbid, as the lattice-node design does by default. But then objects can be each other's ancestors, by Proposition D.4 of [the study of unlinkability](../zero-knowledge/unlinkable-reproofs.md), and a circuit computes its own challenge hash. We must assume that extraction ends, and we have no numerical bound.

**The clocked profile (sketch)** lets ranks grow with time. Fix $G=128$, and give an object with the anchor height $h$ and expiry $x$ the clock $s=(h-(x+1-G))/8$, which must be an integer from 0 to 14. A version has the rank $`168+4\,\mathsf{rg}+s`$, an aggregate has $202+5(\lfloor\log_2n\rfloor+s)$, and $\mathsf{TOP}=339$. A lift now raises the rank, so whoever lifts can also rerandomize, merge or unmerge within a grade. That helps only the maker, since the relays of Section A.10 take no such object from a peer. The price is that a released aggregate must hold a single expiry, or else a cut could hide the one that fixes its rank. Theorem R(a) and (b) still hold, and the bound on supply integrity, counted by length, has 123.0 classical and 59.7 quantum bits, against 123.3 and 60.2.

#### B.5 Through the recursion

A validator sees a proof and no derivation. To close that gap we follow [the tower theorem](../recursion/tower-theorem.md), in its form for [the cell design's bounds](cell-transfer-bounds.md), with ranks as its levels. We treat the proof keys of the highest rank as a random oracle, which no circuit at that rank evaluates, and extract witnesses. These hold accepted objects of lower rank. After 256 rounds of this, only witnesses are left, and Section B.3 applies.

##### The games

An attacker must cause an *event* that it can itself recognize, without witnesses. One event is the creation of value: the attacker opens distinct notes $(\mathsf{cm},e_0)$ with $`\mathsf{cm}\in\mathsf{Base}_{e_0}`$, down to $\mathsf{nk}'$ and $\mathsf{bl}'$, such that no accepted version shows any of their nullifiers and their values add up to more than $\mathsf{Pool}$. Theorem S rules this out, since by rule K6 its left side is $\mathsf{Pool}$. The other events concern notes that an honest wallet lists, and openings that were shown to a device. They are a failure of Theorem A in case (a), which steals or burns a note, or in case (b) or (c); a second spend; a missed deadline; a fee above its cap; and a pair or $`\mathsf{cm}_F`$ other than the one that its opening, $x$ and the fee determine.

Hosts, provers, services and aggregators are all part of the attacker. The challenger's *core* runs the honest devices, and does the honest miners' proof of work up to a cap. It is classical, it is shown no evidence, and it makes no call under a proof or fold key, or under the keys for $\mathsf{fp}$, $\mathsf{fc}$ and $\mathsf{agg}$. As in [the cell design's bounds](cell-transfer-bounds.md), an attacker with *budget* $(T,D,T_c)$ does $T$ units of work in $D$ sequential rounds, perhaps in superposition, and $T_c$ units of classical work, where a unit is one hash call. Quantum attackers are of that page's class X.

An *item* is a fact $y$ with its words, a context $P$, and an *aim*, which says which of the fact's premises we need. *Evidence of rank $l$* for it is an accepted object of rank at most $l$, with a path from its root to $y$. For an action fact, a chain of paths in $W$ must also lead from the innermost anchor to the canonical $P$. Alternatively the item is *opened*: we have the words of the step that made $y$, and evidence of rank $l$ for the premises that the aim names. At rank $-1$, every item is opened.

In the game $G_l$, the attacker must cause the event and give evidence of rank $l$ for its items. In $G_l^+$ it also wins by exhibiting any of three breaks: Col, which now covers the key for $\mathsf{agg}$; TD, a preimage that opens the trapdoor branch; or FOLD, an opened fold that takes a false claim to a true accumulator. The game $G_l^+[O]$ is the same, with a random oracle for the proof keys of rank $l$.

The heuristic $`\mathrm{IH}_l`$ says that an attack on $G_l^+$ gives an attack on $G_l^+[O]$ that takes no longer and loses at most $\delta_l$ in advantage. IM is the like step from $`G_{-1}^+`$ to a model in which the remaining hashes are oracles too (Section 2 of [the quantum tower theorem](../quantum-proofs/tower-quantum-theorem.md)).

##### Three assumptions on the proof system

Let $V^\circ$ be the verifier of the IOP of Section A.1 at the shape of an id, compiled with the table of proof hashes. Its public words hold $\mathsf{St}$, the id and the rank, and it takes the matrix evaluations as hints. An object is *accepted* if $V^\circ$ accepts it with the true hints and its accumulator is true, in both values if there are two.

**BV (one byte-level verifier).** Check is one deterministic function of $\mathsf{reg}$, the root and the bytes, the same for every role. A string that it accepts parses in one way, with lengths fixed by the id, into an id, rank, accumulator, messages, openings and nonces. Its id and rank are in the table, and it is accepted in the sense above. The hash calls of $V^\circ$ are those of the table, under the keys of $(\mathsf{gen},\mathsf{shape},\mathsf{rank})$ and from the state $\mathsf{reg}$. The first holds the public words in the clear, and none depends on a hint. All public keys are distinct, as in Theorem R(a), and proofs and folds keep to the layout and limits of Section 3 of [the standard mode](cell-standard-blake3-mode.md), which is that page's hypothesis KD.

**FC (correct circuits, in the ranked profile).** The registry's table and $\mathsf{gen}$ are constants of the circuits. For each id, a linear-time decoder maps every assignment that is valid for the circuit and its public words to a digest $\mathsf{reg}'$, a root, an accumulator, children with their hints, an opened fold, the application's words and a string $`s^*`$. For concrete BLAKE3, these satisfy the following.

- $`\mathsf{St}=\mathsf{KH}_{\mathsf{agg}}([\mathsf{id},\mathsf{rank}],\mathsf{reg}',\mathsf{root},\mathsf{acc})`$, and the rank lies in the id's band.
- Each child has an id that its slot lists, and a lower rank. Run from the state $\mathsf{reg}'$, the verifier $V^\circ$ accepts it with its hints, on its $\mathsf{St}$ recomputed under $\mathsf{reg}'$.
- The fold of Section A.1, padded if the id is hiding, takes all the hints and the children's accumulators, filled with zeros to the parent's format, to $\mathsf{acc}$. It runs from $\mathsf{reg}'$, and before the batching challenge it absorbs words that fix every claim. Without children, $\mathsf{acc}=(0,\mathsf{Mx}(0))$.
- The application's checks in Section A.5 hold on the children's roots and give checks H1 to H9, where the signature check is the signature's verifier.
- The root is the application's output, or the id is hiding and $`\mathsf{KH}_{\mathsf{td}}(s^*)=Z`$.

**RBR (round-by-round soundness).** For every id, and every prefix of a transcript that ends in a prover's message, there is a set of bad challenges of density at most $2^{-132}$, grinding included. A deterministic extractor, in time $t_X$, maps every transcript that is accepted with the true hints and avoids these sets, together with its oracles, to an assignment that is valid for the circuit and its public words. This is the notion of Section 4.2 of [the hiding binary-field IOP](../zero-knowledge/hiding-binary-iop.md).

Appendix G of [the standard-parts design](standard-parts-design.md) contains Theorem I, which bounds the round errors of every shape satisfying a list of conditions. Its proof depends on the correlated-agreement bound of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056), which caps the number of combinations of two words that can agree with a Reed–Solomon codeword on a large set on which the two words do not. Pinned shapes also need Theorem 1 of [the seeded polynomial pin](../short-proofs/seeded-polynomial-pin.md), and wide shapes need Theorem W of [the wide aggregation level](../short-proofs/wide-aggregation-level.md). [By computation](../../code/systems/hash-node-design/shapes/), each shape listed under "Round errors" (after Section BP.8) satisfies every condition on the list and has errors of at most $2^{-132}$. RBR therefore holds for a registry of these shapes, such as the prototype's, if $V^\circ$ runs the rounds of Theorem I, and this is the part we take as an assumption. For the ML-DSA circuits, the changes of Section BM.3 are needed as well.

##### Which premises to follow

A derivation may have 255 levels with several children at each, so we cannot afford to extract all of it. We follow only the premises on which the event depends. A false NOTE, for instance, must have a false premise, and we can tell which by looking at the chain.

For supply integrity, the items are all the facts of all accepted versions. For spend authority or a second spend there are at most eight at the start: the facts $d_i$ or $f$ in question, their $b$, and the two facts that show a named $\mathsf{cm}$ or nullifier, if it occurs twice in one $`\mathsf{Base}_j`$. A fact that is merely exported again keeps its aim. Otherwise the aims name these premises.

- An action or fee fact has none, except for the NOTE of an old spend if that is false. This can be decided from the chain and from $(\mathsf{cm},k)$, which the item carries.
- A false NOTE or NS has one false premise, and we try the later range first. Outside Col, the last link of the fact that we follow is therefore always canonical.
- For $b$, if a walk or part is malformed, we follow it alone. That means $\mathsf{cnt}\ne\lvert\mathsf{cov}\rvert$, a position in $\mathsf{cov}$ beyond $\mathsf{pos}$ or $n_1$, or a part with $\mathsf{cnt}=0$.
- Otherwise the aim "sum" follows every WALK and PART. The PARTs are nonempty and disjoint, and each WALK or PART has at most one WALK among its premises, so there are at most $n_1$ at a time.
- The aim "position $i$" follows the part and walk that cover $i$, their chain of OK facts, and the first signer met in the descent under the honest $\mathsf{ak}$ whose key has neither leaked nor signed $\mathsf{msg}$. These are at most three at a time, so eight items never grow to more than 24.

Below rank 56, where the band of `j` begins, we keep only the first item that is still unopened.

**Lemma Aim (these premises are enough).** With these items and aims, evidence of rank $-1$ gives Col, a forgery, or the conclusion of Section B.3 that rules out the event.

*Proof.* Read the proof of Lemma I backward. No step without premises makes a false or malformed fact. So such a fault passes to one premise, or gives Col by Lemmas W and G on the chain's own data. This includes a fact about history that is false because its range is malformed or its link is $Z$.

No id below rank 56 makes a $d$, $f$, $b$, WALK, PART, OK or SIG, and Sync exports only NOTE, NS, $Z$ and descendants of its children's roots. So an unopened item there is either a false fact about history, or of a kind that nothing makes. Each is a fault, and one is enough: the descent ends at a step without children, in a collision or a preimage of zero.

Apart from that one choice at rank 56, each choice reads only the step just opened and those above it, and never a sibling's subtree (compare [Section E.3](#sorting-inside-a-merge)). Finally, Section B.3 uses only openings, inclusion, exclusion, the sum, and the signatures for position $i$. ∎

##### The padded fold

In a hiding step, round $i$ of the fold has the challenge $r_i=c_i+p_i$, where $c_i$ comes from the transcript and $p_i$ is a pad. The new accumulator is $(r,\mathsf{Mx}(r))$. The commitment $(T',k',d')$ of Section A.1 never leaves the prover, and has two jobs. It must bind the pads, or the prover could choose $r_i$. And it must hide them from the transcript's hash, which could otherwise cancel them.

**Lemma F″ (the padded fold).**

- (a) Assume BV and FC. Take the oracle model of Lemma F′ of [the cell design's bounds](cell-transfer-bounds.md), in its form for [the standard mode](cell-standard-blake3-mode.md), and read $`\mathsf{KH}_{\mathsf{fc}}`$ and $`\mathsf{KH}_{\mathsf{fp}}`$ as oracles too. Then that lemma bounds FOLD for the padded fold, whose opening includes $(p,T',k',s)$, with two more classes of hash call and the same round error, $2^{-184.4}$ for up to 192 claims, three from each of 64 children.
- (b) For every hash and every list of claims, the Kullback–Leibler divergence of $r$ from uniform is at most $\delta'=2^{-256}$.

*Proof.* (a) If $d'$ has the preimage $(y,s)$, then $`\mathsf{KH}_{\mathsf{fp}}(p)=y+k'+T's`$. So $(T',k',d')$ fixes $p$, unless there is a collision under one of the two keys. We argue as that page's Lemma D′ does for hiding leaves, where a query may *name*, or point back to, one digest in each class. The transcript step that completes $(T',k',d')$ names one digest under $\mathsf{fc}$ and, through it, one under $\mathsf{fp}$. Entries under $\mathsf{fc}$ name nothing themselves, and no challenge comes earlier. The queries that can be reached from a challenge thus fix the claims and the pads, and the bad set for $c_i$ is the usual one, translated by $p_i$ (Lemma 9(c) of [the study of unlinkability](../zero-knowledge/unlinkable-reproofs.md)).

(b) The map $(y,s)\mapsto y+T's$ is a universal hash, because the highest nonzero word of $s$ makes $T'\mapsto T's$ triangular and onto. Given $p$, the shift $k'$ makes $`\mathsf{KH}_{\mathsf{fp}}(p)+k'`$ uniform and independent of $T'$. The salt has 512 bits and $d'$ has 256. So Lemma 2 of that study replaces $d'$ by a draw that is independent of $(p,T',k')$, at a divergence of $2^{-256}$. Now $c_i$ depends only on the earlier pads, and $r_i$ is uniform given the past. ∎

Part (b) is Lemma 9(b) of that study, adapted to our fold. The study's Appendix D pads the sumcheck messages instead, which uses twice as many words and produces a point that hides the claims but is not guaranteed to be uniform. The second accumulator value of the ML-DSA circuits shares the fold's point, so Lemma F″ covers it with no further commitment. All rounds are padded, and the errors are those of Lemma 2V (Section BM.3).

The binding works only with both halves in place. Drop one of them, so that either the transcript does not absorb $(T',k',d')$ or the circuit does not check that $d'$ commits to the pads. A prover could then set $p_i$ after seeing $c_i$, which amounts to choosing $r_i$. Starting from a false claim, it sends a round polynomial whose sum is the claimed one and which agrees with the true polynomial at some point, and it uses that point as $r_i$. From then on, its claim is true. Absorbing only $d'$ is not enough either, as a change of $k'$ opens $d'$ to any pads.

##### One rank, and then all

**Lemma A″ (one rank).** Assume BV, FC and RBR. A straight-line reduction turns an attacker in $G_l^+[O]$ with $n$ items and budget $(T,D,T_c)$ into one in $`G_{l-1}^+`$ with budget $`(T,D+1,T_c+n\,t_X)`$. It loses at most $\kappa_l$ in advantage, the extraction error of Lemma A′ of [the cell design's bounds](cell-transfer-bounds.md), in its form for [the standard mode](cell-standard-blake3-mode.md).

*Proof.* The reduction simulates $O$ and keeps its table, by Theorem 4 of [the quantum tower theorem](../quantum-proofs/tower-quantum-theorem.md) if the attacker is quantum. Take an item whose object has rank $l$. Lemma X′ of the cell design's bounds and FC give its witness. Outside Col, the witness and the object agree on the input to $`\mathsf{KH}_{\mathsf{agg}}`$, so either we have TD or the root is the step's export. Walk the item's path down the export, stage by stage, as in Lemma N. If it ends at a new fact, open that fact. Its premises are imports, which come with paths into a child. Otherwise the path enters a child's root or an opaque value. That is an import or a part of an imported source, the subtree that Keep retains, a tree $t_i$ that $\mathsf{agg}$ opens, or a slot of Canon, and the witness holds its path to a child's root. We prepend that path, and check H1 extends the chain of paths in $W$. Now evaluate the child's claims. If one is false we have FOLD, and otherwise the child is accepted at a lower rank. ∎

**Theorem T (through the recursion).** Take a registry without the ML-DSA circuits. Assume BV, FC, RBR and the heuristics $`\mathrm{IH}_0`$ to $`\mathrm{IH}_{255}`$. Fix an event with at most $n_l$ items at rank $l$, and an attacker with budget $(T,D,T_c)$, in a run whose honest mining keeps within the core's cap. Put $`T_c^*=T_c+\mathrm{hon}+\sum_ln_l\,t_X`$, where $t_X$ is taken for the shapes of rank $l$ and $\mathrm{hon}$ is the honest work outside the core, and let $\kappa$ be the largest $`\kappa_l(T,D+255,T_c^*)`$. Then the probability that the attacker causes the event on a chain that validators accept (or, for a failure of Theorem A or a wrong fee, pair or $`\mathsf{cm}_F`$, in a version that passes Check and rules K1 to K4 at the next height) satisfies

```math
\mathsf{Adv}\ \le\ \mathsf{Adv}(G_{-1})+\Pr[\mathrm{Col}]+\Pr[\mathrm{TD}]+\Pr[\mathrm{FOLD}]+256\,\kappa+\sum_l\delta_l,
```

where the first four terms are success probabilities of one attacker with budget $`(T,D+256,T_c^*)`$. For supply integrity, $`\mathsf{Adv}(G_{-1})\le\Pr[\mathrm{Col}]`$, and for the other events we add the probability of a forgery.

*Proof.* This is Theorem 0′ of [the cell design's bounds](cell-transfer-bounds.md) with $L=255$. An attacker that causes the event wins $`G_{255}^+`$, since the validator computes the path from each stamp's root to each item, as whoever admits a version does from its object's root. For $l=255$ down to 0, apply $`\mathrm{IH}_l`$ and then Lemma A″. A win in $`G_{-1}^+`$ is a win in $`G_{-1}`$ or a break, and Lemma Aim treats the first. For a classical attacker this is also Theorem 0 of [the tower theorem](../recursion/tower-theorem.md). ∎

Lemma F″ bounds FOLD in its oracle model. Given that $`G_{l-1}^+`$ is hard, $`\mathrm{IH}_l`$ is nearly equivalent to the hardness of $G_l^+$ (Section 6 of the tower theorem). So Theorem T does not reduce security to anything weaker. What it adds is that each heuristic step concerns the keys of one rank, and that the losses add up. [Chiesa, Guan, Samocha and Yogev](https://eprint.iacr.org/2023/1646) show that recursion loses essentially nothing when extraction is straight-line, in models where a relation may call the oracle. Here the circuits compute the real hash, so the heuristic stands in for such a model. The bound pays $\kappa$ for every rank that the table admits, although an honest derivation has a depth of about 8. Even a relay that has checked a version's own object needs the ranks up to 184.

For the preimage-proof signature, the forgery term takes one more step, $`\mathrm{IH}_{-1}`$, and also uses the one-wayness of its key map (OW). From there, Lemma V of [the cell design's bounds](cell-transfer-bounds.md) reduces the devices to plain signers. Two theorems bound forgery against those, at our 24 queries and in our layout of hash calls, for $2^{30}$ keys or more with $2^{64}$ runs each: Theorem A-STD of [the sealed-cell design](sealed-cell-design.md) and Theorem S of [the standard mode](cell-standard-blake3-mode.md). The proposition below adapts both to our keys.

With the ML-DSA circuits there are 282 steps in place of 256, and the argument for ML-DSA-87 through the recursion is a sketch. Section BM.3 reduces the forgery term for standard keys (class F) to the unforgeability of one key, by Lemma L1 of [our study of standard signers](../keys/stock-signer-authorization.md). Keys that share a matrix seed (class S) rest on Assumption $\mathrm{MU_S}$.

##### The bound in bits

To see the scale, a classical attacker whose queries have $Q$ blocks in all gains about $`Q\,2^{-132}+Q^2\,2^{-256}`$ at each rank, from a bad challenge or a collision. Over 256 ranks this reaches 1 at $Q=2^{123.3}$.

The table applies the full calculation of Section 4 of [the cell design's bounds](cell-transfer-bounds.md), with IM and $\delta_l=0$, and is computed by [a script](../../code/systems/hash-node-design/bounds.py). Volume is important here, since honest work and extraction are counted as part of the attacker's resources. The parameters are $2^{40}$ cells, $2^{28}$ of honest work per cell, and at most $2^{66}$ signing runs. For supply integrity we allow each cell 16 items at every rank of 56 or above, enough to cover four facts $d$ or $f$, a false NOTE or NS for each spend, four walks or parts, and $b$. By contrast, the cell design has 13 levels and a single item per cell.

Extracting one item means recovering the proof's trees from the query table and climbing its levels by the method of Theorem 1 of [the hiding binary-field IOP](../zero-knowledge/hiding-binary-iop.md). On every level we fold the rows, locate the points where they agree with the codeword one level up, and interpolate each row on those points. If a lookup or a product of two words counts as one unit, [the cost](../../code/systems/hash-node-design/bounds.out) is between $2^{30.5}$ and $2^{31.7}$ units for the shapes of Section A.1, including three evaluations of $\mathsf{Mx}$. We set $t_X=2^{32}$ for ranks up to 184, and $2^{34}$ beyond that.

The lemmas of the cell design's bounds are proved for another way of invoking BLAKE3. Appendix A of [the standard mode](cell-standard-blake3-mode.md) proves Lemmas D′, X′, F′ and A′ for the layout that we use, and we make the assumptions in Section 5 of that page. The constant $N$ of its round lemma is at most $2^{23}$ for our shapes. A single query for a Merkle root can contain as many as 444 digests. When counting *by queries*, such a query counts as 1. When counting *by length*, each 64 bytes of it is counted, and that requires the heuristic to extend to inputs sharing a prefix.

| Bits of the bound on supply integrity | Hash-node, by queries | Hash-node, by length | Cell, by queries | Cell, by length |
| --- | --- | --- | --- | --- |
| Classical | 120.0 | 123.3 | 122.3 | 125.9 |
| Quantum | 58.4 | 60.2 | 62.8 | 62.8 |
| Quantum, at most $2^{40}$ sequential queries | 59.8 | 67.5 | 82.3 | 84.8 |
| Quantum, with $2^{48}$ cells | 43.8 | 51.5 | 62.0 | 62.6 |
| Classical, to reach $2^{-20}$ | 103.9 | 103.9 | 108.2 | 108.2 |
| Quantum, to reach $2^{-20}$ | 19.7 | 27.5 | 42.7 | 49.6 |

With counting by length, the hash-node bound hits 1/2 at 122.5 classical bits and 59.5 quantum bits. No matter how little the attacker computes, the classical bound never drops below about $2^{-39}$, nor the quantum bound below about $2^{-35}$. For burning a note, the bound also includes the forgery term, which does not change these figures. Single spend and spend authority require no more than 24 items. Counted the same way, they achieve 123.3 classical and 60.7 quantum bits, and with sequential queries limited they still have 81.3 quantum bits.

These figures leave scanning out of the honest work, although every wallet scans. At the $2^{14.5}$ units for each wallet and cell of [the cell design's bounds](cell-transfer-bounds.md), $2^{30}$ wallets that scan every cell add $2^{84.5}$ units to $`T_c^*`$. The classical bounds still reach 1 at 120.0 and 123.3 bits. The quantum figures for supply integrity, at any depth and at $2^{40}$ sequential queries, [become](../../code/systems/hash-node-design/volume.out) 57.3 and 58.0 by queries, and 60.0 and 65.7 by length. Those for single spend and spend authority become 60.2 and 67.9 by length. The least values of the bound on supply integrity rise to about $2^{-38}$ and $2^{-34}$.

Mining is left out too, since the core does it, up to a cap of $2^{83}$ calls as in the cell design's bounds. Charged as honest work, it would [bring](../../code/systems/hash-node-design/volume.out) the figures by length at $2^{40}$ sequential queries from 67.5 to 66.7 for supply integrity, and from 81.3 to 70.8 for single spend and spend authority. It would lower the other hash-node quantum figures above by less than a bit, and leave the classical ones as they are.

By default, [the lattice-node design](lattice-node-design.md) has no bound of this kind. With ranks, Theorem T of that design, under its hypotheses (among them Assumption X on extraction, at a stated error and cost) and with the lattice problems and forgery taken as hard, yields a classical bound for spend authority that reaches 1/2 at 107 bits. For supply integrity the corresponding figures are 68 bits with $2^{40}$ roots and 78 with $2^{30}$.

##### Can a stranger make a new version?

The signature covers neither the expiry nor the fee. What should stop a stranger from proving another version of an honest payment is that it lacks the openings. To show this takes extraction and privacy at once, and we have only part of the argument.

**Theorem V (no new versions; partly a sketch and partly assumed).** No version of an honest $m$ is accepted unless holders of its openings released all its facts $d$ and $f$.

- (i) *Sketch, given Theorems T and P, and so for a registry without the ML-DSA circuits.* Suppose that the version shows a nullifier or a $`\mathsf{cm}_F`$ that no release, request or body showed. For a $`\mathsf{cm}_F`$, let the attacker lack $\mathsf{kF}$. For a nullifier, let it lack one of $\mathsf{nk}'$, $\mathsf{rcm}'$ and $\mathsf{bl}'$, and every NOTE and NS of the note. (A descriptor's opening shows $\lambda$ but not $k$.) The value is the true one by Theorem T, and looks like a fresh draw by Theorem P. So the advantage is at most the sum of their bounds plus $q\mu$, for $q$ guesses, where $\mu$ is the largest probability of a commitment's value.
- (ii) *Assumed.* In the other cases we need extraction from an attacker that sees honest releases. The secret that it lacks is each descriptor's mask, made from the 256 bits of $\theta$. For a spend it also lacks the 192 bits of $\theta_0$, if we treat their hash as an oracle. Should this clause fail, the loss is still limited by $\mathsf{cap}$ and $\mathsf{dl}$.
- (iii) *Assumed, for the retry rules.* If an accepted stamp holds a fact $d$ with an honest $\theta$, its anchor descends from one at which that $d$ was released. The reason to expect this is check H1, by which only a recomputed fact of another kind can leave its $\mathsf{at}$ node.

##### The signer's keys and randomness

Section A.6 lists what the signer's keys and randomness must depend on, and admits two derivations. Take a registry that lacks the ML-DSA circuits, and set $\mathsf{tv}$ to $\mathsf{H2}$ of the fixed text that $\mathsf{ver}$ identifies. A *user* $u$ consists of a seed and a path in the sense of Section A.9.1, and $U$ counts every user touched by some call to a device. To keep them apart from the device's rules, we write AP5 to AP7 for rules A5 to A7 of [the signature's analysis](../signing/preimage-proof-signature.md).

**Rule S+** follows Section B.10 of [the sealed-cell design](sealed-cell-design.md), and replaces rule AP5 and the clause on keys in rule AP6. The spend key is $\mathsf{ask}=F(\mathsf{seed};\mathsf{ask},\mathsf{path},\mathsf{tv})$, a second key is $\mathsf{ck}=F(\mathsf{seed};\mathsf{ck},\mathsf{path},\mathsf{tv})$, and the randomness is the stream $F(\mathsf{ck};\mathsf{coin},y)$, where

```math
y=(\mathsf{kd},\ \text{parameter set},\ \text{build digest},\ \mathsf{msg},\ \mathsf{ak},\ \text{256 drawn bits},\ \text{attempt}).
```

The stream begins with the masks, followed by the tags with which the device compares its two runs. Nothing else takes $\mathsf{ck}$ or the stream as input, and $\mathsf{ask}$ keys only $\mathsf{kd}$. The parameter set specifies the layout of the masks, the tests, the order of nonces and the limits on tries. The only inputs to the prover are $\mathsf{ask}$, $\mathsf{kd}$, the set, $\mathsf{msg}$ and the masks. The set's fixed text makes the signature one function of $\mathsf{ask}$, $\mathsf{msg}$ and the masks.

**Proposition (AP keys and randomness).**

- (a) Under rule S+, suppose that every parameter set has the layout and meets the hypotheses of Section B.12 of [the sealed-cell design](sealed-cell-design.md), with S+ as the rule for keys and randomness. Then Theorem A-STD there holds as displayed, for classical and quantum queries, with our $U$ and with each distinct $(u,y)$ as one run.
- (b) Instead let the secret pair $\mathsf{sk}=\mathsf{H2}(\mathsf{seed};\mathsf{tag},\mathsf{path},\mathsf{tv})$ be used nowhere else, and derive the masks by rule AP5 as Section 3 of [the standard mode](cell-standard-blake3-mode.md) reads it, with $\mathsf{kd}$ as the public key and $\mathsf{rnd}=\mathsf{H2}(\mathsf{tag}';\mathsf{ak},\text{drawn bits},\text{attempt})$. Suppose that the signer meets the other hypotheses of Theorem S there, with this $\mathsf{sk}$ for its key, and obeys rule AP7 and the build rule, that builds with the same parameter set and digest compute the same function. Then Theorem S holds with $\mathrm{fr}=0$. So does Lemma V of [the cell design's bounds](cell-transfer-bounds.md), if the device of Section A.9.6 meets the hypotheses listed in Section 3 there, among them that sessions are atomic.

*Proof.* (a) The proof of Theorem A-STD reads the path and $y$ only in its passes 1 and c, under the hypotheses h1 to h4 of that page's Section B.10. Pass 1 replaces the oracle's values on the seeds by independent ones. It needs that distinct $(\mathsf{tag},\mathsf{path},\mathsf{tv})$ are distinct inputs, and that the seed enters only $\mathsf{H2}$ and the call for transparent keys. So distinct users have independent $\mathsf{ask}$ and $\mathsf{ck}$, even if their paths differ only in $\mathsf{alg}$, $t$ or $n$. The seed's other values ($\mathsf{uw}$, $\mathsf{vb}$, $\mathsf{hk}$, the nonces of ENROL and the transparent keys) have other inputs, and go to the attacker.

Pass c does the same for the inputs that begin $(\mathsf{ck};\mathsf{coin},\mathsf{kd})$, and uses the rest of $y$ as an index that the attacker knows. It does know $\mathsf{ak}$, which is a function of key digests, values handed to it and its own strings, and depends on no $\mathsf{ck}$ or mask. Rule S+ gives h1 to h3. It gives h4, that no two runs share their randomness, with no error, because $y$ names $\mathsf{kd}$, the set and $\mathsf{msg}$. The later passes read only the masks, $\mathsf{kd}$ and $\mathsf{msg}$.

(b) Of the path, Lemma V uses only that distinct paths are distinct inputs under the seed. Under the build rule, the game of Theorem S lets the attacker choose $\mathsf{rnd}$, and it can compute ours itself. Two requests with the same key, build, $\mathsf{msg}$ and $\mathsf{rnd}$ read the same masks, and are one run. For its *listed keys* we take all the public keys of Section A.1, which number fewer than $2^{26}$. Its model needs that no circuit hashes 64 or 96 bytes under another key, and inputs under witnessed keys are never whole words. ∎

A forgery here is on a pair $(\mathsf{kd},\mathsf{msg})$, which is what our Theorem A uses. Two policies that list one key can give two runs on one message, and both are counted.

If sessions are atomic and $`\mathrm{IH}_{-1}`$ holds, either part bounds the forgery term of Theorem T, in the oracle model of its theorem, with that theorem's count of queries, and assuming OW. The figures of Theorem A-STD are for $2^{31}$ keys on $2^{30}$ seeds, and those of Theorem S for $2^{30}$ keys.

Any other derivation has to be argued separately.

#### B.6 Privacy

An observer of a payment sees a proof and a body. The proof says almost nothing beyond its public part, so a simulator could have made it without the witness. Once no proof reads the secrets, the digests in the body can be replaced, one after another, by random draws. The same two moves show that co-payers learn only a sum of each other's shares.

##### A release hides its child

We need three properties of the proof system.

- **(C)** For every valid input, and for all pads, $T'$, $k'$ and $s$, the honest assignment satisfies the step's circuit. An input is *valid* if Check accepts each child, each child has an id that its slot lists and a rank below the step's, the step's rank lies in its band, and the application's checks hold. Its root is the application's output or, in a hiding step whose input holds a preimage for the trapdoor branch, any root. The part "Condition (C)", after Section BP.8, proves this, given BV, for circuits that are compiled gate by gate from the verifier and the applications, written as well-formed gate programs. Assumption IMP is that the code realizes them.
- **(PWI)** The interactive proof of a hiding shape is perfectly witness-indistinguishable, except on rare bad challenges, where the prover aborts the attempt.
- **(U)** Each leaf that it commits to is, by itself, uniform and independent of the earlier rounds.

Theorem F.2 of [our study of statistical unlinkability](../zero-knowledge/unlinkable-reproofs.md) proves (PWI) and (U) for the protocol of its Appendix F, including the dot-product lane and the partial cube. We shorten one of its sumchecks from 14 rounds to 8, by change D3 of [the pinned last level](../recursion/pinned-folding-level.md). Lemma (8-round hiding), in Section C.2 of [the sealed-cell design](sealed-cell-design.md), carries both properties over to that form.

The shapes in the next table meet the side conditions of these results. In the terms of that appendix, they have 52 rows where 16 suffice, use 140 distinct pads of the 159, and keep their parallel copies out of the zone of masks. They open the first level once, at 40 to 51 points where the masks cover 64, and their pin is a function of the masked vector $f_1$. The leaf hash does not read the Hankel key, aborts depend only on challenges, and the prover takes the least nonce.

The *public part* of an object is $\mathsf{pub}=(\mathsf{reg},\mathsf{id},\mathsf{rank},\mathsf{root})$. For a version or an aggregate, it names neither the child's id and rank, nor a note's age, nor the accounts and their policies.

**Theorem P0 (a release hides its witness).** Assume (C), (PWI) and (U). Let a prover without faults run $q$ hiding steps on valid inputs, with true randomness and at most $R=8$ attempts each. For every hash, the results, aborts included, are within statistical distance $\varepsilon(q)/2$ of a distribution $`D^*`$ that depends only on their public parts, where

```math
\varepsilon(q)=\sqrt{2qR(\delta'+N\delta)}.
```

Here $N$ is the number of hiding leaves in a proof, and $\delta=\delta'=2^{-256}$ bound the divergence due to one leaf and to the fold. The observer may be unbounded and may hold the children, which can be any objects that pass Check, even forged ones.

*Proof.* This is Theorem D.2 of [the study of unlinkability](../zero-knowledge/unlinkable-reproofs.md), whose hypothesis (C) is ours, with its Corollary D.3 for several circuits and its Proposition D.5(a) for ranks. Our Lemma F″(b) takes the place of its Lemma D.1(d). Each attempt draws its own pads, so the bound holds with $R\delta'$ for $\delta'$. NULL is a valid child, and imports are part of the witness. ∎

Two of the steps behind Theorem D.2 are proved in [Lean](../../lean/zero-knowledge/statistical-unlinkability/): the bound on one leaf (`HashProofs.leaf_hiding_toeplitz`) and the compiled prover's distance from a distribution that ignores the witness (`HashProofs.CompileCore.compilation_theorem`). Theorem D.2 itself, and its application here, are proved on paper.

Hence two releases with the same public part are within $\varepsilon=\varepsilon(1)$ of each other. The values below are [computed by a script](../../code/systems/hash-node-design/bounds.py). Nearly all of the true randomness goes into the leaves' salts, each 64 bytes long. If the randomness is seeded, the generator's advantage $`e_{\mathsf{coin}}`$ is added as well; with concrete BLAKE3 we have no number for it (Section BP.7).

| Shape | $N$ | Distance to $`D^*`$ | $\varepsilon$ | $\varepsilon(2^{40})$ | True randomness |
| --- | --- | --- | --- | --- | --- |
| $\mathrm{C_S}$ / $\mathrm{C_L}$, the wallets' shape C | $43\cdot2^{13}$ / $44\cdot2^{13}$ | $2^{-117.8}$ | $2^{-116.8}$ | $2^{-96.8}$ | 23 / 24 MB |
| $\mathrm{RF_S}$, an optional faster one | $51\cdot2^{12}$ | $2^{-118.2}$ | $2^{-117.2}$ | $2^{-97.2}$ | 14 MB |
| A, for aggregates | $40\cdot2^{14}$ | $2^{-117.3}$ | $2^{-116.3}$ | $2^{-96.3}$ | 42 MB |

##### What the software around a proof must do

A proof's bytes can hide everything while its maker gives the secret away, by refusing a job, taking longer, or repeating itself. So we rely on six rules, drawn from Appendix A.

- **W1.** Whoever receives an object runs Check, tests its id and rank, and recomputes its root from values that the chain and the session fix. A client tests every exclusion path that it asked for, those of virtual notes included.
- **W2.** Only the types in the rank table leave a machine. A hand-off holds only its named facts, with no kept root and no cut. An object that goes to an account's hosts or provers concerns that account alone, and a prover without $\mathsf{nk}'$ gets such an object or no child.
- **W3.** A prover's randomness follows Section A.1. Without the session tag $\tau$, replayed randomness would tell new notes from old ones. Aggregators hedge with a local key, or their hiding rests on the OS bytes alone.
- **W4.** Reads and waits follow Sections A.8 and A.9. The anchor and expiry are drawn after all the steps that need no anchor, and the rest is padded to a fixed time for each number of cells, since the time of a step depends on its child.
- **W5.** No secret $\theta$ appears in a note's plaintext, and $\theta_0$ and the fee slot's $\theta$ come from the session's randomness.
- **W6.** As long as a host has never had more than $\mathsf{Mn}$ live notes, no step runs out of private ranks, import depth or slots, and no unreleased step aborts.

W4 and W6 are assumptions. Payers can steer how many notes a wallet has and when they arrive, and for an arbitrary hash we have no bound on aborts. If the hash is an oracle, a plain step fails all eight attempts with probability at most $2^{-184}$, and a hiding step with probability $2^{-512}$, as we count under "Round errors", after Section BP.8.

**Theorem H (merge history is hidden).** Assume W6 and the hypotheses of Theorem P0. Let two honest makers each make an object of shape A, with the same id and anchor, over the same set of versions and with no cuts. They may start from any valid children, in any order and with repeats or extra versions, as far as ranks, slot depth and the ring $W$ allow. Then their results are within $\varepsilon$ of each other, and so are the seals over two tops.

*Proof.* The root is $\mathsf{at}(t,\mathsf{anc})$, where $t$ is the tree over the $n$ version digests in txid order, and $n$ fixes its shape. The rank is 254 or is fixed by $n$. So the public parts are equal, and Theorem P0 applies. A seal is a deterministic function of its child. ∎

A version digest holds no anchor, so the root does not name the wallets' anchors either. But the theorem is about bytes. A refusal depends on the children's ranks, depths and anchors, and nobody can check that a maker's randomness was fresh.

Cuts are a different case. Where a cut falls in the sorted list confines its txid to a range, and the txid stays the same through a renewal or a fee change; rule K1 excludes cuts from stamps on that account, but a relay that saw the cut can still make this link. A cut also exposes its digest at relays, and anyone holding the public fields of that version can check the digest against them. The mined body of a renewal does not provide those fields, as the expiry $x$ is an input to the mask of $`\mathsf{cm}_F`$. If $x$ were left out, a renewal in the same epoch would match the dead version in every field except $x$, which is known up to a step of 64, and anyone could then compute its digest. That the digest hides everything else is a heuristic claim, one that models the hash as an oracle.

Theorem P0 sets side by side two witnesses for the same root. To dispense with a witness, we turn to the simulation trapdoor and add two assumptions. **TD′** asserts that zero has a preimage $`s^*`$. **EC** states that for each id and rank in the rank table, and for `top`, there is a valid public input, constructed bottom-up from NULL, with the filler signature in every signature check.

**Lemma Sim (simulation).** Assume TD′, EC and the hypotheses of Theorem P0. Given $`s^*`$ as non-uniform advice, a simulator $\mathsf{Sim}(\mathsf{pub})$, for the public part of a hiding object of the rank table or of `top`, makes an object within $\varepsilon$ of an honest release with that public part, and $q$ such objects are together within $\varepsilon(q)$ of $q$ releases. The seal over a simulated `top` is within $\varepsilon$ of the seal over an honest one.

*Proof.* With $`s^*`$, the input that EC gives for a hiding id and rank is valid for every root. So Theorem P0 puts both it and the honest release within $\varepsilon/2$ of $`D^*`$, and $q$ of each within $\varepsilon(q)/2$. A seal is a deterministic function of its child. ∎

##### Why a body looks random

Theorem P, in Section BP.3, covers the whole system. Its core is short. Suppose that the proofs are simulated, and work in the model M0 of Section BP.1, where the hashes that no circuit computes are random oracles. Let every $\theta$ and the fee key $\mathsf{kF}$ be hidden, and for each note at least one of $\mathsf{rcm}$, $\mathsf{bl}$ and $\mathsf{nk}$. Write $D_g$ for the distribution of $`\mathsf{KH}_g`$ on 128 uniform bytes. Lemma C of [the standard mode](cell-standard-blake3-mode.md) says that a commitment with a uniform mask is close to a draw from $D_g$, whatever its message. Each use of it removes a secret from view, and so prepares the next.

1. The mask $s_a$ of a descriptor is a hash of $\theta$ and the message, so it is uniform for each message. The descriptor becomes a draw from $`D_{\mathsf{cm}}`$, and no longer depends on its account, value or identifier. With the identifier go $\lambda$, the deadline and $\mathsf{kF}$.
2. Each pad becomes a draw from $`D_{\mathsf{cm}}`$ in the same way.
3. Now $\mathsf{kF}$ is read only by its XOF, whose input $(a_F,\mathsf{fee},x)$ fixes the message of $`\mathsf{cm}_F`$. If the XOF is a PRF, then $`\mathsf{cm}_F`$ is an independent draw from $`D_{\mathsf{cm}}`$ for each fee and expiry.
4. If $\mathsf{rcm}$ is hidden, $\mathsf{cm}$ becomes a draw from $`D_{\mathsf{cm}}`$. Failing that, a hidden $\mathsf{bl}$ makes $\mathsf{pk}$ a draw from $`D_{\mathsf{pk}}`$, or a hidden $\mathsf{nk}$ makes $\mathsf{ow}$ a draw from $`D_{\mathsf{ow}}`$. The hidden key is then read only as a PRF key, on distinct $\lambda$, so each note's nullifier key $k$ is uniform.
5. The key $k$ is in no message, and its XOF gives disjoint bytes to each epoch's mask. So the nullifiers are independent draws from $`D_{\mathsf{cm}}`$.

$`D_{\mathsf{cm}}`$ need not be uniform. What matters is that every kind of tachygram shares it, so that an output's pair looks like a spend's. With $\mathsf{H2}$ and the KEM granted, and with true randomness, only nullifiers and $`\mathsf{cm}_F`$ rely on BLAKE3 as a PRF. The other commitments hide statistically.

Theorem P leaves out the time from a request to its release, which depends on the threshold, the signature scheme and the cache pages. To hide it, every wallet must wait as long as the slowest. The main text gives these waits, under "Time shows what bytes hide".

##### What co-payers learn

Say that three people share a bill, and that the third is curious and also joins the parts. It must learn that the other two paid 8 together. It should not learn whether they paid 3 and 5, or 5 and 3. The pads do this in a single run. The difficulty is that wallets keep no lasting state, so an attacker may replay a session with altered messages and hope to see one pad on two different shares.

For a session identifier $\mathsf{sid}$, let $K$ be the set of seats $q$ whose roster entry is the whole hello of an honest session for $(\mathsf{par},\mathsf{lay},q)$. An honest party whose hello was altered lies outside $K$, and the users' comparison of $\mathsf{Gh}(\mathsf{show};\mathsf{sid})$ is there to catch this.

**Theorem J2 (co-payers learn a sum).** Assume the hypotheses of Lemma Sim and of Lemma (session keys under E3) below, rules W1 to W6, and that users make the comparison. In place of true randomness, let each honest step use the hash of rule W3, with at least one of its keys hidden. A static coalition that includes the joiner, is no honest party's delegated prover or sync service, and holds no key of the honest parties' accounts beyond their addresses, may replay sessions, randomness and messages. Besides the bodies' public fields, their repeats and the outputs that pay the coalition (L1, L3 and L4 in Section BP.3), it learns

- the layout, the rosters, which hellos and drafts are equal, and the opening of the common payment;
- whether each command of an honest party succeeds (Hello, Draft with its Build, Gate, Release, the fourth send, the first release, bumps and renewals), the anchor and expiry of each party's facts $d$, and the inequalities of the co-payers' floor;
- which releases repeat byte for byte (L7 in Section BP.3); and
- $\sum_K\mathsf{val}$, for each $\mathsf{sid}$ in which all of $K$ released on one $\mathsf{ctx}$.

Its advantage in telling apart two runs that agree on these is at most

```math
2\big(\varepsilon(q)+e_{\mathsf{coin}}+e_C+e_B+8\,\mathsf{prf}+3\,\mathsf{cr}+\mathsf{EUF}+e_{\mathsf{DK}}+n_e e_f+Q^2\,2^{-255}\big).
```

Here $q$ counts the objects that honest parties send, padded PARTs and facts alike, $`e_{\mathsf{coin}}`$ is the generator's advantage, $e_C$ is the cost of Lemma C on the edge tags, $e_B$ is that of replacing the honest parties' descriptors, tachygrams and delivery fields by draws once their proofs are simulated (the five steps above, with the KEM), and $\mathsf{EUF}$ is the advantage in forging a signature under any honest key. The lemma defines the other terms, and like it the theorem covers classical queries only. Advantages are taken against attackers who hold $`s^*`$.

According to the lemma, each honest pair shares a fresh key for each $\mathsf{ctx}$. It uses these points of Section A.7, of which the last is a hypothesis.

- Nonces have 32 bytes. In $r_0$, the word $\mathsf{role}$ names a key's place (its account, or $z$), and orders the identifiers of the other keys.
- Party $p$ derives a key $F(r;\mathsf{glue})$, which we call $\mathsf{glue}$, and maps $F(\mathsf{glue};\mathsf{enc},q)$ to a uniform canonical seed $\mu$. It sends $`\mathsf{ct}_{pq}=\mathsf{Enc}(\mathsf{dv}_q,\mathsf{sg}_q,\mathsf{ek}_q,\mu,\mathsf{B2}(\mathsf{sid},p,q))`$, and this label has a personalization of its own.
- Party $q$ takes the key $\mathsf{Gh}(\mathsf{note};\mu',\text{label},\mathsf{dv}',0)$ if decapsulation returns $(\mathsf{dv}',\mu')$, and the rejection key otherwise. Only the KEM reads $\mathsf{dt}$.
- A session is a write-once record $(r_0,\mathsf{par},\mathsf{lay},p,\text{plan})$. Every call on it recomputes $\mathsf{sid}$ and its own draft, and refuses under another $\mathsf{par}$. A session file gives the record's answers for one stored $\mathsf{sid}$, or refuses.
- Every honest Hello has a hidden key of 32 bytes, drawn uniformly or hashed from a uniform seed: a fresh or replayed $z$, the $\mathsf{hk}$ of an honest seed, or a local secret. The fallback $F(\mathsf{vs};\mathsf{hedge})$ does not count.

A session's *name* consists of the input of $V_0$ and its keys, hidden ones by reference and chosen ones by value. It *answers* $\mathsf{ctx}$ if it passes Gate on it. Let $Q$ bound the fields in all calls and answers, and let $n_e$ count the ordered pairs inside $K$ over all rosters. Let $\mathsf{cr}$ be the probability of a collision of $\mathsf{H2}$, $\mathsf{Gh}$, $\mathsf{B2}$ or a digest in a proof seed, among values of 32 bytes or more. Let $\mathsf{prf}$ be the advantage against $F$, or against either hash of a proof seed, under independent hidden keys, beside the other calls that hold those keys. For $N$ keys it is at most $(T+l+N)N2^{-256}$, with the query counts of Section BP.1. The KEM's advantage $`e_{\mathsf{DK}}`$ and failure probability $e_f$ are those of Section 1 of [the labeled KEM](../delivery/cell-labeled-kem.md), with one wallet for each name and $n_e$ challenges.

**Lemma (session keys under E3).** Take the model M0, with classical queries, static corruption, and calls in any order and number. With the details above, the real game is within

```math
6\,\mathsf{prf}+2\,\mathsf{cr}+e_{\mathsf{DK}}+n_e e_f+Q^2\,2^{-255}
```

of a game in which sessions refuse once the nonce of a new name equals an earlier string, and in which:

- (i) nonces, session keys, rejection keys, the common payment's key, and the functions $F(r;\cdot)$ and $F(\mathsf{glue};\cdot)$ are independent and uniform for each name and input;
- (ii) at most one name answers a given $\mathsf{ctx}$ at a given seat;
- (iii) inside $K$, each $`\mathsf{ct}_{pq}`$ is distributed as a filler, and $`k_{pq}(l)`$ is one uniform value for each preimage of $\mathsf{ctx}$, pair $`\{p,q\}`$ and tag $l$, the same at both ends and independent of all else;
- (iv) the keys on edges that leave $K$ are computed from messages, the randomness of (i) and the KEM's ideal game, and read no plan.

*Proof.* We follow Games 1 to 4 of Theorem 9 in [our study of joint payments](../wallets/session-memory-joint-payments.md).

*Game 1.* Make each $\mathsf{hk}$ uniform, at a cost of $\mathsf{prf}$. The proof of Lemma 7 there, with roles for indices, makes $r_0$ uniform for each name, at a cost of $\mathsf{prf}+\mathsf{cr}+Q^22^{-256}$. Halt on a collision among the challenger's values of $\mathsf{H2}$ and $\mathsf{B2}$, and index all tables by preimages.

*Game 2.* Replace $F$ by a random function under $r_0$, then under $r$, and then under $\mathsf{glue}$, for $`3\,\mathsf{prf}`$. This gives (i), since rejection keys and the common payment's key are values of $F(r_0;\cdot)$.

*Game 3.* Refuse all session calls once the nonce of a new name equals an earlier string, for $Q^22^{-256}$. A replay of an old name repeats its nonce and is not refused. A hello now belongs to one name, and stands in no roster before it is returned, so $K$ is a function of $\mathsf{par}$, $\mathsf{lay}$ and the roster. Since $\mathsf{sid}$ hashes these whole, and a session drafts only with its own hello at its own seat, we have (ii).

*Game 4.* At the first call on a roster, draw $\mu$ and compute $`(\mathsf{ct}_{pq},K_{pq})`$ for all ordered pairs inside $K$, and call these pairs of label and ciphertext *listed*. No answer changes, since $\mu$ depends only on the name of $p$, on $\mathsf{sid}$ and on $q$. Each label is listed once, before any decapsulation under it, and only the session at $q$ decapsulates under $\mathsf{B2}(\mathsf{sid},p,q)$. Answer it with $`K_{pq}`$ on a listed pair, for $n_e e_f$.

Now reduce to the KEM's game, for $`e_{\mathsf{DK}}`$. Each name is a wallet, with an address issued on its uniform $\mathsf{dv}$. Each listed pair is a challenge to the address of $q$ with $\mathsf{pk}=0$, which is sound because only $\mathsf{Enc}$ and $\mathsf{Gh}$ read its $\mu$. All other strings go to the decapsulation oracle. Toward a seat outside $K$, the reduction draws $\mu$ and encapsulates to the entry as it stands, even if that holds an honest $\mathsf{ek}$. It holds all account keys, and builds the payments itself. Listed keys are now uniform and used only as keys of $F$, which we replace under them, for one more $\mathsf{prf}$.

For (iii), let $p$ be the first of the two to answer $\mathsf{ctx}$. Gate ensures that $`\mathsf{ct}_{pq}`$ is its own, and so listed. The point $(\mathsf{ctx},p,q,l)$ is evaluated only by the session at $p$, as its outbound half, and by the session at $q$, as its inbound half, both under $`K_{pq}`$. The other half uses the point $(\mathsf{ctx},q,p,l)$, whatever $`\mathsf{ct}_{qp}`$ is. So each $`k_{pq}(l)`$ has a uniform term of its own. If $q$ answers too, then $`\mathsf{ct}_{qp}`$ is listed as well, and both ends add the same two terms. Last, drop the halt on collisions, for $\mathsf{cr}$. No game uses $`s^*`$. ∎

*Proof of Theorem J2.* By the lemma, the value and mask $`(u_q,s_q)=k_{pq}(\mathsf{ed})`$ of an edge inside $K$ are uniform, fresh for each $\mathsf{ctx}$, and the same at both ends if both answer that $\mathsf{ctx}$. Barring a forgery or one of the lemma's collisions, a session passes Gate only after its approvals. Halt on a collision among the digests that a proof seed hashes, for $\mathsf{cr}$. The two hashes of rule W3 then give a uniform seed for each distinct input, at a cost of $`2\,\mathsf{prf}`$, and for $`e_{\mathsf{coin}}`$ its expansion becomes true randomness. By rule W1 every child is valid. So we can replace each object that is sent by $\mathsf{Sim}(\mathsf{pub})$, run once for each distinct input. The public part of a fourth send holds only fields of the body, the anchor and $x$.

Lemma C then turns the tags of the edges inside $K$ into draws from $`D_{\mathsf{ed}}`$, one for each edge and $\mathsf{ctx}$. Each pad is now read only by the padded shares $z$ at its two ends, and is uniform modulo $2^{64}$. By (iv), the tags and pads of edges that leave $K$ read no plan, so they are made alike in both runs. Every pair in $K$ has an edge, so the $z$, less those pads, are uniform given their sum. Since $m$ and the layout fix each share, a replay repeats the same public part. Last, the drafts and bodies become draws, for $e_B$, since rule W5 keeps every honest $\theta$ hidden. So the two runs reach the same game, and we pay for each step once on each side. ∎

##### What sync and delegates reveal

**Lemma Sv (the sieve finds every path).** Let the chain's $T_j$ follow rule K5. Let a sieve be fed the final stream from the start of its tree, which is the epoch tree or a suffix tree, and let the digest lists be tested as in Section A.8, with $\mathsf{aux}$ recomputed. Then the sieve holds the target's place in the sorted order of that tree's values and its $2^{\mathsf{sw}}$ neighbors on each side, and hence its block of $2^{\mathsf{sw}}$ leaves. For a target other than 0 and $\mathsf{max}$, the wallet obtains an exclusion path in that tree if and only if the lists are accepted and the target is not among the tree's values.

The proof is in Section BS.2. The verdicts of mode W thus depend only on public bytes and on whether the note is spent. Given W4 and W6, this is the basis of the sketch in Section BS.3 that the mode is *blind*, showing nothing of a wallet's notes.

Helpers see more than the chain does. Sections A.8 and A.9.5 give the views of a sync service, a prover of signatures and the link to the device. For the others we count a plain digest, such as a spend's identifier or $\mathsf{msg}$, as showing its inputs. Recall that $\lambda$ names the spent note, and that $k$ gives all its nullifiers.

| Party | What it sees |
| --- | --- |
| Prover of Walk or Join | Types, values, $s_a$, $m$, policies, $\lambda$, $\mathsf{dl}$ and the fields of $\mathsf{fo}$, but not $k$. A WALK names all the accounts of a mask. |
| Prover of a spend | $\mathsf{ak}$, $\mathsf{nk}'$, $\mathsf{rcm}'$, $\mathsf{bl}'$, the masks, the value, $e_0$, $\mathsf{te}$ and $k$ |
| Prover of an output | The payee's $\mathsf{pk}$, the value, $\mathsf{rcm}'$ and $\mathsf{au}$ |
| Prover of Pay | All of the above, and every nullifier of the new change if it spent an own note (one under $`\mathsf{pk}_0`$) |
| Prover of Sync | $\mathsf{cm}$, $\lambda$, $k$ and $e_0$ for its cache page |
| Holder of $\mathsf{fvk}$ or $\mathsf{pak}$ | The threshold $t$ and the key tree $\mathsf{kr}$, through $\mathsf{ak}$ |

#### B.7 What 128 quantum bits would take

[Profile P2](../../conventions.md#security-bounds) aims at $2^{128}$ quantum queries. We take the widths for it from Section 4 of [the cell design's bounds](cell-transfer-bounds.md): a 320-bit field, proof digests of 400 bits, other digests of 392 bits, seeds of 296 bits, and a signature with 304-bit keys and a round error of $2^{-262}$, with extraction eight times as costly. If the proofs have a round error of $2^{-270}$, the calculation of Section B.5 then gives 128.7 bits against burning a note, counted by length. With the cell design's round error of $2^{-264}$ it gives 126.6. Counted by queries, it needs proof digests of 408 bits, and then gives 128.8.

These figures are estimates by analogy, which assume shapes with such round errors. The shapes W and D would not serve. Step W0 of [the wide aggregation level](../short-proofs/wide-aggregation-level.md) has 64-bit keys, whatever the field. It [stands at 147.2 and 153.7 bits](../../code/systems/hash-node-design/shapes/rounds.out) in these shapes, and [cannot pass 156 and 165](../../code/systems/hash-node-design/volume.out) even with a single candidate.

BLAKE3 has 256-bit chaining values, so these widths need a wider hash. Wider proofs alone would not be enough. Rule K8 fixes commitments and nullifiers at 32 bytes for the life of the pool, which caps collision resistance near 85 quantum bits.

#### B.8 What the theorems leave out

No theorem reaches across an upgrade or a change of $E$, or covers option CERT. Sections B.2 to B.5 are about a single chain, without reorganizations, and for the retry rules there is only the proposition in Section A.9.4. No theorem here shows that an attestation or a disclosure is sound. Lemma I as stated does not cover ADDR, whose anchor is not canonical: there a spend asserts only its openings, and not that its note is $`\mathsf{cm}^*`$. The privacy results leave out timing, and keys or parties that are corrupted adaptively. Section A.11 lists what the theorems assume.

### The privacy theorem

A wallet leaks a little by design, such as the size of a transaction, so a privacy theorem must say which pairs of histories look alike. Ours lets the attacker propose any pair, and runs both symbolically. Each field that should look random is replaced by a numbered placeholder, a *serial*. If the two runs send the same pattern of serials and plain values, the theorem says that the real bytes cannot be told apart either.

For example, paying 3 to one address and paying 5 to another can both send four new serials for the descriptors and seven for the tachygrams, so the patterns agree. Now let the payment be dropped, and retried in the same epoch. If one side spends the same note again and the other does not, then only one repeats a nullifier's serial. The game refuses that pair, and we have found a leak.

We follow [the cell design's privacy theorem](../zero-knowledge/cell-privacy-theorem.md) and [its form for standard BLAKE3](../zero-knowledge/cell-privacy-standard-mode.md), which together we call *the cell theorem*. Our result is a sketch, because the wording of the game is not settled: we have not shown that it refuses every pair that would win trivially. It is about the specification, with the wallet rules E1 to E10 as Section BP.8 states them.

#### BP.1 Model and assumptions

In the model **M0**, BLAKE3 is a concrete function. The other hashes are random oracles that no circuit evaluates: $\mathsf{H2}$ (and so $F$, $\mathsf{Ex}$ and $\alpha$), $\mathsf{Gh}$, $\mathsf{B2}$, the header hash, and the call that derives transparent keys. The ML-DSA circuits evaluate Keccak, so a registry that lists them puts every user outside the model. The attacker makes $T_1$ queries before the challenger's last step, and $T$ in all, at depth $D$. The challenger makes $l$. We write $\eta=2^{-256}$, which is the $p$ of the pages that we cite.

The main tool is Lemma K3 of [the oracle lemmas](../quantum-proofs/quantum-oracle-kit.md). It lets the challenger *close* oracle inputs that hold a hidden key, and answer them from a private table. The challenger may close one input, a *point*, or all the inputs under one key, a *row*, and it may release them later. The proof also uses the variant K3P from [the KEM's quantum proofs](../delivery/delivery-kem-quantum.md), and the cell theorem's Lemma Gam, which bounds the share of keys that open a given output.

The bound has the following ingredients.

| Symbol | Meaning |
| --- | --- |
| $S$ | The sum $\sum_m\chi^2$ in Lemma C of [the standard mode](cell-standard-blake3-mode.md). Its mean over $\alpha$ is at most $\eta$. |
| $\mu$ | A bound on the probability of one value under $`D_{\mathsf{cm}}`$, $`D_{\mathsf{pk}}`$, $`D_{\mathsf{ow}}`$ or $`D_{\mathsf{ed}}`$. We assume that it also bounds that of $`\mathsf{cm}_F`$ over fresh $(\mathsf{rcm}',\mathsf{kF})$, whatever the other arguments. |
| $\mathsf{spr}$; $g'$ | $\mu+\sqrt{\mu S}$, which bounds the probability of one value of a commitment with a uniform mask; $`8\,\mathsf{spr}+2^{-235}`$ |
| $\mathsf{PRF}$ | The multi-key advantage against BLAKE3's keyed XOF, with 192 bytes per input |
| $`e_{\mathsf{coin}}`$ | The advantage against the prover's generator |
| $`e_{\mathsf{DK}}`$; $e_f$; $\mathsf{fil}$ | The KEM's advantage (DK2′ in [the labeled KEM](../delivery/cell-labeled-kem.md)), its failure probability, and the probability that it accepts a filler. We cover the instances MK and L34. |
| $`P_{\mathsf{sig}}`$; $`P_{\mathsf{obj}}`$ | The probability that distinct runs give the same key, upgrade word or signature; that two hiding steps with distinct seeds give the same string |
| $\mathsf{ab}$ | An assumed bound on the probability that a step fails |
| $\mathsf{col}$; $\mathsf{enr}$ | The probability of a collision among the values in step 2 of Section BP.5; the term of Lemma (enrollment) |

$\mathsf{PRF}$ and $`e_{\mathsf{DK}}`$ are taken against attackers who hold $`s^*`$. They and $`e_{\mathsf{coin}}`$ are taken at the running time of the attacker and the challenger together, since each reduction runs both. At the counts of Section BP.7, the challenger's part is up to $2^{76}$ oracle calls and $2^{47}$ steps. To take $\mu\approx\eta$ is to assume preimage resistance at every target. Collision resistance, read as $T^2\eta$, gives only that $\mu$ is at most about $2^{-128}$.

We assume (C), (PWI), (U), TD′ and EC from Section B.6. We take the cipher SIV and the condition S0 on signing keys from the cell theorem. Honest links are ideal, there are no faults, and there is one circuit digest and one build. Four more assumptions follow, and a fifth, SYM, is in the next section.

- **VAL.** The challenger drops blocks that fail rules K0 to K7, and reorganizations deeper than 128 against one global tip. The test is public, and includes Check and rule K5, which a wallet takes on the validators' word unless it builds the epoch trees itself.
- **FIT.** Within the limits LIM below, the schedule and layouts meet no limit on rank, depth or slots, and every live note of a synced host is spendable. This is the game's form of rule W6.
- **CLK.** A command takes no time, and the time is one of its arguments. This idealizes the waits and paddings of Appendix A, and the KEM's constant work. The time of the steps that need no anchor is unseen, or else goes into Tell.
- **SID.** An honest party approves a joint payment only if all the honest parties with whom its user means to pay show the same value of $\mathsf{Gh}(\mathsf{show};\mathsf{sid})$.

FIT, CLK and SYM are assumptions about a wallet's code. The prototype meets none of the three (item 8 of Section A.12).

#### BP.2 The game

The challenger holds the honest seeds, devices and host states, and a bit $b$. The attacker sends pairs of commands, one for each *side*, and the challenger runs the one on side $b$. The advantage $\mathsf{Adv}$ is the difference between the probabilities $P_0$ and $P_1$ that the attacker outputs 1.

| Purpose | Commands |
| --- | --- |
| Setting up | Seed, Enrol, Account, Host (with a key level, sync mode and birthday), Addr (handed to the attacker or not) |
| Reading the chain | Feed; Sync, which sends ranges, and in mode C lists |
| Paying | Build, Mint, Log, Share, Approve, Prep (the steps that need no anchor), Prove (a first release, renewal or bump), Release (of parts of a body and an object of the rank table, to the attacker or over an honest link) |
| Joint payments | Hello, Draft, Gate, Part, Send4 (the fourth send), Join |
| Other roles | Merge (`rel`, `top` or the seal), Serve, Delegate, Accept (a returned object), Attest, Disclose |
| Reacting | Tell, a predicate of a host's result that reads only plaintext, verdicts and sent strings |
| Mishaps | Clone, Rollback, Restore, Crash, Lose (any caches, sessions or log entries) |

The attacker causes drops and reorganizations through Feed, and users' acts are arguments. Chains, versions, lists, exclusion paths, and foreign drafts, plans and objects are the attacker's strings, the same on both sides. ENROL nonces are fresh. Any other random input ($z$, fresh bytes, OS bytes, device bits or a local hedge key that is drawn) may be fresh, chosen, or a replay of a hidden one in the same role.

Some random *choices* shape the pattern itself: a layout's order, an address's class, the tip of a renewal, and the births and deaths of virtual notes. As in the cell theorem, the attacker couples the two sides' choices, each with its own distribution, and is sent both. A choice is coupled only while the call that derives it is closed. Otherwise it is an open term in its key, computed on each side and counted as sent. Without this clause, a delegate who holds $\theta_F$ could compute the tip of the renewal and compare it with the two coupled tips.

##### Hidden and shown keys

The game tracks three groups of keys.

- *Oracle keys* are the seed, $\mathsf{vb}$, $\mathsf{vs}$, $F(\mathsf{vs};\mathsf{nk})$, $\mathsf{vr}$, $\mathsf{iv}$, $\mathsf{chg}$, $\mathsf{ovk}$, $\mathsf{dk}$, $\mathsf{dt}$, the key $\mathsf{bk}$ of an address's blind (from $\mathsf{dk}$, under the tag of that name), $\mathsf{nk}$, $\mathsf{bl}$, $\mathsf{rcm}$, $\mathsf{kn}$ and the memo key $\mathsf{km}$; $\mathsf{hk}$, local keys, the random inputs, ENROL nonces, $\tau$ and *hedges* (values of $\mathsf{Gh}$ on a hedge key); and $V$, $r$, $\mathsf{fs}$, $\theta$, throwaway seeds, $V_0$, $r_0$ and its summands, $F(r_0;\mathsf{com},\mathsf{sid})$, $\mathsf{glue}$ and $`K_{pq}`$.
- *Circuit keys* are $\mathsf{nk}'$, $\mathsf{bl}'$, $\mathsf{rcm}'$, $k$ and $\mathsf{kF}$, and the masks $`s_{\mathsf{nk}}`$, $`s_{\mathsf{bl}}`$, $s$, $s_a$, $`(\mathsf{rnd},s_{\mathsf{pad}})`$ and $`(u,s_{\mathsf{ed}})`$.
- We also count as keys the KEM seeds of payments ($\mu_s$) and of sessions, $\mathsf{ak}$, $\mathsf{ow}$, $\mathsf{idx}$, and the $\mathsf{pk}$ of an address that was not handed over.

A side may mark a key as *shown*, but only when the key is first made. It is sent then, or at Build if it belongs to a build. Only an address may be handed over later, by repeating Addr. The keys $V$, $r$, $V_0$, $r_0$, $\mathsf{glue}$, $`K_{pq}`$ and $`(u,s_{\mathsf{ed}})`$ cannot be marked alone. The source $X_0$ of the transparent keys is shown at Seed.

An oracle call is *closed* if it holds a hidden oracle key. So are $\mathsf{Gh}(\mathsf{note})$ with its KEM seed or $\mathsf{pk}$ hidden, $\mathsf{fp}$ with $\mathsf{pk}$ hidden, and the early points defined below. We also call $\mathsf{Enc}$ closed if its seed and $\mathsf{dt}$ are hidden, and likewise a commitment with a hidden mask and an XOF under a hidden key. Every other call is *open*. An account is closed if some $\mathsf{vb}$ of it is hidden, or for a throwaway key its seed. A member's seed brings $\mathsf{ZA}$ and with it every $\mathsf{vb}$, so all the members of a closed account have hidden seeds. Only the challenger's hosts name a closed account to a device, and only for their own Builds.

**Rule X** says what else goes with a shown key. Chosen random inputs are shown, and so are keys that open calls output, except for $V$, $V_0$ and hedges, which are never sent. Other open outputs are terms, sent only inside a message. Plain digests ($\mathsf{id}$, $\mathsf{fo}$, $\lambda$, $\mathsf{msg}$, $M$, $D$, $\mathsf{ak}$, facts and roots) are open terms. Sending an open term sends its subterms, and the challenger refuses if one is an unmarked key. The exceptions are values that nothing tests: the signing secret $\mathsf{sk}$, $\mathsf{sd}$, session keys, and the randomness of signatures and fillers.

In the next table, each item on the left *brings* those on the right. They must be shown from when they are made, or the challenger refuses.

| Shown or done | Brings |
| --- | --- |
| A key level | The levels below it |
| $\mathsf{nk}$, $\mathsf{ovk}$, $\theta$, $s_a$ or $`s_{\mathsf{pad}}`$ | $\mathsf{ak}$ |
| $\mathsf{ak}$ | Its policy: $t$, every $\mathsf{kd}$ and the leaves' preimages |
| $\mathsf{chg}$, $\mathsf{iv}$ or $\mathsf{bl}$ | $\mathsf{ow}$ |
| A mask from $\mathsf{Ex}$ | Its 32-byte key |
| $s_a$ | Every key in $\mathsf{id}$: $\theta_0$, or $\mathsf{rcm}'$, $\mathsf{kF}$ and $`\mathsf{pk}_0`$ |
| $s$ | $\mathsf{pk}$ |
| A fee slot's $\mathsf{kF}$ or $\mathsf{rcm}'$ | The other, and $`\mathsf{pk}_0`$ |
| $\mathsf{km}$; $\mu_s$ with $\mathsf{dt}$ hidden; Disclose; a payee that was not issued | $\mathsf{kn}$ |
| $\mathsf{kn}$ | $\mathsf{pk}$, $\mu_s$ and the position's pair of tachygrams |
| An open $\mathsf{out}$, a mint, an ADDR proof, $\mathsf{bl}$, or a payment's $s$ | The address |
| $\mathsf{dt}$ | $\mu_s$ and $\mathsf{dv}$ of receipts. Addresses are then handed over at once or never. |
| A member's seed, or Share to the attacker | $\mathsf{ZA}$ and every key of the plan |
| A seat outside $K$ (rule Zd) | The opening of $\mathsf{com}$, both keys of the seat's edges, and their KEM seeds |
| Delegate | Every word of the delegated witness, and for a Join or the fee also the fee slot's $\theta$ and $\mathsf{rcm}$. No delegate runs Edge for a member of $K$. |

Only $z$, an $\mathsf{hk}$, a local key or a $\mathsf{vb}$ can close $r$ or $r_0$, and otherwise all keys of the plan are shown. An object whose proof seed (Section A.1) is open needs what Delegate needs. Its descendants are sent too, down to objects of the rank table, and it brings the seeds of the hiding ones outside the table. Such an object is an open term, which steps 3 and 4 of the proof skip. NULL is never sent otherwise.

##### The symbolic run

Every field is a *term*: a constant, a serial, or an open function of terms. A field is a serial only if the call that outputs it is closed, which for a memo means by $\mathsf{km}$. Table 1 gives each serial a *name*, and serials repeat when their names do. Unless the table gives a distribution, a serial is uniform, or is what its algorithm makes from uniform bits.

$`\mathsf{Sym}_c`$ runs the command of side $c$ on terms, and reads a string that equals a sent serial as that serial, except that 64-bit fields are compared as strings. A value is *listed* if the challenger built it. A hiding object is the pair of its proof seed's name and the term $(\mathsf{id},\mathsf{rank},\mathsf{root})$. A plain object or a seal has no randomness, and is the open term of its id, rank, witness and children.

| Table 1: field (distribution) | Closed by | Name |
| --- | --- | --- |
| A build's order, $\theta$, $\theta_0$, $\mathsf{fs}$, dummies' $(\mathsf{rcm},\mathsf{pk})$, fillers ($\mathsf{Fill}$, for a $\mathsf{ct}$) and their randomness, request id, throwaway seed and $\mathsf{glue}$ | $r$ | The build, a tag and a position. A build is $z$, its hedge keys and the input of $V$, or if joint the name of $r_0$ and $\mathsf{sid}$. |
| A session's nonce, key, $\mathsf{dv}$, $\mathsf{sg}$ and $\mathsf{ek}$; its rejection key; the seed, $\theta$, $\mu_s$ and $\mathsf{out}$ of $\mathsf{com}$ | $r_0$ | $z$, the hedge keys and the input of $V_0$; also $\mathsf{ct}$; also $\mathsf{sid}$ and the position |
| A session's KEM seed; its $\mathsf{ct}$ ($\mathsf{Fill}$) and $`K_{pq}`$ | $\mathsf{glue}$; also $q\in K$ | $(\mathsf{sid},p,q)$ |
| $\mathsf{sk}$, $\mathsf{uw}$ and $\mathsf{vb}$; signing randomness | The seed | The path; $\mathsf{sk}$, $\mathsf{kd}$, $\mathsf{ak}$, build digest, $\mathsf{msg}$, bits and attempt |
| A policy's fillers, the account id | $\mathsf{vs}$, $\mathsf{vb}$ | The account |
| A payment's $\theta$ | $\mathsf{ovk}$ or $\mathsf{fs}$ | The account, $a_l$ and the position |
| $a$ ($`D_{\mathsf{cm}}`$); a pad ($`D_{\mathsf{cm}}`$) | $s_a$; $`s_{\mathsf{pad}}`$ | Its $\theta$ |
| $\mathsf{ct}$ ($\mathsf{Fill}$); $\mathsf{out}$ and $\mu_s$ | $\mu_s$ and $\mathsf{dt}$; $\mathsf{ovk}$ or $\mathsf{fs}$ | The label |
| $\mathsf{hp}$, $\mathsf{ho}$, $\mathsf{mem}$, $\mathsf{rcm}$ | $\mathsf{kn}$, itself closed by $\mathsf{chg}$, $\mu_s$ or $\mathsf{pk}$ | The label |
| $\mathsf{cm}$ ($`D_{\mathsf{cm}}`$); $\mathsf{pk}$ ($`D_{\mathsf{pk}}`$); $\mathsf{ow}$ ($`D_{\mathsf{ow}}`$) | $s$; $`s_{\mathsf{bl}}`$; $`s_{\mathsf{nk}}`$ | Its $\mathsf{rcm}$; $\mathsf{bl}$; $\mathsf{nk}$ |
| $`\mathsf{cm}_F`$ ($`D_{\mathsf{cm}}`$) | $\mathsf{kF}$ | The label (in ATTEST, the build) and $(a_F,\mathsf{fee},x)$ |
| $k$ | The first hidden of $\mathsf{rcm}'$, $\mathsf{bl}'$, $\mathsf{nk}'$, or $\mathsf{vs}$ for a virtual note | That key and $\lambda$ |
| $`\mathsf{nf}_j`$ ($`D_{\mathsf{cm}}`$) | $k$ | $(k,j)$ |
| $\mathsf{dv}$, $\mathsf{sg}$, $\mathsf{ek}$, $\mathsf{idx}$ | As in the cell theorem | As there |
| The id of a seen entry | $\mathsf{vr}$ | The account and txid |
| An edge tag $g$ ($`D_{\mathsf{ed}}`$) | $`K_{pq}`$ or $`K_{qp}`$ | $`(\mathsf{ctx},\{p,q\})`$ |
| A padded share $z_p$, less its open pads (64 bits) | Rule Zd | $(\mathsf{ctx},p)$ |
| A proof seed; $\tau$ | OS bytes, fresh bytes, $\tau$, $\mathsf{hk}$ or a local key; one of the first three | All its arguments, with witness and children as terms |
| The digest at an early point | An unsent closed $\mathsf{out}$ or digest in its input | Its input |

The last line is there because $m$ can be sent before the body that it hashes. An *early point* is any $\mathsf{B2}$ node above an $\mathsf{out}$ field: the digests of a slot and of the half that holds $\mathsf{out}$, the inner digests, $m$, the txid, $\mathsf{vid}$ and the transparent sighashes. Until it is sent, $\mathsf{out}$ acts as a hidden key for the node above it, and each such digest does the same for the next.

**Rule Zd** handles shares. Here $K$ is the set of seats whose roster entry is a listed hello for that layout and seat, with $r_0$, $r$, $\mathsf{glue}$ and the session key hidden, whoever sends from the seat. At the first Part of $p$ on $\mathsf{ctx}$, take $z_p$ less its pads to seats outside $K$. This is a new serial if another member of $K$ has yet to release on $\mathsf{ctx}$. Otherwise it is $\sum_K\mathsf{val}$ minus the other members' terms.

$\mathsf{Sym}$ decides every branch by five tests.

- **Z1 (trial decryptions).** With shown keys it runs the trial, except on the challenger's unsent data, where it decides by terms or rejects. With $\mathsf{chg}$ hidden, Own accepts exactly a listed own output (label, $\mathsf{cm}$ and header) or a listed fee note (label, $\mathsf{ho}$, $a_F$, fee, $x$ and $`\mathsf{cm}_F`$). If $\mathsf{kn}$ or $\mathsf{kF}$ is shown, it accepts exactly if the label and any $\mathsf{ho}$ are listed and the open test passes. With $\mathsf{ovk}$ hidden, Out is as in the cell theorem, and Sent accepts exactly if, in addition, the listed $a_l$ sits at a label position and the output's position agrees. In and memos are as in the cell theorem. A serial of $\mathsf{Fill}$ is rejected under any other label, and In accepts a mint exactly if $(\mathsf{dv},\mathsf{pk})$ is an address that the account has issued.
- **Z2 (occurrence).** Whether a nullifier, commitment, descriptor or txid occurs, or is in $`\mathsf{Base}_j`$, is decided by terms on the challenger's unsent data, and by strings if the value is sent or open. Otherwise the answer is no.
- **Z3 (equality).** Inputs, ids, addresses, $\mathsf{sid}$, $\mathsf{ctx}$ and drafts are compared as terms.
- **Z4 (wallet logic).** Ranges, defaults, fit, the floor, the order of notes, the schedule, waits, rules A1 to A5 and Y1 to Y4, and the stops of Prove read plaintext, choices, strings, verdicts and the log.
- **Z5 (verification).** Tests of objects, roots, lists, signatures and the attacker's exclusion paths are run openly, or are true of the challenger's own. An own exclusion path exists exactly if the list is accepted and Z2 says that the value is not recorded.

**Assumption SYM** is that hosts and devices branch on nothing else, and that they order serials only once these are sent, or as arguments. The last clause covers sieves (by Lemma Sv), key digests, ENROL nonces and an honest service's lookups. SYM also includes the cell theorem's assumption on data flow: every value that is sent is described by its term, and under Rule X a hidden value is read only where the proof says. We read all this off Appendix A.

**Rule EQ** is the heart of the game. The challenger refuses a pair of commands unless the two sides' success bits and patterns of sent terms agree, up to one bijection of serials that preserves distributions and serves for the whole game. In this comparison some terms count as sent.

- A descriptor, pad or $\mathsf{cm}$ whose mask is shown counts at Build.
- The headers $\mathsf{hp}$ and $\mathsf{ho}$ count once their position's $\mathsf{cm}$ and pad are sent, or $`\mathsf{cm}_F`$ is sent, or $\mathsf{kF}$ is shown. Sending $\mathsf{B2}(\mathsf{ho})$ sends $\mathsf{ho}$.
- Merge or a cut sends every txid, live or cut.
- Lists, and a policy's key digests, count in the order that the command names, and the attacker sorts them.
- An early digest keeps its serial. Sending an $\mathsf{out}$ or a digest sends again every sent digest above it, and sending a digest's last key sends the equation that it is $\mathsf{B2}$ of its whole input. A released point counts as a sent key of the points above it, and its input is sent only inside the equation of a sent digest.

**The limits LIM** count both sides. There are at most $n$ each of seeds, cells, builds, released steps, sessions and edges, and at most $n$ accounts and addresses (issued or accepted by decapsulation) together. A hiding step counts as *released* if its id and rank are in the rank table or it is `top`, whether or not it is sent. There are at most $4n$ notes, virtual ones included, $\mathsf{Mn}$ live notes per host, and $J=2^{13}$ epochs. There are at most $n_s$ steps, $4n$ of them hiding, $q$ trials and $B$ closes. $P_N$ bounds the pairs of a value and a serial or string that it is tested against or must differ from, where the value is an unsent serial, of 256 bits or from some $D_g$, or a label or descriptor whose mask or $\theta$ is shown but fresh. As in the cell theorem, there are $U$ accounts, $q_m$ altered memos, $P_d$ pairs of diversifiers in one account (or, for mints, in any), and $P_i$ pairs of a closed $\mathsf{idx}$ and another shared path on the same seed.

The game has two readings. In **(a)**, $\mathsf{Sym}$ reads everything that passes VAL or Check, even a forged spend of an honest note, and a wallet's reaction to it counts as leakage.

Reading **(b)** takes that leak out, at the price of relying on spend authority. Approve, or a signature by a throwaway key, counts as sending $m$. $\mathsf{Sym}$ ignores any version that shows a value of a closed account *out of place* for that side, meaning anywhere but where its build put that note or output, under an $m$ so sent. This covers sent or open nullifiers, virtual ones included, and listed descriptors, pads and commitments, in $L$, in a pair or as $`\mathsf{cm}_F`$. A nullifier belongs to its note's $\mathsf{ak}$, and the others to their $\mathsf{au}$. $\mathsf{Sym}$ also ignores a version that shows a listed descriptor over anything but its own sent or open pair, or for $a_F$ its own $`(\mathsf{fee},x,\mathsf{cm}_F)`$.

#### BP.3 The bound and the leak

The oracle lemma costs roughly the probability of guessing one of $v$ keys, when no value of a key has probability above $\eta'$. For classical queries the cost is

```math
K(v;\eta')=(T+T_1+l)\,v\,\eta'+2B(B+l)\,\eta'.
```

For quantum queries it is $2\sqrt{DTv\eta'}+B\sqrt{4T_1\eta'}+2B(B+l)\eta'+lv\eta'$, given the cell theorem's Lemma BT on closes, which we only sketch for this design. Write $K(v)=K(v;\eta)$, and let $C(N)=\sqrt{N2^{-257}}$ be the cost of replacing $N$ commitments by random draws. Let $\delta$ be the sum of the terms below, one line for each step of the proof in Section BP.5.

| Step | Terms |
| --- | --- |
| 1. Oracle keys | $`K(4n)+\mathsf{enr}`$ |
| 2. Names | $\mathsf{col}$ |
| 3. Completeness and randomness | $`(n_s+T_1)\,\mathsf{ab}+e_{\mathsf{coin}}`$ |
| 4. Simulation | $\varepsilon(n)$ |
| 5. The KEM | $`C(2n)+e_{\mathsf{DK}}+e_F`$ |
| 6. Keys from the KEM | $K(3n)$ |
| 7. Commitments | $`C(14n)+K(2n;\mu)+C(n)+3\,\mathsf{PRF}+C(2n)+C(4nJ)`$ |
| 8. Early points | $K(n)$ |
| 9. Tests | $g$ |

The test term is

```math
g=(P_N+3q+1)\,g'+q\,\mathsf{fil}+(P_d+P_i+q_m)\,2^{-128}+P_{\mathsf{sig}}+P_{\mathsf{obj}}+K(4n),
```

with the last term taken at $T=T_1$. The attacker's queries multiply $\mathsf{ab}$ because plain steps have no randomness and the attacker picks their children.

**Theorem P (privacy; a sketch).** Take a classical attacker, and assume Section BP.1, SYM and the hypotheses of Lemma (enrollment).

- (a) In reading (a), $\mathsf{Adv}\le2\delta$.
- (b) In reading (b), given rule TA on throwaway keys (Section BP.5), $`\mathsf{Adv}\le6\delta+2\,\mathsf{Adv}_T`$. Here $`\mathsf{Adv}_T`$ is the bound of Theorem T at $T_1$ queries, with the work of the challenger's hosts and provers as the honest work, for the events of Theorems A, F and Y on closed accounts. It counts the throwaway keys as signers, as in Lemma (throwaway keys).
- (c) Section BP.6 gives the form for an attacker who sees only the chain.

Part (a) has no term for soundness, extraction or forgery. The terms $\mathsf{col}$, $\mathsf{enr}$, $\mathsf{ab}$, $g$ and $`\mathsf{Adv}_T`$ face only the $T_1$ queries made during the game, so later computation does not raise them. The quantum form of the proof is only outlined.

Rule EQ defines the leak, but does not display it. Here it is for reading (b), when only addresses are shown.

**Proposition (the leak).** In that case, rule EQ compares the following.

- **L1 (public fields).** The number of cells, $\mathsf{vbal}$, transparent items and keys, mints, the fee, expiry and anchor, and the subjects of ATTEST. Also the lengths, types and recipients of releases, and the commands at which they happen.
- **L2 (success).** Tell, and the success of every command, which reflects funds, rules Y1 to Y4, waits and stops. A release whose expiry is more than 64 above the first shows that the deadline is not the short default (Lemma (long dl), Section BP.8).
- **L3 (repeats).** Versions of one build repeat descriptors, delivery slots and output pairs. Spends repeat a nullifier exactly if they spend one note in equal or adjacent epochs, so a renewal across a boundary, a retry or a race shows which positions spend. Other repeats are $m$ at Approve, equal address classes, $a_i$ in PAYER, and the nullifiers in ADDR at equal $\nu$, subject and text. Under chosen or replayed randomness, builds repeat exactly if $z$, the hedge keys and all of the input of $V$ do, and likewise hellos. A $\mathsf{dv}$ repeats exactly if its account, mode and argument do.
- **L4 (outputs to the attacker).** Their position, value and text, at Build.
- **L5 (reads).** Their ranges and mode, and so the start of the scan, the cache's height and any loss of state. In mode C, the lists with their counts, births and deaths, real and virtual alike, and their equalities with each other and with shown versions. Virtual lists thus link an account's hosts.
- **L6 (joint payments).** The layout, rosters, equal hellos and drafts, the verdicts of Gate, the common payment, the anchor and expiry of each party's facts $d$, and $\sum_K\mathsf{val}$ once all of $K$ have released on one $\mathsf{ctx}$.
- **L7 (replays).** An object's bytes repeat exactly if all the arguments of its seed do. So replaying every random input but one tests whether that one was read, which can show a threshold of 1, a NULL child or an order of merging.
- **L8 (aggregates).** The set of versions, the anchor, and each cut's place, txid and version digest with its subterms.
- **L9.** The distributions of the coupled choices.

*Proof.* Every other field is a serial, and descriptors and tachygrams all have the distribution $`D_{\mathsf{cm}}`$. An object's id, rank and root are functions of L1 and the fields. Names show only through equality. By Lemmas Hr and UL, the equalities of Table 1 are those of L3 and L5 to L7. ∎

Suppose that each build, address and step has one fresh random input. Then distinct acts have distinct names. Take mode W, since the lists of mode C show when notes were born (L5), and set aside outputs to the attacker (L4) and joint payments (L6). The account, a note's age and value, the payee, the text, the threshold and quorum, the order and the cache page then act only through L1, L2, L9, repeated nullifiers and equal address classes. The threshold and quorum also act through the number of approvals of $m$, in L3. The deadline, fee cap and kind of custody act through renewals and bumps, in L2. Of a host's state, $\mathsf{Sym}$ reads only the cache label, the log, the session bits and the names of seeds, by FIT and Lemma Sv. So clones, rollbacks and losses show only through L2, L3, L5 and L7.

The theorem does not bound how much the retry rules put into L2. When keys are shown, Table 1 and Rule X say what leaks. They concede more than the table in Section B.6, since they give away $\mathsf{id}$, $\mathsf{fo}$, $\mathsf{ak}$ and $\mathsf{vd}$ whole.

#### BP.4 Lemmas

The steps named here are those of Section BP.5. The first two lemmas say that replaying randomness can repeat a value, but cannot reuse a mask on a different message.

**Lemma Hr (names fix bytes).** After step 1, closed values of $r$, $r_0$ and the proof seeds are uniform for each name. Equal names give equal bytes, except with probability $\mathsf{col}$, and the name of a proof seed fixes the statement and witness.

*Proof.* Each of these points holds a hidden key. For $r_0$ it is one summand, whose input names the other keys by their identifiers. A build's bytes are a function of the input of $V$ (rule E10), of $r$ and of static keys. A proof seed hashes a digest of the witness and children. ∎

So each $\theta$ meets one inner digest and one $\mathsf{au}$. Each $\mathsf{kn}$ meets one $(\mathsf{pk},v,\psi)$, or one value $w$ of a fee slot, and each $\mu_s$ meets one address.

**Lemma UL (labels are unique).** Consider the labels and descriptors $a_l$ of the builds whose $r$ is closed. Except with probability $P_Ng'+\mathsf{col}$, each differs from every earlier label or descriptor that has another name, and no string of the attacker tries or meets it before it is sent.

*Proof.* Step 1 halts otherwise, by a test that reads none of the keys that it closes. After step 7, a descriptor or pad with a hidden mask is an independent draw from $`D_{\mathsf{cm}}`$, unread until it is sent. If its mask or $\theta$ is shown but fresh, it is sent at Build, and meets a given earlier string with probability at most $g'$. A pad whose $\theta$ comes from a shown $\mathsf{ovk}$ is an open term in $a_l$, so sending it sends $a_l$. Two such pads meet only through a collision or equal values of $`(\mathsf{rnd},s_{\mathsf{pad}})`$. ∎

If $r$ is open, the attacker can compute a build's labels in advance. Rule X then shows all the keys of its plan anyway.

**Lemma CC (many commitments).** Let $N$ values $`\mathsf{Com}_g(m_i;s_i)`$ be made in turn, on arbitrary messages, with each mask $s_i$ uniform given everything before it and read nowhere else. Replacing them by draws from $D_g$ costs at most $C(N)$.

*Proof.* Let $P_m$ be the distribution of a commitment to $m$. For a fixed $\alpha$, the chain rule bounds the Kullback–Leibler divergence by $`\sum_i\mathbb{E}\,\chi^2(P_{m_i},D_g)\le NS`$. Apply Pinsker's inequality, and then Jensen's over $\alpha$, which is independent of BLAKE3. ∎

Unlike Lemma C's own bound, this needs no limit on the number of masks per message. For one fixed $\alpha$ the cost is $2^{20}$ times greater, outside a share $2^{-38}$ of the $\alpha$, by Markov's inequality for each of the four keys $g$.

**Lemma Zd (shares).** If the pads inside $K$ are uniform for each $`(\mathsf{ctx},\{p,q\})`$ and are read only by the shares, then rule Zd gives the exact distribution.

*Proof.* If $q$ has not released, the pad between $p$ and $q$ is in no share before $z_p$, and will enter only $z_q$, so $z_p$ is uniform. At the last release the pads cancel, and $\mathsf{ctx}$ fixes each $\mathsf{val}$. The joint distribution follows by induction on releases: given the shares shown, the sums of pads owed to the other parties are uniform, subject to their total. ∎

The game bars the attacker from naming a closed account to a device. The last lemma shows that it cannot reach one through ENROL either.

**Lemma (enrollment).** Let the device's draw $z$ have 256 bits, and let $n$ bound all ENROL sessions, including those that the attacker hosts. Let each closed shared account be made by one command Enrol, on honest seeds and the challenger's hosts. Let Hit be the event that a session on a hidden seed computes the $\mathsf{idx}$ of a closed account of either side, outside the command that made it. Then for classical queries, in the game after step 1,

```math
\Pr[\text{Hit}]\le2(T_1+n)U\eta+n^2\eta.
```

This is at most the cell theorem's term $\mathsf{enr}=(T_1+n)(U_e2^{-128}+15n\eta)$, with $U_e\le U$ as defined there, and step 1 holds for the paths of Section A.9.1.

*Proof.* Two draws $z$ agree with probability at most $n^2\eta/2$. Otherwise each nonce is the value of a new point in a closed row, so it is uniform when drawn, and two nonces agree with probability at most $n^2\eta/2$. The input $`I^*=(\mathsf{pe},\text{nonces})`$ of a closed $\mathsf{idx}$ holds a nonce drawn in the same command. So it equals one of the $T_1+n$ earlier inputs at its tag with probability at most $(T_1+n)\eta$, for each of the $U$ accounts.

Outside these events the challenger is the first to call $`I^*`$. The input $I$ of another session holds that session's own nonce, which is not in $`I^*`$. Of $I$ and $`I^*`$, the one called later has a fresh uniform value of 256 bits, whether $`I^*`$ is closed or its nonces are shown. There are at most $(T_1+n)U$ such pairs, which gives the bound, and $U\le n$ gives the comparison.

A closed account has only hidden seeds, and equal paths have equal $\mathsf{idx}$, so the further fields of our paths (the scheme, threshold and number of members) only make it harder to name a closed one. Naming it through ENROL is the event Hit. Rule X bars naming a shown $\mathsf{idx}$ directly, and an unshown one is met with probability $\eta$ for each of the $P_i$ pairs. Otherwise step 1 reads a path only as a name, since the row of a hidden seed is closed whole and distinct paths are distinct points. ∎

If no closed $\mathsf{idx}$ is shown, then $P_i$ also counts the paths made by ENROL, and $\mathsf{enr}=0$.

#### BP.5 Proof sketch of Theorem P

We change the game in nine steps, until the challenger only runs its commands symbolically and draws each serial at random. Call that ideal game $I^b$. A tenth step shows that $I^0$ and $I^1$ are the same game.

The order matters. A commitment can be replaced by a random value only when nothing else reads its mask, and the provers read the masks. So we first make the keys uniform, then simulate the proofs, and only then replace the commitments. Each replacement removes a message, which may have been the last use of some other key, and in this way we reach the nullifiers. We take what reads each value from the written rules, as the cell theorem does in its assumption DF.

Section BP.3 lists the cost of each step, which bounds the change in the probability of any event on the attacker's view and the challenger's history. The challenger runs both symbolic executions throughout. When it computes a value again, in rule A2, Log or Prove, it repeats the closed calls.

**Step 1: oracle keys.** In one use of the oracle lemma, we close the row of each hidden seed, key of $F$, $\theta$, $\mathsf{nk}$, $\mathsf{bl}$ and $\mathsf{rcm}$ as it is made. Of the keys $\mathsf{kn}$, $\mathsf{km}$ and $\mathsf{rcm}$ we take only those of own, fee and dummy outputs. The others, and the keys $`K_{pq}`$ between co-payers, wait for steps 6 and 7(ii). Any other call that holds a hidden oracle key, of none of these four kinds, is closed as a single point. We halt if two keys or points coincide, if an open call has a closed input, if Lemma UL fails, or if the attacker names the path of a closed account.

Let $\mathbf w$ be all the values that key none of these calls: circuit keys, masks, proof seeds, $\mathsf{sk}$ and $\mathsf{uw}$ (by S0), $\mathsf{sd}$, $\mu_s$, pads, identifiers and the keys of trials. BLAKE3, the provers, the KEM, the signers, the sieves and all branches read only $\mathbf w$. Each closed input holds its key at a fixed position, and each key is random or is the output of a call with a name of its own. So the keys are uniform given $\mathbf w$ and the view. A query has one tag, and a tag is used with at most $4n$ keys, the number of $\theta$'s, which gives $K(4n)$. The accounts' paths are treated as in the cell theorem, with Lemma (enrollment) for the further fields in our paths.

The id of a seen entry is one of the values $\mathbf w$. It lies in the row of $\mathsf{vr}$, at a tag of its own, and its argument is the txid of a version that the attacker fed. So it is uniform for each account and txid, and copies of a host agree on it. It keys no call. It is read only by tests of equality, which are among the $P_N$ pairs while it is unsent, and as a field of $V$ and $V_0$, which step 2 replaces by their names.

One change precedes all this. An account that tries a mint with a $\mathsf{dv}$ that it never issued now answers no, without calling the oracle. The games agree until such a trial would have passed. That is an event on the oracle, with its open and closed parts merged, and its probability is at most $qg'$ plus the value of $K(4n)$ at $T=T_1$. Here we use that $\mathsf{bk}$ is fresh, and that by Lemma Gam at most a share $g'$ of keys passes. If the $\mathsf{dv}$ is issued later, its mask is closed.

**Step 2: names.** We index the challenger's tables by terms, and draw masks, one-time pads and the field $\mathsf{out}$ directly. So the challenger no longer reads $V$, the inner digests inside $s_a$, or the $\mathsf{adr}$ and $\mathsf{fp}$ of a hidden $\mathsf{pk}$. We halt on a collision among public hash values ($\lambda$, labels, $\mathsf{sid}$, $\mathsf{ctx}$), and if one $\mathsf{cm}$ is credited under two openings. The latter can be decided from strings and is also a collision, found without the trapdoor $`s^*`$.

A wallet's trials can now be answered from its list of what it built, with errors that we count in $g$. When $\mathsf{chg}$ is hidden, an unlisted output can be offered to Own in four ways.

- An unlisted label gives a fresh $\mathsf{kn}$, which fails by Lemma Gam. The lemma's union bound also covers the fee slot, whose label, $a_F$, $`\mathsf{cm}_F`$, $`\mathsf{pk}_0`$, $\mathsf{ho}$, fee and $x$ make $2^{1184}$ cases.
- A listed, hidden $\mathsf{kn}$ with another pair of $\mathsf{cm}$ and header either unmasks the same value, and fails, or gives a fresh $\mathsf{rcm}$, which passes with probability at most $g'$.
- Another $\mathsf{ho}$ unmasks another $w$, and again gives a fresh $\mathsf{rcm}$.
- A listed label and $\mathsf{ho}$ with another $`(a_F,\mathsf{fee},x,\mathsf{cm}_F)`$ is a *deferred* trial. We halt if it passes, and pay for that in step 7(iii).

Out is treated as in the cell theorem. Sent, at another $a_l$ or position, gets a fresh $\theta$ and fails by Lemma Gam. We also halt if any test hits an unsent value.

**Step 3: completeness and randomness.** When the tests Z4 and Z5 pass, a prover has a valid witness. Credited notes open, and paths come from a stream that passed VAL. Exclusion paths exist by Lemma Sv, since an unsent $`\mathsf{nf}_j`$ is not recorded and is neither 0 nor $\mathsf{max}$, or we would have halted. Other parties' children have passed Check on a recomputed root, and (C) and FIT do the rest. We halt if a proof fails nonetheless. The hidden seeds of released proofs are uniform, one for each name, and only their expansion reads them. So we give those provers true randomness.

**Step 4: simulation.** By Theorem P0 and Lemma Sim we replace each of those proofs by a simulation from its public part, once for each name. Unreleased proofs, paths, sieves and unsent signatures now affect only names, so we stop computing them. This changes nothing, because equal terms had equal bytes, and distinct terms had distinct digests outside the events $\mathsf{col}$, $`P_{\mathsf{sig}}`$ and $`P_{\mathsf{obj}}`$. Seals, and all of the attacker's own proofs, are functions of sent data.

**Step 5: the KEM.** First, Lemma CC replaces each $\mathsf{ow}$ and $\mathsf{pk}$ with a hidden mask by a draw from its distribution, at a cost of $C(2n)$. Then we reduce to the KEM's game. Its wallets are the hidden keys $\mathsf{dt}$, and the session keys whose $r_0$ is closed.

We ask for one challenge ciphertext for each label that pays an address with $\mu_s$ and $\mathsf{dt}$ hidden. This is allowed because only Enc and $\mathsf{Gh}(\mathsf{note};\cdot)$ read $\mu_s$, once for each label. We also ask for one for each edge from $p$ to $q$ within a session's honest set $K$. There the roster's entry is the whole hello of $q$, and $r$ binds $\mathsf{sid}$, so the randomness serves once. (Assumption SID is needed only to put all honest parties in $K$.) In, and every other decapsulation, goes through the game's decryption oracle. From an altered ciphertext to a party in $K$ we need only the resulting value, and for a party outside $K$ the key is sent.

The term $e_F$ is the probability that an honest party decapsulates some challenge wrongly. There are at most $n$ such labels, since a cell has one position that pays, and two challenges for each of $n$ edges, so $`e_F\le3n\,e_f`$. For MK the factor $3n$ is not needed. By Theorem C(b) of [the labeled KEM](../delivery/cell-labeled-kem.md), its bound $e_f$ holds against an attacker who knows the detection keys. Such an attacker can run the whole game, test every challenge and output one that fails. So $e_F\le e_f$, with the challenger's $l$ calls counted among the queries.

**Step 6: keys from the KEM.** The challenges' keys $\mathsf{kn}$ and $`K_{pq}`$ are now uniform. By the oracle lemma again, we close their rows, and those of the $\mathsf{km}$ and $\mathsf{rcm}$ derived from them. Unlisted pairs and memo tags are treated as in step 2. The edge key $`k_{pq}(\mathsf{ed})`$ that $p$ computes has the summand $`F(K_{pq};\mathsf{ctx},\ldots)`$, so it is uniform for each $\mathsf{ctx}$. If both ends pass Gate on one $\mathsf{ctx}$, each draft in it is its maker's, and their values agree.

**Step 7: commitments.** We remove them in five layers, from the outside in.

(i) *Descriptors, pads, note commitments and edge tags,* at a cost of $C(14n)$. Since steps 2 and 4, a closed mask is read only by its own commitment, so Lemma CC applies. The messages $\mathsf{au}$, $v$, $\mathsf{rnd}$ and $\mathsf{id}$ leave the game, and with $\mathsf{id}$ go the $\lambda$, $\mathsf{dl}$, $\theta_0$ and $\mathsf{fo}$ inside it. An edge value $u_q$ is left only in the padded sum $z$, which Lemma Zd treats.

(ii) *Hidden payment keys,* at a cost of $K(2n;\mu)+C(n)$. A hidden $\mathsf{pk}$ is now read in three places: by $`\mathsf{cm}_F`$ (only $`\mathsf{pk}_0`$, which never keys $\mathsf{Gh}$), by the rows $`\mathsf{Gh}(\mathsf{note};*,*,\mathsf{dv},\mathsf{pk})`$, and by the $\mathsf{cm}$ of payments whose $\mu_s$ is shown. We close these rows and those of their outputs. If the address is handed over later we release them, and by Rule X there is then no such payment. With the rows resampled the masks are uniform, so Lemma CC removes $\mathsf{pk}$ from those $\mathsf{cm}$. It is then an unread draw from $`D_{\mathsf{pk}}`$, and the two worlds differ only if it is queried. A trial of In on a hidden $\mathsf{pk}$ is answered no, with error $g'$.

(iii) *Change commitments,* at a cost of $\mathsf{PRF}+C(2n)$. A hidden $\mathsf{kF}$ is read only by its XOF, deferred trials included, so we replace that by a random function. The key's name fixes $`(\mathsf{rcm}',\mathsf{pk}_0,w)`$, so each input to the function masks just one message. A deferred trial on an input that was sent compares strings. On an input that was built but not sent, it is one of the $P_N$ pairs. On any other input the mask is drawn at the trial, which passes with probability at most $\mathsf{spr}$, and conditioning on no hit is the same halt. So $`\mathsf{cm}_F`$ becomes a draw from $`D_{\mathsf{cm}}`$, and its $\mathsf{rcm}'$ leaves.

(iv) *Nullifier keys,* at a cost of $\mathsf{PRF}$. The hidden $\mathsf{rcm}'$, $\mathsf{bl}'$ and $\mathsf{nk}'$ are now in no message, and key an XOF only on distinct $\lambda$. So $k$ is uniform for each name, and by step 2 one $\lambda$ has one name.

(v) *Nullifiers,* at a cost of $\mathsf{PRF}+C(4nJ)$. A hidden $k$ gives each epoch a mask from disjoint bytes of its output. So Lemma CC replaces every $`\mathsf{nf}_j`$, sent or not.

**Step 8: early points.** We apply the oracle lemma to $\mathsf{B2}$ and close each early point. We release it once every key that it holds directly has been sent. Such a key is an $\mathsf{out}$ or a lower digest, and a released point counts as a sent key.

**Step 9: tests.** The serials are now independent, with the distributions of Table 1. The one-time pads of $\mathsf{hp}$, $\mathsf{ho}$, $\mathsf{out}$ and $\mathsf{mem}$ are each used for one message, by Lemma UL, and by Lemma Hr for the fee slot's $\mathsf{ho}$. A trial on a filler ciphertext costs $\mathsf{fil}$. Every other halt needs an unsent serial to equal another serial or a string, which costs $P_Ng'$, since headers are never tested while unsent. The challenger is now $`\mathsf{Sym}_b`$, and this is the game $I^b$.

**Step 10: $I^0=I^1$.** As in the cell theorem, fix the oracles. Use the same randomness in both games to draw serials, choices, $\mathsf{sk}$, the keys of the KEM's ideal game and the simulator's randomness, each when it is first sent. Both games then run the same two symbolic executions on the same strings and verdicts, so they halt and refuse alike. Equal patterns and distributions give equal strings. This proves part (a).

**Part (b).** First we make the seeds of throwaway keys random, within step 1's $K(4n)$. By the lemma below, each such key then signs only the challenger's messages. Let $`\mathsf{Int}_c`$ be the event, on the challenger's history, that a version shows a value out of place for side $c$. The games of (a) and (b) agree until one of these occurs, so

```math
\mathsf{Adv}\le2\delta+\Pr\nolimits_I[\mathsf{Int}_0\text{ or }\mathsf{Int}_1],\qquad\Pr\nolimits_I[\mathsf{Int}_c\text{ first}]\le\Pr\nolimits_c[\mathsf{Int}_c\text{ first}]+\delta\le\mathsf{Adv}_T+2\delta.
```

For the last inequality, take the real game $c$, which does not use $`s^*`$, and count the hosts as part of the attacker. A value at an unlisted position or under another $m$ is the event of Theorem A, since no key of a closed account has leaked, an approval follows a Build, and $m$ fixes $L$. The proof of that theorem uses only that the version's facts are true, so it also covers versions that are read and not mined. A virtual nullifier opens in no proof except by a collision (rule E2). A listed $a$ or $a_F$ over unsent values is a false fact (Theorems F and Y), or else a hit on an unsent serial, which is a halt and costs at most $\delta$. ∎

##### Throwaway keys

A host without a device, or the maker of a common payment, signs with a *throwaway key*. Before the hosts can join the attacker, these keys must be taken out of their hands. For that we assume that hosts keep **rule TA**:

- A throwaway key is a single account with $\mathsf{alg}$ equal to AP, made from its seed as in Section A.9.1, on a fixed path. Nothing else reads the seed.
- Its signing randomness follows the devices' rule, and there are no faults.
- It signs only the message of an ATTEST, or a message $`\mathsf{KH}_{\mathsf{msg}}(m,\mathsf{mask},\mathsf{com},\mathsf{flo})`$ in which every position of $\mathsf{mask}$ holds the descriptor that the seed's own build put there under this $\mathsf{ak}$.

A *plain signer* stands in for a device. It holds a uniform seed, and hands out every derived value except its spend key and the key of its randomness. Given the data of $m$, the triple $(\mathsf{mask},\mathsf{com},\mathsf{flo})$ and the openings, it recomputes $m$ and every descriptor in $\mathsf{mask}$, with its own $\mathsf{ak}$ as $\mathsf{au}$. It then logs the request and signs. It also signs $`\mathsf{KH}_{\mathsf{msg}}(m',\text{all},0,0)`$ for the $m'$ of an ATTEST, which it recomputes. The drawn bits, the build digest and the attempt are arguments.

**Lemma (throwaway keys).** Assume rule TA and classical queries, and let $n_t$ be the number of hidden throwaway seeds. Suppose that Theorem T holds, with its heuristic steps, when the honest signers are the devices and $n_t$ plain signers, with $U+n_t$ keys in all. Let $`\mathsf{Adv}_T`$ be its bound. Then $`\Pr_I[\mathsf{Int}_c\text{ first}]\le\mathsf{Adv}_T+2\delta`$.

*Proof.* By Rule X, a hidden throwaway seed is the output of a closed call, under $r$ or under $F(r_0;\mathsf{com},\mathsf{sid})$. Let $`G'_c`$ be game $c$ with these calls answered by a random function that only the challenger reads. Apply step 1 to $`G'_c`$ with the same closed sets. All closed calls are then answered by tables that are independent of the attacker's oracle, so $`G'_c`$ and game $c$ reach the same game, and steps 1 to 9 put $`G'_c`$ within $\delta$ of $I$.

In $`G'_c`$ the seeds are independent, one for each call, and are read only as rule TA says. Move each into a plain signer, and all hosts into the attacker. A plain signer calls no proof key, no fold key and none of $`K_{\mathsf{fp}}`$, $`K_{\mathsf{fc}}`$ and $`K_{\mathsf{agg}}`$. It keeps a log, and it has opened every position of $\mathsf{mask}$ under its $\mathsf{ak}$. Theorem A, Lemma Aim and Theorem T use nothing else about a signer.

Suppose that a version under $m'$ shows, at position $i$, a listed descriptor, pad, $\mathsf{cm}$ or $`\mathsf{cm}_F`$ whose $\mathsf{au}$ is such a key's $\mathsf{ak}$, or a nullifier of a note under that key. Outside the events of $`\mathsf{Adv}_T`$ its facts are true. So by the proof of Theorem A, position $i$ opens with this $\mathsf{au}$ and lies in a mask that was logged on $m'$. Then $m'$ was deemed sent and fixes $L$, and by rule TA, $L[i]$ is the descriptor that the seed's build put at $i$. A descriptor can appear only in $L$, so a shown one is $L[i]$. In turn $L[i]$ fixes $\mathsf{cm}$, the pad and $\lambda$, and $a_F$ is the $\psi$ of $`\mathsf{cm}_F`$. A seed has one name (Lemma Hr), so the value is in place. The other cases are those of part (b), run in $`G'_c`$, where a hit on an unsent serial also costs $\delta$. ∎

##### Quantum attackers (a sketch)

The oracle lemma also holds for quantum queries, which covers steps 1, 6 and 8. Step 5 would follow Section 4 of [the quantum proofs for the KEM](../delivery/delivery-kem-quantum.md). Theorem P0 and Lemmas CC and Zd are statistical, $\mathsf{PRF}$ and $`e_{\mathsf{coin}}`$ are taken against quantum attackers, and $\mathsf{enr}$ is only estimated, as in the cell theorem. Step 7(ii) needs the variant K3P of the oracle lemma, with the square root of a Kullback–Leibler divergence and our assumption on $\mu$, as Section 4 of [the standard mode](cell-standard-blake3-mode.md) sketches.

The quantum part of the cell theorem does not carry over as it stands. It covers the keyed-data mode only, and leaves out the retry rules and enrollment, which our game has. Its reductions also keep private tables as lists, because they release only single points. Step 7(ii) can release whole rows, which the attacker then queries in superposition, so the three reductions to $\mathsf{PRF}$ need a random function of their own. Either $\mathsf{PRF}$ is taken over distinguishers that have one more random oracle, or a $2(T+l)$-wise independent function stands in for it, at a time that grows as $(T+l)^2$ (K6 of [the oracle lemmas](../quantum-proofs/quantum-oracle-kit.md)).

##### Three pairs that the game admits (a sketch)

The challenger refuses any pair of commands whose patterns differ, so it is worth seeing that interesting pairs get through. In each example, both sides first create the same seeds, accounts and addresses.

1. *Payee, value and memo.* One side pays 3 to a first address with the text "x", and the other pays 5 to a second address with the text "y". The attacker has both addresses but not their $\mathsf{dt}$. The builds have fresh $z$ and equally many cells. Through Log, Approve, Prove and Release, the fields are serials and $m$ is an open function of them. Feed and Sync in mode W also agree.
2. *Age and custody.* One side spends an old note with one key, and the other a new note from a 2-of-3 account. The second side's Share and extra Log are paired with a Lose that loses nothing, and for part (b) the first side approves twice. Prep sends nothing, and there is one renewal.
3. *Co-payers' shares.* Honest parties $p$ and $q$ pay 3 and 5 on one side, and 5 and 3 on the other, in one layout with the attacker as third payer. The common payment and the keys between the attacker and each party are shown. Leaving out the pads that the attacker knows, $z_p$ is a serial and $z_q=8-z_p$. The tag $`g_{pq}`$ is one serial, and the tests of the floor agree.

#### BP.6 What the chain alone shows

Most observers see only blocks. A block's proofs are seals, and each seal is a function of the hiding step `top`. So if its maker is honest, it is enough to simulate `top`, and the proofs beneath it drop out.

In this form of the game, the challenger also runs the relays, aggregators and miners. The attacker sees final blocks and may submit objects. It names, on both sides, which versions are mined, where, and under which stamp and anchor, and its pairs must pass rule EQ with certainty. Here the rule compares only what blocks show, and every version that is named must exist on its side. Only addresses are shown, and a build's keys and choices are sent with its mined body or never. Only `top` counts as released, and the txids beneath it are sorted as strings, since they are sent with the block. We extend Assumption FIT to the depths, ranks and anchors of aggregation, which Section B.4 leaves unsettled.

**Theorem P(c) (the chain alone; a sketch).** Under the hypotheses of part (a), $\mathsf{Adv}\le2\delta$ in this game, where $`e_{\mathsf{coin}}`$ and $\varepsilon$ count only the proofs of `top`, and $\varepsilon(1)=2^{-116.3}$. If the leak is read on plaintext, as in reading (b), the bound is that of part (b), under its further hypotheses. The leak consists of:

- L1, without the wallet's anchor and the command;
- L3, L4 and L9 for mined versions, and L7 for the proofs of `top`; and
- the versions that each block holds, their order in it, their partition into stamps, and the stamps' anchors.

*Proof sketch.* A stamp has no cuts (rule K1), and its seal is a function of `top`. Relays and miners read unmined data only as terms (test Z2). So we run the proof above, with step 4 applied to `top`. ∎

So the chain keeps nothing of wallets' anchors, dropped versions, the history of merges or the randomness of wallet proofs. The cell theorem has a further term here, for a salt. It gives 127 classical and 62 quantum bits, or fewer if several versions of a transaction are cut at one anchor. Our bound has no such term. If a stamp's maker is dishonest, its payments have only part (b).

The same game bounds what rests on BLAKE3 as a PRF. Give `top` true randomness, and mark $\mathsf{nk}'$, $\mathsf{bl}'$, $\mathsf{rcm}'$, $k$ and $\mathsf{kF}$ (and so $`\mathsf{pk}_0`$) as shown, but no mask. Steps 7(iii) to (v) are then not needed. The attacker learns at most the type of each position, the note behind each spend, pseudonyms for the account and address of each credited note, the accounts in each version and so its co-payers, the values of change, the fee caps and $`\mathsf{pk}_0`$. Given the KEM's security, the other values stay hidden, up to the balance equations. So do memos, $\mathsf{ak}$, thresholds, deadlines, and payees for whom the challenger does not scan. The true randomness matters, because a `top` with an open seed shows every witness beneath it.

#### BP.7 The bound in bits

For concrete BLAKE3 we have no value for $\mathsf{PRF}$, $`e_{\mathsf{coin}}`$, $\mu$ or $\mathsf{ab}$. To turn the bound into figures we adopt an additional model, M, just as the cell theorem does. In M the compression function is a random oracle and proofs are ideal, so no circuit evaluates it. The second of these clauses is heuristic. With both in place, the terms have the following values.

- *The three PRF terms.* Every XOF call under a witnessed key takes one input block, and every block of its output comes from one compression with the key as its chaining value. Inputs are 49 bytes long under $\mathsf{kF}$, 33 under $\mathsf{rcm}'$, $\mathsf{bl}'$ and $\mathsf{nk}'$, and 9 under $k$. No other call has an input of any of these lengths. At steps 7(iii) to (v) these keys are uniform and nothing else uses them. Hence, for every key, the oracle lemma can close the row of calls that have that chaining value and length. Each query involves a single chaining value, and the three key counts are at most $n$, $6n$ and $4n$. The terms are then $K(n)$, $K(6n)$ and $K(4n)$. The advice $`s^*`$ involves only calls under $`K_{\mathsf{td}}`$, which can be fixed first.
- *The generator.* The bound on $`e_{\mathsf{coin}}`$ comes from the cell theorem's Lemma (seeded coins). It grows with $T$ as $K(n)$ does.
- *The heaviest value.* Under each chaining value, the second compression of a commitment sends $2^{512}$ blocks to $2^{256}$ values. Chernoff's bound, with a union over all $2^{512}$ pairs of a chaining value and an output, yields $\mu\le(1+2^{-100})\,\eta$ outside an event of probability below $\exp(-2^{50})$. That handles all four distributions $D_g$. For $`\mathsf{cm}_F`$ the second block is itself an oracle output, and at this value we retain the assumption of Section BP.1.
- *Aborts.* The term $\mathsf{ab}=2^{-184}$ is counted below, under "Round errors".

With $n=q_m=2^{40}$, $U=2^{30}$, $B=n_s=2^{47}$, $q=2^{74}$, $l=2^{76}$ and $P_N=2^{98}$, the figures are produced by [a script](../../code/systems/hash-node-design/bounds.py).

The first line of the table matters most, since an attacker can go on computing long after a payment. The last three count only the work done while the game runs.

| Bits of the bound | Work | Classical | Quantum |
| --- | --- | --- | --- |
| Hash terms of part (a) | $T$ | 210.5 | 102.3 |
| The same for [the cell design](../zero-knowledge/cell-privacy-standard-mode.md) | $T$ | 211.5 | 103.1 |
| Collisions | $T_1$ | 127.5 | 84.1 |
| Aborts, counted in plain proofs and before the factor 2 | $T_1$ | 184 | 92 |
| $`2\,\mathsf{Adv}_T`$ in part (b) | $T_1$ | 122.5 | 60.1 |

The first figure is easy to check. Eight terms $K(v)$ grow with $T$, and their $v$ add up to $22n$. So $2\delta$ grows as $`44nT\,2^{-256}`$, which reaches 1 at $T=2^{210.5}$. Against a quantum attacker of depth $2^{40}$ or $2^{62}$, the same terms give 164.6 or 142.6 bits. Part (b) has $6\delta$, and loses 1.6 bits, or 3.2 at a fixed depth. The last line doubles Section B.5's bound on spend authority, counted by length, with the challenger's $l$ calls added to the honest work. It rests on the same heuristics, and allows $2^{30}$ keys, throwaway ones included.

In addition to the table there are three terms: $`e_{\mathsf{DK}}`$, which also grows with $T$, and $\mathsf{enr}$ and $e_F$, which grow with $T_1$. The first two take the same form as in Section 7 of [the cell theorem](../zero-knowledge/cell-privacy-theorem.md). [A second script](../../code/systems/hash-node-design/privacy_terms.py) computes our figures for them.

In the cell theorem $\mathsf{enr}$, doubled, reaches 1 at 97 to 123.0 classical bits, as a seed has more or fewer shared accounts, and at an estimated 47 to 60 quantum bits. Those figures are for a 16-byte index. Ours has 32 bytes, and step 1 pays only for the event Hit, so the bound of Lemma (enrollment) can take the place of $\mathsf{enr}$. Doubled, it reaches 1 at $T_1=2^{224}$. We have no quantum form of it, and the cell theorem's estimate gives 111 bits at our width, with $U_e=U$.

In the KEM's game each session key counts as an extra wallet, so the KEM's terms count $U+n$ wallets instead of $U$. Since MK has eight keys per wallet, the total is about $2^{43}$ keys. For $e_f$ we use Theorem A of [the labeled KEM](../delivery/cell-labeled-kem.md), with FIPS 203's failure rate of $2^{-174.8}$. Within $2e_F$, the failure part reaches 1 at $T_1=2^{130.8}$ classical queries, and the part covering two openings of a single ciphertext at $2^{124}$. Both parts appear twice more in $`e_{\mathsf{DK}}`$. With all three counted, they reach 1 at $2^{129.2}$ and $2^{123.2}$, so for MK the second comes before the collisions of the table. The cell theorem has fewer keys and counts only the two in $`e_{\mathsf{DK}}`$, and its failure part reaches 1 at $2^{139.8}$.

For quantum queries, Lemma Fl of [the KEM's quantum proofs](../delivery/delivery-kem-quantum.md) gives the failure part once in $e_F$ and once in $`e_{\mathsf{DK}}`$. Together and doubled they reach 1 at $T_1=2^{63.8}$, or $2^{87.7}$ at depth $2^{40}$. So at $2^{64}$ quantum queries of unlimited depth the bound for MK is void. The terms of Theorem QM there for guessing secrets reach 1 at $T=2^{102.2}$, or at $2^{101.2}$ together with the table's first line.

For L34, the default, Theorem 2(a) of [the diversified KEM's page](../delivery/lwe-diversified-addresses.md) bounds $e_f$. Its failure term counts the most addresses of any wallet once for every wallet, at most $(U+n)\,n\approx2^{80}$ in all, at the rate $2^{-278.6}$. With the factor $3n$ of Section BP.5, that part of $2e_F$ reaches 1 at $2^{156.0}$ classical queries, and the like part of $`2e_{\mathsf{DK}}`$ at $2^{197.5}$. Both lie beyond the $2^{128}$ queries for which that page states its theorems. Lemma Fl covers all challenges at once, so for quantum queries the factor is not needed, and the two parts together reach 1 at $T_1=2^{97.2}$. The terms of Theorem QD for guessing secrets do so at $T=2^{105.9}$, or at $2^{102.2}$ together with the table's first line.

The hybrids over keys and payments multiply the Module-LWE advantage. With at most $n$ payments to one key, the classical factor in $2\delta$ is up to $2^{88.6}$ for MK (Lemma M′ of the labeled KEM) and $2^{83.2}$ on the sender's side of L34 (Theorem 1 of its page). The quantum theorems also have such a term, times the depth, under a square root.

Some terms of $2\delta$ remain however little the attacker computes. The largest that we compute is $2^{-46}$, for two 16-byte diversifiers that coincide, at the cell theorem's $P_d=2^{81}$. Among the rest are $2^{-55}$ for MK's failures in $e_F$ ($2^{-53}$ with those in $`e_{\mathsf{DK}}`$), $2^{-87}$ for memo tags, $2^{-95.3}$ for the simulated proofs, $2^{-100}$ for the commitments ($2^{-80}$ for a fixed $\alpha$, as after Lemma CC), $2^{-128}$ for keys that meet, and $2^{-136}$ each for $P_N$ and for the challenger's aborts. A fixed $\alpha$ also raises $\mathsf{spr}$, and with it the term in $P_N$ to $2^{-133.7}$. At $T_1=2^{64}$ classical queries, aborts add $2^{-119}$. At as many quantum queries, the closes of the oracle lemma add $2^{-44}$. Apart from the KEM's, the other terms are as in the cell theorem.

Part (b) has each of these three times over. With no work at all, $`2\,\mathsf{Adv}_T`$ adds $2^{-47}$ for a classical attacker and $2^{-42.8}$ for a quantum one. At $2^{64}$ quantum queries of unlimited depth, part (b) is void.

All this needs $\mu$ near $2^{-256}$. At the $\mu=2^{-128}$ that collision resistance gives, the term in $P_N$ is $2^{-26}$. If some $\mathsf{pk}$ is hidden, $K(2n;\mu)$ adds $2^{-3}$, and the bound is all but vacuous.

#### BP.8 The wallet rules

Theorem P assumes ten rules, which are tagged where they occur in Appendix A. Most of them say how a secret is derived, and so fix its name in Table 1. Eight are exactly as specified there.

| Rule | Section | What it fixes |
| --- | --- | --- |
| E1 | A.9.6 | The list of an ATTEST comes from Build, on a $V$ of its own. Its ids, $\mathsf{rcm}$ and $\mathsf{kF}$ derive from $r$, and it uses no label. |
| E3 | A.7 | A session's KEM key and rejection keys derive from $r_0$, and $\mathsf{sid}$ hashes each hello whole. |
| E4 | A.9.3 | The tip at which to renew derives from the $\theta$ of $a_F$. In a joint session, the holder of $a_F$ calls it. |
| E5 | A.9.1 | $\mathsf{ovk}$ is exported with $\mathsf{ak}$, which Sent reads. So it shows as much of the policy as $\mathsf{pak}$ does. |
| E6 | A.9.2 | A dummy's $\mathsf{rcm}$ and $\mathsf{pk}$ derive from $r$, and the unused fields of a delivery slot are filler. |
| E7 | A.9.2 | Spent is tested on all of $`\mathsf{Base}_j`$. |
| E9 | A.7 | The secrets of a common payment derive from $r_0$ and $\mathsf{sid}$, and $V_0$ holds its addresses, values and texts. |
| E10 | A.7, A.9.3 | $V$ names the account at every position, $\mathsf{fs}$ derives from $r$, and $V_0$ holds the request id that was named, never a new one. |

The theorem takes the other two in these forms.

**Rule E2.** The seven words, key $k$, birth and death of virtual note $i$ are $F(\mathsf{vs};\mathsf{virt},\mathsf{par},i)$. Its $\lambda$ is $`\mathsf{KH}_{\mathsf{cm}}`$ of those words and $[3]$, and its masks are made as for nullifiers. Lists are sent sorted by their first value. Mode C is not covered for hosts below the key level $\mathsf{sak}$.

**Rule E8.** The cache's label holds $\tau$. It is fresh at the start of a scan, and every session, with notes or without, replaces it by $\mathsf{H2}(\tau,\text{OS bytes},\text{fresh bytes})$. Provers use it as in Section A.1.

Rule E8 narrows the leak L7. Suppose that there were no $\tau$. Two clones of a wallet, with the same history, sync and make their notes ready with fresh randomness. They then make the same payment, replaying the randomness of Build, the device and Pay. If the notes are old, each child is a fresh `arr`, so the releases differ. If the child is NULL, the releases are equal. So a repeat shows that the notes are new, and hashing in the sessions' ranges and answers would not help, since the clones share those. With $\tau$, the releases differ in both cases. The leak remains for children that have a rank in the table, for clones that hold different accounts over the same ranges, and for aggregators. It also remains for clones that still share one $\tau$, because neither has run a session with fresh bytes since they split.

The leak L2 says that releases can show a long deadline. The next lemma says how.

**Lemma (long dl).** Let hosts keep Sections A.9.3 to A.9.5, on one branch, and let $x_B$ be the default expiry at Build. Call a deadline *short* if $\mathsf{dl}=x_B+64$, and *long* if $\mathsf{dl}=x_B+1{,}152$.

- (a) With a short deadline, every released version has the expiry $x_B$ or $x_B+64$, from any copy of the session. So two releases of one txid, with expiries more than 64 apart, show that the deadline is not short.
- (b) A first release passes its test exactly if the default expiry at the draw is $x_B$, for a short deadline, or at most $x_B+1{,}088$, for a long one.
- (c) After a first release with expiry $x_1$, the default renewal, if it is made, has $x=x_1+64\le\mathsf{dl}$ for either deadline. A host that kept its log entry makes no default release above that.

*Proof.* The default expiry does not fall as $h$ rises. Prove stops if $h$ is below that of Build and does not run at $x>\mathsf{dl}$, and a bump keeps $x$. So $x_B\le x\le\mathsf{dl}$, and 64 divides $x-x_B$. This gives (a), and with the test $x+64\le\mathsf{dl}$ it gives (b).

For (c), write $x_1=64k-1$. A tip in $[x_1-11,x_1-7]$ gives $h=64k-24$, so $64k+88\le h+G\le64k+120$ for every permitted $G$, and the default expiry is $64k+63$. A draw up to 7 blocks earlier gives $h\ge64k-32$ and the same default. The first release had $x_1+64\le\mathsf{dl}$, and the limit on later releases is that of Section A.9.3. ∎

These tests read only plaintext, heights and the log, so they are among the success bits that rule EQ compares. A deadline that is not short means shared or joint custody, foreign transparent keys, or the user's own choice.

##### Where the specification differs

Appendix A differs from the theorem's rules in six points. It keys virtual notes by $\mathsf{net}$, $\mathsf{ver}$ and a fixed text in place of $\mathsf{par}$. It keeps $\tau$ outside the cache's labels, draws it afresh when it is absent, and hashes the session's parameters and answers into it. A bump keeps the expiry. Whether a note is live depends on a dust floor, and on a band. And the time of a first release shows one bit about custody. We expect these to add to the leak and leave the bound alone.

**Proposition (differences; a sketch).** Read SYM, FIT and LIM for the rules of Appendix A, and assume the following.

1. There is one branch id and one parameter text, and a host's room is an argument of its commands.
2. Before a bump to the height $h$, the host tests that the anchor of its version's object is in $\mathsf{CH}$, at a height $h'\le h$ that is a multiple of 8 and has the default expiry $x$. The bump takes the next rung above that object's fee.
3. A note becomes live at a host only at its birth or in a restore, and every input that a host proves is live there.
4. In each session, either the answers hashed into $\tau$ are the attacker's strings, or the OS bytes or the fresh bytes are freshly drawn, stay hidden, and are replayed by no other session.

Then the lemmas of Section BP.4 and the classical steps of Section BP.5 hold with the same $\delta$, and the leak gains these items.

- In L2: the bit $x+64\le\mathsf{dl}$ of a first release, stops for lack of room, and the bits of a bump (the rung is within the cap, 32 blocks are left, the object is held, and its anchor passes).
- In L1 to L3 and L5: the dust setting and the band, which act through funds, the number of cells, inputs, restores, and in mode C the lists. Under a band, so do the verdicts of Own and the log, since an input or heir stays live until its entry leaves, which shows $\mathsf{dl}$.
- In L7: $\tau$ repeats exactly if all its arguments do. So under replayed or chosen randomness, repeats also test whether two hosts had equal session parameters and answers, whether $\tau$ alone was lost, and, for hosts that hold one $\tau$ over different caches, whether a cache was read.

We have not proved that this list is complete.

*Proof sketch.* Of virtual notes, the proof uses only that the call lies in the row of $\mathsf{vs}$ at its own tag, that distinct $i$ give distinct points, and that the input of $\lambda$ ends in the word 3. For one account both prefixes are constant, so the names correspond one to one. The test on births and deaths reads choices and heights (Z4).

Table 1 names $\tau$ by all its arguments, and the hidden key keeps a fixed position, so step 1 closes the point. The new arguments are plaintext, fed strings and the digest of the answers. With an input that is fresh, hidden and never replayed, the point is closed, and it and its name belong to one session. Otherwise the answers are the attacker's strings. Then equal names and equal points agree, outside $\mathsf{col}$ and the halts of step 2, and an open $\tau$ sends only such strings and constants that rule EQ compares. An absent $\tau$ is a random input. Only proof seeds and the next $\tau$ read $\tau$, and they keep their other arguments. So Lemma Hr and steps 3 and 4 use no tie between $\tau$ and a label. Lose, Rollback and Clone act on one more name, which shows only through L7.

In a bump, $h$ is a function of the tip and $x$, and the stops are tests Z4 and Z5. The child is an object of the rank table, the challenger's own or one that passed Check on a recomputed root. Both anchors have the default expiry $x$, so they are at most 56 blocks apart, and the old one is the new one or lies in its $W$. The rung rises, so the rank does, and (C) and FIT give step 3. Theorem P0 holds against whoever has the child, which gives step 4. The name of $`\mathsf{cm}_F`$ repeats exactly if the build, fee and expiry do, and it is one of the $2n$ in step 7(iii). The other fields repeat as L3 says, or are in L1.

Whether a note is live is a test Z4, on its value, position and spent status (Z2), $`b_{\min}`$, the settings, the verdicts of Own and the log, and it orders no serial. The proof reads it only through LIM, FIT and the plans and lists of $\mathsf{Sym}$. The settings are in the label, which $\mathsf{Sym}$ reads, and the clause of Z5 on own exclusion paths now applies to live notes. A first release is one more test Z4, whose heights come from Feed, by CLK. In all, a session gains one open digest and at most one random input, which fit within $l$ and the $4n$ of step 1. ∎

Hypotheses 2 and 3 are rules of Sections A.9.5 and A.8. Without hypothesis 3, a later log entry could make a note outside the band live when it has no exclusion paths, and FIT would fail. Without hypothesis 4, an honest service on a hidden link could answer two different lists with the same paths, and $\tau$ would repeat under distinct names.

Besides what its hypotheses exclude, Theorem P does not cover memo fetches, scan servers, the transport, option CERT, profile P2 or Theorem V(ii). Nor does it cover showing $\mathsf{ak}$ without its policy, which would need model M and the cell theorem's term for a secret leaf in the key tree.

### The recursive step in the prototype

Every proof in the design comes from one routine, the step of Section A.1, run with different shapes and applications. Here we give its costs in the prototype, and then ask what an implementation must get right for a release to hide its child.

#### Shapes and costs

Each child costs the hash calls of its verifier. A hiding step over one child adds 132, of which 89 are for the fold, 23 for the pads, 19 for its own statement and one for the trapdoor branch. A plain step adds 108, or 110 over two children. So a child of the default shape takes $1{,}619+132=1{,}751$ of the 2,367 calls for which that shape has room, and leaves 616 for the application.

A shape can prove faster by using a code of higher rate. Its proofs then need more queries, so they are longer and take more of their parent's room. We [timed](../../code/systems/hash-node-design/prototype/times/shapes.out) the shapes below on a stand-in application, one signature check and filler, on the machine of Appendix C and without the output check described below. Each time is the median of 41 runs on one core.

| Shape | Room; used | Proving (ms) | Proof (bytes) | Verifier's hash calls |
| --- | --- | --- | --- | --- |
| $\mathrm{C_S}$, the default C and R | 2,367; 2,363 | 183 | 71,155 | 1,619 |
| The same, [without GFNI](../../code/systems/hash-node-design/prototype/times/no_gfni.out) or wide carry-less multiplication | | 348 | | |
| $\mathrm{C_L}$, for the large parameter set | 2,495; 2,418 | 185 | 72,379 | 1,646 |
| $\mathrm{RF_S}$, a faster R over a child in $\mathrm{C_S}$ | 2,367; 2,363 | 130 | 77,499 | 1,745 |
| One faster shape for both C and R | 2,559; 2,547 | 132 | 80,283 | 1,803 |
| B, plain, with two children | 4,095; 4,048 | 205 | 77,683 | 1,784 |

Most of the time goes into committing to codewords. [In the default shape](../../code/systems/hash-node-design/prototype/kernels.out), the first two levels of commitment take about 70% of it. Verifying the proof takes 0.9 ms. With the real registry, the whole of Check, which also decides the accumulator, takes 2.3 ms.

[The cell design's](cell-design.md) proof takes 74 ms on the same kernels. So before its output check, a step in the default shape costs 2.5 times as much, and one in the single faster shape 1.8 times. Neither faster shape is the default. The single one adds 13% to a proof and 11% to its verifier, so the wide steps would have to grow, and $\mathrm{RF_S}$ needs a further circuit id, and a further proof for each change of fee.

#### Round errors

[We compute](../../code/systems/hash-node-design/shapes/) each round's soundness error by Theorem I of [the standard-parts design](standard-parts-design.md), with exact binomials. The table gives $-\log_2$ of the errors, which include 12 to 21 bits of grinding. In the other shapes the worst round has 132.01 to 132.88 bits.

| Shape | $\mathrm{C_S}$ | A | S | D | W | M, class F / S |
| --- | --- | --- | --- | --- | --- | --- |
| Worst round | 132.09 | 132.52 | 132.58 | 132.03 | 132.14 | 132.54 / 132.26 |
| Sum of all rounds | 131.16 | 131.48 | 131.54 | 131.04 | 130.80 | 131.28 / 131.12 |

The first level is analyzed by the Johnson bound, and the last by Theorem A of [the pinned last level](../recursion/pinned-folding-level.md). That theorem's error for the seeds is at most $2^{-133}$, and the shapes $\mathrm{RF_S}$, D and W meet its side condition with equality. Two much smaller errors are counted elsewhere: that of the fold, over a field of $2^{192}$ elements (Lemma F″), and that of the ML-DSA circuits' own lanes (Section BM.3).

A prover can also meet a challenge that it cannot answer. With the hash read as a random oracle, the likeliest case is at the pin, with probability $2^{-64}$, and eight attempts make that $2^{-512}$. But a plain step retries only by changing its nonces, so it cannot escape a bad challenge that comes before the first nonce. There are 64 bad values in a narrow shape and 256 in a wide one, so it aborts with probability $2^{-186}$ or $2^{-184}$.

#### The output check

A prover with a corrupted table of the matrices might succeed over NULL and fail over a real child, which would show which it had. So each step runs Check on its own output, and also decides a known true accumulator at a fixed dense point. A corrupted table then stops the release in both cases. Wide steps are never released, and leave this to their parent. The check costs about as much as two runs of Check.

It does not catch every fault. A prover may keep the tables that it made while checking a child, and use them in the fold. If one of those is corrupted, a step over NULL is released and a step over that child is refused. So Theorem P0 does need a prover without faults. The running time depends on the child too, since NULL, repeated children and cached tables all show in it. That is one reason for the fixed delay of rule W4.

To price Theorem P0's randomness, the prover can xor its seeded stream with 23 MB from the operating system. [A whole payment](../../code/systems/hash-node-design/prototype/times/wallet.out) then takes 269 ms in place of 194. The system's generator is itself pseudorandom, so this is the cost of reading and applying the bytes.

Two attacks show what the rules of Section A.1 on randomness are for. Suppose that an aggregator drew its hedge key from the generator that it hedges against. Then whoever knows that generator's output could replay a guessed history of merges and compare the bytes. Or suppose that rule E8 covered only the sync steps. If one signed payment is proved twice, with the randomness of Pay replayed and that of the steps beneath it fresh, its bytes would repeat exactly when the child is NULL or comes from sync. In neither case is a mask used on two different witnesses, since the seed binds the witness and the children.

#### Tests

A check in the circuit is tested by an attack that the check defeats and that succeeds once the check is gone. [The step's tests](../../code/shared/cell-prototype/step/tests/step.rs) contain such an attack for every named check that this design's steps make, including the attacks on the padded fold in Section B.5. The one exception is the test that the selector of the trapdoor branch is a bit, since any other value switches both branches on. They also compare the fast tables to the matrices, and show that the output check rejects a corrupted table. [Thirty false witnesses](../../code/systems/hash-node-design/prototype/circuits/tests/forced.rs) are pushed through the full-size provers as far as the seal, for a block of one payment, and each is rejected. [A search](../../code/systems/hash-node-design/prototype/free_words.out) for words that no constraint defines turns up no free key, counter or flag in any circuit other than the ML-DSA ones, which the search skips. A second implementation of Check, sharing no code with the prover, [matches the first](../../code/systems/hash-node-design/prototype/circuits/tests/second_check.rs) on the registry without the ML-DSA circuits.

#### Condition (C)

Suppose that someone can make a child that passes Check but fails in the circuit. They hand it to a prover and watch whether a release follows, and so learn whether the child was used. Condition (C) says that there is no such child.

To defend against this, we write the verifier just once, as a program over a few kinds of gate, and derive both Check and the circuit from that program. A *gate program* is a fixed sequence of gates. Each gate draws its inputs from the program's inputs and from the outputs of earlier gates. It computes *values*, may make a *test* on them, and corresponds to some *constraints* in the variables holding them. We *run* the program by computing the values and making the tests. The circuit *compiled* from it is made up of all the constraints.

| Gate | Values | Test | Constraints | Domain |
| --- | --- | --- | --- | --- |
| Linear form | Its value | None | None | All |
| Product, or a sum of up to eight | $c=\sum_ia_ib_i$ | None | The same equation | All |
| Equation | None | $\sum_ia_ib_i=c$ | The same equation | All |
| Quotient | $q=a/b$, or 0 if $b=0$ | $qb=a$ | $qb=a$ | All |
| Bits of a word $w$ | The bits $e_i$ in a range | $w=\sum_i2^ie_i$ | $e_i^2=e_i$, and the test | All |
| Compression | The output and the trace | Each selected input equals the current digest | The block's relation | Lengths and flags of BLAKE3; a selector made from proved bits |
| Adder | Sum, carries and the bitwise AND | None | The adder's relation | A carry that is a proved bit |
| Comparison | The bit $`[x<y]`$ | None | Those of its adders, or of 16 bits and selections in a wide shape | All, or values below $2^{16}$ in a wide shape |

A *proved bit* is an output of a gate for bits, a coordinate of a tested one-hot vector, a carry out, a comparison, or a product or complement of such bits. A program is *well formed* if, whenever the earlier tests pass, its wiring supplies each gate with inputs in its domain.

**Lemma (gates).** If a run of a well-formed gate program passes all its tests, then its values satisfy the compiled circuit.

*Proof.* Go through the gates in order. In the first five rows, each constraint is the definition of a value or is the test. The relations of a compression and of an adder are equations between bits that the true trace satisfies, by their definition in [the IOP](../zero-knowledge/hiding-binary-iop.md) and its [wide](../short-proofs/wide-aggregation-level.md) form, as long as the control word and the carry have the form that the relation reads. A comparison is made of gates from the rows above. ∎

We now read Section A.1 as follows. For each shape, the verifier $V^\circ$ of Assumption BV is a well-formed gate program, taking as inputs the first state, the public words, the words of the proof and the hints. In a narrow shape it contains the quotient $1/s_6(z)$ (in the IOP's notation), and therefore rejects any challenge $z$ that is a root of $s_6$. In a wide shape it contains $1/s_8(z)$, and the quotients $s_8(z)/(z+w_d)$ by the 256 roots of $s_8$ as well. Check executes it on the true hints. Every application is a well-formed gate program, and the tests it makes are the ones Section A.5 lists. The circuit of a step is compiled from the application, one copy of $V^\circ$ per slot, and the gates named in the proof below.

**Theorem (Condition (C)).** Assume BV. Circuits of this form meet Condition (C).

*Proof.* Take a valid input. By the lemma, we need only show that every test passes.

*The children.* By BV each child parses in one way, with lengths fixed by its id. The ids of a slot share a shape, so the slot's copy of $V^\circ$ is the program that Check ran. It gets the same inputs, and derives the same keys from the shape and the child's rank. So it computes the same values and passes the same tests.

*The step's own gates.* The one-hot vector has its 1 at the child's id. Ranks are below $2^{16}$, because the table admits them, and the comparisons come out as validity says. The statements, the fold key, $d'$ and the challenges $c_i$ are outputs of compressions, the fold does not grind, and $r_i=c_i+p_i$ is linear. The application's tests pass. Either its output is the root and the trapdoor branch is off, or the branch is on and its test passes.

*The fold.* Its claims are true: the hints by their choice, and the children's accumulators because Check decided them. A child's table is the parent's at the point padded with zeros. So each honest message has the claimed sum, and the last equation is an identity at every vector of challenges. For a narrow child, the fold's weights use one kind of quotient that Check does not compute, $s_6(z)/(z+w_i)$ for the roots $w_i$ of $s_6$. Since $V^\circ$ has divided 1 by $s_6(z)$, no $z+w_i$ is zero, and these are the true weights. A wide child's claims are evaluations at points, so its weights are products and need no quotient. ∎

This argument applies equally to the ML-DSA circuits. Their fold carries a second value, also decided by Check, and on true claims the check of Lemma 2V is once more an identity. The bit lane and the product lane each bring an additional kind of gate, in which every constraint either defines a value or is a test.

None of the conditions on an application can be dropped. An application that feeds an adder a carry of 2 still obtains a sum when computed natively, yet no assignment satisfies the adder's relation. An application comparing $2^{20}$ in a wide id falls outside the 16-bit range, and a native comparison need not test that range. When the number of gates depends on the witness, moreover, the values stop lining up with the constraints. [A test](../../code/shared/cell-prototype/step/tests/step.rs) shows each case.

The theorem concerns gate programs; applying it to code takes an additional assumption. There are three modes in which our gadgets run: *Setup* records the constraints, *Witness* records the values, and *Native*, like Check, just computes and tests.

**Assumption IMP.** The code realizes the gate programs above. That is:

- **IMP0.** Check and the step call one routine for $V^\circ$, on the same first state, public words and proof words, and with the true hints of the child's own circuit. Its control flow reads only the shape. No application's control flow reads its witness, and all these routines are well formed.
- **IMP1.** The three modes of each gate compute the values, tests and constraints of the table, and differ only in where they store them.
- **IMP2.** The fast tables, in all their forms, correctly compute $\mathsf{Mx}$ and the ML-DSA circuits' second table, the fold's messages, its final value and weights, and the padding between accumulator formats.
- **IMP3.** All compression kernels, and the routines that fill in narrow and wide traces, compute BLAKE3 and the adder. In the ML-DSA circuits, Native also tests the constraints of both lanes, on the values that Witness records.

IMP is a claim about a program, and we take it as an assumption. On every release, the output check tests IMP1 and IMP3. A failure of either on a rare child therefore produces a refusal instead of a bad proof, although the refusal still reveals that the child was used. The hiding results (Theorems P0, H, J2, V(i) and P, and Lemmas Sim and Id) depend on (C); supply integrity and spend authority (Theorem T) do not.

### Sync

To spend an old note, a wallet must prove that the note's past nullifiers are absent from their epochs' trees. This part describes the circuits that do so, and proves them sound. It then gives a schedule under which a wallet makes the same number of proofs in a sync session, whatever notes it holds, up to the bound $\mathsf{Mn}$ on their number.

The epoch trees have depth $\mathsf{dg}=28$ / 36, and figures for the optional suffix trees take $\mathsf{sx}=6$. As in Appendix A, $\mathsf{sw}$ is the sieve width, $\mathsf{un}$ the number of epochs in a cache unit, and $\mathsf{Mn}$ the bound on a host's notes.

#### BS.1 The circuits

The sync circuit of Section A.5.4 has up to eight *registers*, each of which follows one note through a range of epochs. A register holds the note's $\lambda$ and $k$, the first epoch $\mathsf{te}$ that it has not read, and a running value $T$ of the epoch chain. A read shows that $`\mathsf{nf}_{\mathsf{te}}`$ is absent from a tree, links that tree's root into $T$, and moves on by one epoch.

The prover may offer any tree. Nothing tests the choice until a spend compares the final $T$ with the value in its anchor. So every sync fact is conditional: *if* $T$ is the chain's value, the range is clear. An NS fact says this of a range that starts at any epoch $a$, from a value $T^0$. A NOTE starts at the note's birth, and adds that the note exists.

| Id | Children | Work | Hash calls, with the children |
| --- | --- | --- | --- |
| `flat` | None | Opens eight empty ranges, and makes $\mathsf{un}$ reads in each | 3,587 / 3,411 |
| `mg` | Two | Merges adjacent ranges for eight notes, or keeps both children side by side | 3,839 |
| `tail` | One | For each of four notes, checks its birth, absorbs an NS from depth at most 25, and makes $\mathsf{un}-1$ reads | 4,028 / 4,004 |
| `arr` | One `tail` or `j` | Picks facts, and hides the rest | 2,155 / 2,179 |

The counts are those of [the prototype's circuits](../../code/systems/hash-node-design/prototype/sizes.out), at $\mathsf{sx}=0$. The first three have the plain shape B, whose room of 4,095 hash calls also holds the join `j`, at 3,859. A read costs 34 / 42, and $\mathsf{un}$ is 13 / 10.

A note born in mid-epoch needs a read in that epoch too, among values that have mostly gone by. By default the wallet buffers the whole open epoch for this. *Suffix trees* are an option that shrinks the buffer. The top $\mathsf{sx}$ bits of a value's position in $r_j$ name its *sub-period*, and suffix tree $u$ holds the gaps among the values from sub-period $u$ on. The ledger and the circuit must split at the same bits.

#### BS.2 Proofs

Throughout, we suppose that no collision of any $\mathsf{KH}$, and no preimage of $Z$ or $\mathsf{max}$, turns up among the values hashed. Each read rests on Lemma G (Section B.2). That lemma uses only that the epoch's list is sorted and complete, so repeated values would do no harm.

**A note's birth.** The *init* operation begins a NOTE from a link $`T=\mathsf{KH}_{\mathsf{ec}}(T',s)`$. An equality $`T=T_{e_0}`$ forces $`s=s_{e_0}`$. Following the all-ones path in $s$ leads to $\mathsf{aux}$, which opens to $`r_{e_0}`$ and to the roots of the suffix trees. Next, the path in $`r_{e_0}`$ places $\mathsf{cm}\ne Z$ in $`\mathsf{Base}_{e_0}`$, in some sub-period $u$. Lemma G excludes $`\mathsf{nf}_{e_0}`$ if init reads the entire epoch tree.

It is also enough for init to read only suffix tree $u$. Theorems F and D need nothing beyond the weaker exclusion of Section B.1. An accepted spend of this note is true at its anchor, which means it is mined after some anchor that holds $\mathsf{cm}$. Because $`\mathsf{Base}_{e_0}`$ has no repeated value (the last claim of Theorem F, whose proof uses rule K4 and no exclusion), that anchor holds the occurrence of $\mathsf{cm}$ that init read. Since $`r_{e_0}`$ follows block order, a spend in epoch $e_0$ would have placed its $`\mathsf{tg}_0`$ in sub-period $u$ or a later one.

**Ranges.** Every register keeps the following invariant, with $a=e_0$ for a NOTE.

1. $a\le\mathsf{te}$, with $`a<\mathsf{te}`$ for a NOTE, and $T$ is an output of $`\mathsf{KH}_{\mathsf{ec}}`$, unless the register is an empty NS, with $a=\mathsf{te}$ and $T=T^0$.
2. If $`T=T_{\mathsf{te}-1}`$, every $`\mathsf{nf}_j`$ with $`a\le j<\mathsf{te}`$ is excluded. For a NOTE, $`\mathsf{cm}\in\mathsf{Base}_{e_0}`$ holds too, and for an NS, $`T^0=T_{a-1}`$.

The invariant holds trivially for an empty range, and the paragraph above dealt with init. Now look at a read whose new value $`\mathsf{KH}_{\mathsf{ec}}(T,s)`$ is $`T_{\mathsf{te}}`$. It follows that $`T=T_{\mathsf{te}-1}`$ and $`s=s_{\mathsf{te}}`$. The invariant then takes care of the old range, and Lemma G of the new epoch. A register may also *absorb* an NS for the same note provided the NS starts at its own $(\mathsf{te},T)$. If such an NS ends at the chain's value, then it also starts at the chain's value, and both ranges come out clear.

The circuit's other checks keep these cases apart. Selectors are bits with at most one set, so each operation reads and writes one register. A register is exported only if it was loaded, opened or initialized, and init refuses the kind NS. The range checks on $e_0$ and $\mathsf{te}$ protect the word that holds a fact's kind. Imports cross only $\mathsf{sn}$ nodes, and a step keeps its children's roots whole. Last, a false fact has a false premise, which an extractor finds by trying the later range first (Section B.5).

**The sieve.** Lemma Sv (Section B.6) says that a wallet can rebuild its exclusion paths from the stream and one public level of the tree. Each digest on that level covers $2^{\mathsf{sw}}$ leaves. So the wallet needs only the place of its target, a future nullifier, in the sorted order, and the $2^{\mathsf{sw}}$ nearest values on each side.

*Proof of Lemma Sv.* The targets divide the values into intervals. For each interval the sieve keeps a count, and it drops a value only when $2^{\mathsf{sw}}$ kept values of that interval lie on each side of it. So it always holds the interval's $2^{\mathsf{sw}}$ least and greatest values. The counts give each target's place. Its nearest values may run through several intervals, but in each they are among the least or the greatest $2^{\mathsf{sw}}$. On the final stream the wallet therefore has the whole subtree around its target.

The wallet accepts the digest lists, one for the epoch tree and one for each suffix tree, only after testing them. Each list must have exactly the length that the wallet's own count of the values gives, and that length must be below $2^{\mathsf{dg}-\mathsf{sw}}$. The wallet then recomputes $\mathsf{aux}$ from the suffix roots and the $r_j$ of its own scan, and the resulting root must link to $T_j$. If $T_j$ follows rule K5, accepted lists are the true ones. They complete the path from the target's gap, which exists exactly when the target is not among the tree's values. ∎

The test of length is needed. In a full list the last digest would come from the server, so the root would not depend on the recomputed $\mathsf{aux}$, and the server could choose the suffix lists. A wallet that rebuilds the whole tree from its buffer needs neither the lists nor rule K5.

**Option CERT, sketched.** If some party posted $s_j$ along with a proof that it is the epoch tree of the recorded values, validators would not have to sort. Such a proof would go shard by shard and use hashed challenges. We have not proved it sound, and no theorem uses it. The fact it asserts falls outside the model of Section B.1, and only when the tree's hashes are treated as oracles does $s_j$ fix its list before the challenges.

Several rules would also change. Filler values that pad the list enter $s_j$, so rule K5 and Lemma G must include them, and sieves must be fed them. A post may be late, so Lemma (delay) needs $\mathsf{rd}(j)$ to be at least 128 blocks after it, and the anchor needs a meaning for a missing $`T_{k-2}`$. Only the poster has the digest lists, so every wallet would depend on that party. And the proof must compare all 256 bits. Among $n$ values, about $n^2/2^{65}$ pairs tie on their top 64 bits, which is 100 per epoch for the large parameter set, and anyone can force a tie by grinding.

#### BS.3 The schedule

The obvious cache would extend one proof per note as the epochs pass. But each extension raises the rank, which for sync may not pass 54, and the amount of work would show the number of notes. The schedule of Section A.8 keeps the rank low, and makes the work the same for any number of notes up to $\mathsf{Mn}$.

The cache has a fixed number $m=\mathsf{Mn}/8\le8$ of *cache pages*, each with eight registers, and every page does the same work whether it is used or not. Time is divided into *units* of $\mathsf{un}$ epochs, counted from genesis. When a unit ends, each page proves it with one `flat`, and pushes the proof on a stack that carries like a binary counter. After seven units the stack holds ranges of 4, 2 and 1 units. The eighth sets off three merges, which leave one range of 8. So the rank grows with the logarithm of the chain's age. The carries follow the unit's number from genesis, wherever the wallet started: unit $n$, counted from 0, sets off one merge for each trailing 1 of $n$ in binary, as long as the stack has an older range left.

Beside each range the page keeps a *prefix*, the merge of that range with all the older ones. A session in which a unit has ended finishes by bringing the prefixes up to date and joining the $m$ pages. To spend, the procedure Ready runs a chain of `tail` steps, one for every four old inputs, and then `arr`. Until a unit has ended the cache holds no proof, so the first `tail` takes as its child a fixed sync object of shape B, which is published with the registry.

A new note takes a free register, or else that of the least note, by value and then position, if it outranks that note. Every live note keeps its exclusion paths and the evidence of its birth, whether it holds a register or not. So Ready can prove a note that has no register in a throwaway cache, and the whole cache can be rebuilt from the paths. Paths and births are tested on arrival, and an epoch is taken whole or not at all. Likewise, a unit's proofs are kept for all pages or for none.

Write $\mathsf{due}(\mathsf{un},m,s,a,b)$ for the number of steps in a session over the epochs $[a,b)$, when the cache was started, with empty stacks, at epoch $s$. Suppose that $L$ units end in the session, that the stack holds $k$ ranges at its start, and that $p$ of these are never merged. Then $\mathsf{due}$ is zero if $L=0$, and otherwise

```math
\mathsf{due}(\mathsf{un},m,s,a,b)=m\big(2L+k-\max(p,1)\big)+m-1.
```

**Lemma K (the cache affects only time).** Let the cache be padded to $m$ pages, over a chain of at most 8,192 epochs. Suppose that the chain follows rule K5, the digest lists are served, the host has room for all its paths and has set no band, and no prover aborts. Let $s$ be the epoch at which the scan starts.

(a) Once the cache has settled at epoch $b$, Ready succeeds on any 64 or fewer live notes with $`e_0<b`$, whatever the host's history. It reaches rank at most 39, absorbs from depth at most 25, and leaves each NOTE at depth at most 18.

(b) A session over $[a,b)$ that follows a settled one makes exactly $\mathsf{due}(\mathsf{un},m,s,a,b)\le\mathsf{due}(\mathsf{un},m,0,a,b)$ steps, for any number of notes. Rebuilding the cache makes $\mathsf{due}(\mathsf{un},m,s,s,b)\le\mathsf{due}(\mathsf{un},m,0,0,b)$ steps, and which notes then hold registers depends only on the keys, the chain, the range, the dust setting and $\mathsf{Mn}$.

(c) If the host has never had more than $\mathsf{Mn}$ live notes since the cache was built or rebuilt, they all hold registers. For a transaction with $c$ cells and $n$ old inputs, Ready then makes $\lceil n/4\rceil+1\le\min(c,\mathsf{Mn}/4)+1$ steps. Otherwise it may need 16 tails and an `arr`, and up to $\mathsf{due}(\mathsf{un},8,e_0,e_0,b)$ further steps, where $e_0$ is the epoch of the oldest input.

*Proof.* A note that holds a register has held it since its birth, or since a rebuild that proved it from its paths, because a register that is lost is regained only by a rebuild. So each page has at most eight notes, each with at most $\mathsf{un}$ tested paths since the unit began or since epoch $e_0+1$, and `flat` succeeds. The note has an NS in every range since $e_0+1$, and these meet in both epoch and $T$. So the merges succeed, and the last prefix holds an NS from $e_0+1$ to the start of the open unit, unless that range is empty. In either case fewer than $\mathsf{un}$ reads remain, and a tail makes them.

That NS lies at depth 3 in its page, and so at depth 4 in the prefix. Each of the three levels of `mg` that join the pages adds 2, and each of at most 15 earlier tails adds 1, for 25 in all. A NOTE lies at depth 3 in its tail, under at most 15 later ones. There are fewer than $2^{10}$ units, so a stack has at most 10 ranges, each of rank at most 10, and a prefix has rank at most 19. Joining the pages adds 3, the tails 16 and `arr` 1.

This proves (a) for notes that hold registers. Any other live note has all its paths, by Lemma Sv. A throwaway cache of eight pages gives a register to each of 64 inputs, and the same argument applies.

For (b), all $m$ pages prove every unit, and the merges depend only on the unit's number and the stack. If a stack ends with $k'$ ranges, its page has made $L$ flats, $k+L-k'$ merges and $k'-\max(p,1)$ new prefixes, which gives the formula. The stack started at $s$ is the top part of the stack started at 0. So it loses no more of its old ranges, and it loses all of them whenever the other does. Hence its $k-\max(p,1)$ is no greater. In a rebuild $k=0$, and $L$ grows with the range. A rebuild gives registers to the first $\mathsf{Mn}$ live notes by value and position, and a host with room never narrows its band, so only the dust setting remains to decide which notes are live.

For (c), no birth finds the registers full. In the other case, the further steps are those of the throwaway cache. ∎

It follows that clones, rollbacks and restores pick the same inputs, and succeed or fail alike. A payer, though, can push a host past $\mathsf{Mn}$ notes. After that, the host's memory and its work on paths expose how many notes it holds. Every Build on a note that lacks a register replays the note's history. This discloses the note's age and distinguishes a running host from a clone. A rebuild fixes this, but not until the host is back within $\mathsf{Mn}$ notes. Paths have no quota either, so a host can run out of room and have to set notes aside. At that point success again depends on the host's history (Section A.8).

**Why mode W hides the notes (a sketch).** After a session over $[a,b)$, the wallet waits for

```math
\mathsf{ts}\cdot\mathsf{due}(\mathsf{un},m,0,a,b)+(b-a)(2\,\mathsf{Mn}\,\rho+\sigma).
```

Here $\mathsf{ts}$ is the time of a step, $\rho$ is the time to compute and test one path, and $\sigma$ is the time of one pass over an epoch, with $`2\,\mathsf{Mn}`$ targets and a sieve for every sub-period. If the cache must be rebuilt, the wallet waits a further $\mathsf{ts}\cdot\mathsf{due}(\mathsf{un},m,0,0,a)$, so a rebuild shows as such. Ready is padded to $`(\min(c,\mathsf{Mn}/4)+1)\,\mathsf{ts}`$, since its time would show the number of old inputs.

The wallet downloads the same lists whichever notes it holds, and by Lemma Sv public tests decide whether its unspent notes get their paths. By Lemma K, its work fits inside these waits, as long as it stays within $\mathsf{Mn}$ live notes. The argument assumes an ideal clock, the other timing rules of Section A.8, and $\mathsf{sx}=0$ or $\mathsf{sx}\ge3$.

#### BS.4 Costs

These figures are for one core, with $\mathsf{Mn}=64$ and $\mathsf{sw}=11$ / 16. [One script](../../code/systems/hash-node-design/schedule.py) counts the steps of the schedule, and [another](../../code/systems/hash-node-design/sync_costs.py) prices them with [the prototype's times](../../code/systems/hash-node-design/prototype/times/sync.out). It charges every step as the slowest kind, 0.22 / 0.21 s. Times include computing the paths unless marked.

| A wallet's proving | Small | Large |
| --- | --- | --- |
| Catching up a year, until spendable, per note on a full page | 0.44–0.49 s | 0.74–0.80 s |
| One page online, proofs only, per year over ten years | 4.9 s | 6.3 s |
| A lone note, per year: catching up, or online | 3.2–4.9 s | 4.6–6.5 s |
| The same, made ready in every epoch | 49 s | 50 s |
| 64 notes online, per year | 51 s | 76 s |
| Making those ready in every epoch, per year | 377 s more | 374 s more |
| The padded wait, per year, without sieving | 52 s | 86 s |
| The end of a unit: median; maximum in 20 years | 23 steps (5.0 s); 71 (15 s) | 23 steps (4.9 s); 71 (15 s) |
| Ready, for up to 4; 8; 64 old inputs | 0.43; 0.65; 3.67 s | 0.43; 0.64; 3.64 s |
| A padded rebuild after one year, proofs only | 111–127 steps | 159–175 steps |
| The same after ten years | 1,263–1,279 steps (4.6 min) | 1,631–1,647 steps (5.9 min) |
| A restore after ten years also computes the paths | 7 s more, plus the sieving | 3.3 min more, plus the sieving |

A Build on ten-year-old notes that hold no registers takes up to 1,279 more steps at the small parameter set, or 159 if the throwaway cache needs only one page.

The next table takes its sizes from [a count of bytes](../../code/systems/hash-node-design/loads.py). Its times are measured on parts of an epoch and scaled up.

| Other work | Small | Large |
| --- | --- | --- |
| The stream, without memos, per epoch | 55 GB | 28 TB |
| Sieving it for 64 targets; for the 128 of a padded wallet | 55; 68 s per year | 653; 795 s per epoch |
| Trial decryptions with L34, per account | 43 hours per year | 2.5 cores, all the time |
| The buffer for the open epoch | 3.9 GB (8.6 at the cap) | 2 TB |
| The digest list, per epoch | 1.9 MB | 30 MB |
| One exclusion path | 0.053 ms; 968 bytes | 1.5 ms; 1,224 bytes |
| Sorting an epoch, at 0.09 µs per value | 11 s | 5,400 s, if it fits in memory |

The trials are the scan's work, which every mode needs. [We compute](../../code/systems/hash-node-design/scan_and_spam.py) their row from one ciphertext per payment and [49 µs per trial](../../code/delivery/lwe-diversified-addresses/time.out) with AVX2. They outweigh everything in the first table, which leaves them out. At the small parameter set, a restore after ten years needs about 430 core-hours of decryption for each account, and by default it scans eight of every account version (Section A.9.1). The prototype's whole scan takes [0.084 ms](../../code/systems/hash-node-design/prototype/times/blocks.out) per cell and account, timed on cells that all pay it. At that rate the 430 become about 740.

At the small parameter set, sieving costs a little more than the padded proofs do, and suffix trees make it much worse. There $\mathsf{sx}=6$ shrinks the buffer to 0.25 GB. But the lists grow by 33 MB, and the padded sieves take 0.6 GB and about 980 s per year. That is why suffix trees are off by default.

The closest comparison is profile N of [the lattice-node design](lattice-node-design.md), in which validators also sort each epoch. It proves each note on its own, in short steps that keep the note always ready. We share each proof among eight notes. So at the small parameter set a full page costs us less than its 2.2 core-seconds per note and year, while a lone note costs us more, above all if it is kept ready.

#### BS.5 Tests

[The tests](../../code/systems/hash-node-design/prototype/circuits/tests/sync.rs) exercise the schedule on the real circuits, using a stand-in for the proof system and, at $\mathsf{Mn}=8$ with 13 notes, real proofs on small shapes. When flooded with gifts, a running host, a failing host and a restored clone all spend the same notes, and each takes $\mathsf{due}$ steps. In the prototype each operation is wired to one register, with a bit that switches it on. Of the 34 checks in the sync circuits, 26 each have an attack that the check defeats and that yields a false fact once the check is removed, and one more attack needs the range tests of load and absorb removed together. The test that an import stops at one point has its attack among the wallet's. The other five say that a word is a bit. For the switches of load, open and init, any nonzero value enforces the operation's tests. For a register's kind and init's choice of tree, another value leaves an equation between hash outputs to solve. [A search](../../code/systems/hash-node-design/prototype/sync_search.out) that mutates one word of a witness (35,658 runs) or several words (200,000 runs) turns up no false fact. With checks deleted, that search exposes 22 of the 34. The prototype computes the waits of Section BS.3 but does not actually sleep for them, and hence does not conceal its timing. Its wallet also sieves an epoch only once it has closed.

### Aggregation

An aggregator turns many wallet proofs into one through a fixed stack of shapes, the *aggregation tower*. Wide steps, of shape W, verify many proofs at once, but their own proofs are large. A descent step, of shape D, shrinks the result. A step of shape A hides how it was made, and for a block the seal, of shape S, shrinks it once more.

#### BA.1 One application for every merge

Every merging step runs the application $\mathsf{agg}$ of Section A.5.5, which merges, lifts and sorts with no adder and no challenge.

The step opens its anchor $\mathsf{anc}$ to get the ring $W$, and opens the root of each child as $R_i=\mathsf{at}(t_i,c_i)$. The child's anchor $c_i$ must be $\mathsf{anc}$ or lie in the ring. So the step climbs eight levels from $c_i$ to a value $`\mathsf{top}_i`$, and takes a word $l_i$ from the prover such that

```math
l_i\,(\mathsf{top}_i+W)=0\qquad\text{and}\qquad(1+l_i)(c_i+\mathsf{anc})=0.
```

Since $l_i$ and $1+l_i$ cannot both vanish, $l_i$ need not even be a bit. The step then joins the $t_i$ in a tree $u$, and exports $\mathsf{at}(\mathsf{out},\mathsf{anc})$. In a plain merge, $\mathsf{out}=u$.

To sort, in the form called Canon, the prover lists values $v_j$ in *slots*, and shows a path from each of them up to $u$. Then $\mathsf{out}$ is the tree over the slots. The circuit never compares two transaction ids. It has no need to, because the validator computes the root of the sorted list for itself. Leaving a version out of the slots is a hidden unmerge. A maker who holds every version's own proof can sort first, and needs no slots.

With $k$ children, the application costs $5+k$ hash calls, 10 more for each child, and for each slot one more than the depth of its path.

**Lemma (merging).** Outside Col, if every $R_i$ is true, in the sense of Section B.1, then so is $\mathsf{at}(\mathsf{out},\mathsf{anc})$.

*Proof.* We take $\mathsf{anc}$ to be an anchor of the chain; Lemma N covers any other. The root $R_i$ parses in only one way, so $t_i$ is true at $c_i$. If $l_i\ne1$, then $c_i=\mathsf{anc}$. If $l_i=1$, then $c_i$ is a leaf of $W$, since the path has fixed depth. So it is an earlier anchor, or else $Z$, at which no spend is true. In each case $t_i$ stays true at $\mathsf{anc}$, and so $u$ is true there. An input of 64 bytes is neither a fact nor an $\mathsf{at}$ node, so each $v_j$ is a subtree of $u$, and is true as well. Any tree of $\mathsf{sn}$ nodes over true values is true, whatever its shape and order. ∎

#### BA.2 The steps

The counts are [the prototype's](../../code/systems/hash-node-design/prototype/sizes.out).

| Shape | Room, in hash calls | Proof | Id | Children | Slots | Hash calls |
| --- | --- | --- | --- | --- | --- | --- |
| W | 110,591 | 391 kB | `wr` | 64 versions | | 104,548 |
| | | | `ws` | 16 versions | | 26,240 |
| | | | `wm` | 8 of shape W | | 67,261 |
| | | | `wc` | 8 of shape W | 2,048, at depth 20 | 110,268 |
| | | | `wa` | 8 aggregates | 2,048, at depth 14 | 44,228 |
| D | 10,239 | 139 kB | `dn` | 1 of shape W | | 8,512 |
| | | | `dr` | 4 versions | | 6,663 |
| | | | `da` | 4 aggregates | 128 | 8,230 |
| A | 3,135 | 72,939 bytes | `rel`, `top` | 1 of shape D | | 3,045 |
| S | 1,855 | 60,315 bytes | `seal` | `top` | | 1,796 |

A block of 512 versions, for example, can be made by eight `wr` steps, and then `wc`, `dn`, `top` and `seal`. An aggregate that is to be relayed ends at `rel`. A list of more than 2,048 versions is sorted in slices, with one `wc` for each slice over the same eight children.

The depth of the slots in `wc`, 20, limits a stamp's size. The tree of a `wr` has depth 6, and each level of merges above it adds 3. So four levels fit, and a stamp can cover $2^{18}$ versions that arrive with their own proofs. If one of the wide objects holds a tree deeper than 8, at most three levels fit, or 512 wide objects. A released aggregate is limited by ranks instead. Grades are five ranks apart, which `wa`, `wm`, `wc`, `dn` and `rel` fill, so a merge into the next grade has room for 64 wide objects.

#### BA.3 Small and repeated jobs

The tower is cheap in bulk, at 15.9 ms per version in a block of 512. Its weakness is the fixed cost of the last steps. [In the prototype](../../code/systems/hash-node-design/prototype/times/tower.out), a block of one version takes 0.7 s, and a block of 16 takes 1.1 s.

A miner pays that cost again at every new tip, to drop the versions that the last block mined. Even with the wide objects kept, the steps `wc`, `dn`, `top` and `seal` take 1.3 s for 64 versions and 1.4 s for 512. One stamp over 7,500 versions needs four slices, and so four `wc` steps and a `wm` above them, which add up to 3.9 core-seconds once its wide objects are merged into eight. If a block has several stamps, only those that lost a version must be made again. The wide prover needs AVX-512 and GFNI.

#### BA.4 Tests

[The tests](../../code/systems/hash-node-design/prototype/circuits/tests/tower.rs) take one set of versions and merge it along four histories, making real proofs on small shapes, and all four arrive at the same id, rank and root. They feed the prover false witnesses, among them a wrong opening, an anchor outside the ring and a slot whose path ends in the wrong place. None of them passes; seven do after their check is deleted. [The ledger's tests](../../code/systems/hash-node-design/prototype/ledger_tests.out) check rules K0 to K2 on stamps, and also the relay pool of Section A.10. That pool lacks a layer for peers or fetching, refuses versions that arrive early instead of holding them, and caps the bytes of its versions but not those of its aggregates or its cache of failures. The biggest block we prove holds 1,536 versions, or 64 for the large parameter set.

### ML-DSA-87 signatures as facts

A chain may choose at genesis to list the *ML-DSA circuits*, which let a device sign with ML-DSA-87. The key has 2,592 bytes and the signature 4,627 (FIPS 204), and neither reaches the chain. There are two classes of key. *Class F* has standard keys. In *class S*, all keys share one matrix seed $\rho$, which makes the circuit cheaper but departs from the standard's key generation.

#### BM.1 How a signature becomes a fact

Verifying ML-DSA takes Keccak and arithmetic modulo a prime, and neither is cheap in a prover made for BLAKE3. So we borrow two gadgets from [hidden authorization with a standard signer](../keys/stock-signer-authorization.md). The *bit lane* proves a fixed circuit of ands, xors and rotations. The *product lane* checks an equation over the integers as an equality between products of powers in a binary field. Together they form the *region* of a shape. Their proofs are in [hidden standard signatures](../signing/hidden-stock-signatures.md), [the product lane](../signing/product-lane-signature-proof.md) and Section A of [the lemmas on sampling and encoding](../recursion/sampling-folding-encoding-lemmas.md).

The step `ml`, of shape M, has one child of shape C and one signature check. It exports $\mathsf{sn}(\text{child},\mathrm{SIG}(\mathsf{alg},\mathsf{kd},\mathsf{msg}))$. It is not hiding, so it stays on the host, and a step `mlw` of shape C hides it. Pay then imports the SIG fact under a selector bit.

The selector is not cheap. The region has constraint matrices of its own, $M_2$, and so the accumulator above an `ml` step must carry a claim about $M_2$. If only the users of ML-DSA carried such a claim, it would give them away. So every object carries one, and every verifier must evaluate $M_2$.

In class F, a payment that does not use ML-DSA pays 13 hash calls, 120 bytes and about 6 ms for this. Checking its proof takes 1.6 times as long, and checking and aggregation together take 1.3 times as long. Where signing time is padded, it must also wait for as many proofs as ML-DSA would need: three in place of one for a single signer, and 38 in place of 12 for 15 signers.

#### BM.2 The relation

The signature check is that of Section 2.1 of [hidden authorization](../keys/stock-signer-authorization.md). It is FIPS 204's Verify in pure mode, on the message $\mathsf{msg}$, with the context of Section A.6. A valid signature has no witness if its SampleInBall needs more than one block of SHAKE output, which holds 8 bytes for the signs and 128 for the positions. [We compute](../../code/systems/hash-node-design/bounds.py) a probability of $2^{-87.7}$ for an ideal SHAKE. The signer then signs again. It verifies each signature before release, and keeps no state.

The circuit never expands a public key. It opens a digest of the key in expanded form,

```math
\mathsf{kd}=\mathsf{KH}_{\mathsf{mlk}}([\mathsf{alg}],\ \text{text},\ \mathsf{tr},\ \text{key words}),
```

where $\mathsf{tr}$ is the standard's hash of the key. The first three fields take 13 words, and a polynomial takes 92, at 23 bits per coefficient. In class F the input includes the whole matrix, for 64 polynomials in all, and its 5,901 words cost 784 hash calls by the count of Section A.1. In class S the matrix is a constant, which leaves 8 polynomials, 749 words and 99 hash calls.

The key words follow the circuit's layout, yet an account's $\mathsf{kd}$ must never change. So the text and the map from public keys to key words are fixed constants of $\mathsf{alg}$, and a new layout must keep the map or take a new $\mathsf{alg}$. A registry has one region, so the two classes are never both in use, and every later registry must carry the one that was chosen at genesis.

#### BM.3 Changes to the proof system

We change the proof system in three ways.

1. The linear check ends on a table $s$, which both of the region's claims use to weight their columns. Soundness is Theorem I in Appendix G of [the standard-parts design](standard-parts-design.md) (steps L1 to L3, and part (d) of the proof), for shapes that meet its conditions and true values of the claims. We assume that the prototype runs that protocol. As in Section E.5 there, a shape with $2^{\mathsf{nb}}$ blocks opens its first level at $`t\le\min\big(63,\ 121-2(2\,\mathsf{nb}+7)\big)`$ points.
2. The circuit digest $\mathsf{reg}$ binds the region. A child slot has one shape, and so one region.
3. The accumulator has a second value.

The last change needs a proof. Here we write $M$ for the main table $\mathsf{Mx}$, in $n_1$ variables. The region's table $M_2$ has $n_2$ variables: 46 in class S and 47 in class F. We let the two tables share the fold's challenges, so that an accumulator needs only one point. With $L=\max(n_1,n_2)$, the accumulator is $(r_1,\ldots,r_L,y_1,y_2)$, and it claims that $y_1=M(r)$ and $y_2=M_2(r)$, where each table reads as many coordinates as it has variables. This adds $24\big(1+\max(0,n_2-n_1)\big)$ bytes. To fold both at once, we extend the smaller table by zeros. That is the purpose of the factor $`\mathrm{eq}(0,x_{>n})=\prod_{i>n}(1+x_i)`$, which on the cube vanishes unless every variable after the $`n`$th is zero.

**Lemma 2V (folding two tables at one point).** Let $M$, $M_2$ and all weights be multilinear over a binary field $\mathbb{F}$. Take $k$ claims, each of the form $\langle u_j,M\rangle=v_j$ or $`\langle u'_j,M_2\rangle=v'_j`$. Batch them by the powers $1,\nu,\ldots,\nu^{k-1}$ of a challenge $\nu$, which gives weights $U$ and $U'$. Run the sumcheck on

```math
g=U\,M\,\mathrm{eq}(0,x_{>n_1})+U'\,M_2\,\mathrm{eq}(0,x_{>n_2}),
```

and check that its last claim, at the point $r$, equals

```math
y_1\,U(r)\prod_{i>n_1}(1+r_i)+y_2\,U'(r)\prod_{i>n_2}(1+r_i).
```

If some claim is false and the checks pass, then $y_1\ne M(r)$ or $y_2\ne M_2(r)$, except with error $(k-1)/\lvert\mathbb{F}\rvert$ for $\nu$ and $2/\lvert\mathbb{F}\rvert$ for each round.

*Proof.* The polynomial $g$ has degree at most 2 in each variable, and its sum over the cube is the batch of the true values. A false claim makes the error in the batch a nonzero polynomial in $\nu$. Outside the stated errors, the rounds therefore leave a last claim that differs from $g(r)$. But true values $y_1$ and $y_2$ would make the checked expression equal $g(r)$. ∎

The final check is a single equation. If the coefficient of $y_2$ is not zero, a prover can make $y_1$ true and solve for $y_2$, and so move any false claim into $y_2$, even a claim about $M$. Otherwise $y_2$ is free. That is why both values enter the next fold as claims, and why Check must make both evaluations on every object. *Supply integrity depends on $y_2$ even if nobody uses ML-DSA.*

Each child brings four claims, or six if it is `ml`, and all of them are bound before $\nu$. All $L$ rounds are padded, as in Lemma F″. For children that pass Check, $(y_1,y_2)$ is a function of $r$, and so shows nothing more. Condition (C) holds for these circuits as for the others. The lanes need no zero knowledge of their own, since an `ml` object never leaves its host.

**Spend authority.** The argument is that of Theorem T1 of [hidden authorization](../keys/stock-signer-authorization.md). Given witnesses, an exported SIG means that the signature check holds, and if $\mathsf{kd}$ is the digest of an honest key, then the standard's Verify accepts. Some key words have a second encoding (Lemma 9 of [the product lane](../signing/product-lane-signature-proof.md)), but a corrupt member gains nothing by it. So theft needs a collision or a forgery under one of $N$ keys. In class F, Lemma L1 of [hidden authorization](../keys/stock-signer-authorization.md) bounds the probability of such a forgery by

```math
\mathrm{MU}\le N\big(\mathrm{EUF}+\mathrm{prf}(\mathsf{H2})+2\,\mathrm{prf}'\big)+\sum_i q_i^2/2^{257}.
```

Here EUF is the advantage in forging under one ML-DSA-87 key, $\mathrm{prf}(\mathsf{H2})$ is the advantage in telling the two functions that a seed keys, $\mathsf{H2}$ and the call for transparent keys, from random ones, $\mathrm{prf}'$ is that against the signer's SHAKE, and $q_i$ counts the signatures under key $i$. Class S rests on Assumption $\mathrm{MU_S}$, that forgery under any of many keys with a shared $\rho$ is hard for the concrete SHAKE. Lemma 7(b) of [hidden standard signatures](../signing/hidden-stock-signatures.md) supports this in the oracle model.

As Section B.5 requires of a device, the signer uses no proof key, no fold key and not $`K_{\mathsf{agg}}`$. It signs $\mathsf{msg}$ without $\mathsf{ak}$, which is sound only because its keys are derived as in Section A.6, and because the device recomputes $\mathsf{msg}$ and opens every position that it approves (rule A2).

**Supply integrity and privacy.** Supply integrity now also rests on Theorem 1 of [the product lane](../signing/product-lane-signature-proof.md), on the first change above and on Lemma 2V. [We compute](../../code/systems/hash-node-design/shapes/) round errors of at most $2^{-132.5}$ for class F and $2^{-132.2}$ for class S, and the lanes' own terms are below $2^{-165}$ and $2^{-167}$. The privacy theorem treats cSHAKE256 as an oracle that no circuit evaluates. Since `ml` evaluates Keccak, that theorem covers no user of such a chain.

**Ranks.** The ids `ml` and `mlw` must have ranks of at least 56. Absorbing $t$ signatures in series ends at rank $55+2t+\lceil t/2\rceil$, and handing off the OK takes two more, which makes 95 for $t=15$. So Section A.1 moves the finished OK to rank 102, and the greatest rank to 281.

#### BM.4 Costs

The table gives [times](../../code/systems/hash-node-design/prototype/times/mldsa.out) in ms on one core for a one-cell payment from new notes, and [sizes](../../code/systems/hash-node-design/prototype/sizes.out) of its released proof. AP is the preimage-proof signature. The last column is the cost of checking a version and merging it in a step of 64, for an aggregator that keeps its tables from the check.

| Registry and payment | Proving after the approval | Pay: hash calls; bytes | Check | Check and merge |
| --- | --- | --- | --- | --- |
| AP only | 194 | 2,343; 71,155 | 2.3 | 13.4 |
| AP and class F, paying with AP | 200 | 2,356; 71,275 | 3.6 | 17.5 |
| The same, paying with F | 607 | 2,356; 71,275 | 3.6 | 17.5 |
| AP and class S, paying with AP | 207 | 2,354; 71,251 | 4.6 | 19.6 |
| The same, paying with S | 563 | 2,354; 71,251 | 4.6 | 19.6 |

Each hidden signature adds an `ml` and an `mlw`, which take 0.39 s in class F and 0.34 s in class S. A 2-of-3 payment takes 1.2 s and 1.1 s. On chain, only the seal grows, by 24 bytes. In [the lattice-node design](lattice-node-design.md), by contrast, a signature with a shared matrix seed costs other users nothing.

#### BM.5 Tests

[With real proofs on small shapes](../../code/systems/hash-node-design/prototype/circuits/tests/ml.rs), payments are accepted in both classes for 1-of-1, 2-of-3 and 5-of-7. Proofs forced over an altered key, message, signature or context are rejected, and in class S a key that names another $\rho$ gets no $\mathsf{kd}$. [Three attacks](../../code/shared/cell-prototype/step/tests/second.rs) put a false claim into $y_2$. All three are rejected, but if Check skips the second evaluation, each of them is accepted.

[By the counts](../../code/systems/hash-node-design/prototype/sizes.out), both classes fit the shapes of the small parameter set and of the large one, though only the small set is timed. The second value reduces what is left for applications: in class F with the small set, shape C still has 603 hash calls, where Pay needs 592 and Co 597.

## Appendix C. Measurements

### Three designs side by side

All timings come from the prototypes of [this design](../../code/systems/hash-node-design/prototype/README.md), [the lattice-node design](lattice-node-design.md) and [the cell design](cell-design.md). Each ran on a single core of an Intel Xeon 8375C with warm processes. Both hash-based provers run with GFNI and the tuned kernels from Section E.1, and the lattice prover runs with IFMA. Except for ML-DSA-87, the lattice-node column reports the variant that signs with a Poseidon challenge. The tables are assembled by [a script](../../code/systems/hash-node-design/compare.py) from the outputs of the three programs.

Each time is a median, in milliseconds where no other unit is stated, and repeated runs differ by up to about an eighth. Summed figures are sums of medians. A dash marks either an operation the design does not have or a figure we lack. When a row names several cases but shows one figure, that figure belongs to the first case.

| Wallet | Hash-node | Lattice-node | Cell |
| --- | --- | --- | --- |
| The reference payment, from new notes | 194 | 204 | 73.6 |
| The part of it after the approval | 194 | 158 | 73.6 |
| From old notes: before the approval; after | 396; 194 | 232 | 73.6 |
| Two cells; 60 cells | 384; 6,161 | 374 | – |
| The bundle fact alone; the other facts alone | 193; 194 | 150; 203 | – |
| A stranger checks and joins those two | 598 | 225 | – |
| 2-of-3; 7-of-15 | 387; 780 | 262 | – |
| ML-DSA-87, standard keys: new notes; 2-of-3 | 607; 1,200 | – | – |
| ML-DSA-87, shared matrix seed: new notes; 2-of-3 | 563; 1,125 | 440; 619 | – |
| A change of fee; a renewal from old notes | 194; 198 | 197; 232 | – |
| Two co-payers: one who sends; one who joins | 382; 1,195 | 433; 757 | – |
| A stranger joins two co-payers; three | 1,417; 2,235 | 415 | – |
| Rerandomizing a version; an aggregate of 6 | 203; 506 | 162 | – |
| A year of sync in mode W, at once | 3,349 for 8 notes | 3,730 per note | None |
| The same, epoch by epoch | 9,672 for 9 notes | 12,350 per note | None |
| A restore of 13 notes over 21–24 epochs | 613 | – | None |
| Signing, on this core | 12.1 | 1.69 | 12.1 |
| Setting up the wallet's circuits | 382 | 412 | – |
| Wallet proof, kB | 71.2 | 286 | 59.2 |
| Checking it | 2.26 | 28.8 | 0.75 |

An aggregator checks and merges each payment, and then runs the last steps once for the whole block. In the two hash-based designs, the cost of each payment counts its check and the first level of merges, and the last steps are everything above that. Our aggregator keeps its tables from the check for the merge, which saves about a millisecond per payment (Section E.1).

| Aggregator and validator | Hash-node | Lattice-node | Cell |
| --- | --- | --- | --- |
| A block of one payment, after its check | 684 | 445 | 157 |
| 64 payments: each; last steps | 13.4; 1,331 | 80.9; 526 | 8.42; 581 |
| 512 payments: each; last steps | 13.2; 1,417 | 80.9; 526 | 8.40; 1,055 |
| 1,536 payments: each; last steps | 13.0; 2,919 | 80.9; 526 | 8.41; 2,361 |
| In all, per payment, at 64 | 34.2 | 89.1 | 17.5 |
| In all, per payment, at 512 | 15.9 | 81.9 | 10.5 |
| In all, per payment, at 1,536 | 14.9 | 81.2 | 9.95 |
| Releasing an aggregate of 3; checking an aggregate | 490; 5.42 | 267; 29.8 | – |
| Merging and lifting two small aggregates | 505 | 268 | – |
| A hidden unmerge from a large aggregate | 959 | 203 | – |
| A lift of a large aggregate | 936 | 214 | – |
| The seal alone | 201 | 334 | – |
| Block proof, kB | 60.3 | 83.7 | 59.6 |
| Checking a block of 1; 64; 512 | 5.10; 5.60; 9.10 | 15.7 | 3.74; 5.11; 14.6 |
| Checking a block of 1,536 | 17.8 | 78.8 | 35.6 |
| Body, bytes | 2,453 | 2,454 | 2,250 |

Bodies carry the diversified KEM with the parameter set L34. A delivery slot enters the proofs only through a digest, so their sizes and times do not depend on the KEM.

The final table covers variants of the hash-node design.

| Variant | Payment | Check | Check and first merge, per payment of 64 | Last steps |
| --- | --- | --- | --- | --- |
| Default | 194 | 2.26 | 13.4 | 1,331 |
| Large parameter set | 193 | 2.29 | 13.1 | 1,295 |
| ML-DSA circuits of class F listed but not used | 200 | 3.60 | 17.5 | 1,339 |
| The same, class S | 207 | 4.62 | 19.6 | 1,396 |
| Without the tuned kernels | 354 | 5.34 | 17.4 | 1,608 |
| Without GFNI and wide carry-less multiplication | 361 | 4.74 | – | – |

#### Where the work is unequal

The columns do not time quite the same jobs, and none of them includes padding or waits for privacy.

**The signatures differ.** The hash-node and cell designs use the preimage-proof signature, which has 15.9 kB and makes the device prove. The lattice-node design's Poseidon variant is a modified ML-DSA, and its standard variant has the standard signer with a shared matrix seed, as our class S does.

**A cell does a different job.** It has two inputs, two outputs and two signature checks, and its proof has no child. Its nullifiers are static, so old notes cost no more than new ones and need no sync. It does not offer either order, lifts, hidden thresholds above 2, or co-payers who hide their shares from each other.

**Old notes are paid for at different times.** For each payment from old notes, our wallet makes two proofs before the approval, which hold up to 13 epochs of reads. The lattice-node wallet has done those reads while syncing, and its figure covers the whole payment. So it is the sum of sync and payment that should be compared. Our time for a restore likewise leaves the reads of the last, incomplete unit of epochs unproved.

**Sync covers proving only.** Our trees are full depth yet hold few values, and the downloading, sieving and sorting are added in Section BS.4. The lattice-node figure omits the evidence builder, whose work is priced on that design's page.

**Blocks.** Our blocks and those of the cell design contain distinct payments. For the lattice-node design, the per-payment cost is measured over 16 distinct payments, and the last steps over a single set of 7,685 facts, as large as 1,537 payments. At that size its block check does not include recording the values.

**Sending and receiving.** The lattice-node figures count the step that shrinks a proof before it is sent, and its joins count checking the proofs that arrive. For joining co-payers, our times do not count those checks. Each of our steps that releases an object does run Check on its own output, and the times in these tables include it. Wide steps leave it to their parent.

**Some of our proofs cannot be relayed.** In the ranked profile, a hidden unmerge or a lift by itself must go into a block, so our times for them end at `top`, while the lattice-node proofs can be relayed. Rerandomizing needs our cyclic profile, for which we have no numerical bound. The lattice-node column is timed in that design's default profile, which likewise assumes that extraction ends. In its ranked profile the times differ little, but a proof on the network can be rerandomized or cut only as part of a lift, a larger merge or a block proof.

**The block proofs show different things.** The cell design's tree keeps the order in which payments arrived, with a map on chain. Our last steps also sort the payments and hide the merges. Our aggregation needs the wide prover, and so GFNI, and our block checks start from bodies that are already parsed.

#### Totals for a whole chain

The same script also derives totals, assuming reference payments, the KEM set L34 and 75-second blocks. Every entry covers three loads of 1 / 100 / 50,000 transactions per second, and the third of these is extrapolated. Our column takes the times of the small parameter set at every load. Our validator's row adds the sort, timed in memory, to block checks timed on a test chain that holds a few thousand values. So it leaves out the cost of reaching a large set $\mathsf{Fwd}$ (rule K4), which holds [up to 8.1 GB](../../code/systems/hash-node-design/loads.out) at 100 per second. For the lattice-node column we reproduce [that design's own totals](../../code/systems/lattice-node-design/times/totals.out). No column counts the work that keeps old nullifiers prunable. For us that work is sync, for the lattice-node design it is evidence building, and for cells it is proofs of absence.

| At 1 / 100 / 50,000 per second | Hash-node | Lattice-node | Cell |
| --- | --- | --- | --- |
| Block, MB | 0.24 / 18.5 / 9,200 | 0.27 / 19.1 / 9,510 | 0.23 / 16.9 / 8,440 |
| Chain, TB per year | 0.1 / 7.8 / 3,870 | 0.11 / 8 / 4,000 | 0.096 / 7.1 / 3,550 |
| A wallet's reading, GB per day | 0.21 / 21.2 / 10,600 | 0.22 / 22.4 / 11,200 | 0.19 / 19.4 / 9,720 |
| A relay's intake, MB per second | 0.074 / 7.4 / 3,740 | 0.29 / 28.9 / 14,400 | 0.061 / 6.1 / 3,070 |
| A relay's work, cores | 0.0023 / 0.23 / 113 | 0.029 / 2.9 / 1,440 | 0.00075 / 0.075 / 37.5 |
| Aggregating one candidate for each block, cores | 0.041 / 1.5 / 736 | 0.087 / 8.1 / 4,060 | 0.016 / 0.99 / 497 |
| A validator's work, cores | 0.00008 / 0.00093 / 0.43 | 0.00024 / 0.0062 / 3.1 | 0.00007 / 0.0021 / 1 |

The three chains are nearly the same size, because ciphertexts and memos fill them. The proof system shows in what relays carry and in the work of checking and aggregating. No row counts the trials that a wallet runs on each cell. Our prototype's scan takes 0.084 ms per cell and account (Section BS.4), and the lattice-node design's 0.12 ms. At 100 transactions per second [ours comes to](../../code/systems/hash-node-design/scan_and_spam.out) 74 core-hours per account and year, against about two minutes for padded sync, and at 50,000 it takes 4.2 cores to keep up.

The state kept differs more. With 100 transactions per second, our relays store roughly 10 GB of proofs on average (Appendix D), a validator keeps [up to 12.4 GB](../../code/systems/hash-node-design/loads.out) of values, a validator starting out downloads 17 GB, and a wallet lacking suffix trees buffers 3.9 GB. At 50,000 a validator keeps up to 6.2 TB of values, and a relay at least 4.9 TB of proofs. At 100 on the lattice-node side, a validator keeps 7.9 GB because other parties sort its epochs, and one starting out also downloads 17 GB. For [cells](cell-design.md), a validator that does not prune grows by 0.2 TB per year.

### The ledger prototype

#### C.1 What it covers

[The ledger prototype](../../code/systems/hash-node-design/prototype/README.md) connects the circuits to a chain, a wallet and a device, which lets a payment be traced from its approval through to the payee's scan. Its components are:

- A validator, with rules K0 to K7 and undo for reorganizations.
- The relay pool and the planner of Section A.10.
- Delivery with the KEM set L34 or ML-KEM-1024. With L34, a body is 373 bytes and a delivery slot of 2,080, or 2,453 in all.
- A device that keeps only its seed, with the refusals and screens of rules A1 to A6.
- A wallet that scans, syncs and builds payments.

By default the registry holds 21 circuits. Eleven serve aggregation, and the remaining ten are `null`, `j`, `mg`, `flat`, `arr`, `pay`, `cell2`, `co`, `sigf` and `tail`. ML-DSA-87 adds two. The prototype's departures from the specification are listed under item 8 of Section A.12.

A single run [mines all of the following](../../code/systems/hash-node-design/prototype/mine.out): once with real proofs at a round error of $2^{-132}$ on a chain whose epochs are 32 blocks long, and once more at the specified intervals with a *stand-in* for the proof system, which checks the statements outside the circuit. Once each block is processed, the notes that wallets recover from their seeds sum to the pool's balance.

- *Payments:* mints, moves into and out of the transparent pool, new, old and mixed inputs, and transactions of 1, 2, 3 and 60 cells.
- *Signing:* either order, a stranger's join with a lift, 2-of-3 and 7-of-15 accounts, two accounts at once, and ML-DSA-87 as 1-of-1 and 2-of-3.
- *Co-payers:* two with payments of their own, and three or eight with a common payment.
- *New versions:* a fee change, and a renewal into the next epoch.
- *Sync:* from a retained cache, after a restore, and with paths supplied by a service.
- *Aggregation:* merges with lifts, a conflict, a cut at a relay, sorting, a block carrying two stamps, and re-merging after a reorganization.

#### C.2 Tests

A failed attack proves little on its own, because the fault may lie with the attack. For that reason every check in the prototype is named, and [each attack](../../code/systems/hash-node-design/prototype/ledger_tests.out) is run twice. It has to be rejected by the unmodified code, and accepted once the checks meant to stop it are removed. Every check in the ledger, relay, wallet and device that can be switched off is tested in this way, in that file, in the prototype's other outputs or among the assertions of [its tests](../../code/systems/hash-node-design/prototype/ledger/tests/), except that those which only save work, such as the pool's cache of failures, are tested for the work that they save. A few, such as the range test on $x$ in rule K1, fall only together with other checks that stop the same attack. The checks that cannot be switched off have no such test. Most of them test form, but they include the tests that a spent coin exists, that a transaction without cells moves no shielded value, and that an anchor does not lie above the tip. These runs use the stand-in. In addition, five false witnesses in small shapes are pushed through the real provers as far as the seal, and are rejected.

There are also two random searches. [The first](../../code/systems/hash-node-design/prototype/forks.out) reorganizes a chain far enough back to undo completed epoch trees, with wallets holding on to their caches, versions and block proofs across the forks. It uncovers no double spend and no spend of a note that was never created. [The second](../../code/systems/hash-node-design/prototype/sync_search.out) alters several words of a sync witness jointly and, in 200,000 tries, finds no false fact. When checks are removed one at a time, the fork search catches 11 of 12 removals and the sync search 22 of 34.

### The wallet circuits

#### Sizes

The table [counts](../../code/systems/hash-node-design/prototype/sizes.out) the applications of Section A.5.2 on their own, for the small and for the large parameter set.

| Application | Hash calls | Multiplications | Auxiliary words | Adders | What it proves |
| --- | --- | --- | --- | --- | --- |
| Pay | 592 / 616 | 1,509 / 1,557 | 4,680 / 4,728 | 128 | The last cell, the fee, one signer and the balance, with a lift for facts that it keeps |
| Cell2 | 572 / 636 | 1,252 / 1,380 | 1,124 / 1,252 | 114 | Two earlier cells and their sum |
| Co | 597 | 1,941 | 5,144 | 232 | Sig for one checked and one imported signature, Part for 6 cells, and Mix for 4 parts and 16 edges |
| Fin | 510 | 1,404 | 1,791 | 113 | Close for 16 parties (277 calls), and Asm for 4 cells (233 calls) |
| SigF | 1,386 | 3,827 | 16,794 | 294 | Four signature checks in parallel, with no child |
| Pick | 239 / 263 | 496 / 544 | 558 / 606 | 0 | The child's root, or up to 8 facts from it |

Of Pay's 592 calls, the signature takes 330. Each of the three actions takes 60, of which 29 are for the note, 29 for its path and 2 for a NOTE fact. The fee takes 14, four imports take 20, and keeping and lifting an earlier version takes 15. The remaining 33 hash the anchor, the policy, the other facts and the exported tree.

A step adds the child's verifier, the fold, the headers and the trapdoor branch. In shape $\mathrm{C_S}$ this brings Pay to 2,343 calls and Co to 2,348, and the proof has 71,155 bytes. In shape $\mathrm{C_L}$, Pay has 2,394 calls and the proof 72,379 bytes. The whole wallet circuit of [the cell design](cell-design.md) has 826 / 844 calls, with two signature checks.

#### Proofs per workflow

Each step is a complete proof, and the cost of a workflow is therefore close to its number of steps. The counts below ignore sync and the steps that get old notes ready. A join costs two proofs: a plain step `j` over two children and a hiding step on top of it. Fin runs inside `j`, as in Section A.5.2.

| Workflow | Proofs |
| --- | --- |
| One cell, with new, old or mixed inputs; a PAYER or ADDR attestation, which is one run of Pay | 1 |
| Proving before signing | 1 before the approval and 1 after |
| The bundle fact first, then old inputs | 1, and later a join and 1 more. The join is not needed if the signature was kept. |
| A stranger joins proof and signature | A join and 1 more |
| A higher fee, or a renewal of a payment from new notes | 1 |
| 2-of-3, or four accounts | 2 |
| 7-of-15; 15-of-15 | 4, or 6 with old inputs; 12 |
| 3 cells; 60 cells | 1 before the approval and 1 after; 30 before and 1 after |
| Two co-payers, one cell | 8 in all, with 2 joins. The payer who does not join makes 2. |
| Two co-payers, two cells | 14, with 3 joins |
| Three co-payers | 19, with 5 joins |
| Eight co-payers, interleaved in five cells | 58, with 19 joins |
| Sixteen co-payers, 60 cells | 299, with 45 joins |

The rows for two cells, three co-payers and eight co-payers have a common payment under a 2-of-3 key, which brings one extra proof.

#### Tests of the circuits

The circuits get the same kind of testing as the ledger. [113 attacks](../../code/systems/hash-node-design/prototype/wallet_attacks.out) target the wallet's circuits, including several from Section E.3, and 27 target sync. Each is refused, but goes through when the checks against it are deleted. The wallet attacks also run on the real prover in small shapes, with the same two outcomes. In eleven of them a selector that is not a bit exports a sum or multiple of digests, which is no tree of facts, but not a value of the prover's choice. Sixteen of the wallet's checks have no attack, and the output gives the reason for each. [A search for unconstrained words](../../code/systems/hash-node-design/prototype/free_words.out) turns up no free key, counter or flag in any hash call outside the ML-DSA circuits, and [changing one free word](../../code/systems/hash-node-design/prototype/wallet_words.out) of a wallet circuit leads to no false fact. Check agrees as well with [a portable verifier](../../code/shared/sealed-cells/reference/) that has no code in common with the prover.

#### What the circuits leave to others

A true fact protects nobody unless it is about the right things. The circuits rely on the following being enforced outside them.

- The sighash $m$ binds the list $L$, its length $n_1$, $\mathsf{vbal}$ and the branch (Section A.3).
- Validators recompute the whole root, with one expiry $x$ for all the facts of a version, and apply rules K3, K4 and K5.
- A device opens every position of its mask, since the message that it signs does not name the account $\mathsf{ak}$.
- Filler leaves in the key tree have 32-byte inputs, so that none can pass as a key.
- The verifier of an attestation has all four positions of its cell.

#### Fixed limits

The circuits allow 15 keys in an account and 16 co-payers, where [the lattice-node design](lattice-node-design.md) allows 91 co-payers. Padded parts can be merged only by Close. One lift spans at most 256 blocks. The ranks leave room for 25 Asm steps in a joint transaction (Theorem R(c)), while owners whose positions are interleaved can need as many as $c$. A NOTE fact may lie at most $\mathsf{dr}-3$ levels deep in a cache. The epoch length $E$ is built in, only one signature scheme can be checked within a wallet step, and the field that holds a wallet step's id has room for 15 ids.

## Appendix D. Open problems and limits

These are the places where the design stops, or where its rules could be better. Most concern load and wallet behavior rather than the proofs.

### The epoch tree caps throughput

Rule K0 caps the values in a block, since an epoch's values must fit in a tree of fixed depth. Each reference payment records four of them. The specified depth of 28 puts the cap at 209 payments per second; depth 27 would put it at 104.

Blocks arrive at random, which means a chain needs capacity well beyond its load. We [simulated](../../code/systems/hash-node-design/backlog.py) reference payments in a first-in, first-out queue. Block arrivals follow a Poisson process, and the model has no difficulty adjustment and no renewals. In some runs, blocks found within 2 s of their predecessors were also left empty, as happens while the block proof is being remade (Section A.10). The backlog column reports the mean number of payments waiting when a block is found, expressed in blocks of load.

| Depth | Load, per second | Backlog | With 2 s of delay | Proofs kept by a relay, GB | Versions that expire |
| --- | --- | --- | --- | --- | --- |
| 28 | 100 | 1.2 | 1.2 | 10.3 | None |
| 28 | 180 | 3.8 | 4.5 | 21–22 | None |
| 28 | 200 | 12 | 21 | 32–42 | 0.03–0.3% |
| 27 | 90 | 3.8 | 4.5 | 10.5–10.8 | None |
| 27 | 100 | 12 | 21 | 16–21 | 0.03–0.3% |

The proofs kept are means. With the greatest backlog in two million blocks added to the mean for mined objects, [the five rows](../../code/systems/hash-node-design/backlog.out) read 18, 60–66, 113–122, 30–33 and 56–61 GB.

A delay as short as 2 s needs several cores. With one core for each slice of the sort, four for a block of 7,500 versions and eight for one of 15,000, the steps that must follow one another [add up to](../../code/systems/hash-node-design/scan_and_spam.out) 1.9 s. On one core the remake takes 3.9 s and 6.5 s. With 5 s of delay, the backlogs at depth 28 are 1.3, 6.2 and 42 blocks, and 2.5% of versions expire at a load of 200.

The rows for depth 27 show that it is too tight for a load of 100. Depth 28 doubles the capacity. The deeper tree adds one hash call to each read and three to Pay. A later increase in depth would mean recomputing every epoch tree from its full list (rule K8).

The cap also determines how expensive spam is. A transaction with 60 cells records 240 values and pays $`240\,b_{\min}`$. Under a load of 100, 136 such transactions per block exhaust the spare capacity at depth 28; at depth 27, six do. Filling a whole block at depth 28 calls for 261 of them, at a total of about $`62{,}600\,b_{\min}`$. Four times that amount lifts the spammer to the highest default fee, a fee that default wallets cannot outbid. Each transaction needs its own proof, of 6.2 s, so the spam [also takes](../../code/systems/hash-node-design/scan_and_spam.out) 11 cores for the spare capacity and 21 for whole blocks.

Eviction favors the spammer, because it weighs bytes against fees (Section A.10). A full relay draws a reference payment at the highest default fee five times as readily as a 60-cell transaction that pays only the fixed fee. Fees are not burned, which lets a miner fill the blocks it mines without losing anything. Compare [the cell design](cell-design.md), which allows 16,376 cells per block and whose fee rule targets half that cap, or 109 payments per second.

### Fees follow cells, but costs follow versions

An aggregator verifies one proof per version, however many cells it has, and a relay carries that proof once. But the fixed fee is proportional to the number of cells. So a 60-cell transaction pays 60 times as much as a reference payment for the same child in a merge, and 20 times as much per relayed byte. The fee has no term for the version itself.

### Stamps at 50,000 transactions per second

Rule K1 caps a stamp at $2^{18}$ versions, or roughly 3,500 payments per second. Canon, the sorting step, can cover no more than that when each version arrives carrying a separate proof. Over full aggregates its reach is four times as great, though even that would come to only 14,000 per second. A block at the higher rate therefore calls for many stamps, and the work of finishing any one stamp cannot be shared.

It is the order of the payments that causes trouble. A prover might sort them ahead of merging, yet a single insertion displaces the entire tree, so all of the merging (49,000 core-seconds) would have to wait for the list to be chosen. Leaving the sort until last, done as 1,832 slices of 2,048 versions, needs 1,200 core-seconds per candidate block. Validators, too, would sort 2 TB in every epoch.

### The first release can show shared custody

The default expiry $x$ moves forward once every 64 blocks. By default a single owner signs a deadline of $x+64$, and a first release must leave room for one renewal. So if the default moves between Build and the choice of the anchor and expiry, the approval is dead and the wallet builds again. If that interval is $d$ blocks, a single owner's first release therefore never chooses its expiry in the first $d$ blocks after the default has moved.

For a shared account or a joint session the signed deadline is $x+1{,}152$, and there is no gap of this kind. The first releases of such an account or session land in those $d$ blocks with probability $d/64$, and any relay that knows $d$ can flag every release that lands there. This bit is added in Section BP.8 to the leak L2 of the privacy theorem.

One alternative is to give single owners a deadline of $x+128$, which the cap on releases in Section A.9.3 allows. Their approvals would then stay live for 64 blocks longer.

### The release windows are tight

Since the defaults have a period of 64 blocks, the timing rules can be tested at every tip by [a script](../../code/systems/hash-node-design/windows.py), allowing from 0 to 7 blocks for proving. A first release picks its expiry $x$ when the tip is somewhere between $x-G+11$ and $x-G+74$. For every $G$ from 112 to 144 with $8\mid G$, rule K3 and the relays' requirement of 24 blocks of remaining life are satisfied by every first release, fee increase and renewal, and no fee increase lifts by more than 56 blocks. There is no slack beyond that range. When $G=112$, one out of every 512 first releases already leaves no time to raise the fee; down at 104, a first release can be rejected, and up at 152, most renewals are.

Section A.9.4 proves, within one branch, for hosts that read whole bodies and under its other hypotheses, that a retry with no waiver excludes the nonempty entries that it names: a tied one on every chain, and any other on chains that hold its block $h$. What rule Y3 adds after a reorganization rests on clause (iii) of Theorem V, which is assumed. A security game for cancels, and for rule Y4, which covers the attempts that are not named, is open.

### Gifts can fill a host's disk

A host keeps a sieve and a growing list of exclusion paths for each live note, and anyone can send it notes. Ten thousand gifts take [1 GB per year in paths, and 1.3 GB in sieves](../../code/systems/hash-node-design/loads.out) at $\mathsf{sw}=11$. Each gift costs a payer $`5\,b_{\min}`$. It costs a miner about $`b_{\min}`$, since the miner collects its own fee.

A host that runs out of room stops making default Builds (Section A.8). That also stops it from merging its own notes, which is the one way to free room without giving any up. The user can instead narrow the live notes to a band. But the band is host state, so a loss of state forgets it, and the payer can fill the band again. Lemma K(a) says that a host's history does not affect which notes it can spend, but it assumes room for all the paths, and does not cover bands.

So the design falls short of three goals that we added to Tachyon's: that [nobody else can block a note's spending](../../goals.md#z14), that [a note that decrypts is spendable](../../goals.md#z15), and that [building a transaction needs no memory](../../goals.md#z26). One idea is to let a full host still merge its own notes when the user asks.

### Overlapping aggregates can cost more than they save

A miner's *planner* decides which aggregates to build on. A wide step verifies 8 aggregates or 64 versions (Section BA.2). An aggregate saves work, then, only if it brings in more than 8 versions not yet covered by the plan. The rest of its positions are not costless either. They add depth to the merged tree, and Canon's slots extend to a fixed depth and no deeper. If a planner tallied wanted versions without regard to whether they were new, it could be fed many overlapping aggregates and would end up verifying all of them. The rule of Section A.10 guards against this by demanding that an aggregate add at least 64 wanted versions, making up half of its positions, unless it adds a version whose own proof the planner lacks.

A second duty of the planner is to retain the longest list it has seen of every aggregate. If it did not, a copy whose tail has been cut off could arrive first and hide the full list, and the plan would fail. A bound on the cost of planning is open.

## Appendix E. Design choices

Every payment incurs the same two costs: the wallet produces a proof in shape R, and an aggregator verifies that proof inside a merge. The kernels that set the speed of both are the topic of Section E.1. Section E.2 considers why the wallet's proof includes a child, which makes up three quarters of its circuit. Section E.3 walks through the less obvious rules of Appendix A and, for each, explains what breaks if it is left out.

### E.1 The tuned kernels

Encoding the witness and hashing the codeword's leaves account for half of a wallet proof's running time. [The tuned kernel](../../code/shared/cell-prototype/prover/src/tuned) operates on chunks of $2^{12}$ points. It loads a chunk from the message with one radix-8 pass, letting the low layers of the transform and the hashing both run in cache. It stores words as byte planes over a tower basis, a layout in which GFNI multiplies 64 words in parallel. [Diamond and Posen](https://eprint.iacr.org/2023/1784) already use GFNI to speed up arithmetic in towers of binary fields. The kernel obtains each leaf's mask $Ts$ from three levels of Karatsuba multiplication, with 27 products instead of 64. For shape $\mathrm{C_S}$, committing to 352,000 leaves [then runs in](../../code/systems/hash-node-design/prototype/kernels.out) 92 ms, compared with 133 under the baseline routines.

In the same shape, the constraint sumchecks finish in 32 ms rather than 83, and the full proof in 174 rather than 291. Part of the gain comes from keeping freed memory for the next buffer. Without GFNI and wide carry-less multiplication, that is the only gain: the commitment is no faster, the sumchecks run in 56 ms, and the proof in 336 rather than 389. For a given proof seed, the kernels leave every byte of a proof unchanged.

Accumulators benefit from sharing. Circuits verifying the same kind of child start with identical rows, so their matrices are stored only once, by the set of circuits that have each part. The time to decide a version's accumulator falls from 4.7 ms to 1.4. On accumulators, a wide step spends 3.7 ms per child, down from 6.2, or 1.9 if it held on to the tables from checking the child. The whole step takes 12 ms per child, or 10 with those tables, and keeping them adds 0.6 ms to the check.

What remains is a trade between time and bytes. A code of higher rate has fewer leaves to hash, but the verifier must open more of them. The table shows a test circuit that fills each of four hiding shapes.

| Shape | Room, in hash calls | Proof without accumulator, kB | Verifier's hash calls | Least time, ms | Median time, ms |
| --- | --- | --- | --- | --- | --- |
| $\mathrm{C_S}$, the default | 2,367 | 70.1 | 1,600 | 167 | 174 |
| $\mathrm{RF_S}$ | 2,367 | 76.4 | 1,726 | 116 | 125 |
| Tuned for speed | 2,175 | 84.0 | 1,871 | 81 | 86 |
| Near the cell design's | 927 | 60.2 | 1,402 | 74 | 78 |

The third shape proves more than twice as many calls as the fourth, in roughly the same time, but with larger proofs. Between $\mathrm{C_S}$ and $\mathrm{RF_S}$, each additional hash call in the verifier shaves about 0.4 ms off the wallet's time and adds 6 µs to an aggregator's.

However, a wallet proof is sometimes itself a child, as happens when its fee is raised. A self-verifying shape must fit its verifier plus 132 additional calls, on top of roughly 600 for the application. Consequently it grows as its rate rises, and the saving falls to about 0.3 ms per call. For such shapes with the recursive step, see Appendix B. Since shape $\mathrm{RF_S}$ does not verify itself, a change of fee with that shape requires an extra proof.

### E.2 Why a release holds a child

The child's main job is to hide a note's age while dropped versions still heal. Healing means that a note shows unrelated values at distant times. An earlier spend could have come at any of those times, so the wallet must rule out a different value for each. If the wallet proof does those reads itself, and all wallet proofs have one shape, then every payment pays for the oldest note that anyone might spend.

The *lookup model* of [our study of stateless sync](../sets/memoryless-sync-barriers.md) (Part I, Section 2) gives this a precise form. In that model a note's values are independent, uniform outputs of a PRF at *points*. The evidence that a note is unspent is a set of points whose values were looked up and found absent. A version *shows* each point whose value can be derived from what the wallet releases, whether to aggregators or to the chain. When it is mined, consensus *files* some of the points that it shows and no others. The sets that are shown, filed or accepted as evidence depend only on heights. The symbols $h$ and $T$ denote lengths of time in this section, counted in whole steps between possible anchors. Versions *heal within $h$* if no two versions of a note anchored at least $h$ apart show a common point. We rely on just one of the model's three hypotheses, soundness: a second spend must look up or show some point that the first spend filed. Lookups made inside a release are counted as evidence. By a *checkpoint* we mean anything that substitutes for earlier lookups, be it recorded on the chain, signed, or proved.

**Proposition FR (reads in a release without checkpoints).** In the lookup model with soundness alone, suppose that versions heal within $h$, that releases have one shape for all ages up to $T$, and that there is no checkpoint, so that the released relation itself looks up all the evidence. Then the shape holds at least $T/h-1$ lookups for each input that may have age $T$. If one cell can hold three such inputs, it holds at least $3(T/h-1)$.

*Proof.* By Theorem R in Part III of [that study](../sets/memoryless-sync-barriers.md), which uses only the model's soundness, the evidence for a note of age $T$ has at least $T/h-1$ points. With no checkpoint, they are all looked up in the release, and different notes have different points. Since there is one shape, every release pays for them. ∎

In this model, a release of one shape that heals and stays short at every age therefore requires some form of checkpoint. That checkpoint need not be a child; the child is merely the cheapest one we found that involves no trusted party, no registration and no leak. Moreover, the requirement comes only from our demand for quick healing. Other designs in this collection allow a retry to show a nullifier twice (allowance AL1 in Part V of the same study).

Proposition FR counts points, and such a count measures a cost only because the values are independent in all their bits. If instead all of a note's nullifiers started with the same secret $b$ bits, and validators maintained an epoch chain per prefix, no value would repeat, yet a read would skip about $b$ levels of the tree. The shared prefix, however, would link the note's versions, the very thing healing is meant to prevent.

#### When the child pays for itself

Converting points into hash calls relies on the read we designed, so the result is a price, not a lower bound. A read costs 34 / 42 calls, or 33.5 / 41.5 on average if consecutive epochs share a block of their masks, which is the price that we take here. The child needs 1,751 calls in the default shape and 1,521 in the cheapest shape that [our search](../../code/systems/hash-node-design/shapes/search.out) turned up. Split across three inputs, this equals [the price](../../code/systems/hash-node-design/child_price.py) of 15–17 / 12–14 reads per input.

At one read per epoch, the child is therefore cheaper once notes may be older than 54–62 / 43–50 days. At the same price per read, even a scheme that met the lower bound with healing in two epochs would lose to the child beyond 115–131 / 94–107 days.

These figures compare only the hash calls of the release, which every payment pays. With a child, the holder of an old note still makes the reads, in sync and in two proofs before the approval. The release also carries an accumulator. Deciding it takes 1.4 of the 2.3 ms of Check, and folding it is part of the 1.9 to 3.7 ms per child that a wide step spends on accumulators (Section E.1).

#### Ways to do without it

A wallet proof with no child has about 620 hash calls. We compute that it would take 55.5 kB, against 71.2, with a verifier of 1,303 calls, against 1,619, and no accumulator. Each way to reach it gives something up.

**Give up healing, or heal slowly.** A static nullifier that is checked in the clear gives [the cell design](cell-design.md). One identifier for each long era gives [routed nullifiers](../sets/routed-nullifiers.md) and [the registry design](registry-specification.md). To cover 30 years at the child's price, even a scheme that met the bound of Proposition FR would heal only after 1.6 to 2.3 years.

Alternatively, a static nullifier could be excluded privately; we sketch only the construction, without a price or a proof of privacy. The wallet reads all of the published values, locates its own exclusion paths, and proves within the release that its nullifier does not appear in the closed history. As the value is unchanged from epoch to epoch, a single read could cover many epochs if some tree spans them. Validators could then drop old nullifiers without any party keeping an index of them, and any observer could check the chain for double spends by sorting, as in Corollary 1 of [static nullifiers with exclusion proved by anyone](../sets/static-nullifier-exclusion.md). Validators must still keep every value that no closed tree yet covers, a window that floods can widen. The read count still increases with the chain's age, and constructing the spanning trees is an unsolved problem.

**Let age show.** Proofs could come in a few classes by age, or notes could have to be refreshed before a maximum age. A refresh needs an online wallet and a fee, so dormant wallets would fall into a visible class. This misses the goals that [a note's age stays hidden](../../goals.md#r17) and that [anchors last](../../goals.md#z17).

**Hand the reads to the aggregator.** The nullifiers are derived from a GGM tree, where one key opens an entire range of epochs. The release reveals the keys for every epoch since genesis, and the aggregator proves absence openly. With our cost per read, this amounts to roughly 10,300 calls per payment per year of chain age, which exceeds the cost of verifying a whole wallet proof, child and all, once the chain is two months old. In addition, the aggregator has to store 0.4 TB of history per year and is able to link attempts indefinitely, while relays would be unable to check a single version on its own. The nullifier would also need another form, since opening ours shows $\lambda$, which names the spent note.

**Record facts on the chain.** In the approach of [ledger-registered claims](../recursion/ledger-registered-claims.md), a wallet could get its cache verified and recorded once, then import it through a Merkle path. For a registration to leak nothing, it may depend only on the epoch range a session reads; hence each host registers on a fixed schedule, paying or not. Registrations have to be merged in the same way as payments. A wallet waits at least 11 blocks after registering (rule K2), and gains nothing for thresholds or either order. They go unpaid, since a fee requires the device, and a registration that paid a fee would be a second transaction type, contrary to [the goal of one anonymity set](../../goals.md#z27). The registered-claims theorem additionally requires that the entries be stored and checked outside the circuit. In our setting, a path found at rank 168 would sit beneath a block proof of rank 255, which our extractor has already gone past (compare [sorting inside a merge](#sorting-inside-a-merge)).

**Send the checkpoint alongside the proof.** Each payment would include a second, zero-knowledge proof of salted NOTE facts, produced prior to the approval. The post-approval work would then involve no child, but together the two proofs occupy 127 kB and cost 2,922 calls to verify, roughly 1.8 times our figures. Alternatively, a set of key holders could sign a verdict that the note is unspent, which requires one signature check plus trust in those holders.

#### The child's other jobs

Checking a signature costs 330 calls, so the child costs as much as 4.6 to 5.3 such checks. At the same price, a proof without a child could hide thresholds up to 5 or 6. A lone prover, too, can hide the order of its own work with no child. We found nothing cheaper than the child for larger thresholds, for either order across separate provers, or for co-payers who keep their shares hidden from one another.

### E.3 Why the checks are needed

Each part of this section takes a rule of Appendix A and shows what goes wrong without it. Several turn on a *claw*, a pair of inputs with the same output under two different keys. Apart from the signature, all that the theorems of Sections B.2 and B.3 assume of keyed BLAKE3 is that the event Col of Section B.1 does not occur. It covers collisions under one key, so the circuits avoid relying on the absence of claws.

#### One key for tachygrams

A note commitment, a pad and a nullifier may each occupy the same position, and which kind sits there is hidden. With three keys, Theorems S and A would then assume that no claws exist. Under Lemma C of [the standard mode](cell-standard-blake3-mode.md), the three would also each get a distinct distribution, and statistical hiding would no longer extend to whether an action is a spend or an output. Instead, the outer commitment and all the inner values share one key, $`K_{\mathsf{cm}}`$, and the inner values differ in length or in their final word. Sharing the key adds no hash call. In the same way, the first word inside $\mathsf{cm}$ records whether it is an output, the change or a mint. This separates the three sources of its $\psi$ with no appeal to claws.

#### The fee key

Since the change commitment $`\mathsf{cm}_F`$ varies with the fee and its owner must be able to recompute it, its mask is derived by the circuit. That mask cannot be keyed with $\mathsf{rcm}'$, which belongs to the message under the mask: a PRF guarantees nothing about a key that is also hashed in the clear. We give the mask a distinct key $\mathsf{kF}$ instead, so the mask is $`\mathsf{XOF}_{\mathsf{kF}}(a_F,[\mathsf{fee},x],4)`$. $\mathsf{kF}$ is bound nowhere but in $\mathsf{fo}$, the identifier of the fee slot, and that identifier lies inside a descriptor with a separate mask. After the descriptor is hidden, nothing but the XOF touches $\mathsf{kF}$ (Section B.6).

#### The lift test

The anchor plays no part in a bundle fact, so copying one from a child with no lift test looks attractive. An opaque copy of this kind would let anyone create value. Make up an anchor whose tree contains a large note, and prove a spend against it. Import the spend's fact where the bundle fact belongs, and export it under a genuine anchor. Then import it once more, now as a spend.

So an opaque import that passed $\mathsf{at}(\cdot,\mathsf{anc}')$ leaves only under $\mathsf{at}(\cdot,\mathsf{anc})$ and with the lift test, wherever it is taken: for actions, $f$ and earlier cells, and in Pick and Canon. A step may skip the test only if it recomputes the fact under a kind other than $d$. Pay does so for $b$, whose first word then has kind 4, and for this reason a source that gives only $b'$ is not lifted. A path passes at most one $\mathsf{at}$ node, and $\mathsf{anc}$ is opened under $`\mathsf{KH}_{\mathsf{ep}}`$ wherever a spend or a path in $W$ is used.

#### Constant depths

A gap leaf and an inner node of an epoch tree both hash 64 bytes. If they shared a key and the prover could choose the depth of a path, an inner node $(l,r)$ would pass as a gap, and a note could be spent twice. With the two keys of rule K5, only the absence of claws would prevent that. So the depths of $s_j$ and $r_j$ are constants of the circuit. Where a path in $r_j$ shares its hash calls with an import of variable depth, a spend of a new note climbs every step.

The edges of the tree need the same care (Lemma G). Padding leaves are $(0,0)$, the last leaf is $(\mathsf{max},\mathsf{aux})$, the comparison $`\mathsf{lo}<\mathsf{nf}<\mathsf{hi}`$ is strict on all 256 bits, and rule K1 refuses 0 and $\mathsf{max}$ as tachygrams. Rule K0 caps each block's values so that $`\mathsf{Base}_j`$ fits, since $2^{16}$ per block would overflow depth 28. And the birth epoch is never skipped: a NOTE fact always has $\mathsf{te}>e_0$, and Init proves both inclusion and exclusion at $e_0$.

#### Ranges and small tests

A fact's first word packs its kind with other fields, such as the expiry $x$ in an action fact. A field that wrapped around could rewrite the kind. So every packed field is range-checked, both where the word is made and where it is read.

Sums are taken modulo $2^{64}$, so testing that a co-payer's share lies in $[0,2^{64})$ tests nothing. The floor tests the sign bit instead, that the value is below $2^{63}$, with $`\mathsf{flo}<2^{52}`$. An opened position must have $\mathsf{au}\ne Z$, since $Z$ marks an unused place in a list of accounts, for which nobody signs. And the verifier of an ADDR attestation checks $f'$ with the rest of the root (Section A.9.6).

#### The matrix of pads

If the co-payers' tags were collected in a tree, each party would need a fifth message. Thanks to the fixed $16\times16$ matrix, Gate is a local test. The pads cancel because of the matrix's symmetry, its zero diagonal and the all-$`Z`$ rows of absent parties (Lemma Pad).

#### One id and one rank

An object's id and rank are public, and would show its history. So every type of object that travels has one id and rank for its public part, which the receiver tests by equality (the rank table of Section A.1).

#### The birth epoch

A sieve must know its target before the values stream by. But a wallet learns $\mathsf{cm}$ and $`\mathsf{nf}_{e_0}`$ only when the note arrives. By then part of $`\mathsf{Base}_{e_0}`$ has passed, and perhaps up to $G$ blocks of the next epoch's values. So mode W buffers one epoch of values, 3.9 GB / 2 TB at the loads of the two parameter sets, or reads it a second time. Suffix trees cut the buffer to about $2/2^{\mathsf{sx}}$ of an epoch, plus 128 blocks (Section A.8).

#### Masks bound to messages

The mask $s_a$ of the descriptor, and the pad's $\mathsf{rnd}$ and $`s_{\mathsf{pad}}`$, are hashes of the secret $\theta$ with their message, computed outside the circuit (Section A.2). No circuit links the pad to $\theta$, while a wallet recognizes payments it sent by recomputing the pad. For this reason, the device recomputes $\psi$ from $\theta$ for pay and own positions. If it did not, a host could strip the Sent record.

#### Sorting inside a merge

One could sort in a separate proof, which shows that each value of a sorted list lies under the merged tree $u$ of Section A.5.5. That is sound given witnesses, but it defeats our extractor, which works down the ranks and opens only the proofs on the way to the facts that it needs. It learns the path into $u$ only when it opens the sorting proof, and by then it has passed any objects of higher rank under $u$. The sorting proofs would need their own ids and child slot, and ranks above every other child of the step that takes them, so they could serve only block proofs. We fuse the sort into a merge instead, and relayed aggregates stop at its capacity of 2,048.

#### An upgrade that changes the life of a version

Rule K8 allows an upgrade to change $G$, and some epoch is open at every height. Values of epoch $j$ show up no sooner than height $\mathsf{cl}(j-1)-G+2$. One would therefore naturally assign the block at height $t$ the slot $t-\mathsf{cl}(j-1)+G-2$ in $r_j$. Rule K5 opts instead for the slot $t-\mathsf{cl}(j-1)+190$, and rule K0 divides the tree's capacity by $E+191$, keeping $G$ out of both. With the divisor $E+G-1$, lowering $G$ would raise the cap in mid-epoch, and an epoch could then hold more values than $s_j$ has room for, which halts the chain. With the $G$-dependent slot, lowering $G$ to $G'$ would shift the slots back by $G-G'$, with two harmful effects.

1. Some slots are used twice, so blocks go missing from $r_j$ and their notes lose the paths they need to be spent. A validator that indexes an epoch's values by slot also loses recorded nullifiers from $s_j$, and a second spend is then accepted two epochs later, as [a test](../../code/systems/hash-node-design/prototype/ledger/tests/spends.rs) shows.
2. On a chain with suffix trees, the sub-period (the top $\mathsf{sx}$ bits of the slot) can run backward. A note can be spent 11 blocks after it is recorded. Once $G-G'>11$, its $`\mathsf{nf}_{e_0}`$ can therefore lie before the suffix that starts at $\mathsf{cm}$, in violation of the suffix clause of Theorem D.

The sub-period must also be read from the height at which a value was recorded, and not from its expiry. Otherwise Theorem D fails even for a fixed $G$: a note created with the expiry $x=t+127$ can be spent with the earlier expiry $x-64$, which may put its nullifier before its suffix.

#### An upgrade that deepens the trees

Rule K8 recomputes the epoch chain and the open trees $r_j$ from the full lists, and resets $W$. Padding the old roots would be cheaper, but it is easy to get wrong. Init finds $\mathsf{aux}$ by the all-ones path of $s_j$, and reads the number $u$ of the suffix tree from the top $\mathsf{sx}$ bits of the path in $r_j$. So the two trees need padding on opposite sides.

1. If $s_j$ becomes a left child, its all-ones leaf is no longer $(\mathsf{max},\mathsf{aux})$. Then no note born before the upgrade can pass Init, after a restore or under the new circuits.
2. If $r_j$ becomes a right child of the new root, on a chain with suffix trees (so $\mathsf{sx}\ge3$), then the top bit of $u$ is 1 for every such note. That suffix tree starts at slot 4,096 or later, while the slots end at 4,286 of 8,192, so it lists at most the epoch's last 191 blocks. After two such levels it starts at slot 6,144 or later and is empty. Exclusion at $e_0$ then covers at most those blocks, and a note that was spent before them in its birth epoch can be spent again.
3. Padding $r_j$ or a suffix root changes $\mathsf{aux}$. So $s_j$ must be rebuilt from the $\mathsf{dg}$ siblings of its all-ones path, which validators do not keep.
4. Without the reset, rule K2 and $W$ would admit earlier anchors under circuits with another depth or key. That is safe only in the absence of claws, between $`K_{\mathsf{gl}}`$ and $`K_{\mathsf{gn}}`$ and between $`K_{\mathsf{cm}}`$ and $`K_{\mathsf{nt}}`$.

If validators did keep each $r_j$, the suffix roots and those siblings, they could deepen the trees without the lists. They would make $r_j$ the leftmost subtree, with $Z$ elsewhere, so that $u$ cannot rise. They would make $s_j$ and the suffix roots rightmost subtrees, with $(0,0)$ leaves elsewhere. Then they would recompute $\mathsf{aux}$, $s_j$ and $T_j$ from epoch 0. Any other change to the trees needs the lists.
