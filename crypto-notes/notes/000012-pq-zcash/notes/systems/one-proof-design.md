# The one-proof design: a 61 kB block proof that hides how it was assembled

In [Tachyon](../../01-tachyon.md), proofs of payments are merged until one short proof stands for many. Hash-based proofs can be merged too, but whoever merges one must prove every hash call that its verifier makes. How cheap can that become if the wallet's proof is designed for it?

Here a wallet makes one non-recursive proof of 61 kB for a two-action payment, in about 0.06 s. Aggregators turn these into a single block proof, also of 61 kB, at 3 ms of core time per payment in a block of 4,096. The same block proof has slots for 16.8 million payments, live or dropped. It is masked. We prove that with true randomness, and under Theorem B14's conditions on the prover and its program, its bytes do not show how the payments were grouped or which were dropped on the way, for any hash under which the provers below it rarely abort. The price is that a payment can be proved only after its last signature, and that a shared account can require at most four signers.

We also ask how much can be proved about such a tree of proofs. Under hypotheses on our protocols, the argument that no value is created splits into two halves. Theorem A says that inflation leaves a trace, such as a collision or a lucky challenge, in any sufficiently complete list of the hash calls. Theorem B says that against ideal ciphers such a trace takes about $2^{128}$ classical calls or $2^{65}$ quantum queries, however deep the tree. The halves fit together in an ideal world of our own making, which runs a near copy of our prototype. For the prototype itself, on real hashes, putting them together is a heuristic.

The design stops well short of [Tachyon's scale](../../goals.md#r32), which we take as 50,000 such payments per second. We estimate that it carries a few hundred. What holds it there is what wallets must read and validators must store, rather than proving.

## The design

An *action* spends one note and creates another, and a *cell* is two actions: enough for two inputs, a payee and change. A transaction is made of identical cells, as in [the cell design](cell-design.md). [The sealed-cell design](sealed-cell-design.md) splits a cell's proof into one for value and one for spend authority. Here we keep its value rules and return to one proof per cell.

That proof includes four signature checks. They always run, so one signer, a quorum of four and a dummy input all give proofs of the same size. The signatures come from a *device*, which holds the seed and takes the user's approval, and are our hash-based [preimage-proof signatures](../signing/one-call-device-signatures.md). Because they are part of the witness, one prover sees both notes and signatures, and we give up [signing and proving in either order](../../goals.md#r6).

Three ideas account for the costs. Appendix B has their details.

**A wallet proof shaped for its aggregator.** A cell's circuit comes to 1,527 BLAKE3 calls, most of them in the signature checks. We prove it with a single level of Ligero, the Reed–Solomon argument of [Ames, Hazay, Ishai and Venkitasubramaniam](https://eprint.iacr.org/2022/1608), and commit to only a quarter of the carries in BLAKE3's additions. The proof's own Merkle tree and challenges use SHAKE128, and verifying it takes 576 Keccak calls. Those are cheap to prove in bulk, because a prover can commit to their inputs and follow the rounds by sumcheck. A *batch*, which proves that each of 128 or 1,024 wallet proofs verifies, takes 2.1 ms per proof at the larger size.

**One protocol for every higher level.** Each proof above a batch, such as a *merge* of several batches, is a *recursive step*: it verifies proofs of lower *rank*. Its verifier is written once, as constraints: a parent proves them, and a validator evaluates the same constraints directly. That verifier needs values of the large tables that describe the circuit. Each step passes these up as claims, and only the validator evaluates the tables, once. A proof's shape and program are its *format*, and the list of all formats is the *registry*.

**Hidden cuts.** The statement of a wallet proof is a 32-byte *item*, which a validator can compute from the transaction. Suppose that a batch proves items $a$, $b$ and $c$, and that $b$ then loses to a conflicting spend. The batch is still true, since it is the validator who checks that *nullifiers*, the values that mark notes as spent, are new. We only have to show that the block's list, $a$ and $c$, is part of what was proved.

So the *block prover*, who makes the block proof, gives each item a hidden bit, *live* or *dead*, and commits to the items and bits. A challenge $\gamma$ is hashed from that commitment and the block's list. The proof outputs the product of $\gamma+x$ over the live items $x$, and the validator compares this *fingerprint* with $(\gamma+a)(\gamma+c)$. Different multisets give different polynomials in $\gamma$, so they almost never agree. The item $b$ has been *cut* without redoing the batch, and the validator never sees it. This last stage, the *close*, always ends in one masked format, whatever tree lies below.

![The pipeline. A wallet proves a cell, a batch verifies up to 1,024 wallet proofs, optional merges verify batches, and the close produces one block proof. Validators check it against the block, and one merged proof, a cover, later replaces many block proofs.](figures/one-proof-design-1.svg)

*The pipeline in our prototype. Only batches of 1,024 can be merged. The largest merges and closes are timed on copies of the same inputs, and the capacity and on-chain bytes are computed.*

### What it costs

The figures are for our prototype (Appendix H), and a payment is one cell. Times are medians on one core of a server processor with AVX-512 and GFNI. The other two columns are from G.1 of the sealed-cell design's page.

| | One-proof | [Sealed-cell](sealed-cell-design.md) | [Cell](cell-design.md) |
| --- | --- | --- | --- |
| Proving one cell | 0.06 s | 0.21 s | 0.07 s |
| Upload for one cell | 61 kB | 114 kB | 59 kB |
| Aggregation per payment, in a block of 512 | 7.0 ms | 24 ms | 10.5 ms |
| Making the block proof for one payment | 2.5 s | 0.7 s | 0.16 s |
| Block proof | 61 kB | 60 kB | 60 kB, not hiding |

Against the sealed-cell design, we roughly halve the one-cell upload, and take about a third of the time to prove a cell and to aggregate 512 payments. Each further cell costs 61 kB here and 43 kB there. The cell design aggregates more slowly than we do at that size, and faster in small blocks. Without AVX-512 our wallet's prover [takes](../../code/systems/one-proof-design/variants.out) 0.16–0.28 s, while the aggregator's code needs it.

![Aggregation time per payment against block size, on logarithmic axes. The prototype falls from 35 ms at 75 payments to 7.0 ms at 512 and 2.8 ms at 4,096, while the sealed-cell design falls from 30 ms at 128 to 23 ms at 1,536.](figures/one-proof-design-2.svg)

*For the prototype, the lower point of each pair checks every wallet proof once, among others. The upper point adds a second check of each proof alone, as on arrival at a node. The last point is the large block of Appendix H. [A script](../../code/systems/one-proof-design/figure.py) draws the figure from the saved outputs.*

The close takes 2.1 s or more however few payments it covers, so the design suits large blocks. At one payment per second aggregation takes 35 ms per payment. At 4,096 payments all of it costs about a third as much per payment as the cell design's first level alone.

[The prototype](../../code/systems/one-proof-design/README.md) has the formats of *the rules*, the ledger specification of Appendix D. It orders the words in some hash inputs differently, which matters only for privacy, and Appendix H lists its other departures.

## What can be proved about supply

*Supply integrity* means that no value is created. To prove it, we would like to extract a witness for every payment under a block proof.

For one hash-based proof there is a standard way. Model the hash as an oracle and write down the prover's calls. Start at the Merkle root, look up the call that produced it, then the calls that produced its inputs, and so on down to the committed witness.

The witness of a block proof contains further proofs, and to extract from those we need their hash calls too. But those calls are *gates*: they are proved inside a circuit, by running the real hash's code. Nothing says that anyone made them to the oracle, and an oracle has no code to run. This is the usual [difficulty with recursion](../../07-recursion.md). Our approach is to isolate it in a single condition, and to prove everything on either side.

### Two halves

Take any finite *table* of hash calls, from wherever it may come, and run the extractor on it. The table is *closed* if it holds every gate of every witness that the extractor finds. It is *bad* if it holds a collision, a hit on a fixed target, or a lucky Fiat–Shamir challenge, one that lets a false claim survive a round. Appendix A makes these exact and proves two theorems about the prototype's formats.

**Theorem A** is deterministic, and holds for any functions in place of the hashes. If a table that contains the validator's calls is closed and not bad, then extraction reaches every payment and no value is created. So if value is created, every such closed table is bad.

**Theorem B** is about probability. Replace the ciphers inside the hashes by ideal ones, which the attacker may use in both directions, and call the table of everyone's calls the *record* of the run. The theorem bounds the probability that the record is bad. Badness is one event for all formats at once, so neither the depth of the tree nor the number of malicious proofs adds a factor.

It covers quantum attackers, with two budgets: classical *calls*, and *queries* in superposition. The distinction matters because we estimate that honest provers and miners make up to $2^{96}$ calls in fifty years. Counted as queries, those alone would make the bound vacuous. We [compute](../../code/systems/one-proof-design/walk_bound.py) these budgets:

| The bound reaches | with calls alone | with queries, beside $2^{104}$ calls |
| --- | --- | --- |
| 1 | $2^{128.1}$ | $2^{64.9}$ |
| $2^{-20}$ | $2^{111.9}$ | $2^{54.8}$ |

On this page, *bits* are the logarithm of the budget at which a bound reaches 1 in an ideal model, written classical / quantum. So the first line is 128.1 / 64.9 bits. The bound charges for honest calls too, and with $2^{96}$ of them it is never below $2^{-36}$.

The theorems rest on three kinds of hypothesis.

- **Round errors.** Each challenge is lucky with probability at most $2^{-132}$. Appendix B gets this from our own coding lemmas, and Lean proves it for these protocols as it writes them out, given checks on their programs and shapes and a hypothesis on the wallet proof's glue. That its verifiers are the prototype's is not checked. The kernel evaluates the check on the wallet proof's shape, and for the other formats we trust a compiled run of the checking program, which every format passes but the cover, whose round errors rest on Appendix B alone, in part as a sketch. The lemma that matters most is Theorem B2 there, a seeded form of [the polynomial-multiplier test](../short-proofs/reed-solomon-polynomial-multipliers.md) that [the seeded pin](../short-proofs/seeded-polynomial-pin.md) treats in full. Without it we could guarantee at most 81 bits for the same wallet proof, and honest mining would use those up.
- **Wiring and layout.** Each format verifies its children correctly, children have lower rank than their parent, and hash calls follow a fixed layout, which we test on honest proofs and do not prove. The registry is fixed in advance, the calls that set it up are not themselves bad, and nodes skip the test proofs that the rules have them verify at start-up.
- **The ledger.** A finite tree of valid witnesses, over one table with no collision and no hit on a fixed target, implies a sound ledger, if the registry is well typed and validators check the ranges of amounts and the rules on nullifiers directly. Appendix D proves this.

### Where the halves meet

If the record were closed, we would be done. But the prototype's gates hold values of the real ciphers, and an ideal record holds other values.

![Theorems A and B, with two ways to compose them: by proof in an ideal world with a judge, and by a heuristic on real hashes.](figures/one-proof-design-3.svg)

We can close the record by adding a *judge*, an ideal party that sees a whole witness. The hash circuits still run the real code, but the other constraints read each gate's output plus an offset, which shifts it to the ideal cipher's value. The judge checks the shifted outputs against the ideal ciphers, and tags the proof if they are right.

The prototype has a near copy in this world, its *sibling*, with the same hash circuits, proof shapes and signer, and one more oracle call per proof to check the tag. Theorem D gives the sibling's supply integrity the figures of Theorem B, assuming that the sibling too is wired correctly. It says nothing about the hash, since the offsets make it hold for any code in the hash circuits. Nor does it test the rounds whose work the judge does: that of Theorem B2, and those that open the commitment of a batch or of a recursive step other than the block proof. It is a test of the remaining rounds and of the wiring.

Could a better ideal model hold the prototype itself? Proposition C1 of Appendix C rules out a natural class. No model has a record of calls that catches every accepted gate, a check of gates that uses no oracle, and a public prover that calls only the hash. [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) prove a related barrier for random oracles, and [Hall-Andersen and Nielsen](https://eprint.iacr.org/2022/542) one for zero-knowledge incremental proofs. Models outside our definitions remain open. Recursion can be proved sound over richer oracles, which verifiers query, such as the low-degree one of [Chen, Chiesa and Spooner](https://eprint.iacr.org/2022/383) and the arithmetized one of [Chen et al.](https://eprint.iacr.org/2023/587).

So for the prototype we use *the heuristic*. We assume that an attack on the real hashes and this fixed registry leaves some closed table, and that this table is bad no more often than Theorem B says of the record. This is more than the random-oracle heuristic assumes. Indeed, on a run that creates value every such table is bad, by Theorem A, so there the heuristic amounts to its own conclusion. What the theorems add is a check of the structure. Under their hypotheses, no attack on the sibling beats the bound. That tests the layout, the wiring, the depth of the tree and every round whose work the judge does not do.

One can instead apply the random-oracle heuristic to each level in turn (Appendix C). Leaving aside the fingerprint and the covers described below, that takes eight heuristic steps, whose ideal-model errors sum to 126.0 classical bits. Counted the same way, the sealed-cell design takes nineteen, for 125.4. If that design gives up merging for [a block proof of one layer](seal-oracle-steps.md), it needs only two steps, for 127.2 bits under that page's assumptions. Whether our single step assumes less than such a sequence is open.

### Theft

*Spend authority* means that there is no theft: no shielded spend that its owners did not approve. In the judge world we bound theft too, for honestly enrolled devices with honest screens and no faults. This takes three conditions on how a device derives its keys and randomness, and two more assumptions, all stated in Appendix A. One assumption extends our sketched treatment of the devices' secret calls to all the ciphers, and the other says that the signer's code follows its specification.

It also takes one-wayness of the BLAKE3 call that turns a signing key into a public key. With $2^{30}$ keys our reduction loses about 32 bits, so to end near 128 it must ask for more than BLAKE3's stated level of 128 bits. It is enough that time $t$, with memory to match, inverts that call, for one key, with probability at most $t/2^{164}$, where generic search achieves only about $t/2^{256}$. Under that hypothesis, and for up to $2^{94}$ signatures in all, we [get](../../code/systems/one-proof-design/forgery.py) 127.9 classical bits, with a bound that is never below $2^{-23}$. At that load, $t/2^{128}$ for one key would leave the bound vacuous. The 127.9 prices a lookup in memory at about one call, and at 128 calls it becomes 126.6. No quantum figure follows from one-wayness of this kind; a further idealization, sketched in Appendix A, gives 64.9 bits.

## Privacy

Wallet proofs and block proofs hide which of a statement's valid witnesses was used. With true randomness this assumes nothing of the attacker, and of the hash only that provers rarely abort: after $N$ attempts at a block proof, two ways to assemble the same lists differ by at most $2^{-180}\sqrt{N}$, plus $2N$ times the probability that a lower prover aborts in one attempt (Theorem B14). Both provers must test each challenge before sending the words whose hiding depends on it (Theorems B6 and B13). The block prover's tests fail with probability below $2^{-87}$, and its program must meet three conditions on where the masks lie, which we test on the prototype's. The timed provers use seeded randomness, so their hiding also rests on a PRF under many keys, and Appendix B gives the larger bounds that result. Batches and merges show their lists of items.

For the ledger as a whole, Appendix E sketches a simulation theorem against attackers who make quantum queries and reveal secrets adaptively. It is about near copies of our formats, with deadlines for provers and further conditions on the hash layout, which the prototype's does not meet. To yield a list of what this design leaks, it needs a conjecture, which handles keys that straddle two blocks of a hash input. Incoming payments also need a particular wrapper around ML-KEM, which the prototype lacks, and there the reduction is lossy: with $2^{40}$ cells and $2^{36}$ keys, it guarantees at most 44.5 quantum bits against queries made while the system runs, even for a perfect KEM. The published bounds on ML-KEM give far less. The simulator also learns which key is paid wherever a payment may later be opened. At that load, we estimate that aborted wallet proofs and batches add about $2^{-18}$ to the bound.

We know of no leak in the bytes that honest parties publish, beyond what they are meant to show. Timing, relay and revealed secrets do leak, as Appendix E lists.

## Scale

The cost of proving holds up as blocks grow. With 16 provers side by side, we proved and validated a block of 393,011 distinct payments, a tenth of a block at 50,000 per second (Appendix H). Each payment cost 2.6 ms of core time, not counting relay or the transaction pool.

At the full rate, a block holds tens of gigabytes, and consensus depends on how fast miners can fetch and check it. [Kiffer et al.](https://eprint.iacr.org/2023/381) give a model of bounded processing capacity for this question. In it, Appendix F proves Nakamoto consensus safe at a depth linear in the security parameter, once miners can handle about 1.4 full blocks per block time against an attacker with 10% of the work, or 4.4 against 40%. The theorem takes classical miners, fixed difficulty and a fetch schedule that is not part of the rules. Retargeting is a conjecture, and fees far above the subsidy would tempt the miners whom it takes to be honest.

Those thresholds are for zero delay and leave no margin. With finality at depth 128, even 25 blocks per block time bound a failure within ten years only by $2^{-11}$ against a quarter of the work, and not at all against a third.

Appendix F finds these obstacles to 50,000 payments per second.

- **Relay.** Flooding every wallet proof to everyone [takes](../../code/systems/one-proof-design/relay/load.out) 3.2 GB per second and 114 cores at each block builder. Sharing batch proofs would cut that to 117–162 MB per second. But in [our models](../../code/systems/one-proof-design/relay/attacks.out) an attacker then stalls payments for at most about 1% of the fees, and miners gain by keeping proofs to themselves. A rule that is cheaper than flooding and resists both is an open problem.
- **Links.** A useful margin against a quarter of the work needs finality at 512 blocks or more. Ten to thirty full blocks per block time [need](../../code/systems/one-proof-design/chain/links.out) 42–125 Gbit per second, if applying a block takes a third of the time.
- **Validation.** A parallel validator [applies](../../code/systems/one-proof-design/state/validator.out) a full valid block in 13–43 s of core time, leaving out proofs and transparent parts, and with a small nullifier set. Of invalid blocks we timed only those with a bad last nullifier or expiry (Appendix F). Nothing in the rules bounds the work on a block that is too large. So the figures for links assume a further rule, which rejects a block on the wire once it exceeds a cap.
- **State.** The nullifier set grows by 100 TB per year, which forces pruning. Pruning, like the sharing of batch proofs, lies outside our theorems.
- **Wallets.** Our wallets scan every cell's envelope, so one that spends would read 102–147 MB per second.

Our estimate of a few hundred payments per second is for whole nullifier sets and plain flooding, over unpaid relays that do not mine. At 100 per second a spending wallet already reads 18–25 GB per day.

## Old proofs and old nullifiers

Appendix G looks at what a chain must keep.

**Covers.** Block proofs can themselves be merged. An unpaid prover who holds 448 blocks can merge their proofs into one *cover*, which leaves 0.66 kB per block in place of 0.06–1.2 MB. (The upper figure is for a miner with no prover, who includes wallet proofs as they are.) A joining node still reads every transaction, so covers save it about a quarter at one payment per second, and under 1% at 100.

A cover counts only in a step that also makes its range final, and Appendix G proves that this leaves no block without evidence, at a node that keeps its evidence until a substitute has counted and never joins again without replay. The rule for finality has a price of its own. In [small simulations](../../code/systems/one-proof-design/chain/README.md) of a malicious majority, reorganizations are unbounded, and nodes that skip buried proofs accept counterfeit value. A race of headers remains against nodes that are catching up.

**Shorter proofs.** A *terminal proof*, which cannot be merged again, shrinks a block proof to 14.4–15.5 kB, all told, by [proving its openings](../short-proofs/recursive-backend-block-proof.md) in further layers. It travels beside the block proof without replacing it, and its reader must hold the transactions. It takes six to eight times as long to make as the block proof, each layer adds a heuristic step, and our theorems do not cover it.

**Pruning.** Validators could keep only a window of recent nullifiers, with "this nullifier is not among the older ones" as one more item under the block proof. A nullifier that is missing from a *superset* of the old ones is certainly new. So each prover may keep its own index, and prove only that it holds them all. Consensus holds no root of the index, and no update has a deadline.

At 50,000 payments per second the window is 184–338 GB, at the depths of finality that this load needs. The burden moves to unpaid holders of an index, who keep [61 TB](../../code/systems/one-proof-design/state/index.out) after ten years, and spends stop if they all refuse. An index keeps only part of each nullifier, so by year ten one fresh nullifier in 4,600 falls in it by accident, and needs a second index or an archive. Serving every note takes the whole 1 PB. This extension has no security bound, and a false proof that an index holds all the old nullifiers would go unseen.

## Limits

**Assumptions.** Supply integrity rests on BLAKE3 and Keccak, through the heuristic. Batches and recursive steps use keyed BLAKE3 as their oracle, so this includes treating [calls under public keys](hash-modes.md), and with data in the key, as ideal. Spend authority adds BLAKE2b and SHA-256, which are used outside circuits, and the assumptions named under Theft. The cell's circuit has a simulation trapdoor in the manner of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010): it also accepts a preimage of zero, a branch that only the proof of hiding uses. Nobody generates a secret, since the target is a public constant, but whoever found a preimage could forge proofs.

**The registry.** Soundness needs it wired correctly. A test at setup refuses registries whose formats do not fit together, but it does not read what a program checks: with one check deleted, a program passes it and admits forged items. So the registry and the last verifiers' programs must be fixed by their digests.

**The prototype** measures costs. It runs on one machine, with no network, transaction pool or signing device, and is not constant-time.

**Other goals.** A wallet's files are more than a cache, since losing its log of pending payments can make it pay twice. Miners hold the whole nullifier set. [Open aggregation](../../goals.md#r26) is met only in part: anyone can merge, but merges can be used to censor (Appendix F), and cuts wait for the close.

## Trade-offs

**Longer wallet proofs** buy the sealed-cell design's split or its large quorums. Splitting the proof in two frees the value proof from signing, for 99 kB and 1.6 times the hash calls to verify, though the wait after approval is no shorter. Sixteen signature checks allow quorums up to 15, and we compute 111 kB and 1.7 times the calls. Our theorems do not cover these variants.

**Published coding theorems** for our codes, which lie over binary fields, reach at most the Johnson radius, where the wallet proof would open at least 47 columns in place of 26. The block proof would grow too, and our other lemmas would still be needed. In the other direction, using Theorem B2 in the block proof too shrinks it to 55 kB.

**No oracle in circuits** removes the heuristic for recursion. [The oracle-free variant of the cell design](end-to-end-theorem.md) takes that route. Under its assumptions, its bound for classical attackers and ideal oracles reaches 1/2 at 101 to 123.8 bits. At 112 bits it aggregates 1,024 cells at about 4 ms each with twelve-round Keccak, the permutation of [Bertoni et al.](https://eprint.iacr.org/2023/342)'s TurboSHAKE. It pays with a 104 kB upload and a third more on-chain bytes than the cell design, and its block proof, 110 kB for 1,024 cells, grows with the block. Its signers and validators are slower, and it has no proof of privacy.

**A larger quantum budget.** More grinding (proof of work on challenges) and more opened columns raise Theorem B's 64.9 bits to 66.9, for 1.3 times the proving. With 32-byte digests our bound cannot pass about 73 bits beside $2^{104}$ calls.

**Less recursion.** [The tower design's block proof](../short-proofs/short-tower-block.md) stops at four fixed levels, with an ideal-model extraction theorem and a heuristic step for each, and gives up open merging. [The flat design](flat-design.md) also has one proof per payment, and avoids recursion by keeping digests on chain. [Chapter 11](../../11-designs.md) sets all twelve designs side by side.

## Appendix A. The supply argument

This appendix makes the two halves exact. We define bad tables and prove Theorem A, then build the tools for Theorem B, and last compose the two in the judge world (Theorems C and D). Theorems A and B both speak of the formats of the prototype. Its gates hold values of the real ciphers, which we write $`E^{*}`$.

Results labeled B1, C1 and so on belong to the appendix of that letter, and Lemma E is in Appendix B. Lemmas with plain numbers, and all symbols, are local to their appendix.

### Tables, walks and hypotheses

**Tables.** A *primitive* is a family of bijections $E_k$ on $N$ points. Keccak-f has one key and $N=2^{1600}$. For the cipher inside BLAKE3 the key is the message block, and $N=2^{512}$. The ciphers inside BLAKE2b and SHA-256 are the other two primitives. An *entry* $(k;x,y)$ says that the *input* $(k,x)$ has the answer $y$, and a *table* $Z$ is a finite set of entries with distinct inputs.

Two kinds of call get special treatment. *Squeeze* calls, which stretch a digest into a longer challenge, are *left out* of the table. A public table $Q$ gives their values, at most $\sigma$ for each key. The *setup* calls, fewer than $2^{24}$ with the device's known-answer test, form a table $H_0\subset Z$ at the values of the real ciphers.

**Names.** The extractor moves through a table by looking up digests. The input of a binary Merkle node, for instance, holds two 256-bit values, and each says "find a node one level down with this digest".

In general, a *layout* gives each input a *class*, or marks it as malformed, and picks out its *windows* of 256 bits. It gives each entry a 256-bit *digest*, which is balanced as a function of $y$. Put $p=2^{-256}$. A *name* is read from a window, and consists of a value and the classes that it expects. An entry *matches* a name if its class and digest fit, along with any bits that grinding must clear.

Two inputs count as *related* whenever one name may expect both, or the proof of the ledger theorems compares them. A layout may relate more pairs, and a *coarse* one relates all inputs of a class. The table $Z$ is *clean* if three things hold.

- No related entries share a digest, or a longer part of the output.
- No digest of a well-formed entry outside $H_0$ hits one of $K$ *targets*: zero, the IVs, keys, format digests, the values in $H_0$ and the entry's own windows.
- No two sponge chains meet at a capacity.

In a clean table a name has at most one match. In the bounds below, a longer part of the output counts as a digest.

**Walks.** To say whether a challenge was lucky, we need to know what the prover had committed to before it. A *root* is an input $z$ whose answer gives a challenge. The *walk* from $z$ follows names backward, to at most $M$ positions.

Some things must be found whole, and we call them *full parts*. They are the transcript's chain of calls, down to the format's name, and the digest trees of statements, lists and bits. Merkle nodes may be missing, and so may the *columns* at their leaves, which are at most $m$ chains of at most $\ell$ blocks. A walk may also follow a *derived* name, a function of several entries of full parts, which Theorem B14's shifted commitment needs.

Let $\pi(z)$ be the prefix of the protocol that the walk reads, with incomplete columns erased. Hypothesis H1 below gives every prefix a *bad set* of challenges. Put $g_z(Z)=1$ if $z$ has an entry, all full parts are found, and the challenge lies in the bad set of $\pi(z)$. Otherwise put $g_z(Z)=0$.

**The table $Z$ is bad** if it is not clean, or if $g_z=1$ for a root of a format other than the device's signature.

Badness is not monotone. A verifier's own calls form a bad table: they hold only the few columns that were opened, so the extractor finds no witness, and yet the proof passed. Adding an honest prover's calls normally cures this, while adding the whole graph of $E$ makes the table bad again. We except the signature because it is itself a proof, whose unopened columns stay hidden on the device. Without them, one honest signature would make the table bad.

We assume that $H_0$ is not bad, that none of its digests is zero, and that none of its calls on a chain has a digest that starts a chain. This is a finite condition on fixed values. [A program](../../code/systems/one-proof-design/steps/setup.cc) tests the $2^{21.1}$ distinct calls with which a validator loads the registry and the wallet proof's circuit. No two share a digest, none has a digest that is zero, the IV or a window of its own input, and none is a call of a recursive step's oracle. The device's test and the cell's fixed keys lie outside that test. The rules also have a node verify some fixed proofs when it starts. Those calls cannot be added to $H_0$, since a verifier's calls alone are bad, so our theorems speak of nodes that skip this self-test.

**Tagged formats.** The bounds are best when an input says where it belongs. A format is *tagged* if each class of Merkle node (format, tree, height, index) is named at one position, a column block's class is its block number, a column's first block holds its position, and everything else is a full part. Wallet proofs, batches and recursive steps are tagged, and the prototype's signature is not. A *reading* is one way in which a walk may parse an entry's windows as names, and an entry has at most $F$ of them.

**Hypotheses.** An *object* is a format, a statement and a proof. It is *accepted in* $Z$ if $Z+Q$ answers the verifier's calls, the verifier's tests pass, and its claims about the circuit's tables are true.

- **H1 (round errors).** Bad sets have density at most $\varepsilon_0$. From the $\pi$ of an accepted run with no bad challenge, an extractor computes a witness $W$ of an oracle-free relation, whose constraints include the rounds of $`E^{*}`$.
- **H2 (wiring).** The witness $W$ decodes to gates, live bits and children, and it obeys its step's rule on the gates' values. Every child, live or dead, passes its verifier on the gates, and the child's claims about tables are true or are folded into the parent's. The fingerprint's calls are gates, or are made outside the circuit.
- **H3.** Children have lower rank than their parent.
- **H4.** Calls follow the layout.
- **H5 (ledger).** A finite tree of valid steps over one clean table gives true facts about the ledger, for a well-typed registry and under the rules on nullifiers and on the ranges of amounts that validators check directly (Appendix D).

The folding of claims and the fingerprint count as formats with no witness. Appendix B treats H1 and H2, and gets $\varepsilon_0=2^{-132}$ from Theorem B2 and Lemma B8. We [tested](../../code/systems/one-proof-design/steps/layout.py) H4 on the calls that the verifier of each format makes on an honest proof. Appendix D proves H5, for the prototype's order of words in hash inputs as well as for the rules'.

### Theorem A

First we check that the walks see the same proof as the verifier.

**Lemma (read-out).** Suppose that $Z$ is not bad, and that an object other than a signature is accepted in $Z$. Then each of its walks finds the verifier's own chain, full parts and opened columns, and none of its challenges is bad.

*Proof.* The verifier's entries match the names on its paths, and matches are unique. ∎

The *decoded tree* of a set of objects is built by running the extractor, adding all children that are accepted in $Z$, and repeating. Dead children are added too, since the fingerprint's walk reads them. Signatures are not children, and appear only as gates of a wallet proof. The table $Z$ is *closed* for these objects if every gate of every valid witness in the tree agrees with $Z+Q$.

For spend authority we need one more event. *Forge* says that a signature is accepted in $Z$ under the key of an account's member who has not leaked it, on a message that the member's device did not sign.

**Theorem A (closed tables).** Assume H1–H5 and, for (ii), honest enrollment and honest screens on the devices. Let $Z+Q$ answer the calls that a validator makes outside circuits, whether it follows the tip, replays the chain or reads covers. Let it also answer the devices' calls on public values, and the calls that open the commitments named by a break. Let $Z$ be closed for the objects checked, and not bad. Then:

- (i) every object has a finite tree of valid steps below it, and supply integrity holds;
- (ii) every break of spend authority, transparent keys aside, implies *Forge*.

*Proof.* We use induction on rank. By the read-out lemma and H1, an accepted object has a valid witness $W$. Since $Z$ is closed, the gates of $W$ are entries. By H2 its folds of claims are then accepted in $Z$, so the folded claims are true, and so all its children are accepted in $Z$, at lower rank.

When the tree is complete, the fingerprint's calls lie in $Z$, so the fingerprint holds. Since $Z$ is clean, H5 gives (i). For (ii), H5 gives a signature check whose calls are gates, and hence entries. ∎

The proof uses no property of any hash. A finite menu of registries, fixed in advance, counts as one registry; allowing 64 shapes of digest tree costs half a classical bit in Theorem B. The theorem does not cover upgrades to programs that were not fixed in advance, nodes that join from state proofs (Appendix G), faults, or advice about $E$.

### Compressed ciphers with two budgets

A quantum attacker's queries cannot be written down. [Zhandry](https://eprint.iacr.org/2018/276)'s *compressed oracle* keeps instead a superposition of small databases, which can be measured at the end. [Carolan](https://eprint.iacr.org/2025/1734) gives a form for permutations, and [Kim](https://eprint.iacr.org/2026/2135) proves the sharper bound on its error that we use. We need a form in which classical calls are much cheaper than queries, as [Hamoudi, Liu and Sinha](https://eprint.iacr.org/2024/360) have for random functions. So we keep two stores: a classical *history* $H$ of the calls, and a quantum *database* $D$, which never holds more entries than there were queries.

**Runs.** In a *run* $(T,C)$, the cipher $E$ is uniform given $Q$ and $H_0$. An unbounded quantum party takes steps of two kinds, and the classical history fixes each step.

- A *query* reads a point $u=(k,\pm,\cdot)$, forward or inverse, in superposition, through any unitary $O$ controlled by the entry there. There are at most $T$ queries.
- A *call* copies a point and its entry to $H$. There are at most $C$ calls, counting those of all parties and the entries of $H_0$.

Put

```math
R=T+C,\qquad n^{*}=N-\sigma-C-2T,\qquad \rho=2/n^{*},\qquad p'=pN/n^{*},
```

and assume that $`n^{*}\ge T`$. Here $`n^{*}`$ is a lower bound on the number of unused points, and $p'$ bounds the probability that a fresh answer has a given digest.

**The compressed run.** The database $D$ is a partial injection that avoids $H$. Fix a point $u$ and the rest $D'$ of the database. This *block* $(u,D')$ has as its basis $\bot$, for "no entry", and the entries at $u$ that fit $Q$ and $Z'=H+D'$. Let $\varphi$ be the uniform superposition of those entries, and put $a=\varphi-\bot$. Then $`S=1-aa^{*}`$ swaps $\bot$ and $\varphi$. The unitary $O$ fixes $\bot$.

In the *compressed run*, a query is $U=SOS$. A call applies $S$ and then the map $\Pi$ that moves the entry to $H$ and annihilates $\bot$. The *record* is $Z=H+D$, measured at the end.

We write a set $L$ of entries and its projector alike, and call $|L\varphi|^2$ its *density*. A state is *real* if it is orthogonal to $\varphi$ in every block, as the states of an exact run are.

**Fact (Kim, Section 3).** An isometry embeds superpositions of bijections into real database states, and takes the uniform superposition to the empty database. Its image is graded by the *degree* $t=|D|$, which a query raises by at most 1. Let $J_u$ read the entry at $u$, embed the rest of the bijection, and adjoin the entry. Then $J_u$ turns the exact query into $O$, and

```math
|(J_u-S)\xi|^2\le\rho|\xi_1|^2+2T|\xi_0|^2/n^{*2},
```

where $\xi_i$ is the part of $\xi$ on which the rest has degree $t-i$.

Kim treats one permutation, and the estimate is in Section 3.4 there. For a cipher we take the tensor product over keys. A step touches one factor, which has degree at most $T$ on at least $`n^{*}+2T`$ free points.

**Adding up errors.** Suppose that the steps $V_s$ of a run and a projector $g$ satisfy $gV_s=\Gamma_sg+\kappa_s$, with contractions $\Gamma_s$. Moving $g$ back through the run then leaves the total error $`\sum_s\Gamma_{>s}\kappa_s\xi_s`$, where $\xi_s$ is the state before step $s$ and $`\Gamma_{>s}`$ is the product of the later contractions.

We split these terms into *groups* of orthogonal vectors, and add the norms of the groups. This is where calls become cheap. By the triangle inequality alone, $C$ errors of size $e$ would cost $Ce$, but in $G$ groups they cost at most $`\sqrt{GC}\,e`$. Errors made at different steps are orthogonal if the final state tells which step it was, and we then say that it *names the step*. For calls this is often possible, since they leave their entries in the history. Queries leave no such trace, so the $j$-th query of each branch makes one group, $T$ in all.

We use two facts throughout. Let $b_s$ be the weight, or squared norm, outside $\bot$ in the block that call $s$ reads. That call lowers the mean of $|D|$ by $b_s$, and only queries raise it, so

```math
\sum_s b_s\le T.\qquad(\ast)
```

The second is the *one-block bounds*. For a set $L$ of density $d$ on one block, $|L(U-O)|\le\sqrt{8d}$ and $|L(S-1)|=\sqrt{2d}$, and $S$ moves amplitude at most $\sqrt{d}$ from $L$ to other entries. On real states the first two improve to $2\sqrt{d}$ and $\sqrt{d}$. Within $\delta$ of real states, the improved constants hold with a factor $1+2\delta$.

**Lemma 1 (soundness).** The exact and compressed runs differ by at most

```math
D_0=2T\sqrt{\rho}+\sqrt{\rho TC}+C\sqrt{2T}/n^{*}.
```

*Proof.* A query makes the two errors $O\cdot(S-J_u)$ and $J_u-S$, each at most $\sqrt{\rho}$ by the Fact. The exact call is $\Pi J_u$. It lowers the mean degree by $|\xi_1|^2$, so over all calls these weights sum to at most $T$. Take $C$ groups, and apply the Fact and Cauchy–Schwarz. ∎

Next we remove rare transitions from the run, at a price that is paid once. To *pinch* a step on a set $L$ is to stop it from moving amplitude into or out of $L$.

**Lemma 2 (pinching).** Let $L(u,Z')$ consist of a fixed set of density $v$ and a set of density $w$ for each old entry, and put $q=v+Rw$. Replace each query $U$ by $LO+(1-L)U(1-L)$, and at $C'$ calls replace $S$ by $L+(1-L)S(1-L)$. Then the run moves by at most

```math
4T\sqrt{q}+4\sqrt{(T+1)C'q}.
```

If the run before this pinch is within $\delta_0$ of real states, the first term can be replaced by $`(1+2\delta_0)\sum_{s\le T}\sqrt{12(v+(C+s)w)}`$. If $C'=0$, only the density of $L$ matters.

*Proof.* At a query, the parts of the error inside and outside $L$ are orthogonal, and the one-block bounds apply to each. At a call, the part outside $L$ is at most $\sqrt{qb_s}$, and $(\ast)$ sums these. For the part inside, say that a pinched call *hits* if its entry lands in $L(u,H)$. After an error the steps are pinched, so a call hits only by using up an entry of $D$. Hence at most $T$ hits follow an error, they are visible in the history, and their number names the step. That makes $T+1$ groups. The rest of $L$ has density at most $Tw$, and its errors sum to at most $C'\sqrt{2Tw}\le\sqrt{2TC'Rw}$. ∎

We pinch twice. First we pinch inverse steps on well-formed inputs, which have density $\nu$, and sponge steps on capacities, with $w=2^{-511}$. Call the cost $D_1$.

Then we pinch forward queries, but not calls, on the set $L_1(x,Z')$ of entries whose digest is a target, a related digest, or the value of a name that expects the class of $x$. Call this cost $D_q$, taken with $\delta_0=D_0+D_1$. An old entry can contribute its digest, those of its windows that expect this class, and, if $Z'$ is clean, one value for a derived name that does. Let $m_e$ bound the number of these values, so that at $|Z'|=r$ the density of $L_1$ is at most $q_r=(m_er+K)p'$. Put

```math
\delta=D_0+D_1+D_q,\qquad q=q_R.
```

From now on only a forward call can change whether the record is clean, or change the walk of another root.

To simulate signatures later, we also allow *plantings*, which add entries drawn from fresh randomness to $H$. They are not calls: the points that they use count in $\sigma$, and their digests and windows count among the $K$ targets of other entries. A planted entry does not lie on a sponge chain, is not a root whose $g_z$ is counted, and may match the names of entries planted with it. Let $\eta$ bound the mean total number of planted digests that meet $L_1$, or meet each other in any other way. Without plantings $\eta=0$.

**Lemma 3 (collisions).** The amplitude of records that are not clean is at most

```math
a_c=(1+2\delta)\left(\sqrt{C^2/2+CK}+\sqrt{CT}\right)\sqrt{p'}+\sqrt{\eta},
```

and projecting on clean records at every step costs at most $D_c=a_c(1+\sqrt{2Cq})$.

*Proof.* Take one projector for each related pair of inputs, and one for each pair of an input and a target, and stack them into one map. On the block of either member, such a projector is a set $L$ of density $p'$. It commutes with every step except a forward call on a member, where $\Gamma=\Pi L$ errs by $L(S-1)$. A pair has one call with the partner in $H$ and one with the partner in $D$. That makes two groups, which give the two square roots.

For the second claim, unroll the difference on the states of the run before the projection. A call undoes a collision by at most $\sqrt{q}$ times its amplitude. A pair is read twice, and we take $C$ groups. ∎

### The walk lemma

It remains to bound lucky challenges, as [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834) do for a random function and a single budget. A challenge can be lucky when it is drawn. It can also become lucky afterward, when a new entry happens to match a name in its walk and so changes the prefix.

The second way is the hard one. One call may move the walks of $C$ recorded roots, each with $M$ names, and a union over roots or names would lose those factors. Instead we follow each $g_z$ under an evolution that freezes the entries which it reads. Most errors then turn out to be one vector, the same for all $z$, cut by projectors. A self-bounding inequality sums them over all roots at once.

If $g_z=1$, its *support* $\omega$ consists of $z$ and the entries that the walk found, less the incomplete columns if the format is tagged. In a clean table, every subtable that holds $\omega$ has the same pair $(g_z,\omega)$.

A *head* is a root, or an entry that a derived name may match. An *open name* of a head in $H$ is a name that is reached through windows and entries of $H$, under any reading, and has no match in $H$. Let a head have at most $m_f$ open names of one class and column position. An open name is *shared* if at least $\theta$ heads have it. The threshold $\theta$ balances two cases: shared names are few, and a hit on an unshared one affects few heads. Finally, let $\varepsilon$ bound the density of a bad set plus $Mp'$.

**Lemma 4 (walks).** Take any $\theta\ge 1$, and put

```math
M'=\min(T+1,M),\qquad Y=2T+4Cq,\qquad \Lambda=1+\ln\min(C,M),\qquad \Sigma=\sum_{j<C}q_{T+j},
```

```math
A_1=(T\sqrt{8}+\sqrt{2C})\sqrt{\varepsilon},\qquad \gamma=1+2(\delta+D_c+\sqrt{q}).
```

Define $X$, $\beta$ and $\lambda$ by the kind of layout.

- (a) For any layout with at most $m_c$ names of one class in a walk, read as untagged, $X=\beta=0$ and $\lambda=\sqrt{2M'\Sigma}+\sqrt{m_cCTp'}+\sqrt{\eta}$.
- (b) For a tagged layout, if $CTp'\le 1/64$ and $\eta\le 1/2$, then $X=C^2p'/2$, $\beta^2=2\Lambda\theta CYp'$ and $\lambda=\sqrt{2M'C(m_fC/\theta+FT)p'}+\sqrt{3m\ell CTp'}+\sqrt{\eta}$.
- (b′) One derived name adds $\sqrt{(C^2+2CT)p'}+\sqrt{2X}+\beta$ to the $\lambda$ of (b).
- (c) For an untagged layout with no derived name, with $m_c$ as in (a), in which the reading of an entry fixes those of the entries below it, $X=0$, $\beta^2=2\Lambda\theta m_cCYp'$ and $\lambda=\sqrt{2\Sigma}+\sqrt{2M'CFm_c(C/\theta+T)p'}+\sqrt{m_cCTp'}+\sqrt{\eta}$.

If several kinds occur together, their terms add. If $`\lambda<1`$, the record is bad with amplitude at most

```math
\Phi=\delta+D_c+\gamma\left((2T+\sqrt{C})\sqrt{\varepsilon}+\sqrt{X}\right)+\beta+\frac{\lambda(1+A_1+\sqrt{2X}+\beta)}{1-\lambda}.
```

(d) Let $T=0$. Let each challenge call of a transcript show its round, and let calls of different rounds be unrelated. Let the chain of calls that gives the fingerprint's challenge have a tag of its own and end in two different constant blocks. Then the record is bad with probability at most

```math
C(\varepsilon+\nu+Cw+Kp')+\alpha C^2p'/2+\eta,
```

where $\alpha=3/2$ for tagged formats, and $\alpha=2$ if the roots of the prototype's signature are counted too.

Two terms explain the figures. In $\Phi$, the term $2T\sqrt{\varepsilon}$ is Grover's search for a lucky challenge, and at $\varepsilon=2^{-132}$ it reaches 1 at $T=2^{65}$. In (d), the birthday term $\alpha C^2p'/2$ reaches 1 near $C=2^{128}$. The work of the proof is to show that little else matters at these budgets.

*Proof.* We work in the pinched run, projected on clean records, and write $V$ for its steps.

*Step 1: one forward call.* Fix a root $z$ and a block $(x,D')$ with $x\ne z$. Let $(g_0,\omega_0)$ be the pair $(g_z,\omega)$ read on $Z'$. Let $L_z$ be the entries at $x$ that change this pair, and let $I\subset L_z$ be those among them with $g_z=1$. An entry of $I$ lies in the new support. The frozen step is

```math
\Gamma^z=\Pi\left(I+g_0(1-L_z)S(1-L_z)\right),
```

and its error is

```math
g_zV-\Gamma^zg_z=-\Pi\left(I\varphi a^{*}+g_0(1-L_z)\varphi\varphi^{*}L_z\right).
```

We call the two terms the *in-error* and the *out-error*. Apart from plantings, all other steps away from $z$ were pinched, and commute with $g_z$, since $L_z\subset L_1$. So all that $\Gamma^z$ does to $\omega$ is to move its entries from $D$ to $H$. Projectors that read only $\omega$, as a set of entries, and the history already written commute with all later frozen steps.

*Step 2: self-bounding.* Let $\chi_z$ be the projector which says that $z$ is the least root with $g_z=1$ at the end. Write $`V_{>}`$ and $`\Gamma_{>}^z`$ for the products of the remaining steps. Let $\Omega$ be the supremum of

```math
\Big(\sum_z\left|\chi_z(V_{>}-\Gamma_{>}^zg_z)\xi\right|^2\Big)^{1/2}
```

over all times and all clean unit states $\xi$ in which $|D|$ is at most the number of queries made. The $\chi_z$ are orthogonal, so

```math
\sum_z\left|\chi_z\Gamma_{>}^zg_z\xi\right|^2\le(1+\Omega)^2|\xi|^2.\qquad(\mathrm{K})
```

At the start every $g_z$ is 0, so there the expression that defines $\Omega$ is the amplitude that we want. We unroll it into the errors of single steps. Suppose that an error has the form $g_zP\zeta$, where $\zeta$ does not depend on $z$ and $P$ is a projector as in step 1. Then (K) bounds it with no count of roots. Such errors will add up to $\lambda(1+\Omega)$, and we can solve for $\Omega$.

*Step 3: steps at the root itself.* A query at $z$ errs by $\sqrt{8\varepsilon}$. Distinct roots are orthogonal points, so queries make $T$ groups. A root is called once, so calls make one group, of squared norm $2C\varepsilon$. Together these give $A_1$.

*Step 4: plantings.* The highest planted entry on a path matches an old name. The last planting that meets $\omega$ names the step. So plantings make one group, which costs $`\sqrt{\eta}\,(1+\Omega)`$.

*Step 5: out-errors.* Here $g_0=1$, so the full parts are already whole, and $x$ fills a name $v$ of a Merkle node or a column. The error is $\sum_vg_zP_v\zeta_v$, where $P_v$ says that $\omega$ names $v$ and leaves it unmatched, and $\sum_v|\zeta_v|^2\le p'b_s$. At most $m_c$ of the $P_v$ hold at once, and only one for a tagged node. With $C$ groups, (K) and $(\ast)$ give the term $\sqrt{m_cCTp'}$ of $\lambda$.

A tagged column needs more care, because its name is read through blocks outside $\omega$. Index that name by the column's position and by the first name that $H$ leaves open. An entry $e'\in D$ matches this first name and determines it. So we count all pairs $(e',e)$ in $D$ with $e$ on the chain from $e'$ downward, whether or not $e'$ matches an open name yet. A call consumes those with $e$ at $x$.

A query adds at most $\ell$ pairs, those below its own entry. A call creates pairs only by matching the one open name below some $e'$, and creates at most $\ell T(2p'+2\sqrt{2p'b_s})$ in the mean. Plantings add $\ell T\eta$. By $(\ast)$ and the two conditions of (b), the pairs consumed number at most

```math
\left(1+\tfrac{1}{32}+2\sqrt{\tfrac{1}{32}}+\tfrac{1}{2}\right)\ell T\le 1.89\,\ell T.
```

With the nodes, this gives the term $\sqrt{3m\ell CTp'}$.

*Step 6: in-errors, by a union.* Let $L'\supset I$ be a set that does not depend on $z$, and let $e_s$ be the entry that call $s$ records. Then the error is $g_z[e_s\in\omega]\zeta_s$, with $|\zeta_s|^2\le 2|L'\varphi|^2$. The number of entries of $\omega$ left in $D$ falls at each such call, so it names $s$. That makes $M'$ groups. Taking $L'=L_1$ gives the $\lambda$ of (a).

*Step 7: in-errors, split by sharing.* Say that call $s$ is *private* for a head in $H$ if $e_s$ matches an unshared open name of that head inside $\omega$. Let $j$ count the private calls between the time of the state $\xi$ and call $s$. It names $s$. In (b), all of $I$ has one digest value. It is that of the first missing name of a full part, or else of the one name of a node's class, or else of the open name of the column of $x$. There are three cases.

- Private calls with $j=0$ make one group. Its squared norm is $2p'$ for each call and each recorded root, so $2X$ in all.
- Private calls with $j\ge 1$ make groups $G_j$, and Cauchy–Schwarz gives $\sum_j|G_j|\le(\Lambda\sum_j j|G_j|^2)^{1/2}$. An entry is private for fewer than $\theta$ heads, and in the mean at most $Y$ of these later calls match a window of $H$, by $(\ast)$. This gives $\beta$.
- If the call is not private, the name is shared, which leaves $m_fC/\theta$ values, or it lies below an entry of $D'$, which leaves one value for each reading of such an entry. Step 6 applies to this set.

For (b′), let $d\in\omega$ match the derived name. If the walk reaches $e_s$ without passing through $d$, argue as in (b). If $e_s=d$, take all derived values, one for each old entry, which makes one group. Otherwise take $d$ as the head, and let $j$ count all the calls that are private for $d$, including those whose entries the walk also reaches without passing through $d$. Then the vectors do not depend on $z$, and the sums of (b) pass through (K).

In (c), the set $I$ lies in the first missing name of the transcript's chain until that chain is whole, and after that in $m_c$ names of one reading. For $j=0$ we use $L_1$ and (K). A head or an entry of $D'$ leads to at most $Fm_c$ names of one class, which gives the count for calls that are not private.

In every case, then,

```math
\Omega\le A_1+\sqrt{2X}+\beta+\lambda(1+\Omega).
```

For the run from its start the states are nearly real, so step 3 and the case $j=0$ take the improved constants, times $\gamma$. Adding $\delta+D_c$ gives $\Phi$.

*Step 8: part (d).* Sample lazily, and take the first call that makes $Z$ bad. Give each pair of an old entry and a new input a weight: one if they are related, plus the number of values charged to the entry. A tagged root is charged one value. For transcripts, only pairs of a root and a non-root weigh 2, since a challenge call names only a lower round.

A root $z$ of the fingerprint holds the last constant block, and its chaining value names a call $e$ on the constant block before it, which is not a root. While $e$ is missing, the value of $z$ expects that other block, so no new root can match it. Once $e$ is there, we charge the value to $z$ if the new input is not a root, and to $e$ if it is. The digest of $e$ fixes $z$, so $e$ is charged at most once. Again only pairs of a root and a non-root weigh 2. With $r$ roots, the weights sum to at most $C^2/2+r(C-r)\le 3C^2/4$.

For the signature we charge windows to entries, in the layout of Lemma 9 below. A Merkle node has two windows for the height below, to which it is not related, since each height has its own key. A block of a longer input has at most two windows for the roots of subtrees, to which it is not related either. It has one more for a chaining value or for the previous state, and it may be related to the blocks that this window expects. So every pair weighs at most 2, and the weights sum to at most $C^2$. ∎

A challenge may also read squeeze calls, which we left out of the table. For almost every $Q$, a bad set of challenges is still a sparse set of digests.

**Lemma 5 (squeezes).** Let a challenge also read $Q$ at $j$ points that are fixed by the digest, with different digests reading different points. Suppose that $j\sigma/N\le 2^{-21}$, and that there are at most $2^B$ bad sets, where $2^9\le B\le 2^{218}\varepsilon_0$. Then for all but a fraction $2^{-128}$ of the tables $Q$, every bad set has density at most $`(1+2^{-18})\varepsilon_0N/n^{*}`$.

*Proof.* Reveal $Q$ digest by digest. Let $\beta_d$ be the share of bad challenges at the digest $d$, so that the $\beta_d$ have mean at most $\varepsilon_0$. Given the earlier values, $Q$ makes $d$ bad with probability at most $`\beta_d(N/(N-\sigma))^j\le(1+2^{-20.9})\beta_d`$. Chernoff's bound for a relative deviation $\theta$ from a mean of at most $\mu$ is $\exp(-\theta^2\mu/(2+\theta))$. For the number of bad digests among the $D\ge 2^{256}$, take $\mu=(1+2^{-20.9})\varepsilon_0D$ and $\theta=0.86\cdot 2^{-18}$. So one set exceeds the stated density with probability at most $\exp(-2^{220}\varepsilon_0/3)$. The union over the sets is below $2^{-240}$. ∎

The prototype has $`B<2^{37}`$.

### Symmetry, sponges and feed-forward

So far each $E_k$ was a uniform bijection whose well-formed inputs are sparse. Our four primitives depart from this in three ways. BLAKE's cipher has a symmetry, the inputs along a sponge carry no tag, and every input of SHA-256 is well formed. Lemmas 6–8 carry Lemmas 1–5 to these three forms.

Each primitive has its own $N$, $\sigma$ and $`n^{*}`$. We take the largest values of $\rho$ and $p'$. From here on, H4 includes that no root and no name on a walk has a sponge class or a SHA-256 class. Our formats meet this, since their oracles are tagged one-call SHAKE128 and BLAKE3. No planting lies under a symmetric key (defined next) or a SHA-256 key, and planted Keccak inputs are tagged. Lemma Judge, below, uses only the one-block bounds and holds unchanged.

**BLAKE's column symmetry.** The ciphers of BLAKE2b and BLAKE3 keep their state as a 4 by 4 matrix of words. A round applies one function to each column and then to each diagonal, and only the message words tell the columns apart. So if all sixteen message words are equal, rotating the four columns before the cipher has the same effect as rotating them after. A uniform bijection would not do that.

[Guo et al.](https://eprint.iacr.org/2013/467) point out that in BLAKE2 such keys preserve states with four equal columns, and that the distinct IV words keep the compression function away from those states. [Luykx, Mennink and Neves](https://eprint.iacr.org/2016/827) build this property into a *weakly ideal* cipher, and prove BLAKE2's modes secure over it. Our model adds the rotation itself, on all states. It treats the cipher as [Bernstein et al.](https://eprint.iacr.org/2014/795) treat its ancestor ChaCha: as an ideal permutation of the orbits, with asymmetric constants that keep different inputs in different orbits. Like any ideal model, this is an assumption about the real cipher.

The next lemma also allows for the *patched* entries of a later section, which are fixed at their real values like those of $H_0$.

**Lemma 6 (orbits).** Let a group $\mathcal{G}$ of order 4 act on the $N\in[2^{512},2^{1024}]$ points, and suppose the following.

- At most $2^{64}$ keys are *symmetric*. For such a key, $E_k$ commutes with $\mathcal{G}$. It is any fixed bijection on the points with a nontrivial stabilizer, which are left out and counted in $\sigma$. Otherwise it is uniform, given $H_0$ and any patched entries.
- A set $W_0$ holds all well-formed, squeeze, setup and patched inputs. It lies in free orbits, and meets each at most once.
- For each orbit, the record holds the entry at a fixed transversal $X_0\supset W_0$.
- The bad sets number at most $2^B$, as in Lemma 5.

Then, outside Lemma 5's event of probability $2^{-128}$, Lemmas 1–5 hold with $N/4$ for $N$ and $4\nu$ for $\nu$, and with $p$ and $\varepsilon_0$ raised by the factor $1+2^{-100}$ in all densities.

For BLAKE, $\mathcal{G}$ rotates the columns, a key is symmetric if its words are equal, and $\sqrt{N}$ points have a nontrivial stabilizer. The set $W_0$ consists of the inputs with the four distinct IV words in place.

*Proof.* Fix a symmetric key, and draw $Q$ first. Each value is uniform outside the orbits already used, so on at least $N-4\sigma$ points, where $\sigma$ now counts $H_0$ and the patched entries too. So the proof of Lemma 5 holds with $N/4$.

A bijection that commutes with $\mathcal{G}$ is a bijection of the free orbits, together with one point chosen in each image orbit. So, given these tables, the set $Y_0=E_k(X_0)$ takes an independent uniform point in each remaining orbit, and $E_k:X_0\to Y_0$ is uniform given $Y_0$. Publish $Y_0$. For $\tau\in\mathcal{G}$, $x\in X_0$ and $y\in Y_0$, the entry at $\tau x$ or $\tau y$ is a function of $\tau$ and the entry at $x$ or $y$. So each query or call is one query or call to a uniform bijection with at least $N/4-\sigma$ free points.

It remains to see that sparse sets stay sparse inside $Y_0$. A set of at most $dN$ values meets the drawn part of $Y_0$ in a sum of independent bits, of mean at most $dN/4$. This sum exceeds $(1+2^{-100})dN/4$ with probability at most $\exp(-2^{310}d/3)$. Take the union over fewer than $2^{2200}$ fibers of digests and longer parts, with $d=p$, and over $2^{B+1100}$ bad sets, with $d=(1+2^{-18})\varepsilon_0$. The total is below $2^{-1000}$. It fits within Lemma 5's $2^{-128}$, since the union there is below $2^{-240}$.

These upper bounds are all that Lemmas 1–4 use of the values. All well-formed inputs lie in $X_0$, which gives $4\nu$. ∎

The record and $Q$ answer every call in $W_0$, so Theorem A reads them unchanged. The figures below take $\nu$ after the factor 4, and take $\sigma$ from BLAKE3. For BLAKE2b, $\sigma/N\le 2^{-511}$.

**Sponges.** An input in the middle of a sponge has no tag, so we classify it by the chain that leads to it. Write $\mathrm{cap}$ for the last 512 bits of a Keccak state. Call the inputs of one-call oracles and the left-out inputs *tagged*. An entry with an untagged input $x$ is *live* if $\mathrm{cap}(x)$ is 0 or the output capacity of a live entry, where we take the least fixed point.

**Lemma 7 (sponges).** Let no tagged input have $\mathrm{cap}=0$, and let the tagged inputs and their capacities have density at most $\nu$. Let only live entries have a sponge class, read down their chain. Let a digest be read from the rate part of $y$, and let targets depend only on $x$. Let $H_0$, as part of its finite condition, have this property:

(I) The output capacities of live entries are distinct and nonzero, and fit no tagged input.

Then Lemmas 1–5 hold with $\nu+2^{-510}$ for $\nu$, with $`w=2^{-511}N/n^{*}`$, and with $D_1+\sqrt{\nu+Rw}$ for $D_1$. Property (I) may be added to the definition of clean.

*Proof.* Pinch queries and calls on the following set $L$, which has the form of Lemma 2 and costs $D_1$.

- Forward at an untagged $x$, it holds the entries whose $\mathrm{cap}(y)$ is 0, $\mathrm{cap}(x)$, the capacity of a tagged input, or an input or output capacity in $Z'$.
- In the inverse direction, it holds those where $x$ is tagged, or $\mathrm{cap}(x)$ is 0 or an output capacity in $Z'$.
- Forward at a tagged $x$, it is empty.

A pinched step is diagonal on $L$. Outside $L$, a forward entry at an untagged point precedes no entry, an inverse entry is untagged and not live, and a tagged entry is never live. So on each block, outside $L$, the entries of $Z'$ keep the liveness, chain and class that they have in $Z'$, and (I) persists. Read $L_1(x,Z')$ through $Z'$. An old entry gives one value, and pinching queries needs only the density.

For Lemma 3, take the projector of a pair of related inputs with equal digests, each of them live or classed by its tag, or the projector of a live input and a target. Outside $L$ it is constant on every block except a member's forward block, where it is a set $L_c\subset L_1$ of density at most $p'$. A call there errs by $L_c(1-L)(S-1)(1-L)$, and $1-L$ moves a state away from the real ones by at most $\sqrt{\nu+Rw}$. The same term covers $\delta_0$ in $D_q$. So Lemma 3 holds.

No $g_z$ and no support reads an untagged Keccak entry, so they commute with these steps, and Lemma 4 holds. In part (d), a call lands in $L$ with probability at most $\nu+Cw$. ∎

Under (I), a live input fixes its chain. So if the capacity is at least 512 bits and last padded blocks are nonzero, two distinct strings whose outputs are compared and found equal give related entries with one digest.

**Lemma 8 (feed-forward).** For SHA-256, the key is the message block, $N=2^{256}$, $\sigma=0$, and the digest is $x+y$, word by word. Let its inputs form one class that is related only to itself, with no windows and with constant targets. Omit for it the pinch of inverse steps on well-formed inputs. Then Lemmas 1–5 hold, with $\nu$ taken over the other primitives.

*Proof.* The digest is a bijection of $y$ for fixed $x$, and of $x$ for fixed $y$, so the two directions behave alike. Pinch queries in both directions on the entries whose digest is a target or a digest in $Z'$. The density is at most $q_r$, and a query reads one block, so $D_q$ pays for this.

In Lemma 3, stack one projector for each pair of *entries* with one digest, and one for each entry on a target. On a block, such a projector is constant, or is one entry inside the pinched set. These entries number at most $K$ plus one for each old entry, and each has density $p'$. An error $\Pi L(S-1)$ records its entry, so the history names the step, and the two groups stand. After a call at $x$ or at $y$, the entry $(k;x,y)$ is in $H$ or no longer fits, so a pair is still read twice.

Walks do not read these keys, so Lemma 4 is unchanged. In part (d), an inverse call weighs the same as a forward one. ∎

By its length padding, a collision of single or double SHA-256 unwinds to two entries with one digest. This primitive has the fewest points, and $\rho\approx 2^{-255}$. The formula for $D_0$ then gives at most $2^{-34}$ up to $T=2^{65}$ and $C=2^{120}$, which changes none of the figures below.

### Theorem B and the bits

Theorem B has two parts. The first bounds the probability of a bad record, which is all that supply integrity needs from it. The second, which takes the next three sections, adds forged signatures.

**Theorem B(i) (bad records).** Assume the Fact, the densities of H1, the layout of H4 and the finite condition on $H_0$. Then for the verifiers of the prototype, in every run $(T,C)$,

```math
\Pr[\text{the record is bad}]\le\Phi^2+2^{-128},
```

where $\Phi$ is taken at any $\theta$ for which the conditions of Lemma 4(b′) hold. If $T=0$, the bound of Lemma 4(d) may replace $\Phi^2$, since Appendix B lays out the challenge calls as it asks.

*Proof.* The bad sets are defined from the real ciphers $`E^{*}`$ and from constants, so they do not depend on the ideal $E$. Apply Lemma 5, and then Lemma 4(b′) with the coarse layout or Lemma 4(d), in the three forms of Lemmas 6–8. ∎

The proof uses the verifiers only through these hypotheses and the constants below, so it holds for any tagged formats within them. The bound of Lemma 4(d) also needs that lemma's layout of the challenge calls, and has $\alpha=3/2$ here, since badness leaves out the signature's roots. Like Theorem A, the theorem speaks of programs that are fixed in advance, and of nodes that skip the start-up self-test.

We count the prototype's constants as at most $M=m\ell=2^{27}$, $m_f=2^{20}$, $F=32$, $K=2^{33.01}$, $\nu=2^{-198}$ and $\sigma=2^{257}$. The widest input on a walk, a 167-byte call of SHAKE128, has room for five windows, and its digest is not related to the BLAKE3 class that the derived name expects. So we take $m_e=6$. The value of $\nu$ is set by BLAKE3, and is part of H4. A well-formed input has the four IV words in place, and we allow it $2^{56}$ triples of a counter, a length and flags, which gives $2^{-198}$ with the factor 4 of Lemma 6. The prototype needs about $2^{46}$: the upper half of each counter is zero or one fixed constant, also in the circuits, where a signature's nonce is tested to lie below $2^{32}$. The quantum figures depend on this, and at $\nu=2^{-180}$ the table below would read 64.6, 62.4 and 55.7.

With these constants we [compute](../../code/systems/one-proof-design/walk_bound.py) that the bound reaches 1 at $2^{128.1}$ calls. The *coarse count*, which puts weight 3 on every pair in place of the weights of step 8, gives $2^{127.6}$. For a quantum attacker, calls make little difference until they approach $2^{125.2}$, where $\Phi$ reaches 1 with a single query.

| Calls | $2^{104}$ | $2^{112}$ | $2^{120}$ |
| --- | --- | --- | --- |
| Queries at which the bound reaches 1 | $2^{64.9}$ | $2^{64.7}$ | $2^{63.3}$ |

The bound charges $\varepsilon$ to every call, honest or not. We estimate the honest load at $2^{74}$ calls without mining and $2^{96}$ with it. Beside a modest $2^{30}$ queries, these put the bound at $2^{-58}$ and $2^{-36}$.

The quantum figure is set by the round error. Without Theorem B2 we would have at most 81 classical bits, and 39 quantum bits beside $2^{74}$ calls. With no round error at all, 32-byte digests would still hold our bound to 83.6 quantum bits beside $2^{74}$ calls, 76.9 beside $2^{96}$ and 72.9 beside $2^{104}$.

**A wallet proof on its own.** One case should need no closure. A wallet proof's gates are BLAKE3 calls while its oracle is Keccak, so when a validator checks it directly, we can let Keccak-f alone be ideal. Its witness is then extracted unless the record is bad, and what remains is for the real BLAKE3 to resist collisions and hits on fixed targets, including the simulation trapdoor's. This is a remark, and it bounds no ledger that admits block proofs.

### Closing the devices' secret calls

A device signs by proving that it knows a preimage of its public key. We would like to extract that preimage from a forgery. But the forger has seen honest signatures, which a reduction must produce without the key. So our first task is to take the devices' secret calls out of the cipher.

Only honest devices read their seeds, the *randomness keys* from which they derive masks, and the unopened columns of their signatures. We *close* the points that hold such secrets (the word has nothing to do with closed tables). This means that we answer them from fresh randomness, kept outside $D$, and plant only the entries that are later shown.

A challenger may close points at time 0, or in one of $N_r$ *atomic runs*, such as the making of one signature. An atomic run proceeds in layers. Layer $j$ closes and calls a set $Z_j$, chosen by fresh randomness and earlier answers, with $\Pr[x\in Z_j]\le p_j$ for every point $x$. There are $l$ closed calls in all, and we compare two worlds.

- In *world L*, closed calls are ordinary calls.
- In *world I*, they return uniform values, which go into a hidden table. A value is dropped if it is already an image in that table, in $H$ or in $Q$.

Both worlds halt if an open call or a planting meets a hidden point, or if some $Z_j$ meets an old point. Given the attacker's view, take the point that is likeliest to be hidden, and let $e_h$ bound the mean of that probability over views. Let $v$ bound the density, in the block of any other point, of the entries that touch hidden points.

**Closing lemma.** Put

```math
D_2=2T\sqrt{e_h}+14T\sqrt{v}+\sqrt{2TCv}+3Cv+2\sqrt{N_rT}\sum_j\sqrt{p_j}+l(R+l+\sigma)/N
```

and $b=C(e_h+2v)+\Pr_I[\text{other halts}]$. If an event on the outputs and the record has probabilities $P_L$ and $P_I$ in the two worlds, then $\sqrt{P_L}\le\sqrt{P_I}+D_2+\sqrt{b}$. If $T=0$, then $P_L\le P_I+D_2+b$.

*Proof sketch.* Compare world L with world I projected on "$`D`$ misses the hidden points". Away from closed points, this projection removes a set of density $v$. At closed points the weight is $e_h$, since the steps of world I read only the view. An atomic run errs by $r=\sum_j\sqrt{Tp_j}$. Earlier errors do not depend on its fresh randomness, so their overlap with its error is of order $r^2$, and the squares add. At $T=0$, sample lazily. The two worlds agree until a halt, an open call whose entry touches a hidden point, or a dropped value, and these have probability at most $b+3Cv+l(R+l+\sigma)/N$. ∎

Secrets are derived from other secrets, so we apply the lemma in *passes*. The answers of one pass are fresh random values, and the next pass closes their *rows*, meaning all points whose input holds one of them.

Suppose now that a format's prover is one atomic run. Let its view be independent of the witness up to $\delta_Z$, and let us be able to sample both the view and its *fiber*, the masks that explain it. Let the hidden blocks of its hash inputs have mean *mass* $2^{-318.9}$, where the mass is the largest probability that one call meets them. Lemma 9 will show all this for our signature.

World I can then simulate the prover. Lemma 4 holds there for statements that were not simulated and are absorbed before the challenges, with $D_0+2D_2+2\sqrt{b}$ in place of $D_0$, with $3N_rm_h$ more targets, and with

```math
\eta=N_rm_h(4R+3N_rM_h)p'.
```

Here an atomic run has, on average and counting its grinding tries, at most $m_h=2^{13}$ entries in one class and $M_h=2^{13.5}$ in all. The constants count three values for each entry, in place of $m_e$, since at most two windows of a signature's call expect any one class. Call the resulting bound $\Phi'$.

A reduction must also run the ideal cipher in bounded time.

**Machine lemma.** For one primitive with $N=2^{512}$ and $\sigma=2^{257}$, as in BLAKE3, a machine can simulate the compressed run to within $D_M$, where $`D_M<2^{-124}`$ at $T=2^{65}$ and $C=2^{128}$. It takes time $\tilde{O}(C)$ if $T=0$, and $\tilde{O}(TR)$ quantum gates otherwise.

*Proof sketch.* Draw $\varphi$ over all values, and flag those that do not fit the table. The error of a step is linear in $(R+\sigma)/N$. ∎

Lemmas 6–8 carried the earlier lemmas over to our four primitives. For these two, we assume that the same can be done.

**Assumption (closed calls).** Let no SHA-256 point be closed or planted, and let the points with a nontrivial stabilizer be left out at the values of $`E^{*}`$. Change the constants as in Lemmas 6–8, take $4v$ and $4D_M$ for $v$ and $D_M$, and read $e_h$ on orbits. Then the closing lemma and the bound $\Phi'$ also hold when closed or planted points lie under symmetric keys or on sponge chains. So do the error and time of the machine lemma, for a machine that runs all four primitives and redraws the values that do not fit under SHA-256 keys.

Only our bounds on spend authority use this assumption.

### The signature in our layout

A signature is a proof of knowledge of a key $k$ with $f(k)=kd$, where $kd$ is the public key and $f$ is one keyed BLAKE3 call, of length 60, on a fixed block. The signer proves the real code of $f$, so its signatures would fail if $f$ were ideal. By inspection, no other call has that length. So we use the *patched* cipher, which keeps these $2^{256}$ points at their values in $`E^{*}`$ and is ideal elsewhere. Like squeeze calls, they are left out of the table and counted in $\sigma$, and no name expects them. Otherwise a party with unlimited computation could search the real values for one that hits a target, and make the record bad with one call. Whether this mixture is a fair model of the hash is an open question.

The proof commits to the *trace* of $f$, its intermediate values, in 1,536 columns. It runs masked sumchecks and opens 24 of the columns. Section B of [the signature's page](../signing/one-call-device-signatures.md) defines it as an oracle proof. Our prototype hashes it in another way, given in B.12 of [the sealed-cell design](sealed-cell-design.md), so we must check that its soundness and hiding survive.

In Lemma 9 and its proof, letters are those of that Section B, except for $p$, $p_j$, $Q$ and $\delta_Z$. In particular, $K$ is the field of $2^{64}$ elements, $E=K[z]$ is its quadratic extension, and $`c_0,\ldots,c_{24}\in K`$ form column $y$. *Steps* are the oracle proof's steps 0 to 9, and *hash steps* are steps 0 to 37 of B.12.

**Lemma 9 (signature layout).** Run the oracle proof on the statement $(ak,m)=(kd,msg)$ at $t=24$, so that $k'=43$. Let the words of $M_0$ lie in $`\{0,2^{31}\}`$, with the last word zero, and let $L_4$ hold $(0,0,60,27)$. Hash as in B.12, so that:

- the 46 keys are distinct, and a leaf is one keyed chain of four blocks on $`c_0,\ldots,c_{24},y`$;
- the caps (the roots of the Merkle subtrees) and then $(kd,msg)$ are absorbed before $\gamma$;
- the first block of hash step 37 holds a hiding entry of $Y$;
- grinding clears 10 bits for $\tau$, 7 for $\theta$, 4 for each $\sigma_b$, 8 in step 9 and 5 for the other challenges after $\gamma$;
- all parts of a challenge and its ground bits are disjoint bits of a digest and its squeeze.

The prover has a valid trace and uniform masks. It takes the first nonce that is *live*, meaning that it clears the ground bits, and *good*. Goodness may be any test that reads only the states, squeezes and messages so far, passes at least half of the live states after every history, and forces

```math
u_0\notin K,\qquad u_2u_3\ne 0,\qquad \Omega^{*}\langle 8\rangle\ne 0,\qquad \lambda\ne 0,\qquad \upsilon\Omega^{*}\langle 8\rangle+\lambda\delta\ne 0.
```

If the prover gives up, the challenger finishes the run, plants the finished run's entries, and cuts the output off where the prover stopped. The message counts as signed. A run halts if no nonce below $2^{32}$ is live and good, which has probability below $34e^{-2^{21}}$, or if two positions in a layer share an input. Then the following hold.

- (a) *Rounds.* For a uniform digest and squeeze, every prefix with erased columns has a bad set of density at most $2^{-132}$. An accepted run whose opened columns are not erased and whose challenges are not bad interpolates to a trace that holds a $k$ with $f(k)=kd$. This is H1 for the signature.
- (b) *View.* Fix any table of answers, indexed by position and try. Then the distribution of the messages, nonces and opened columns does not depend on the trace, and can be sampled. Given a finished view and the trace, the masks are uniform on a fiber that can be sampled. So $\delta_Z=0$.
- (c) *Hidden blocks.* Let the run's answers be uniform. Let the view include all of them, except that for unopened leaves it includes only the digests. Given the view and the trace, one forward or inverse call meets a block of an unopened leaf with probability at most $2^{-320}+2^{-372}$ outside an event of probability below $2^{-63.99}$, and at most $2^{-256}+2^{-372}$ inside it. The mean over views is below $2^{-318.9}$. Squeezes may be uniform, or read from a table $Q$ as in Lemma 5.
- (d) *Layers.* Leaving out squeezes, a run has 121 layers of calls, and each has $p_j\le p$ over the masks and answers. Two positions in a layer share an input with probability below $2^{-491}$.

*Proof.* The signature's Lemmas 1 to 5 cover the oracle proof at $t=24$. They depend on the hashing only through the ground bits, on $M_0$ only through the form of its words, and on the length only as a constant in $L_4$. The proof of its Lemma 5, and its simulator, use goodness only through the five conditions above.

*Rounds.* Take the signature's Lemma 4 with no free stratum, and count its roots against our ground bits. The round of $\gamma$ has density $`\binom{1536}{44}(6/2^{192})^2(18/2^{64})<2^{-154}`$. Next come $63/2^{138}$ for $\tau$, $6/2^{135}$ for $\theta$, $1/2^{132}$ for each $\sigma_b$, and $2/2^{133}$ for step 2, the plain rounds and $\lambda$. Step 9 has

```math
2^{-8}\max(7/2^{128},\,2^{18-6t}+3/2^{192})=7/2^{136}.
```

The signature's Lemma 1 turns the valid trace into $k$. If squeezes are read from $Q$, Lemma 5 of this appendix applies, since a prefix has fewer than $2^{22}$ bits. It gives the densities in the digest alone, for all but $2^{-128}$ of the tables.

*View.* Given the table of answers, each challenge, nonce and opened index is a function of earlier messages. A view occurs exactly when it agrees with these functions and the prover, run on its challenges, produces it. Such views are admissible in the sense of the signature's Lemma 5. At $n=t$ that lemma gives them all one probability, and its simulator gives the same. So the remaining outcome, that no nonce is found, also has the same probability for both. In the proof of that lemma, the view and trace fix 48 pads, and so the seven that are tied to them, and they leave a solvable affine system in the other masks.

*Hidden blocks.* Fix an unopened column $y$. By the same lemma at $n=t+1$, the words $`c_0,\ldots,c_{15}`$ are uniform given the view. Nothing in the view reads the leaf's three inner chaining values, so they are uniform and independent of the column. Length and flags tell apart block 0, blocks 1 and 2, and block 3. Only block 3 names $y$, so a guess at an earlier block can aim at all 1,536 columns at once.

Block 0 holds $c_0,\ldots,c_7$, so its mass over all $y$ is at most $1536\cdot 2^{-512}$. Block 1 holds $`c_8,\ldots,c_{15}`$ and weighs no more. For block 2, put $\beta_l=\mathrm{eq}(u,l)$. The $\beta_l$ sum to 1, and those of odd $l$ sum to $u_0\notin K$, so they span $E$ over $K$. Hence

```math
c_{16}+zc_{17}=\lambda^{-1}\Big(Y(\omega_y)+\sum_l\beta_lc_l\Big)
```

is uniform in $E$, and block 2 has mass at most $`1536\cdot 2^{-256-128}<2^{-373}`$. The outputs of blocks 0 to 2 are unread, which gives at most $3\cdot 1536\cdot 2^{-512}$ for inverse calls. All these terms sum to less than $2^{-372}$.

Block 3 has the cipher key $`(c_{24},y)`$. Its input holds a hidden chaining value, and its output is uniform on the $2^{256}$ points with the shown digest. That gives $2^{-256}$ in either direction, and $`c_{24}`$ must supply the other 64 bits. By step 1, $`c_{24}`$ is a constant plus

```math
\sum_{l<16}\big(\gamma_3^{l+1}+\Theta(\beta_l/\lambda)\big)\,c_l,
```

where $\Theta$ is the $K$-linear form $\Theta(a+bz)=\gamma_3^{17}a+\gamma_3^{18}b$. So it is uniform unless all sixteen coefficients vanish.

Let $\gamma_3\ne 0$, and take $\beta_l$ and $`\beta_{l'}`$ independent over $K$. The map $`x\mapsto(\Theta(\beta_lx),\Theta(\beta_{l'}x))`$ is injective, since a nonzero $x$ in its kernel would make $\Theta$ vanish on $xE=E$. So at most one $\lambda$ kills all the coefficients, and given all that precedes it, $\lambda$ takes that value with probability at most $2^{-127}$. The case $\gamma_3=0$ has probability $2^{-64}$. If squeezes are read from $Q$, multiply this by the factor in Lemma 5 of this appendix, at $\varepsilon_0=2^{-64}$.

*Layers.* The layers are 4 leaf blocks, 5 heights of Merkle nodes, and $16+10+40+32+14$ blocks of the transcript. A block with grinding closes the row of all its nonces, calls the tries up to the first live and good one, and reopens the rest unanswered. Only the tries count as closed calls.

Since $\chi_0=1$, any one column is uniform. So leaf blocks 0 to 2 have mass at most $1536\cdot 2^{-512}$, and block 3 has $2^{-320}$. A height of nodes has at most $768p^2$. A transcript block that is not the first in its hash step holds a fresh chaining value, and the first blocks of hash steps 0 to 4 hold a fresh digest that is not ground. The first blocks of hash steps 5 to 37 hold a state of mass at most $2^{11}p$, and an element of $E$ which by (b) is uniform given all answers and earlier messages. That element is a message of steps 2 to 8, or a hiding entry of $Y$, on which the check (V1) has coefficient zero.

Last, any two columns are jointly uniform and digests are fresh. So two positions share an input with probability at most $2^{-512}$, and far less at blocks 1 and 2. Sum over the $\binom{1536}{2}$ pairs of leaves and the pairs at each height. Both kinds of halt fit in the seven layers that our count of 128, below, leaves spare. ∎

If we condition also on the points of lower layers, which fix the masks, the first blocks of hash steps 5 to 37 have mass at most $2^{11}p$, and all other layers keep $p$. Taking that value in $D_2$, and the mean of (c) in $e_h$, changes none of our figures. The halts in $b$ keep $p$, because the points of other parties and runs do not depend on this run's masks, and a first block differs in its key or flags from all lower points of its own run.

Lemma 9 is about a specification. That the code follows it is our second assumption.

**Assumption (built signer).** The prototype's signer reads its masks from disjoint bits of its stream of randomness. Both the signer and the signature checks of the cell's relation (Appendix B) compute this oracle proof in this layout, with the distinct keys and the prover's rule for nonces of Lemma 9. Their calls meet H4, with the classes, windows and counts that Lemma 4(c) and (d), $m_h$ and $M_h$ use.

### Forgery

Let $\mathrm{OW}(U;t)$ bound the probability of inverting $f$ in time $t$ on one of $U$ public keys, when the inverter may have the other keys opened. Any bound on it is an assumption about the real BLAKE3. The ledger results D4 to D8 assume that *Forge* does not occur, and we can now bound that event.

**Theorem B(ii) (forgery).** To the hypotheses of Theorem B(i) add the two assumptions above, and suppose that:

- devices run without faults, and the call that derives a signature's randomness binds all that the prover reads;
- any other call that derives a key from the seed holds the seed in one block;
- the salt of a key leaf (Appendix D) reads no signing key or randomness key.

Then, on the record less the entries that devices never release,

```math
\sqrt{\Pr[\text{bad or Forge}]}\le D_0+D_2+\sqrt{b}+\Phi'+D_M+\sqrt{\mathrm{OW}(U;t_B)+N_r\delta_Z+2^{-128}}.
```

Here $D_2$ and $\sqrt{b}$ are summed over the passes in the table, and $t_B$ is the time of all parties, plus that of the machine, the signing runs and the search of $Z$. At $T=0$ the terms add without square roots, and the bound of Lemma 4(d), with $\alpha=2$ and the same targets and $\eta$, may replace $\Phi'^2$.

| Pass | Points closed | $e_h$ | Other halts |
| --- | --- | --- | --- |
| 1 | the rows of the $U_s$ seeds | $U_sp$ | equal seeds |
| 2 and 4 (about 80 in all) | sponge blocks under hidden capacities | $`l\,2^{-512}`$ | none |
| 3 | the rows of the randomness keys | $Up$ | equal keys |
| 5 | the signing runs, in 128 layers | $N_r2^{-318.9}$ | $128N_r(C+l)p$ |

*Proof.* Apply the closing lemma to each pass. In the last world, a signing key enters only its $kd$ and its traces, and the views are simulated. If a member is corrupted, we fill in its hidden points from the fiber.

Now count the roots of signatures too, and let walks read hidden entries under formal inputs. A root under the key $kd_u$ of member $u$ erases the unopened columns of the runs of $u$. It is switched off when $u$ signs its message or is corrupted. So releasing entries moves no walk of a root that is still on, and Lemma 4(b′) and (c) give $\Phi'$.

A forgery's roots stay on, since its message was not signed and its member is not corrupted. So outside that event the proof of the read-out lemma applies to it: it opens only entries of $Z$, and Lemma 9(a) gives a trace of $f$. The reduction runs the machine and measures $D$. It follows the chain below each call of a signature's last round, and checks the columns wherever the chain is whole and the ground bits are clear. For an accepted root that is still on, it opens the other keys that the walk meets, and interpolates. ∎

For figures we take $U=2^{30}$ keys, 256-bit seeds, and up to $N_r=2^{94}$ signatures in all, though devices do not count them. A signature's walk has fewer than $2^{13}$ positions, $m_c=1536$ and at most 128 readings of an entry. In passes 1 and 3, $v\le 4Up=2^{-224}$. In the others a closed call hides at most the row of its $2^{32}$ nonces, so $`v<2^{-370}`$. Leaving out one-wayness, we [compute](../../code/systems/one-proof-design/forgery.py) that the bound has 127.9 classical bits. Honest signatures enter it through $N_rm_h$, so it does not start from zero: beside $2^{30}$ queries and $2^{74}$ other calls its value is $2^{-36.5}$.

The term for one-wayness is the delicate one, because the reduction must make every signature itself. At $2^{17}$ units of time each, where a unit is one BLAKE3 call, $t_B$ is $2^{111}$ before the attacker starts. Suppose that time $t$ inverts $f$ for one key with probability at most $t/2^{164}$, against about $t/2^{256}$ for generic search. By a union over the keys, the term then starts at $2^{30}\cdot 2^{111}/2^{164}=2^{-23}$. With $t/2^{128}$ for one key, the same union is vacuous.

If the machine spends four units of time on each call, then each call adds $2^{30}\cdot 4/2^{164}=2^{-132}$ to the term, the same as a round error. So $t/2^{164}$ is enough to keep the 127.9 bits, while $t/2^{128}$ for the whole game on $2^{30}$ keys gives 125.8.

The four units must also cover the caller's own time and the search of $Z$. That prices a lookup at about one unit, in a memory that holds every entry: up to $N_rM_h=2^{107.5}$ from the signing runs, and one more for each call. So the hypothesis is about inverters with that much memory. A binary search at one unit a step costs 128 units for each entry. At that price the term under $t/2^{164}$ starts at $2^{-19}$, and the two figures [become](../../code/systems/one-proof-design/forgery.out) 126.6 and 120.9.

None of these levels follows from the ideal model, since $f$ is real here. At this load, no quantum figure follows from time-bounded one-wayness.

### The judge world

Theorem A needs a closed table, and an ideal record is not one: gates compute $`E^{*}`$, while the record holds $E$. We now build a world in which a trusted party makes up the difference.

The *judge* is an ideal functionality that sees whole witnesses and tags the proofs whose gates are true. Let $O_1$ and $O_2$ be random functions to 512 bits, with $O_1$ public and $O_2$ private to the judge. Anyone can check a tag through the public oracle $\mathrm{Ver}(\mu,\tau)=[O_2(\mu)=\tau]$.

The hash circuits prove $`E^{*}`$ on the committed witness $W$, as before. The other constraints read $W+\Delta$, where the uncommitted *offsets* $\Delta$ are $`E(x)+E^{*}(x)`$ at each gate $x$. So those constraints see the ideal outputs. The prover adds three things to its proof.

- A salted *handle* $h=O_1(W',\Delta)$, which names what the judge will see. It is absorbed with the first commitment, before any challenge, and walked as a full part. An honest prover takes $W'=W$, with its masks.
- One word $u=\langle\psi,\Delta\rangle$, where $\psi$ holds the weights of the constraints' last claim. This turns a claim about $W+\Delta$ back into one about $W$.
- A tag $\tau=O_2(\mu)$.

The statement $\mu$ holds the format, $h$, the challenges, $u$, and a *link*, which is a linear claim about the witness that the prototype already sends. We call $\mu$ *true* if these values are the stated linear forms of $(W',\Delta)$, the degrees fit, all gates lie in the record, and Ver accepts each child's $(\mu,\tau)$, which fixed forms read from the witness. Acceptance includes the truth of $\mu$, so $u$ and $\tau$ are not absorbed.

The judge holds the registry, and takes the opening of $h$ from its caller. It checks that opening, and the linear forms and degrees of $\mu$ on it. It tests each entry and each child's tag, and gives the tag if all of this passes, that is, if $\mu$ is true. For a classical caller, such as an honest prover, each test is a call. For a caller in superposition, a test is a query that writes the outcome into a bit, the judge undoes it afterward, and both steps are charged as queries. The witness of a recursive step may be the sum of two arrays, each covering its own runs of the verifier program and vanishing on all other words. Its handle is then $O_1(h_1,h_2)$, under another prefix.

This system is the *sibling*. It has the prototype's hash calls, rounds, shapes, cell circuit and signer. It differs in its programs and their digests, in one call to Ver, and in 144 more bytes per proof: 64 for $h$, 16 for $u$ and 64 for the tag. Dropping $h$, $u$, the tag and the call to Ver, and taking $\Delta=0$, gives the prototype back, but no theorem comes with it: under ideal ciphers the prototype is neither complete nor sound.

**Lemma Judge.** Take any objects whose verifiers, run by classical calls, accept. Except with probability $c$, the record is bad or is closed for these objects, where

```math
\sqrt{c}\le(2T+\sqrt{CT})\sqrt{2p'}+9R^{1.5}2^{-256}.
```

If $T=0$, then $c\le 2^{-510}R^2$.

*Proof.* Compress $O_1$ and $O_2$, and keep this invariant: $O_1$ has no collision, each $\mu$ in the database of $O_2$ is true, and whenever a test bit or a classical answer of Ver is 1, its point has the tested value. On any one point, the invariant allows everything, or one value, or only $\bot$, or all but $R$ values. The unitary $O$ and the plantings keep it, and the one-block bounds and $(\ast)$ bound the amplitude that $S$ moves out of it. At $T=0$ it can fail only by a collision of $O_1$ or a guessed tag, among at most $R$ calls.

Under the invariant, the $\mu$ of an accepted object is true. So by the next lemma the outputs that its constraints read are entries, and each child's $\mu$ is true in turn. ∎

A cheater might show one witness to the judge and commit to another. The link prevents this, since it must be true of both.

**Lemma Link.** Given the results of Appendix B, the sibling's round errors stay at $(1+2^{-18})2^{-132}$. If no challenge is bad, the extracted witness $`W^{*}`$ equals $W'$ wherever the constraints or the judge read it.

*Proof.* Since $\mu$ is true, the link value that was sent is that of $W'$.

*Batches and recursive steps.* Here $W'$ is fixed by $h$, and $`W^{*}`$ once the pins are answered. The link is $a_0$, the first of the values that the prover sends after the rounds that join its claims. It is the multilinear extension of the committed words, at challenges for the run, the word and the bit, one per round and all drawn after the pins. If the difference $`W^{*}+W'`$ is nonzero, we follow it in place of a false constraint. One value of each round's challenge kills it, and every round allows for at least one root. Otherwise $a_0$ is false of $`W^{*}`$, and the opening carries that false claim. If the difference is zero, Theorems B7 and B11 hold for the fixed table $`W^{*}+\Delta`$.

*The block proof.* The link is the answers to the pins of Lemma B8, which also cover the row of pads. Another array on the decoding list fits 11 pins of degree 23 with probability below $2^{-1070}$.

*Wallet proofs.* The link is the $g$ of Theorem B2, whose letters we use. On $\rho$ points where the columns differ from $W'$, agreement with $g$ is a generically regular system in the seeds, and has probability at most $(w/2^{64})^{\rho}$. By Markov's inequality, $S$ holds more than 587 such points with probability at most $2^{-9430}$. Otherwise at least $k+\delta$ points of $S$ agree with $W'$, and by their degrees $P_i/D$ is row $i$ of $W'$. The factor $1+2^{-18}$ covers the two small terms. ∎

In the first case the judge checks $a_0$ against its copy $W'$, which is the job of the commitment's opening. In the last, that copy fixes the rows, which is the job of Theorem B2. So this world does not test that theorem, and above the wallet proof it tests the opening (the ring switch, pins, folds and queries) only in the block proof.

**Theorem C (supply integrity from closure).** Take a world in which H1–H5 and the conclusion of Lemma Judge hold, with tagged formats that meet the hypotheses of Theorem B(i) and the constants listed after it. Then supply integrity fails with probability at most

```math
\kappa=(\Phi+\sqrt{c})^2+2^{-128},
```

where $`5R\sqrt{3R}\,2^{-256}`$ is added to $\delta$. By Lemma 2, that is the cost of pinching every step of $O_1$ on the values that an old entry holds or names, at most three for each. At $T=0$, if the challenge calls are laid out as Lemma 4(d) asks, the square may be replaced by its bound plus $2^{-510}R^2$.

*Proof.* Apply Theorems A and B(i) to the record. ∎

**Theorem D (the sibling).** Take the judge world over the patched cipher. Assume H1–H5, with H2 for the sibling's programs, and assume the hypotheses of Theorem B(i). Then honest parties' proofs are accepted, up to the aborts and restarts of Appendix B, and:

- (i) supply integrity fails with probability at most $\kappa$, even for parties with unlimited computation;
- (ii) given honest enrollment, honest screens and the further hypotheses of Theorem B(ii), the square root of the probability of theft, transparent keys aside, is at most that theorem's bound plus $\sqrt{c}$.

In (ii), $\delta$ is raised as in Theorem C, and $t_B$ also covers running the judge, $O_1$ and $O_2$. At $T=0$ the terms add without square roots, as in Theorem B(ii). If the bound of Lemma 4(d) then replaces $\Phi'^2$, the one term $2^{-510}R^2$ covers both $c$ and the raise of $\delta$.

*Proof.* Whoever holds a signature can show the judge all the inputs of its check, so honest provers get their tags. The sibling calls the ciphers in the prototype's layout, so it has the same constants, and Lemma Link gives its round errors. Part (i) is then Theorem C. For (ii), pass to world I, which is a compressed run with plantings, and apply Lemma Judge, Theorem A(ii) and Theorem B(ii). ∎

Part (ii) needs a bound on time, since unlimited computation inverts $f$. It covers every way of altering signatures that reaches their oracle by calls or queries. The world leaves out provers who cannot show the inputs of their gates, and it says nothing about hiding. And it works for any code in the hash circuits, even the zero map, so what it tests is the wiring and the rounds that the judge leaves to the proofs.

**The twin.** For a quantum figure on theft we can idealize further. In the *twin*, $f$ is ideal too, and the signer is replaced by a sibling of its own, which the judge also tags. The points of $f$ are closed with the signing runs, and a forgery becomes a hit on a target, so $U\sqrt{p}$ replaces $D_M$ and OW. This is a sketch. Under the assumption on closed calls, and with the signer's constants unchanged, it [gives](../../code/systems/one-proof-design/forgery.py) 127.9 / 64.9 bits. It covers only those alterations of a signature that keep its challenges. Reading it on the prototype would be a second heuristic step, beyond the one of Appendix C.

**A classical simulation.** [A program](../../code/systems/one-proof-design/judge/README.md) runs the judge world from signatures up to a cover, on small stand-in formats with the design's wiring and with keyed functions in place of the ciphers. An extractor that reads only the record recovers all honest witnesses and keys, for 26 wallet proofs and 104 signatures, and finds no gate missing. A forged block passes if the judge trusts its caller or skips the link, and fails otherwise. This tests completeness and wiring, and not the bound: the simulation has no device, ledger, masks, grinding or inverse calls, it keeps callers from the judge's oracle only by convention, and it does not evaluate whether the record is bad.

### Lean

[One file](../../lean/shared/recursive-ledger/TowerProofs/OneProofDesignTheorem.lean) has the classical core of this appendix, for two ideal primitives used in either direction: Keccak-f, and BLAKE3's cipher, taken as uniform without the symmetry of Lemma 6. Its ledger is a variant of the sealed-cell design's, with a word order of its own in the note and item hashes.

The theorem `fit_anchored` is the induction of Theorem A: on a table that is closed and not bad, an accepted chain has witnesses. From witnesses, `wit_main` gives supply integrity, and `wit_no_theft` gives an approval for each spend under an enrolled policy with fewer than $t$ leaked keys, if devices follow their rules, no signature is forged, and no digest that a device signs or attests collides with that of another transaction.

The theorem `judge_end_bound` is Theorem C with Lemma Judge at $T=0$: except with a bounded probability an accepted chain has witnesses. The bound is that of Lemma 4(d) by the coarse count, plus $C/2^{511}$ for guessed tags, and `bnd_bits` checks that the first part stays below 1 at $3\cdot 2^{126}$ calls. Here the handle is a table committed under the same ciphers. The judge reads the gates from the handle's vector, by a map that is a parameter, and tags only if they are entries of the record, so each BLAKE3 gate carries the ideal cipher's output ([`tagged_ideal`](../../lean/systems/one-proof-design/JudgeGates.lean)). Lean has no offsets and no word $u$; for the sibling, the vector would hold $W'$ and $\Delta$, and the map would add them.

Both theorems take round errors, wiring, the layout of digests and a well-typed registry as hypotheses. The first also takes that the table holds the setup calls and that its squeezes are consistent, and the second takes the finite condition on the setup calls. The round errors of the second include the conclusion of Lemma Link, a step that `kernel_safe` proves for a link that is a value at one fresh point. They are not the round errors that Lean proves for Appendix B. Those concern verifiers with no handle or tag, and conclude that the constraints hold on the outputs of the real hashes. A judge that read those outputs would tag no payment, unless the ideal ciphers happened to agree with them.

The theorems are stated for any registry and judge that satisfy these hypotheses. The prototype and its sibling do not, since they lay out notes, facts, items and the digests of the close and of history proofs differently (see the end of Appendix B), and for notes and items Lean's word order also differs from that of the rules in Appendix D. Hence the theorems check the argument on a similar ledger and a tree of similar steps, while for the prototype the argument relies on the proofs on paper. [A toy chain with one payment](../../lean/systems/one-proof-design), under a toy cipher and verifiers that draw no coin, satisfies the hypotheses of the first (`OneProof.Paid.paid`). A toy registry and judge meet those of the second, and no run with a judge that ends in an accepted payment is built. The finer count behind $2^{128.1}$, and the bounds for quantum attackers and for forgery, are argued on paper.

### Related work

[Chiesa, Guan, Samocha and Yogev](https://eprint.iacr.org/2023/1646) show that recursion costs essentially no security when circuits may call the oracle and extraction needs no rewinding, and Theorem A is in that spirit. Classical forms of the walk lemma are in [Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116) and [Chiesa and Yogev](https://eprint.iacr.org/2021/188). Quantum forms for random functions are given by [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2022/270) and by [Chiesa, Di, Hu and Zheng](https://eprint.iacr.org/2025/2166). [Unruh](https://eprint.iacr.org/2023/770), [Huang et al.](https://eprint.iacr.org/2026/146) and [Cojocaru et al.](https://eprint.iacr.org/2025/738) offer other tools for permutations, and [Hülsing, Kudinov and Majenz](https://eprint.iacr.org/2025/633) and [Cojocaru, Garay, Liu and Song](https://eprint.iacr.org/2025/1743) for two budgets. [Kim](https://eprint.iacr.org/2026/2135)'s bound builds on [Rosmanis](https://arxiv.org/abs/2103.08975)'s analysis of inverting a permutation. [Carolan](https://eprint.iacr.org/2025/1734) and Kim also bound collisions of the sponge and of keyless Davies–Meyer under a single budget, and our Lemmas 7 and 8 are relatives of those bounds. The machine is a form of the quantum lazy sampling of [Czajkowski, Majenz, Schaffner and Zur](https://eprint.iacr.org/2019/428) and [Foxman et al.](https://eprint.iacr.org/2026/1510).

Closing has the setting of [Alagic, Bai, Katz and Majenz](https://eprint.iacr.org/2021/1601), where the secret calls are classical and the public permutation takes quantum queries; [Hosoyamada](https://eprint.iacr.org/2025/1059) treats keyed sponges in it. [Fiore and Nitulescu](https://eprint.iacr.org/2016/112) show why extraction beside a signing oracle needs care. [Chase et al.](https://eprint.iacr.org/2017/279) build signatures from proofs of a preimage, and [Kosuge and Xagawa](https://eprint.iacr.org/2025/1999) and [Baum et al.](https://eprint.iacr.org/2026/164) analyze such signatures against quantum attackers.

The judge has the form of the oracle that [Zhandry](https://eprint.iacr.org/2022/783) uses to prove Theorem 6.1 on augmented random oracles: it checks a witness and answers with a private random tag. Related models are in [Pass, Shi and Tramèr](https://eprint.iacr.org/2016/1027), [Campanelli, Fiore and Pancholi](https://eprint.iacr.org/2025/2086) and [Maller, Mohnblatt and Zapico](https://eprint.iacr.org/2025/1663). [Campanelli, Fiore and Querol](https://eprint.iacr.org/2019/142) link proofs that share a committed witness, as our link does.

For random functions in place of ciphers, these notes treat [closing](../quantum-proofs/closing-atomic-runs.md), [squeezes and the extraction from signatures](../signing/preimage-proof-signature.md), and [supply integrity](../recursion/short-proof-tower.md). Sections B.10 and B.12 of [the sealed-cell design](sealed-cell-design.md) bound forgery in our layout in that model, given one-wayness and the rule for randomness in A.1 there, from which our prototype's signer departs in one point (Appendix H).

## Appendix B. The proof system

This appendix follows a payment from the cell's relation up to the block proof. We treat each proof as an interactive oracle proof, and give what it proves and the error of each round. The numbered results are ours. Extracting through a proof that verifies another's hash calls is a separate matter, for Appendices A and C.

### Overview

A wallet proof proves one cell, and its statement is a 32-byte item that validators compute from the transaction. A batch proves that the wallet proofs in its 128 or 1,024 *slots* verify. Every proof above it is a recursive step. The table gives [the sizes in our prototype](../../code/systems/one-proof-design/steps/bench.out), leaving out the statements of recursive steps. A *hash call* is one compression or one permutation.

| Proof | Proves hash calls of | Its own oracle | Hides | Size in kB |
| --- | --- | --- | --- | --- |
| Wallet proof | BLAKE3 (1,527) | SHAKE128 | yes | 61.0 |
| Batch of 1,024 | Keccak-f (576 per slot) | keyed BLAKE3 | no | 535, with its list of items |
| Merge, cut, product or other step | BLAKE3, at lower ranks | keyed BLAKE3 | no | 74–275 |
| Block proof | BLAKE3 (1,953) | keyed BLAKE3 | yes | 60.9 |
| Cover of 512 | BLAKE3 | keyed BLAKE3 | no | 222 |
| History proof | BLAKE3 | keyed BLAKE3 | no | 65 |

We work in three nested fields, $F=\mathrm{GF}(2^{16})$, $L=\mathrm{GF}(2^{64})$ and $K=\mathrm{GF}(q)$ with $q=2^{128}$. Over them both hashes are affine in their bits, except for the carries of BLAKE3 and the $\chi$ step of Keccak. Reed–Solomon codes have length $n$ and dimension $k$. In this appendix a *query* is a point at which the verifier opens a commitment.

Round-by-round soundness bounds, for each challenge, the probability that it rescues a transcript whose extracted witness is false. We size shapes and grinding for $2^{-132}$. Most rounds are *algebraic*: their bad challenges are the roots of a polynomial of some degree $\Delta$ over $K$. Such a round grinds $\lceil\log_2\Delta\rceil$ bits and 4 extra, which brings its error from $\Delta/q$ to at most $2^{-132}$.

### The cell's relation

One hiding proof holds both a cell's value rules and its authorization, so there is no second proof to tie to the first. But the cells of a transaction are proved separately, and must still agree on two things. Their values must balance as a whole, and they must agree on which of them each approval covers.

Both are carried by *links*, hiding commitments that two neighboring cells open. A link holds the running sum of value. If one approval covers both neighbors, it also holds that approval's *span*, the set of cells that it signs, written as a word of bits. Say that Alice approves cells 0 and 1 and Bob approves cell 2. Then the link between cells 0 and 1 holds the span $`\{0,1\}`$, and the link between cells 1 and 2 holds the empty word. A validator sees only the two commitments.

Write $\mathrm{KH}$ for BLAKE3 under the public key that its subscript names, and $\mathrm{Com}$ for a hiding hash commitment whose input encodes message and blinding injectively. A transaction has $c\le 19$ cells, a net outflow $\mathsf{out}$, and signed links $`lk_0,\ldots,lk_{c-1}`$, with $lk_c=0$. It has three signature digests $m_0,m_1,m_2$, which bind one sighash to three past blocks. A note is owned by a *policy*, which commits to $(\mathsf{alg},t,kr)$: a signature algorithm, a threshold, and the root of a key tree of depth 4.

For cell $i$, with anchor $rt$, note commitments $cm_0,cm_1$ and nullifiers $nf_0,nf_1$, the validator computes the *fact*

```math
e_i=\mathrm{KH}_{st}(3+2^8\mathsf{first}+2^9\mathsf{last}+2^{32+i},\ \mathsf{first}\cdot\mathsf{out},\ rt,cm_0,cm_1,m_0,lk_i,lk_{i+1},m_1,m_2,0^6,nf_0,nf_1),
```

where $\mathsf{first}=[i=0]$ and $\mathsf{last}=[i=c-1]$. The item is the hash of $e_i$ with the digest of the wallet proof's format. The circuit computes it in two calls, and reads that digest as a free input. This is the order of words that the prototype computes and its tests cover. For privacy alone, Appendix D moves the same fields so that none straddles two blocks. Lemma E uses only that the input has one reading, and holds in both orders.

The *relation E* has $r=4$ signature checks. It opens $e_i$ with the first word $3+2^8\mathsf{first}+2^9\mathsf{last}+2^{32}at$, where $`at<2^{32}`$, and checks the following.

- *Span.* A free word $\mu$ contains the bits of $at$. Two bits $a$ and $b$ say whether the span continues into the previous and the next cell. If $a=0$ then $\mu$ has no bit below $at$, and if $b=0$ it has none above. The flag $\mathsf{first}$ forces $a=0$, and $\mathsf{last}$ forces $b=0$. The message to be signed is $`msg=\mathrm{KH}_{msg}(m_{\sigma},\mu)`$, for a hidden $`\sigma\in\{0,1,2\}`$.
- *Value.* In the first cell the sum $u$ starts at $2^{62}-\mathsf{out}$, and in any other it is opened from $lk_i=\mathrm{Com}(u,a\mu)$. Each action adds its input's worth (Appendix D) minus its output's value, and the sum stays in $[0,2^{63})$. The result $u'$ is $2^{62}$ in the last cell, and in any other it satisfies $`lk_{i+1}=\mathrm{Com}(u',b\mu)`$.
- *Notes.* Nullifiers, membership, outputs and the fee gates under $lk_0$ (Appendix D) are checked exactly as in [the sealed-cell design](sealed-cell-design.md).
- *Signatures.* Every check always runs. Check $j$ climbs from a 64-byte key leaf to a policy $pol^j$ with threshold $t_j$. It verifies a signature on $msg$ under the key $kd$ of that leaf (Appendix D), with the constant entry that $\mathsf{alg}$ fixes.
- *Count and pick.* A counter tallies the signers, from $ct_0=1$. Check $j$ either restarts it, with $ct_j=1$, or continues it, with $pol^j=pol^{j-1}$, a later seat in the key tree and $`ct_j=ct_{j-1}+1`$. Each action *picks* one check $j\le 14$ that has the action's own policy and has reached its threshold, $ct_j=t_j$. (The bound on $j$ matters only for the variant with sixteen checks.)

With a note tree of 57 levels, 24 of them within a block, this takes $175+338r=1527$ hash calls. Each check spends 330 on verifying a signature (Lemma 9 of Appendix A), so signatures account for 1,320 of them. One call is the simulation trapdoor. [The code](../../code/systems/one-proof-design/cell/README.md) has the relation, with 56 attacks on it: each is refused, and passes once the check that it aims at is deleted.

**Lemma E (cells compose).** Let a validator compute $`e_0,\ldots,e_{c-1}`$ from one transaction with $`|\mathsf{out}|<2^{52}`$, as it is when amounts are in range, and let each have a witness that does not use the trapdoor. Unless there is a collision:

- (1) inputs minus outputs equal $\mathsf{out}$ over the integers;
- (2) the words $\mu_i$ split $`\{0,\ldots,c-1\}`$ into intervals, with $i\in\mu_i$;
- (3) for each policy of cell $i$, key leaves at $t\ge 1$ distinct seats sign $`\mathrm{KH}_{msg}(m_{\sigma_i},\mu_i)`$, though one key may hold two seats;
- (4) the split is a function of the links, and so of the sighash;
- (5) honest inputs that need at most $r$ signatures per cell have a witness.

*Proof.* The first word parses in only one way, so $at=2^i$. Cells $i-1$ and $i$ open the same $lk_i$, so they open it to one pair $(u,o_i)$.

For (1), the sum starts without wrapping because $`|\mathsf{out}|<2^{52}`$, each step is exact, and it ends at $2^{62}$.

For (2), we have $`b_{i-1}\mu_{i-1}=o_i=a_i\mu_i`$. No span is zero, so $`b_{i-1}=a_i`$, and the two spans are equal if these bits are 1. Break the cells into intervals wherever $a_i=0$. All cells of an interval have the same $\mu$, which contains the interval. The test at its first cell leaves no bit below it, and the test at its last leaves none above. Part (4) follows, since $a_i=[o_i\ne 0]$.

For (3), $1\le ct_j\le j+1\le 15$, so $t_j=ct_j$ holds over the integers. The $ct_j$ checks that end at $j$ share one policy, and hence one $(\mathsf{alg},t,kr)$ and one entry. Their seats increase, and all of them sign the same $msg$.

For (5), list each policy's signatures in order, pick the last check of each, and fill the remaining checks with unpicked copies of the final one. ∎

A link carries the span and nothing else about the approval, so no signed field names the quorum. Appendix D asks how much of the proving could be done before the last signature arrives.

### The wallet proof

In Ligero, the prover lays out its witness as rows of polynomial coefficients, evaluates every row at $n$ points, and commits to the resulting columns in a Merkle tree. The verifier asks for random combinations of the rows, and checks them on a few columns. Here each hash call gets one coefficient position, across all the rows.

Every column that is opened must be uploaded, and then hashed again inside a batch. So we want short columns, and few of them. Lemma B1 shortens them, Theorem B2 lets us open only 26, and Lemma B3 shrinks the last combination of rows from 25 kB to 5.

**Committing to a quarter of the carries.** The only nonlinear step in BLAKE3 is the carry of an addition,

```math
c_{i+1}=(a_i+c_i)(b_i+c_i)+c_i.
```

Committing to all carries makes the columns long, and committing to none makes the circuit deep. But three of BLAKE3's four rotations are by multiples of 4. Suppose that we know the bits at positions $0,4,8,\ldots$ of every word. Then one layer of AND gates gives the carries at positions $1,5,9,\ldots$, in all rounds at once. Four such layers bring us back to the positions that we started from, where we can compare.

**Lemma B1 (four planes).** For $`l<4`$, let *plane* $l$ be the set of bit positions congruent to $l$ modulo 4, and let its *wires* be the carries and the bits rotated by 7 that land there. Commit to a compression's inputs and outputs, and to the wires of plane 0, which fill 44 words of 64 bits. Define each wire of plane $l+1$ by an AND gate on plane $l$, that is, as a product of two XOR sums plus a third. The *closing constraints* say that the AND gates on plane 3 equal the committed wires of plane 0. These and the constraints on the outputs in all four planes hold if and only if the call is BLAKE3's.

*Proof.* XOR and the rotations by 16, 12 and 8 keep positions modulo 4, while a carry and the rotation by 7 move them up by one. Use induction on the additions and their bits, starting from the carry 0. ∎

**The commitment.** There are $w=332$ rows $U_1,\ldots,U_w$ over $F$, with $k=1568$ and $n=26\cdot 2^{11}$, and one uniform row $U_0$ over $L$. That row masks the message $g$ below, and has as many coefficients as $g$. The low 32 coefficients of every row are uniform, to hide the opened columns. Some rows hold further masks: two vectors $\mathsf{pad}$ and $\mathsf{msk}$ over $K$, and masks for the ring switch below. Each message of the sumchecks on the witness has its own one-time pad in $\mathsf{pad}$.

Each oracle call is SHAKE128 on 167 bytes that include a tag for its position. The transcript's chaining value, the challenge and the ground bits come from disjoint lanes of the output. The first chaining value hashes the shape and the expanded circuit.

**Fewer queries.** We combine the rows with random polynomials in place of Ligero's random scalars. The prover's answer $g$ is a *pin*, an early message that singles out one candidate for all the rows. At our parameters this makes a query worth 4.50 bits, where the usual analysis, at the Johnson radius, gives 2.54. The catch is that the candidate's rows are fractions $P_i/D$, which need not be polynomials.

**Theorem B2 (the pin).** Let $\delta=\rho-1$ and $`A^{*}\ge k+3\delta+1`$, and let $X_j$ be monic of degree $j$. Draw seeds $(\phi_j,\psi_j)$, for $`j<\rho`$, uniformly from $L^2$, and put

```math
z_i=\sum_{j<\rho}\phi_j\psi_j^{i-1}X_j,\qquad \varepsilon_1=(w/2^{64})^{\rho}\binom{n}{k+2\delta+1}\Big/\binom{A^{*}-\rho}{k+\delta}.
```

For any committed words $U_i$, the following holds except with probability $\varepsilon_1$. If a polynomial $g$ of degree below $k+\delta$ agrees with $U_0+\sum_iz_iU_i$ on a set $S$ with $`|S|\ge A^{*}`$, then there are polynomials $D\ne 0$ and $P_i$ over $F$, with $\deg D\le\delta$ and $`\deg P_i<k+\delta`$, such that $DU_i=P_i$ on $S$ for every $i\ge 1$. The fractions $P_i/D$ depend only on the words and $S$, since $|S|\ge k+2\delta$.

*Proof sketch.* On a set $S'$ of $k+2\delta+1$ points, let $M_i$ be the $\rho\times\rho$ matrix of the moments of $U_i$ against the dual code. By duality, passing on $S'$ means that $\sum_j\phi_j\sum_i\psi_j^{i-1}M_i[j,\cdot]$ equals a target fixed by $U_0$. Also, a combination $\sum_i\xi_iU_i$ has a solution $(D,P)$ on $S'$ if and only if $\det\sum_i\xi_iM_i=0$. Call $S'$ *rigid* if this determinant is not identically zero in the $\xi_i$.

Specialize the matrix, row by row, to $\xi_i=\psi_j^{i-1}$. Each row lowers the rank by at most one, and does so with probability below $w/2^{64}$. On the rank that remains, $\phi$ must hit the target. So a rigid set passes with probability at most $(w/2^{64})^{\rho}$.

If every combination has a solution on $S$, then one $D$ serves them all. To see this, take the least common multiple of two least pole divisors and a generic point of their pencil, which needs $|S|\ge k+3\delta$. Otherwise some combination has no solution, and deletion and contraction find $\binom{|S|-\rho}{k+\delta}$ rigid subsets of $S$, all of which pass. Apply Markov's inequality. ∎

Theorem 1 of [the seeded pin](../short-proofs/seeded-polynomial-pin.md) gives this argument in full for the monomial basis. Its proof uses only that the multipliers span the polynomials of degree below $\rho$, so it holds for the $X_j$. [The polynomial-multiplier test](../short-proofs/reed-solomon-polynomial-multipliers.md) treats it more generally. For $\rho=1$, where the multipliers are scalars, [Jo](https://eprint.iacr.org/2026/1432) states the ratio and the count behind it.

We take $\rho=193$ and $`A^{*}=2347`$, and [compute](../../code/systems/one-proof-design/wallet_proof.py) that $\varepsilon_1=2^{-136.37}$. This is a small difference of large exponents: one set passes with probability $2^{-10735.6}$, there are $2^{12072.3}$ sets, and the divisor is $2^{1473.0}$. So the bound is steep. Lowering $`A^{*}`$ by 2 leaves 131.5 bits, and raising $k$ by 16 leaves 25.9.

The theorem is not a proximity gap, since a fraction can be far from every codeword. To use it, the prover sends $g$ in the clear, which takes 14 kB.

**The protocol.**

0. The prover commits, receives the seeds and sends $g$.
1. Challenges merge all the closing constraints and all the *glue* constraints into one claim. Glue constraints are the products and linear equations that tie the hash calls together, over a cubic extension of $L$.
2. For $l=3,\ldots,0$, sumchecks over the hash calls and the bit positions reduce the claim to one about plane $l-1$ and the committed words. They end in a product, of which the prover sends one factor. An unused AND gate holds a pad that makes this factor uniform, so no product of two pads has to be committed.
3. A *ring switch*, in the sense of [Diamond and Posen](https://eprint.iacr.org/2024/504), turns the claim on bits into one on symbols of $F$. It leaves $v=\langle\alpha,G\rangle+\langle\lambda,\mathsf{pad}\rangle$, for a combination $G$ of the rows and public weights $\alpha$ and $\lambda$.
4. The prover sends three cross terms and receives $\beta$. This gives one linear claim on $`y=G+\beta\,\mathsf{pad}+\beta^2\mathsf{msk}`$, which is opened as described next.
5. The points are divided into 26 equal *strata*, and one column is opened in each. Five more rounds, on public values, evaluate the polynomials that were sent in the clear.

**Opening the claim.** Ligero would now send $y$, which has $k$ coefficients in $K$ and takes 25 kB. We send a short polynomial over $K$ and a long one over $F$, which take 5 kB together.

Put $Y=X^{16}+X$, and split $y$ into its sixteen *parts*, $`y=\sum_{j<16}X_j\,y_j(Y)`$. Two rounds fold these parts into one, with weights $\tau_j$, and so turn the claim into one on $h=\sum_j\tau_jy_j$. The prover sends $h$, which has $k/16=98$ coefficients, and receives $\zeta\notin L$.

A claim on parts *fails* if some part is not a polynomial of degree below 98, or if the claimed value is wrong. A challenge of these two rounds is bad if it turns a claim that fails into one that holds. A round that folds $R$ parts at a time has at most $2(R-1)$ bad challenges, by Lemma 5 and Theorem 2 of [the seeded pin](../short-proofs/seeded-polynomial-pin.md).

Let $\hat{\tau}$ be dual to $\tau$, so that the $`X_{15}`$-part of $\hat{\tau}y$ is $h$. The prover writes each coefficient of $\hat{\tau}y$ in the basis $1,\zeta,\ldots,\zeta^7$ of $K$ over $F$, and puts $Y$ in place of $\zeta$. It sends the result, one polynomial $g_2\in F[X]$ of degree below $k+127$. The verifier tests the claim on $h$, tests the $`X_{15}`$-part of $g_2$ against $h$ at $\zeta$, and tests $g_2$ on the opened columns.

**Lemma B3 (the gadget).** Let $S$ and $D$ be as in Theorem B2, and let $P$ be the combination of its $P_i$ that gives $y$, so that $`\deg P<k+\delta`$. Suppose that $y=P/D$ is not a polynomial of degree below $k$ that meets the claim, and that the challenges of the two rounds are not bad. Then for all but $\delta+98$ values of $\zeta$, if the first two tests pass, $g_2$ passes at fewer than $`k+127+\delta=1887<A^{*}`$ points of $S$.

*Proof.* The field $K(X)$ is free over $K(Y)$ on the $X_j$, so fractions have parts too. The true sum $\sum_j\tau_jy_j$ has a denominator $D'$ of degree at most $\delta$. The claim holds for $h$ and, with no bad challenge, still fails for the true sum, so the two differ. So $D'h$ minus the true sum's numerator is a nonzero polynomial of degree below $\delta+98$. If $\zeta$ is not one of its roots, then $Dg_2$ differs from the packed numerator. That difference has degree below $k+127+\delta$, and vanishes wherever the test on columns passes. ∎

**Theorem B4 (soundness of the wallet proof).** The wallet proof is round-by-round knowledge sound, with no factor for a list of candidates. Its errors are $\varepsilon_1$ for the seeds, at most $2^{-132}$ in the algebraic rounds, and for the queries, with 15 bits of grinding,

```math
2^{-15}\left[\left(\frac{A^{*}-1}{n}\right)^{26}+\frac{26}{q}\right]=2^{-132.10}.
```

*Proof sketch.* Let $S$ be the set on which $g$ passes. If $`|S|<A^{*}`$, all queries must fall in $S$, and by the inequality of arithmetic and geometric means a cheater does best to spread $S$ evenly over the strata.

Otherwise Theorem B2 fixes all the $P_i/D$ before the first challenge of step 1. If one of them is not a polynomial of degree below $k$, this defect survives the folding of the rows, except at the roots that we count, and Lemma B3 applies. If all are, then the witness and pads are fixed. By Lemma B1, an invalid witness violates a closing, output, glue or public constraint. Follow that constraint through the rounds. In each, the polynomial that is sent differs from the true one, and the pads pass through with known weights. The ring switch keeps the error because it is a Moore system, and so invertible. ∎

At the Johnson radius the same queries would give 81 bits. So 51 bits of that round rest on Theorem B2, as does the round of the seeds. From the other side, Section 6 of [the polynomial-multiplier test](../short-proofs/reed-solomon-polynomial-multipliers.md) gives an attack on our gadget, in which a prover with honest rows and a false claim fits $g_2$ to as many points as it can. Here it passes at 1,687 points, and we [compute](../../code/systems/one-proof-design/wallet_proof.py) its cost as $2^{144.5}$. Better attacks may exist.

**Hiding.** We first set the Merkle digests aside, and look at the oracle proof alone. A mask hides a message only if the challenges let it move that message to any value. So call the challenges *good* if they meet the conditions in Section 3 of [the page on masked proofs](../zero-knowledge/masked-proof-hiding.md), read at our shape, which has one hash call for each coefficient. These say that $\beta$, the weights of the four unused AND gates and that of a spare coefficient are nonzero, that no weight is divided by zero, that $\zeta\notin L$, and that two families of weights span $K$. Let $`\Lambda_0,\ldots,\Lambda_3`$ be the Lagrange polynomials on $\mathrm{GF}(4)$. Up to a common factor, the families are as follows.

- (R1) The 256 products $`\Lambda_d(x)\,\mathrm{eq}(r_1\ldots r_6,c)`$ span $K$ over $\mathrm{GF}(2)$. Here $x$ is the last challenge that folds the rows before the ring switch, and the $r_i$ are the last layer's challenges for six bits of the call's index.
- (R2) The 16 products $`\Lambda_d(x')\Lambda_{d'}(x'')`$ span $K$ over $F$, where $x'$ and $x''$ are the last two challenges that fold the rows after it.

**Theorem B5 (hiding of the wallet proof).** Give the verifier all of $y$, in place of the messages that open it and those of the five rounds on public values.

- (a) On good challenges, this view of a prover with a valid witness is uniform subject to the verifier's equations: the claim on $y$, and the agreement of $y$ and $g$ with the opened columns. The messages left out can be computed from it, so the real view is also independent of the witness.
- (b) Uniform challenges fail to be good with probability below $2^{-61}$.

*Proof.* (a) Given a view, solve for the masks in order. Each step inverts an affine map of fresh masks that is onto, with fibers whose size does not depend on the witness. Solve for the pads in the unused AND gates from the four factors, for the ring switch's masks from its vector by (R1), and for each pad from its message. Then solve for one low coefficient of 16 rows from the first cross term by (R2), and for two spare coefficients from the other two. Next move $y$ to any value off one place by $\mathsf{msk}$, adjusting that place and the two spare coefficients so that the cross terms stay. The claim on $y$ fixes the place that is left. Last, solve for the other low coefficients from the opened columns, and for $U_0$ from $g$. Theorem 5 of that page writes out each step for two calls per coefficient, and the steps are the same for one.

(b) The weight of the spare coefficient starts, at the ring switch, as a nonzero polynomial of degree 2 in its challenges. Each of the four later folds of the rows keeps it nonzero, except at four roots at most (test (N4) of that page). The other weights that must be nonzero, and the common factors, are products of nonzero polynomials in single challenges. All these polynomials vanish with probability below $2^9/q$. The challenge $\zeta$ lies in $L$ with probability $2^{-64}$.

For (R1), let $\mathcal{U}$ be the span of the values $`\mathrm{eq}(r_1\ldots r_5,\cdot)`$. It has dimension 32, except with probability $2^{-95.9}$, by Lemma 3(c) of that page. Map $\tau\in\mathcal{U}^4$ to $`\sum_d\tau_d\Lambda_d(x)`$, and let the kernel have $N$ nonzero elements. A nonzero $\tau$ maps to zero for at most 3 values of $x$, so $N$ has mean below 3. The image $\mathcal{V}$ has an annihilator of $N+1$ elements under the trace form. If $\mathcal{V}+r_6\mathcal{V}\ne K$, then $r_6$ is zero or a ratio of two nonzero elements of the annihilator. That has probability at most $1/q+\min(1,N^2/q)\le 1/q+N2^{-64}$, whose mean is below $1/q+3\cdot 2^{-64}$.

For (R2), let $x'\notin L$, which fails with probability $2^{-64}$. Then $x'$ has a minimal polynomial $\mu$ of degree 8 over $F$, and the $\Lambda_d(x')$ span the values at $x'$ of the polynomials of degree at most 3. By Euler's formula for the dual basis, the annihilator of that space under the trace to $F$ is the same space divided by $\mu'(x')$. So if (R2) fails, there are polynomials $g_0\ne 0,g_1,g_2,g_3$ of degree at most 3 with $`g_{i+1}(x')=x''g_i(x')`$. The polynomials $`g_{i+1}g_j+g_{j+1}g_i`$ have degree below 8 and vanish at $x'$, so they are zero. Hence $g_i=(a/b)^ig_0$, for $g_1/g_0=a/b$ in lowest terms. Then $b^3$ divides $g_0$, and $a^3$ divides $g_3$ or $a=0$, so $a$ and $b$ have degree at most 1. Thus $x''=a(x')/b(x')$ is one of fewer than $2^{49}$ values.

The total is below $5.01\cdot 2^{-64}$. ∎

If Keccak-f is an ideal permutation, a simulator can sample this view and program 26 leaf digests. Take the model and layout hypotheses of Lemma (programmed leaves) in B.1 of [the page on short hash-based proofs](../short-proofs/short-hash-proofs.md). For $N_p$ attempts that make $N_h$ calls, beside $Q$ other classical calls, that lemma bounds the simulator's error by $(2QN_p+N_h^2)2^{-256}$.

But a batch runs the real code of Keccak, which no simulator can program. So we also make the digests hide by themselves, whatever the hash. The prototype hashes a column $\mathsf{col}$ as a *coset column* $(s,\mathsf{col}+Hs)$. Here $s$ is 640 fresh bits, and the *key* $H$ is a fresh uniform Hankel matrix, sent before any challenge.

**Theorem B6 (coset columns).** Soundness holds for every key. For hiding, let the prover use true randomness and take least nonces, under a cap, and let it test *early*: it tests each challenge before sending the words whose hiding depends on it, and aborts if the challenges are not good. Then, with any function in place of Keccak-f, $N_p$ attempts are witness indistinguishable up to

```math
\sqrt{2N_pn2^{-384}}=2^{-183.6}\sqrt{N_p}.
```

*Proof.* The map from the hashed pair back to $\mathsf{col}$ is a universal hash, and $\mathsf{col}$ is uniform. So the distribution of a digest given its column has mean $\chi^2$-divergence at most $2^{256-640}$ from its marginal distribution. That bounds the relative entropy, which adds over the columns and attempts. With digests drawn from their marginals, Theorem B5 makes the view independent of the witness. Pinsker's inequality gives the bound. ∎

Theorem 10 of [the page on masked proofs](../zero-knowledge/masked-proof-hiding.md) treats the same construction in more detail, and gives the game. An unbounded adversary adaptively names a statement and two valid witnesses for each attempt. One secret bit picks the witness in all attempts, and the adversary sees the key, all digests, the opened salts and the messages up to the end or the stop. A coset column is a [Halevi–Micali](https://doi.org/10.1007/3-540-68697-5_16) commitment, here with one key for all columns, as [Chapter 8](../../08-zero-knowledge.md) explains.

Theorem B6 takes 4.4 MB of true randomness per proof, mostly for the salts $s$. Reading it from the operating system means trusting that generator, and can leak the witness if its bytes are ever replayed. This is the reset attack that [Canetti, Goldreich, Goldwasser and Micali](https://eprint.iacr.org/1999/022) study, applied to our prover.

The prototype uses seeded randomness instead. It draws from one-block calls of SHAKE128 on a seed, fresh bytes and a digest of the format, the code and the witness. It tests early by the nonce rule in Section 3 of the page on masked proofs, taking the least nonce whose challenges pass. This seeded proof is zero knowledge in the ideal-permutation model, under the hypotheses above. By Theorem 11(a) there, it is witness indistinguishable if those calls are a PRF and the digest resists collisions, provided that the prover is deterministic in its input and draws, that the seed or the fresh bytes are uniform, secret and used nowhere else, and that fresh bytes do not repeat. If they do, it shows which attempts had the same witness.

The PRF is used under many keys at once. Model it as a random function, with $u$ hidden words of 256 bits. As in step (1) of the proof of Theorem 14(a) there, Lemma 12 of that page then prices this step at $4T\sqrt{u}\,2^{-128}+2Cu2^{-256}$, for $T$ evaluations in superposition and $C$ classical ones in all, counting the provers' and those made after the last attempt. For $2^{40}$ attempts with one hidden word each, we [compute](../../code/systems/one-proof-design/hiding.py) $2^{-42}$ at $T=2^{64}$ and $2^{-87}$ at $C=2^{128}$, where Theorem B6 gives $2^{-163.6}$.

The prototype's prover takes 56–59 ms (Appendix H), plus 6 ms to compute the witness and check its own proof.

### The batch

We compile the wallet proof's verifier to a straight-line program. It has 576 Keccak-f calls, wires that carry field elements, and 506 *hints*, which are free words that the constraints fix.

The batch commits only to the inputs of the calls and to the hints, with the commitment of the recursive step (below). Everything else is followed by sumcheck. The outputs of the calls come from 24 uncommitted layers, one for each round of Keccak-f, and the wires come from five uncommitted stages of products. At each stage we group the products by a vertex cover, a set of wires that holds a factor of each, so that the prover sends only one factor's value. The verifier defers no claims.

**Theorem B7 (soundness of the batch).** Every round errs with probability at most $2^{-132}$, and an accepted batch with no bad challenge yields, for each slot, a string that the wallet proof's verifier accepts on that slot's item.

*Proof sketch.* The committed array is fixed before the challenges, by Lemma B8 or by unique decoding. A false constraint makes the first claim false, and the rounds keep it false. It splits into a claim on inputs and a claim on outputs. The second runs down the layers to the inputs, and a random merge of the two stays false if either was. Finally, [a mechanical check](../../code/systems/one-proof-design/steps/slots.py) of the program shows that every input lane is either tied by a constraint or made of proof bytes, and that every hint has one solution. ∎

An aggregator admits a wallet proof by computing its part of the batch's witness, on the very copy that it will later prove. So admission and the constraints are the same predicate, and an attempt at a batch of admitted proofs fails only if its prover has to refuse a challenge. That has probability below $2^{-58}$, almost all of it for one of 48 challenges to lie in $L$ (Section 3 of [the page on completeness](honest-prover-completeness.md)), and the prover then starts again under a fresh salt. With admission, a batch of 1,024 takes 2.1 ms per slot, and a batch of 128 takes 2.9 ms.

### The recursive step

Every proof above a batch says that some lower proofs verify. A verifier mostly hashes and multiplies, so we write it as a *program*: a list of BLAKE3 calls, quadratic constraints over $K$, and claims about public tables. A recursive step proves many runs of one program. Its own verifier is compiled to such a program in turn, and a validator interprets those same constraints outside the circuit.

A format's digest $\mathrm{FD}$ starts its transcript and keys its Merkle trees. A program holds the $\mathrm{FD}$ of its child's format as a constant, or, in the universal form of Lemma B10, those of the formats among which it selects. Every oracle call carries its kind and its rank in BLAKE3's counter. A call that draws a challenge holds the number of its round.

Programs speak of *forms*, which are $K$-linear combinations of $\mathrm{GF}(2)$-linear functions of the committed words. A constraint says that a sum of products of forms is zero. A *claim* says that

```math
\langle T,\ x^7\otimes\cdots\otimes x^0\rangle=\mathsf{val}
```

for forms $x^i$ and $\mathsf{val}$ and a numbered public table $T$. The table holds either a program's coefficients or the linear maps of one plane of Lemma B1, in which case we call it a *gate table*.

The prover commits to its bits as 32-bit symbols. It checks the hash calls by the four layers of Lemma B1, proves the claims and constraints by sumcheck, and batches the results. It then opens the commitment by a ring switch, as in [Diamond and Posen](https://eprint.iacr.org/2024/504), and by folding and switching codes level by level, as in [Novakovic and Angeris](https://eprint.iacr.org/2025/1187)'s Ligerito, with stratified queries. Large steps run the four layers on bits *packed* into field elements, which is faster. Small ones use *plain* sumchecks over bits, which send fewer bytes.

**Fixing the committed array.** A few opened columns show only that the committed word is close to an array of codewords, and near the Johnson radius there may be several such arrays. We need to single one out before the other challenges are drawn.

A *fold* halves an array, replacing its halves $U^0$ and $U^1$ by $U^0+zU^1$ for a challenge $z$. As $z$ varies, the folds of one array trace a line. Before the first fold we ask for some evaluations outside the code's domain, the *pins*. For all but a few $z$, the close arrays that fit those answers will then lie on a single line, and that line is the array that we extract.

**Lemma B8 (pinned folds).** Let an interleaved code be folded $R$ times and then queried at $N_q$ positions. Let $A_0^2>n(k-1)$, and let at most $\Lambda$ arrays agree with any word on $A_0$ positions. For integers $d_1$ and $d_2$, put $A=A_0+Rd_1$, and suppose that $A-2Rd_1\ge k$. Before the first fold, draw $p$ pins, each of degree $\nu$ in its random point. The prover answers each for both halves of the array, and the pins are carried through all the folds. Put

```math
\theta=\sum_{i\le R}\left((q\Lambda/d_2)^3(\nu/q)^p\right)^{1/i}.
```

Then the round errors are $\theta$ for the pins, $(n/d_1+d_2+2)/q+\theta$ for each fold, and $((A-1)/n)^{N_q}+1/q$ for the queries. The extracted array is fixed once the pins are answered.

*Proof sketch.* At one fold there are at most $q\Lambda$ pairs of a challenge and a close array. Suppose that no line holds all but $d_2$ of those that fit the pins. Then in $d_2^3$ of the $(q\Lambda)^3$ triples, the third array differs from the line through the other two by a nonzero array on which every pin vanishes. Markov's inequality bounds this event. At fold $i$ it depends on $i$ rounds of challenges, and spreading it over them gives the $i$-th root.

A position where the line and the word differ agrees after the fold for at most one challenge. So, outside $n/d_1$ challenges, a fold raises the agreement by at most $d_1$. Decode from the last fold back to the first. ∎

Lemma 3 and Theorem 1 of [the page on folded proofs](../short-proofs/folded-tower-openings.md) give the argument in full. At the first level, our pins fix two coordinates to $(\omega,\omega^2+\omega)$, with a different $\omega$ for each pin. A nonzero array has degree at most 3 in $\omega$, so there $p$ is the number of pins less 3. Section 4 of that page treats these as *coded samples*. The block proof's first level has $k=3840$, $n=2^{21}$, 14 pins and 24 queries.

**Passing tables upward.** A child's verifier needs the values of its tables at its challenges. The parent takes each value as a hint, with a claim that the hint is right. It merges the claims of all its runs, and reduces them to one point by a sumcheck over the tables' index. That leaves one value for each table, which is itself a claim for the next rank.

**Lemma B9 (deferred tables).** Suppose that a claim of some run is false, and that no challenge is bad. Then the parent's verifier rejects, or it is left with a false value of a table or of a form. So no statement needs to hold an accumulator, and only the last verifier, outside the circuit, evaluates tables.

*Proof.* A false claim makes the eq-weighted sum of the errors, over all runs and claims, nonzero. The multilinear extension of a tensor is the product of those of its factors, so a claim's term has degree at most 8 in each bit of the run's index. If the sumcheck ends with true values of the tables, then a factor, a claimed value or a constraint's sum is false, and each of these reduces to forms. ∎

One evaluation of the gate tables thus vouches for the hash calls of every recursive step. [A program](../../code/systems/one-proof-design/steps/gates.py) expands those tables and checks by propagation that they force BLAKE3's compression.

**One program for several formats.** To hide which format a child has, its parent must be able to verify any of them.

**Lemma B10 (universal form).** Formats that are padded to one shape are verified by one program. It has bits $\eta_i$ with $`\eta_i\sum_{j<i}\eta_j=0`$ and $\sum_i\eta_i=1$, and it uses the digest $`\sum_i\eta_i\mathrm{FD}_i`$ and the tables $\sum_i\eta_iT_i$.

*Proof.* The constraints force exactly one $\eta_i$ to be 1, so the digest and tables are those of format $i$. ∎

### Merging and closing

The tree above the batches is built from a few kinds of program.

- A *merge* verifies its children and exports the digest of their statements.
- A *cut* reads a hidden bit for each item of a batch, 0 for dead. It exports $cd$, which hashes the bits with the list's digest, and the fingerprint $\pi=\prod(\gamma+\text{item})^{\text{bit}}$ in $\mathrm{GF}(2^{256})$.
- A *product* multiplies its children's fingerprints under further bits, and hashes those bits with the children's values $cd$.
- A *list step* cuts lists without verifying the proofs under them, and a *join* verifies a list step and a merge on the same digests. These two let batches be merged early, before $\gamma$ is known.

The close makes two passes. First the digests go up the tree, and the block prover commits to the last one as $Cm$. The challenge $\gamma$ is the digest of a chain of 32 calls under a tag of their own. The first three blocks hold the digest of the block's list, $Cm$, and the shift and key of Theorem B14, and the other 29 hold numbered constants. Then the steps that depend on $\gamma$ are proved. Each holds $\gamma$ in its statement, and verifies under the same value those of its children that depend on it. The block proof tests that $Cm$ opens to the last digest, and that the fingerprints below it multiply to $\pi$. Validators compute $\gamma$ and $\pi$ for themselves, from the transactions and the 160 bytes of $Cm$, shift and key that come with the block proof.

The prototype has four *classes* of subtree: 4 batches of 128 slots, 16 batches of 1,024, 512 batches of 1,024, or a join over 256 early merges of 16. Each class ends in a product of one run, and the four are padded to one shape. A universal step takes four subtrees, its *parts*, and the block proof verifies that step. So there are at most six steps above a batch, and room for $4\cdot 256\cdot 16\cdot 1024$ items, or 16.8 million, under the same 61 kB. These are slots, live or dead: the rules of Appendix D admit half as many cells in a block. [Our tests](../../code/systems/one-proof-design/steps/test.out) close blocks of every class and of four parts, on small shapes. At full size the largest close has 4.2 million items in one part, all copies of 4,096 wallet proofs.

These programs are sound only if they are put together properly. The registry of a branch (a version of the consensus rules) is *well typed* if the following hold.

- Cuts read a fixed batch format, and products read cuts, products or joins. Merges read batches, merges or block proofs. The universal step reads cuts, products or joins of one run and one shape, and the block proof reads the universal step. A list step follows a merge of batches. Products, the universal step and the block proof read no child with extra words in its statement, and outside history proofs a verified child has lower rank than its parent. The block proof has one run, and it alone among recursive steps is masked.
- Under a join, the list step and the merge have equal numbers of runs and no extra words in their statements, at every level down to one batch format.
- Among batches and merges, each pair of a rank and a statement's length has one format, and one format is the block proof.
- Each table number names one program and no gate table, and a format's own number names its own program.
- No rank is one of the tags of the close's digests, and no program makes a call under the tag of $\gamma$.
- All formats grind 4 extra bits, and $\gamma$ reads the key and shift of Theorem B14 whenever $Cm$ uses them.

The conditions matter. If a product may read a list step, for example, a forged item with no wallet proof behind it reaches the block proof. A [test at setup](../../code/systems/one-proof-design/steps/types.h) accepts the prototype's registry, and refuses that one and the 31 other ill-typed registries in [our tests](../../code/systems/one-proof-design/steps/test.out). It reads how the formats fit together, and not what their programs check. A program with one check deleted passes it and admits a forgery, or a second list under one $Cm$, and a last verifier that skips its claims admits one too. So the registry and the last verifiers must be fixed by their digests (Appendix H). The next two results say that the conditions suffice, if the programs are correct.

**Theorem B11 (soundness of a step).** Take a format of a well-typed registry. Let its program pass [a mechanical check](../../code/systems/one-proof-design/steps/census.py): each word has one place, each hint has one defining constraint, and the claims' forms fit in the cube that indexes the constraints. Let its commitment be sized so that Lemma B8, or unique decoding, gives errors of at most $2^{-132}$ after grinding, as the prototype's are (see below). Then every round error is at most $2^{-132}$. From a step that is accepted with true table values and no bad challenge, a straight-line extractor gets a committed array in which every run holds inputs that pass the child's verifier.

*Proof sketch.* Lemma B8, or unique decoding, fixes the array. If a run's inputs fail, then one of its hash calls, constraints or claims is false. Follow that one through Lemmas B1 and B9 to a false claim on the array, which the opening rejects. ∎

An aggregator needs the converse, that one bad child cannot spoil its parent. It admits a child by running the parent's own constraints. So admitted steps of one format can be merged or covered, unless the prover meets a challenge that it cannot use or finds no nonce. For uniform challenges we [compute](../../code/systems/one-proof-design/steps/refusals.py) that one attempt stops with probability $2^{-44.6}$ if the layers are packed, and at most $2^{-91}$ if they are plain. The prover then starts again under a salt, in a committed word that no form reads. Appendix D says what more this needs as a claim about the ledger.

**Lemma B12 (fingerprint).** Take a well-typed registry. Suppose that the block proof is accepted, and that it and every step below it have valid witnesses. Then, barring collisions, every item on the block's list is an item of an accepted batch. The error is $N_s/2^{256}$ for each try at $\gamma$, where $N_s$ is the larger of the number of slots and the list's length.

*Proof.* The kinds of item have distinct tags, and the collisions excluded include those of the list's hash. So $Cm$ has one reading, which fixes all items and bits before $\gamma$. Distinct multisets give distinct monic polynomials in $\gamma$, of degree at most $N_s$. ∎

So, under the heuristic, a block proof whose tables the validator has evaluated yields a cell's witness for each listed item. Checking it takes 10 ms, plus 15 ns per item and the hashing of the items themselves. Cuts are made only at the close, by one party or by a group that restarts if any member defects.

### Hiding the tree

The block proof's sumcheck messages would give away the classes, the tree and the dead items. So they are sent under one-time pads, to which the prover has committed. The verifier can then no longer run its checks as they stand. Say that it would test $a+b=c$, but sees $a+r_1$, $b+r_2$ and $c+r_3$. In a binary field the test becomes a claim about the pads, that $r_1+r_2+r_3$ is the sum of the three words seen. We call the difference between the two sides a *residual*, and the prover must show that it is zero. The verifier keeps each value as a public part plus a linear form in the pads. Where it multiplies two padded words, it needs the product of their pads, which is committed too.

The commitment and the masks are those of the block proof in Section 4 of [the page on masked proofs](../zero-knowledge/masked-proof-hiding.md), and we use Lemmas 1 to 3 of that page. What differs is the program above them: one run, plain layers, and claims about tables in place of a product tree.

**The table.** Let $\mathbb{E}=\mathrm{GF}(2^{32})$, with a basis $\theta_0=1,\ldots,\theta_{31}$. There are 128 rows $U_i$ over $\mathbb{E}$ and one row $`U_{*}`$ over $K$, each with $k=3840$ *places*, and $`U_i(c)=\sum_l\theta_lu_l(i,c)`$ for bits $u_l$. Place $c$ is the coefficient of a polynomial $X_c$ of degree $c$ over $\mathrm{GF}(2)$, with $X_0=1$, and the $n=2^{21}$ points lie in $\mathbb{E}$. The places form 15 *segments* of 256. The first four are the *low* places, the next ten hold the program's hash calls and words, and the last has 192 *pad* places and 64 *ring* places. The rows $U_i$ are uniform at the low, pad and ring places, and all of $`U_{*}`$ is uniform.

The program's constraints are laid out as *terms* $`j<2^m`$, with $m\le 30$. A term has forms $`\mathsf{a}_j,\mathsf{b}_j,\mathsf{c}_j`$, and a constraint says that $`\sum(\mathsf{a}_j\mathsf{b}_j+\mathsf{c}_j)`$ vanishes over a run of terms. A fourth list of forms $`\mathsf{d}_j`$ holds the values and factors of the claims. The program also has uniform *mask words*, which are the *word pads* and a pair $(r_a,r_b)$. It has a *product word* for $(r_a,r_b)$ and for each pair of word pads that the verifier multiplies.

**The protocol.** A round sends the coefficients of its polynomial that the claim does not fix.

0. The prover commits. Challenges give 14 pins $\eta_j$, and the prover sends a value and a slope for each, in the clear.
1. Four plain layers check the hash calls. Each ends in a pair that the verifier multiplies, passes a claim to the layer below, and keeps a claim on committed bits.
2. The claims about tables are merged and reduced to one point, as in Lemma B9. Challenges give weights to the constraints. The prover sends the weighted sum of their errors and the factors of the claims, and sends each partial product of factors again under a *fresh pad*. All words of steps 1 and 2 are padded by word pads.
3. The four kept claims are sent anew. A challenge merges them with the residuals so far, the factors and the constraints into $`\sum_jw_j(\mathsf{a}_j\mathsf{b}_j+\mathsf{c}_j)+w'_j\mathsf{d}_j`$.
4. Rounds fold the terms to a point $\nu\in K^m$. The prover sends the folded $\mathsf{a}$ and $\mathsf{b}$ in the clear, and the folded $\mathsf{c}$ and $\mathsf{d}$. Further rounds reduce the forms to committed bits.
5. Eleven rounds and six values join all the claims. They leave weights $\xi(i,c)$, and the prover sends $`\mathsf{s}_l=\sum\xi\,u_l`$ for $`l<32`$, in the clear. Challenges $`\sigma_0,\ldots,\sigma_{31}`$ give the claim $\langle\alpha,U\rangle$ with $`\alpha=\sum_j\sigma_j\xi^{2^j}`$.
6. Seven rounds fold the rows at $z_1,\ldots,z_7$, with 14 slopes in the clear from the second round on. Put $`\zeta_i=\mathrm{eq}(z_1\ldots z_7,i)`$, $`\alpha'=\sum_i\zeta_i\alpha(i,\cdot)`$ and $\psi=\sum_i\zeta_iU_i$. A challenge adds in the three residuals of steps 4 and 5, which leaves a public $v$ and a public form $\lambda$ on the pad places. The prover sends $e_0$, $e_2$ and 14 last slopes in the clear, and a challenge $z$ folds $`U_{*}`$ in:

```math
e_0=\langle\alpha',\psi\rangle,\qquad e_2=\langle\alpha'+\lambda,\psi+U_{*}\rangle,\qquad\chi=(1+z)\psi+zU_{*},\qquad\alpha''=(1+z)\alpha'+z\lambda.
```

7. The upper levels of the commitment, with unsalted trees, prove the claim on $\langle\alpha'',\chi\rangle$, and $t=24$ columns of the table are opened after the second root. All of this is in the clear, draws no randomness and, apart from the columns, reads only $\chi$ and public values.

The words of steps 3 to 6 that are not in the clear are padded by $`U_{*}`$, the $i$-th at pad place $i$. One of the six values of step 5 is there only to mask $\mathsf{s}$. It puts $`\xi(i,c)=\xi_0\,\mathrm{eq}(r',i)\,\mathrm{eq}(r'',c)`$ at the ring places, where $r'$ and $r''$ make up 13 separate challenges of steps 4 and 5 and $\xi_0$ is a product of three more.

A pin has 7 row coordinates, 17 place coordinates and a last coordinate $`\eta_j^{*}`$. The ninth and tenth place coordinates are the constants $(\omega,\omega^2+\omega)$ of Lemma B8, which lie in $\mathbb{E}$, and the others are challenges. Write $h[j]$ for the multilinear extension of a row $h$, padded with zeros, at the place coordinates, and $`R_j=(U_i[j])_i`$. The value and the slopes at $\eta_j$ are those of the table $`(1+\eta_j^{*})R_j+\eta_j^{*}U_{*}[j]`$ as it is folded, and the last slope is $`\psi[j]+U_{*}[j]`$.

We give the verifier more than this. Its *view* holds all of $\chi$, the $R_j$ and the $`U_{*}[j]`$, from which it can compute the values, the slopes and the upper levels.

**What the program must satisfy.** These conditions can be read off the program.

- (M1) The program's calls and words lie in the ten middle segments, and steps 3 to 6 pad at most 192 words. Mask words and product words lie in no hash call.
- (M2) A form that reads a mask word or a product word is that word alone. A term whose $\mathsf{a}$, $\mathsf{b}$ or $\mathsf{c}$ does so is a constraint of its own, which says that a product word is the product of its pair. Every product word has such a term. The words $r_a$ and $r_b$ occur in one such term, $j_0$, as its $\mathsf{a}$ and $\mathsf{b}$.
- (M3) The values and factors of the claims read no mask word or product word. Each padded word of steps 1 and 2 has its own word pad, and the pads and the products that the verifier uses are further forms $`\mathsf{d}_j`$.

**The tests.** They read only the challenges.

- (T1) $\mathrm{eq}(\nu,j_0)\ne 0$, and $`z\notin\{0,1\}`$.
- (T2) The pairs $`(\xi(i,c),\alpha'(c)\zeta_i)`$, over all rows and ring places, span $K^2$ over $\mathrm{GF}(2)$.
- (T3) The $\zeta_i$ span $K$ over $\mathbb{E}$.
- (T4) The map that takes a row $h$ over $\mathbb{E}$, supported on the low places, to its values at the distinct opened points and its values $h[j]$ is onto.

The *early* prover takes least nonces, under a cap, and stops before the first word that a failed test guards. It tests (T4) with no opened points before step 0's words, $\mathrm{eq}(\nu,j_0)\ne 0$ before $(\mathsf{a},\mathsf{b})$, that the $\xi$ at the ring places span $K$ before $\mathsf{s}$, (T2) and (T3) before $e_0$, $`z\notin\{0,1\}`$ before anything that reads $\chi$, and (T4) before the columns. An input is *valid* if its hash calls are true and its constraints and claims hold.

**Theorem B13 (mask).** Let the program meet (M1)–(M3).

- (a) Under the hypotheses of Theorem B11, the format is sound as stated there.
- (b) On challenges that pass (T1)–(T4), the view of a prover with a valid input has a distribution that depends only on the statement and the challenges, and can be sampled from them. However the challenges are computed from the messages before them, the early prover's messages, up to its end or its stop, have the same distribution for all valid inputs of a statement.
- (c) Uniform challenges fail a test with probability below $2^{-87}$.

*Proof.* (a) Lemma B8, with eight folds, fixes the rows and $`U_{*}`$ once the pins are answered, and so fixes all pads. Columns are read as symbols of $\mathbb{E}$, so the fixed rows lie over $\mathbb{E}$. If a product word is wrong, a constraint is false. Otherwise each value that the verifier keeps is the one that it would have kept on the words less their pads. So wherever the verifier of Theorem B11 would reject, a residual is nonzero. The challenges of steps 3 and 6 keep a false claim or a nonzero residual false, except at the roots counted under *Errors by round*. This leaves $`v\ne\langle\alpha',\psi\rangle+\langle\lambda,U_{*}\rangle`$. The quadratic $`Q(Z)=\langle\alpha'+Z(\alpha'+\lambda),\psi+Z(\psi+U_{*})\rangle`$ then differs from $e_0+(v+e_2)Z+e_2Z^2$ for any words sent, since $Q(0)+Q(1)\ne v$. So the claim on $\chi$ is false for all but two $z$, and the opening rejects it.

(b) Fix passing challenges and a valid input. We show that seven pieces of the view are jointly uniform, by Lemma 1 of the page on masked proofs. For each piece in turn, we shift masks that move it over its whole range and fix the pieces before it. The weights of steps 3 to 6 depend only on the challenges and piece 1.

1. *The words of steps 1 and 2.* Shift the word pads, and recompute the product words. The true words read hash calls, values and factors, and so no mask, by (M1) and (M3). The one exception is the sum of the constraints' errors, which is 0.
2. *The pair $(\mathsf{a},\mathsf{b})$.* Shift $(r_a,r_b)$. By (M2) this moves the pair by $\mathrm{eq}(\nu,j_0)\ne 0$ times the shift.
3. *The pair $(\mathsf{s},e_0)$.* Shift the $U_i$ at the ring places, which no form reads. The bit $u_l(i,c)$ moves $`\mathsf{s}_l`$ by $\xi(i,c)$ and $e_0$ by $`\alpha'(c)\zeta_i\theta_l`$. By (T2), the bits with $l>0$ reach any $`\mathsf{s}_l`$, and then those with $l=0$ reach any $`(\mathsf{s}_0,e_0)`$.
4. *The padded words of steps 3 to 6.* Shift $`U_{*}`$ at the pad places. No true word and no earlier piece reads $`U_{*}`$.
5. *The row $\chi$ at the pad places.* Shift the $U_i$ there, where $\xi$, $\alpha$ and all the weights of steps 3 to 5 vanish. This moves $\chi$ by $1+z$ times a combination of the $\zeta_i$, which reaches everything by (T1) and (T3).
6. *The opened symbols of the $U_i$, with the $R_j$.* Shift the $U_i$ at the low places, where the weights vanish too, and apply (T4) to each row.
7. *The row $\chi$ elsewhere.* Shift $`U_{*}`$ off the pad places, which moves $\chi$ with the factor $z\ne 0$.

The rest of the view follows from the pieces. The formula $`U_{*}=(\chi+(1+z)\psi)/z`$ gives the $`U_{*}[j]`$ and the opened symbols of $`U_{*}`$. Each round keeps a true claim true and the product words are right, so all residuals vanish and $v=Q(0)+Q(1)$. Hence $(z+z^2)e_2=\langle\alpha'',\chi\rangle+e_0+zv$, which gives $e_2$. A sampler draws the pieces and computes the rest.

For the early prover, Lemma 2 of that page asks for the same distribution on each passing prefix of the challenges. Once the columns are sent, we have just shown it. From $e_0$ until then, take $t=0$, and any passing $z$ if $z$ is yet to come. Before $e_0$, sweep as much of pieces 1 to 4 as has been sent, where $\mathsf{s}$ alone needs only the span of the $\xi$. Then move the $R_j$ and the $`U_{*}[j]`$ by shifting all rows at the low places, using (T4) with no opened points.

(c) *Test (T4).* Fix the opened points, at which $X_0,\ldots,X_{23}$ interpolate any values. Add the pins in turn. For each, take a low segment on which its two constant coordinates have a nonzero weight; the four weights sum to 1. The rows on that segment that the earlier evaluations kill have codimension at most $24+4\cdot 13=76$ over $\mathbb{E}$. By Lemma 3(d) of that page, their values at the first eight place coordinates fill $K$, except with probability $29.01\cdot 2^{-96}$. The last seven place coordinates multiply these values by a factor that vanishes only if one of them is 1. With (T1) and the $`\eta_j^{*}`$, which the prover also requires to differ from 1, these events add $(98+30+2+14)/q$.

*Test (T3).* A challenge enlarges a proper nonzero $\mathbb{E}$-subspace of $K$ unless it lies in $L$. Three steps lead from dimension 1 to 4, so five of the seven challenges would have to lie in $L$.

*Test (T2).* At the ring places $`\alpha'(c)=\Lambda(\mathrm{eq}(r'',c))`$, where

```math
\Lambda(x)=\sum_{j<32}\sigma'_jx^{2^j},\qquad\sigma'_j=\sigma_j\,\xi_0^{2^j}\prod_{i\le 7}\left(1+z_i+(r'_i)^{2^j}\right).
```

The factors beside $\sigma_j$ are all nonzero except with probability $(3+7\cdot 32)/q$, and then $\Lambda$ has uniform coefficients. Summing over subcubes of $i$ and $c$ turns the pairs into $`(\xi_0\mu'\mu'',\ \mu_z\Lambda(\mu''))`$, where $\mu'$ and $\mu_z$ are the same multilinear monomial in $r'$ and in $z_1,\ldots,z_7$, and $\mu''$ is one in $r''$. If these do not span $K^2$, some nonzero form $\mathrm{Tr}(y_0x+y_1x')$ kills them all. Let the 16 monomials in four coordinates of $r''$ be independent over $\mathrm{GF}(2)$, and likewise the 32 monomials in $z_1,\ldots,z_5$. By Moore's determinant, $\Lambda$ takes the 16 to independent uniform words. So a form with $y_1\ne 0$ puts 32 independent conditions on each of them, and holds with probability $2^{-512}$, while there are $2^{256}$ forms. Lemma 3(c) of that page covers the case $y_1=0$ and the two independences, at $2^{-95.9}$ each.

The total is below $410\cdot 2^{-96}$. ∎

[A script](../../code/systems/one-proof-design/hiding.py) adds up these terms, and evaluates (T2)–(T4) at this shape on sample challenges. The searches for nonces fail with probability below $2^{-91}$, so an attempt stops with probability below $2^{-87}$ in all. Lean proves (a), up to the program's constraints, and the first sentence of (b) for this protocol over the field of $2^{128}$ elements, for any program and any shape of the levels that pass decidable checks, which include (M1)–(M3). These are [`safeMX`](../../lean/shared/recursive-ledger/TowerProofs/MaskedVerifier.lean) and [`hides`](../../lean/shared/recursive-ledger/TowerZeroKnowledge/BuiltNodeHiding.lean). There the upper levels are replaced by $\chi$, as in our view. For a stopped attempt Lean covers the messages up to the first challenge that no later ones can make pass, which can be fewer than the early prover sends. A toy program passes the checks in the kernel and has [an honest table](../../lean/shared/recursive-ledger/TowerZeroKnowledge/MaskedWitnessInstance.lean) for a statement that the zero table does not meet. Lean exhibits no challenges on which its view is released. The prototype's block proof [passes these checks](../../code/systems/one-proof-design/steps/lean.out), in a compiled run.

If the challenges fail a test, the prover starts again with new masks. A prover may also test late, by finishing an attempt and discarding it if a test failed. If its searches for nonces are capped, it releases the same bytes as the early prover, and differs only in the time that it takes. The prototype's prover tests late.

**The digests.** It remains to hide what the digests show. Columns are hashed as in Theorem B6, as 33 words under a key of 37. In the same way, $Cm$ is the hash of $(s,cd+\kappa+Hs)$, where $s$ is 640 fresh bits, and the key $H$ and the *shift* $\kappa$ are fresh and public. The commitment, key and shift take 160 bytes. The block proof has one format, and its statement is a function of the block's list and those bytes. No column's hash reads its key or the transcript, and the hash in $Cm$ reads neither $H$ nor $\kappa$.

An *attempt* of the block prover draws $H$, $\kappa$ and $s$, computes $\gamma$, proves the lower steps that depend on $\gamma$, and runs the early prover on the result. It stops if a lower prover aborts, which includes making a proof that its parent refuses. Its *record* is the 160 bytes, the key and all digests of the columns, the opened salts, and the messages up to the end or the stop.

**Theorem B14 (hiding for any hash).** These changes leave the round errors and Lemma B12 as they were. Take any hash functions and true randomness, and let the block proof's program meet (M1)–(M3). An unbounded adversary adaptively names, for each of $N_b$ attempts, a list and two valid choices of classes, tree and dead items for it. A secret bit picks the choice for every attempt, and the adversary sees the records. Its advantage is at most

```math
\sqrt{2N_b(n+1)2^{-384}}+2N_b\varepsilon_2<2^{-180}\sqrt{N_b}+2N_b\varepsilon_2,
```

where $\varepsilon_2$ bounds the probability, given any past, that a lower prover aborts under $\gamma$.

*Proof.* For soundness, a hashed pair decodes to one column under every key, and the key is absorbed before the first challenge. Since $\gamma$ reads $H$ and $\kappa$, the opening of $Cm$ decodes to one $cd$ before $\gamma$ is drawn.

For hiding, put $\delta=2^{256-640}$. First fix a statement $x$ and a valid input for the block proof. An *ideal* run draws each digest from its distribution under a uniform hash input, runs the early prover on the challenges that these digests give, and draws each opened salt uniformly among those that fit its key, column and digest (among all salts, if none does). By Theorem B13(b), its record has a distribution $\mathcal{D}(x)$ that does not depend on the input. For a statement with no valid input, let $\mathcal{D}(x)$ be any fixed distribution. Every column is uniform and independent of the key, since place 0 of every row is a mask and $X_0=1$. So, as in Theorem B6, the real record has relative entropy at most $n\delta$ from $\mathcal{D}(x)$.

Next fix $cd$. The word $cd+\kappa$ is uniform and independent of $H$. So $(H,\kappa,Cm)$ has relative entropy at most $\delta$ from a triple with uniform $H$ and $\kappa$ and an independent $Cm$, drawn as the hash of a uniform input. That triple does not depend on $cd$.

Now change the attempt so that, where a lower prover aborts, it draws the rest of its record from $\mathcal{D}(x)$. This costs $\varepsilon_2$ per attempt, for each value of the bit. Given the triple, the rest of the record is then a mixture of $\mathcal{D}(x)$ and real runs on valid inputs, so it is within $n\delta$ of $\mathcal{D}(x)$ by convexity. By the chain rule, $N_b$ attempts are within $N_b(n+1)\delta$ of a process that does not read the bit. Pinsker's inequality gives distance $\sqrt{N_b(n+1)\delta/2}$ for each value. ∎

A restart of the early prover on the same 160 bytes counts as one more attempt, since given them each run is within $n\delta$ of $\mathcal{D}(x)$.

This statistical hiding takes 168 MB of true randomness, and a hash on which the lower provers rarely abort. A lower prover aborts only when all its attempts have stopped. At most 140 steps lie under $\gamma$, so for uniform challenges two attempts each put $\varepsilon_2$ below $2^{-82}$. The second term of the bound is then the larger one. One attempt of the block prover for each 75 s block in fifty years gives $N_b=2^{24.3}$, and we [compute](../../code/systems/one-proof-design/hiding.out) $2^{-56.7}$ for it against $2^{-168.8}$ for the first. Three attempts for each lower step bring it to $2^{-101}$, and five bring it below the first term. The prototype allows 98 attempts.

With seeded randomness, take a deterministic prover, and let inputs repeat in the same pattern under both choices, as they do if every attempt has a fresh secret word. Then the proof of Theorem 11(a) on the page on masked proofs adds twice the advantage against a PRF and twice the probability of a collision in the digest of the input. For a random function, the first added term has the bound in $T$, $C$ and $u$ that follows Theorem B6. With three hidden words for each of $2^{24.3}$ attempts, as in the prototype, it is $2^{-49}$ at $T=2^{64}$ and $2^{-101}$ at $C=2^{128}$.

The prototype seeds its masks, the salts of its columns, and $H$, $\kappa$ and $s$ in this way, with BLAKE3 over bytes from the operating system's generator. A block prover may mix a secret of its own into the seeds. Without one, a stuck generator lets an observer test a guess at the cut and the classes. Only the block proof is masked, so the steps below it that depend on $\gamma$ show the dead items to anyone who holds them.

### Covers and history proofs

A cover is a merge with 512 places for block proofs, enough for 448 blocks (Appendix D), made from those proofs alone. Its reader recomputes each statement from the block's transactions and the 160 bytes of Theorem B14. Appendix G gives the costs.

An optional *history proof* goes further. It chains a digest over block proofs, and has [two formats](../../code/systems/one-proof-design/steps/history.h) of one shape and rank. Each has two runs. Its statement holds the digest of the second format, a depth, and, for each run, a *range* (the chained digest before and after). A run of the first format verifies a block proof and extends the digest, or leaves it as it is. A run of the second verifies a proof of either format and of lower depth, whose statement holds the same format digest as its own. A proof of the second format is verified under that digest. The run checks that the two ranges of that proof meet, and exports their union. The reader makes the same check on the last proof, and supplies the format's digest and the two outer ends of the ranges.

Induction on the depth gives an accepted block proof at each extension of the digest, but only of some statement, with no list or height. So a history proof replaces the stored block proofs for a reader who holds the transactions and 192 bytes per block, and does nothing for a light client. Unlike our other formats, it has no fixed depth and proves calls of its own rank.

### Errors by round

Most rounds can be lucky only at a root of some polynomial over $K$. The table gives its degree $\Delta$, and the round grinds $\lceil\log_2\Delta\rceil+4$ bits.

| Proof | Rounds, each with its degree |
| --- | --- |
| Wallet proof | first challenges 10; glue 4; two bits of the call's index 4; positions 9; factor 4; folds of rows 6–8; ring switch 2; $\beta$ 3; $\zeta$ 290 |
| Batch | start 32; quadratic rounds 2; the five kinds in a layer 7, 381, 3, 24, 254 |
| Recursive step, hash layers | packed, at most 256, 7, 254, 3, 63; plain 32, 2, 3 |
| Recursive step, other rounds | claims at most 16; claims with constraints 32; runs 8; factors, one more than their number; forms 2; batching 5; ring switch 1 |
| Block proof | the two challenges on residuals: 12 plus the number of fresh pads, and 3 |

For the other rounds we compute the error directly. The wallet proof has $2^{-136.37}$ for its seeds, with no grinding, and $2^{-132.10}$ for its queries, with 15 bits. The pins, folds and queries of batches and recursive steps have [at most $2^{-132}$](../../code/systems/one-proof-design/steps/levels.out), by Lemma B8 on all 44 levels of commitment. The block proof's first level grinds 24 bits for its queries. By Lemma B12 the fingerprint has $2^{-232}$ at $2^{24}$ slots, with no grinding.

### Limits of the formats

These proofs are malleable in their grinding nonces, so no identifier reads them. The challenge $\gamma$ names no format, network or branch. The wallet proof's shape holds at most 1,535 hash calls, eight more than the cell needs. The code that computes a cell's witness is not constant-time. When the prover runs on the circuits of the tower design, [Valgrind finds](../../code/shared/wallet-proof/taint.out) no branch or address that depends on a secret.

### Lean

[The Lean model of towers of proofs](../../lean/shared/recursive-ledger/README.md) writes out these protocols over the field of $2^{128}$ elements, as oracle proofs with ground challenges. It proves round errors of $2^{-132}$, for four extra bits of grinding, with extraction and hiding as follows.

| Results | Theorem | What it assumes |
| --- | --- | --- |
| B1–B4 | [`nlS`](../../lean/shared/recursive-ledger/CellCircuit/BuiltFieldClosure.lean) | A check on the shape, which [`menu`](../../lean/shared/recursive-ledger/TowerZeroKnowledge/BuiltShapes.lean) evaluates for ours, and that the glue names only words of the calls and is linear in its last rows |
| B5(a), hiding in B6 | [`nlZ`](../../lean/shared/recursive-ledger/TowerZeroKnowledge/LeafZkInstance.lean), [`nlC`](../../lean/shared/recursive-ledger/TowerZeroKnowledge/ClosedZkTheorems.lean) | The same |
| B7 | [`Batch.safe`](../../lean/systems/one-proof-design/FormatChecks.lean) for the constraints, [`Row.ex`](../../lean/shared/recursive-ledger/TowerProofs/TowerLeafRank.lean) for the step to the child's verifier | Checks on the program and the levels of the commitment. The second lets a hint be any value that passes |
| B8, B9, B11 | [`safeQ`](../../lean/shared/recursive-ledger/TowerProofs/VerifierTermSafe.lean) and [`Rgs.rows`](../../lean/shared/recursive-ledger/TowerProofs/RegistryBuild.lean), likewise | Checks on the program and the levels, with codes whose length is a power of two. The second takes that the program runs the child's verifier, on calls that the table holds |
| B12 | [`ax`, `axK`](../../lean/shared/recursive-ledger/TowerProofs/FingerprintLemma.lean): a list with the right fingerprint holds just the live items; [`mean_step`](../../lean/shared/recursive-ledger/TowerProofs/TreePrograms.lean): one step of the induction that gives these witnesses | A table that is not bad, and a registry that fits the layout. The second allows for the shift of Theorem B14. The error, `fp_density`, has a factor for the number of shapes of tree |
| B13(a), and (b) as above | [`safeMX`](../../lean/shared/recursive-ledger/TowerProofs/MaskedVerifier.lean), [`hides`](../../lean/shared/recursive-ledger/TowerZeroKnowledge/BuiltNodeHiding.lean) | Checks on the program, the pads and the levels |

Lean and the prototype lay out the cell's hashes and trapdoor, and the digests and statements of B12 and of history proofs, differently.

| | Lean | Prototype |
| --- | --- | --- |
| Note | Three digests, then 0 and the value | 0 and the value, then the digests |
| Fact | $0^2$ after the first two words, and $0^4$ before the nullifiers | $0^6$ before the nullifiers |
| Item | The format's digest, the fact, then two words | The two words first |
| Trapdoor | Frees the fact under the item | Frees the item |
| Cut, list step | The list's digest, then the bits, under one tag | The bits, then the digest, under a tag each |
| Lists in a list step | 15 | 16 |
| Product | A tag for each rank, and bits in units of 32 bytes | One tag, and units of 16 bytes |
| Product of one child | No bit | One bit |
| Universal step | The class is hashed into $cd$ | The class is left out |
| Block's digest | A product, with bits | Its own tag, and no bits |
| List step's statement | The digest, $cd$, $\pi$ | $cd$, $\pi$, the digest |
| Block's statement | $\gamma$, $Cm$, $\pi$, the rest | $\gamma$, $\pi$, $Cm$, the rest |
| Link of a history proof | Two digests, and it always extends the chain | One digest, under a bit |
| History proof | Reads a step that joins links | Reads links |

Lean's fact is in the rules' word order (Appendix D), and its note and item are in neither that order nor the prototype's. In an item of either of those orders, Lean reads half of each digest as the fact. So the item of an honest wallet proof is not an item in Lean's sense, barring a collision, the trapdoor, or a fact whose digest is those two halves ([`item_fails`](../../lean/systems/one-proof-design/LeafLayout.lean)).

An honest cut, list step, universal step, block proof or link of the prototype, or a product over at most 128 children, does not satisfy Lean's relation for its kind of step either, barring a collision or a digest that begins with the bits hashed before it. [Two short theorems](../../lean/systems/one-proof-design/CloseLayout.lean) show this for the order in a cut and the length of a product. Hence `Rgs.rows`, `mean_step`, `ax` and `axK` do not apply to the prototype's close or history proofs. For the close, the one reading of $Cm$ is argued on paper: a tag and a length fix the kind of each node.

The kernel evaluates the check on the wallet proof's shape. [A Lean program](../../lean/systems/one-proof-design) reads the prototype's files for the other formats. Its tests, proved to imply the hypotheses of `safeQ`, `safeMX` and `hides`, form the hypothesis of `Batch.safe`. In [a compiled run](../../code/systems/one-proof-design/steps/lean.out) both batches, the block proof and every step pass, except the cover, whose first code has a length of $48\cdot 2^{17}$. The tests of levels, which bound the error of the spot checks, also pass in the kernel, for a list of the parameters of all formats but the cover.

Lean does not check the glue of the wallet proof's circuit, that a program runs its child's verifier, or that its verifiers are the prototype's. For stopped attempts, `nlC` has the same limit as `hides`. Lemma E, Theorems B5(b) and B13(c), and the step in Theorem B14 that hides $cd$ are argued on paper.

### Published bounds and related work

We could do without Theorem B2 by using the published bounds on correlated agreement at the Johnson radius, those of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056) and of [Jo](https://eprint.iacr.org/2026/891). At the same shape and grinding, the wallet proof must then [open at least 47 columns](../../code/systems/one-proof-design/wallet_proof.py) in place of 26. In place of Lemma B8, the block proof could use unique decoding, as surveyed by [Arnon, Boneh and Fenzi](https://eprint.iacr.org/2026/680), at the price of more columns. Our other results would still be needed, Lemma B3 only in its polynomial case.

Deferring tables is the idea of [Bowe, Grigg and Hopwood](https://eprint.iacr.org/2019/1021)'s Halo. [Bünz, Chiesa, Mishra and Spooner](https://eprint.iacr.org/2020/499) formalize it as accumulation, and [Haböck, Garoffolo and Di Benedetto](https://eprint.iacr.org/2021/930) and [Paslis, Ràfols and Zacharakis](https://eprint.iacr.org/2026/538) develop it. Lemma B8's pins are the out-of-domain samples of [Ben-Sasson, Goldberg, Kopparty and Saraf](https://eprint.iacr.org/2019/336), carried through folds as in [Guo et al.](https://eprint.iacr.org/2024/1595)'s DeepFold. [Frigo and shelat](https://eprint.iacr.org/2024/2010) pad a sumcheck and commit to the pads with Ligero, and [Dalal, Hemo, Rabinovich and Rothblum](https://eprint.iacr.org/2026/683) and [Chiesa, Fenzi and Weissenberg](https://eprint.iacr.org/2026/391) mask hash-based proofs at little cost.

There are also close relatives of Theorem B2 and its gadget in [Feneuil and Rivain](https://eprint.iacr.org/2025/1085), of [our uncommitted Keccak layers](../short-proofs/batch-keccak-prover.md) in [Kostrzewa et al.](https://eprint.iacr.org/2025/1764), of the fingerprint in [Nguyen et al.](https://eprint.iacr.org/2024/416) and [Arun and Setty](https://eprint.iacr.org/2024/1605), and of the universal form in [Chiesa, Tromer and Virza](https://eprint.iacr.org/2015/377).

## Appendix C. The heuristic and its alternatives

Extracting through a tree of proofs needs a record of all hash calls, including the gates that are proved inside proofs, and a real hash keeps no record. So at some point we must take a theorem about an ideal model and read it at the real hash. Each such reading is a *heuristic step*. This appendix says what our single step assumes and how close an ideal model can come to our formats. It then gives the rules that guard against the known failures, and compares the single step with a sequence of smaller ones.

### One step

Theorems A and B meet in worlds where some tool vouches for the gates. The judge of Theorem D keeps our hash circuits and shapes, but its verifier calls an oracle. The heuristic reads the bound on the formats themselves: a real attack on this fixed registry leaves a closed table, which is bad no more often than Theorem B says.

What this assumes is sight of every prover in the tree. An aggregator's own calls would not do. They hold all of its gates but only a few columns of each wallet proof, so even for an honest batch they form a table that is closed and bad.

We know of three things that the heuristic cannot see. One is a hash that is coded in arithmetic constraints rather than in gates. Our only guards against that are fixed programs, a single witness table and the margin of lag described below. The others are contrived structure in the hash, as in Theorem 1 of [Bartusek et al.](https://eprint.iacr.org/2019/997), and hashing under encryption or in a multiparty computation.

The one step is for supply integrity. Spend authority reads the patched cipher, under the further assumptions of Appendix A, or reads the twin as a second step. Privacy reads the worlds of Appendix E, since the judge world has no hiding. So the whole ledger takes three readings.

### Ideal worlds

To compare models, we separate the hash from the way in which its gates are proved. A *presentation* $(f,M,V)$ consists of a function, a prover of gates, and the public text of their verifier. The verifier $V$ reduces a claim on the gates' outputs to linear claims on a committed table. A *schema* turns any presentation into the ledger's programs.

An attack reads $V$, runs in time $t$, and reaches $f$ and $M$ through $T$ queries and $C$ calls. A *world* is a distribution on presentations, with a bound $\kappa$ on an attack's mean success. So a world rules out only attacks that beat $\kappa$ on average over its members, and can miss one that works on a single presentation, such as the real one. We would like a world with six *traits*.

1. The proof of gates is complete: one run of the honest prover is accepted except with a small probability $\varepsilon_c$.
2. It is sound against unbounded provers, up to its round errors.
3. The verifier $V$ is a small circuit with no oracle.
4. The gates' outputs are not committed.
5. There is a record.
6. The prover $M$ is public code with no oracle.

Our real gates have traits 1, 2, 3 and 6, and the batch's have 4 as well. Their $\varepsilon_c$ is the probability that one attempt stops, which Appendix B puts at $2^{-44.6}$ or less for uniform challenges. What they lack is the record. A world has a $(t,\delta)$-*record* if it is $\delta$-close, for time $t$, to a distribution with three properties. The function $f$ is an ideal $O$, independent of the public text and of any key that $M$ holds. The prover $M$ calls $O$ only on gates that it is shown. And time $t$ finds an accepted gate that was never called with probability at most $\delta$.

We cannot have all six. If the verifier calls no oracle, it cannot tell which oracle the prover used, so a public prover could be run on a private one.

**Proposition C1 (barriers to a record).** Put $p=2^{-256}$.

- (a) If $f$ has public code with no oracle and outputs of at least 256 bits, then $\delta\ge 1-p$, once $t$ covers one run of the code and one call.
- (b) Under traits 1 and 3, suppose that there is a public prover $P^f$ that calls only $f$ and is accepted except with probability $\varepsilon_c$. Then $\delta\ge(1-\varepsilon_c)/2$, once $t$ covers one run of it on a lazily sampled function.
- (c) If $f$ is exactly ideal and independent of $V$, then traits 1 and 3 exclude trait 2: an unbounded prover has a false output accepted with probability at least $1-\varepsilon_c-p$.
- (d) Under traits 1 and 3, $\delta\ge(1-\varepsilon_c)/2$ if $t$ is unbounded.

*Proof.* (a) Run the code on an input, call the function on it, and compare.

(b) The verifier accepts $P^f$ on one gate with probability at least $1-\varepsilon_c$, so it accepts $P^O$ with probability at least $1-\varepsilon_c-\delta$. Now run $P$ on a privately sampled $O'$. Since $O$ is independent of the text and $V$ calls nothing, the outcome has the same distribution. This run records nothing, so $1-\varepsilon_c-\delta\le\delta$.

(c) Fix $V$ and a gate $x$, and let $a(y)$ be the best probability with which any strategy has the output $y$ accepted. It depends on $V$ alone, since $V$ calls nothing. The value $f(x)$ is uniform given $V$, so by trait 1 the mean of $a(y)$ is at least $1-\varepsilon_c$. A prover that draws $y$ for itself and plays the best strategy has $y=f(x)$ with probability at most $p$.

(d) A search of the game tree finds the best strategy for the output $f(x)$, after one call to $f$. It does at least as well as the honest prover, so it is a prover as in (b). ∎

So if a world has a record and a verifier with no oracle, the tool that vouches for its gates must keep a secret. Part (b) is a relative of the barrier of [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728), who build on [Chiesa and Liu](https://eprint.iacr.org/2019/1430)'s barrier for probabilistic proofs. Our form speaks only of our notion of a record and of provers that call only $f$, and other models remain open. One is the arithmetized random oracle of [Chen, Chiesa, Gur, O'Connor and Spooner](https://eprint.iacr.org/2023/587), which idealizes a hash together with its arithmetization, and in which they build proof-carrying data of any depth. There the calls are accumulated into a claim that the last verifier checks by querying the oracle. So it fits our definitions only loosely.

These four worlds have a record.

| World | What vouches for a gate | Traits |
| --- | --- | --- |
| Signed calls | The oracle signs each answer | 1, 3, 5 |
| Early judge | A tag on the whole witness | 1, 5 |
| Late judge | The same, bound after the challenges | 1, 4, 5 |
| Keyed function | A signature, and a proof about a committed key | 1, 2, 3, 5 |

The judges also let $V$ call an oracle, and fit as loosely. In return they keep our hash circuits, where the other two worlds check a signature at each gate.

*Signed calls* are the model of [Chiesa and Tromer](https://conference.iiis.tsinghua.edu.cn/ICS2010/content/papers/25.html) (2010), which [Chiesa, Guan, Samocha and Yogev](https://eprint.iacr.org/2023/1646) also discuss, and we have [a quantum form](../recursion/soundness-through-recursion.md) of it for random functions. The judge is the tool that [Zhandry](https://eprint.iacr.org/2022/783) uses for Theorem 6.1 on augmented random oracles. That model asks for security with every tool, while we fix one. For classical attackers, [Lean proves](../../lean/shared/recursive-ledger/TowerProofs/OneProofDesignTheorem.lean) extraction in a model of this tree of proofs, with BLAKE3's cipher and Keccak-f ideal, under signed calls, up to a forged signature (`Build.witness_extract_bound`), and under an early judge (`JB.judge_end_bound`). The round errors, the wiring and the layout enter as hypotheses; the prototype's cells and close have another layout (Appendix B).

The *early* judge is that of Appendix A, and it alone gives us figures, those of Theorem D. Its handle, the digest that names the witness, precedes the challenges and binds the offsets. A *late* judge's handle follows the challenges, which is truer to the batch and its uncommitted outputs. The batch proves calls of one hash and draws its challenges from another, and we expect that to be enough.

**Conjecture C2 (foreign gates).** Let Keccak-f and BLAKE3 be independent ideal primitives, with a late judge for the batch and an early one for the rest. Then, after more grinding in the batch and with no lag (defined below), supply integrity has the bounds of Appendix A for the two primitives, on shared budgets.

Once Keccak's whole table is fixed, the batch's bad sets involve no oracle, so the batch and the steps above it can be extracted from BLAKE3's record. Then call Keccak on the new gates, at most $T$ of them, and extract the wallet proofs from its record. A query splits its weight between the primitives, and Cauchy–Schwarz sums the two bounds. The missing step is a joint invariant for the two judges.

The last world shows that a record can coexist with traits 1, 2 and 3. By Proposition C1(c) its function cannot be exactly ideal, so it is a quantum PRF $F_k$ ([Zhandry](https://eprint.iacr.org/2012/182)). With a trusted setup, and quantum-hard LWE at a super-polynomial modulus, we add lossy commitments ([Canetti, Lombardi and Wichs](https://eprint.iacr.org/2018/1248)), a dual-mode NIZK ([Waters, Wee and Wu](https://eprint.iacr.org/2024/1401)) and a signature with no oracle ([Chatterjee, Chung, Liang and Malavolta](https://eprint.iacr.org/2021/1616)) that stays secure under signing queries in superposition, in the sense of [Alagic, Majenz, Russell and Song](https://eprint.iacr.org/2018/1150). The verifier holds $a=\mathrm{Com}(k)$ and $b=\mathrm{Com}(0)$. A call returns its entry, a signature, and a proof that "$`a`$ opens to a key with this entry, or $b$ opens to 1".

**Theorem C3 (consistency).** Let the NIZK be perfectly complete and the signature perfectly correct. Given the round errors and the wiring, the world of the keyed function has traits 1, 2, 3 and 5. For supply integrity, with functions in place of ciphers and under the lag rule below, its bound $\kappa$ is negligibly above that of signed calls.

*Proof sketch.* The first hypothesis gives trait 1 with $\varepsilon_c=0$, and trait 3 holds by construction. Under binding keys $b$ cannot open to 1, so every proof takes its first branch, which gives trait 2. For the record and the bound, move by hybrids to a lossy commitment key, a hiding reference string, $b=\mathrm{Com}(1)$, proofs made from $b$, $a=\mathrm{Com}(0)$, and last a random function for $F_k$. Two tables whose entries are $d$-close are $4q\sqrt{d}$-close for $q$ queries. ∎

This is a statement about the traits. Its verifier is not ours, so it rules out no attack on our formats. It is open whether a record can coexist with traits 2–4 and with provers that, like ours, show their table to nobody.

### Lag

A circuit whose wires are not committed may compute its own challenge, as [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) show. The smallest case is our toy *S1*. Let the challenge be $f(x)$, where $x$ is the transcript so far. The circuit has one constraint, with error $E_1$, and one gate that claims the output $y$ on that same input $x$, with error $E_0$. The verifier tests $E_0+f(x)E_1=0$, in a binary field.

With signed calls this is sound. But if uncommitted wires compute the gate, then $E_0=f(x)+y$. The prover takes $y=0$ and $E_1=1$, and the two errors cancel whatever the challenge is.

The remedy is to wait. Wires that are $D$ calls deep cannot follow the transcript through $D$ more calls, so the verifier can hash some empty blocks before it draws the challenge that judges them. ([Arnon and Yogev](https://eprint.iacr.org/2025/329) put a challenge out of a circuit's reach in another way, by a proof of work.)

To make this exact, let the transcript be a chain of calls $`c_i=(cv_{i-1},\mathrm{block}_i)`$ to a random function $O$. The answer is $(cv_i,\rho_i)$, with the 256-bit chaining value and the challenge in separate bits. Block $i$, the challenge $\rho_i$ and the words committed under a root in block $i$ have *date* $i$. For each $i$, the words of date at most $i$ have at most $L$ joint decodings, and a decoding of later words restricts to one of these.

For the challenge of $c_j$, the format fixes a *probe*, which lists the points where the wires read $O$. It consists of sets $I_1,I_2,\ldots$, where $I_a$ depends only on data of date at most $a$ and on the values of $O$ on earlier sets. The probes of all challenges have $N$ points in all. The set $`\mathrm{Bad}_j`$ is a union over the decodings. It has density at most $\varepsilon$, and depends on the transcript before $c_j$ and on $O$ at their probes.

The *lag rule* says that $I_a$ is empty for $a\ge j$. So wires of depth $D$ over block $i$ are first judged at $`c_{i+D}`$, which we call lag $D$.

**Theorem C4 (lag).** Let a transcript name at most $\Gamma$ digests of one class, and let an input hold at most $w$. Under the lag rule, a classical attacker with $C$ calls, counting those that verify its output, finds an accepted transcript with a bad challenge with probability at most

```math
C\left(\varepsilon+(\Gamma+LN)p\right)+(w+1)C^2p/2.
```

*Proof.* For a call $z=c_i$, fix the transcript before it and fix $O$ away from $z$. Run the probes of $c_i$ and of the later challenges as far as $`I_{i-1}`$, and drop those that contain $z$. The answer $(cv,\rho)$ at $z$ is a *hit* in three cases: its own probe was kept and $`\rho\in\mathrm{Bad}_i`$; the transcript before $z$ names $cv$; or $cv$ is the chaining value of a point in $`I_{\le i}`$ of a kept probe. None of these points depends on $cv$, which gives the first term. The second covers collisions, and answers that land in older inputs.

Now assume that there is no hit, and take the probe of $c_j$. If $`c_i\notin I_{\le i-1}`$, then the probe is kept at $c_i$. So no point of $`I_{\le i}`$ holds $cv_i$, and $`c_{i+1}\notin I_{\le i}`$. By induction the probe is kept at $c_j$, and by the lag rule it is then complete. So $\rho_j$ is not bad. ∎

The rule is tight. Give S1 a chain of $D$ gates, which compute the transcript's own calls $`c_i,\ldots,c_{i+D-1}`$ from block $i$ and the empty blocks after it. At lag $D-1$ the last gate computes the challenge that judges it, and the prover [always wins](../../code/systems/one-proof-design/lag.py). The theorem is open for quantum queries, for the low-degree oracles of [Chen, Chiesa and Spooner](https://eprint.iacr.org/2022/383), and for depth that comes from arithmetic rather than gates.

By inspection our gates need no lag, since none can be parsed as a transcript call of its own format. The wallet proof and the batch each prove the other's hash, a recursive step's gates carry a constant lower rank, and no circuit holds the calls that make $\gamma$. History proofs are the exception, and need a lag of one call. As a heuristic margin against arithmetic, we use lags of 4, 32, 4 and 29 for the wallet proof, the batch, the recursive step and $\gamma$. These cover AND depths of 4, 29, 4 and 27.

### Design rules

Three more toy protocols fail in ways that lag does not prevent.

- *S2.* All wires are committed, but a second table recomputes the first one's Merkle tree and challenge in arithmetic, after Theorem 2 of Bartusek et al. None of the worlds above detects this.
- *S3.* The relation mints coins if arithmetic recomputes one of its gates, after [Canetti, Goldreich and Halevi](https://eprint.iacr.org/1998/011). World 0 below detects this.
- *S4.* The verifier accepts if the hash expands a later, short message to a long challenge. A random challenge almost never has such a message, but here the prover can send the digest from which it was squeezed. No probe decides which challenges are bad, since that depends on the hash at every short input.

The toys and the published attacks suggest the following rules. Whether some schema obeys them all and is unsound for every hash is open.

| | Rule | Guards against |
| --- | --- | --- |
| 1 | The real format has a polynomial-time extractor | Formats with empty proofs |
| 2 | Formats come from a finite typed list, and programs are hashed first | Chosen programs: [Fenzi](https://eprint.iacr.org/2026/1838); Theorem 1 of Khovratovich, Rothblum and Soukhanov |
| 3 | There is one witness table, and the verifier's algebra codes no hash | S2, S4 |
| 4 | The lag after roots and decoding keys is at least the depth in calls | S1 |
| 5 | Chaining bits are separate from challenge and grinding bits | Probes fed by challenges |
| 6 | Every gate has a constant lower rank, or uses another primitive | Self-reference |
| 7 | The relation relies on hashes only for collisions and targets, and has no malleable secrets | S3; [Fiore and Nitulescu](https://eprint.iacr.org/2016/112) |

By inspection our formats meet rule 4, and we know of no breach of rule 3. Three rules are met only in part: $\gamma$ names no format and the Keccak tables are code (2), the device's signature mixes the two kinds of bits (5), and history proofs verify their own format (6). We know of no attack from these. Rule 1 is about the real hashes, and the heuristic assumes it. Given witnesses, supply integrity uses the relation's hashes only as rule 7 asks (Theorem D3). The signature checks use theirs as an oracle, so for spend authority the rule is an assumption.

### Several smaller steps

The single step idealizes every hash at once. We can idealize less if we are willing to take more steps. Split the hashes into those of the cell's relation and one proof hash for each rank, with rank 0 for wallet proofs and rank 1 for batches. In *world* $j$, the block proof's hash is a plain random oracle, the other hashes of rank at least $j$ are ideal with a tool for their gates, and the rest are real. Let $`\mathrm{Led}_l`$ be the advantage against a ledger that checks proofs of rank at most $l$ directly, on real hashes. For $l=-1$ it checks the cells' witnesses. Let $\kappa$ be the bound for the ideal part of the world, with the round errors of the real gates.

**Theorem C5 (peeling ranks).** If circuits hold only gates of lower rank, then the advantage in world $j$ is at most $`\kappa+\mathrm{Led}_{j-1}(B)`$ for a straight-line reduction $B$. For $j\ge 2$, add the advantage against the fingerprint.

*Proof.* The reduction runs the ideal parts, extracts from ranks $j$ and above, and hands in the children. Real gates are sound, so these children pass when they are checked directly. ∎

What remains is a game on real hashes, and each layer of it takes a heuristic step of its own. No reading avoids the random-oracle heuristic for the block proof or for the wallet proof. At the far end is the *ladder*, which applies the random-oracle heuristic to one rank at a time and needs no tool. For $n$ steps we add $n$ copies of the leading terms of Theorem B, by its coarse count, and one term for collisions. With $\varepsilon$ about $2^{-132}$, we [compute](../../code/systems/one-proof-design/layer_bits.py) where

```math
n\left(C\varepsilon+3C^2p/2\right)+C^2p/2\qquad\text{and}\qquad n(2T)^2\varepsilon
```

reach 1. The prototype's ladder has one step for each of its ranks, from 0 to 7, and leaves out the fingerprint. The first row is from Theorem D, under its hypotheses, and the last is an estimate from its own page, by another formula.

| Reading | Steps | Bits | Remark |
| --- | --- | --- | --- |
| The heuristic | 1 | 128.1 / 64.9 | 127.6 by the coarse count; any depth; for the sibling of Appendix A |
| World 0 | 1, and collisions | 127.4 / 64.9 | The relation may use its hashes' code |
| World 1 | 2 | 127.0 / 64.4 | No ideal Keccak gates |
| Ladder | 8 | 126.0 / 63.4 | The prototype's own programs; no history proofs |
| The same, with covers | 9 | 125.9 / 63.4 | |
| Ladder of [the sealed-cell design](sealed-cell-design.md) | 19 | 125.4 / 62.8 | Its page estimates 125.6 / 62.5 by another formula |
| Batches posted on chain | 2, and collisions | 127.0 / 64.4 | 502 kB per batch; no hiding |
| [A block proof of one layer](seal-oracle-steps.md) | 2 | 127.2 / 64.9 | For the sealed-cell design; no merging |

Steps are cheap in bits: having eight in place of nineteen is worth only about half a bit. With Theorem B's finer count, which halves the term $3C^2p/2$, eight and nineteen steps give 126.5 and 125.8 classical bits. The four steps of [the tower design's block proof](../short-proofs/short-tower-block.md) give 126.9 counted this way, and 127.1 with that page's own constants. We expect our ladder to take one more step for spend authority, where the sealed-cell design's takes 41 in all.

Steps are expensive in time, however, since $B$ takes $\tilde{O}(T(T+C))$. Below the first row, the quantum figures count only the attacker's queries, at $C=0$. They leave out honest hashing, the reduction's time, and the random functions that the reduction simulates for itself. Whether that is harmless is open. Appendix A of [the tower design's block proof](../short-proofs/short-tower-block.md) charges the reduction's time. Without quantum RAM, each step there roughly halves the quantum bits even on an idle ledger, and at the textbook price of a hash call, without history proofs, that design's bound keeps 43, 23 and 13 after one, two and three steps. Under load, that last bound is vacuous. If the simulated functions must be charged, every honest call at one rank becomes a query at the next, and $(2T)^2\varepsilon$ reaches 1 at $2^{65}$ honest calls.

The inner steps can also be removed by putting more on chain. In the row of posted batches, validators check every batch directly, which takes its 535 kB less the 33 kB of its list. [A keel](../short-proofs/short-block-proof.md) posts less, by making the prover show its children's data to an oracle that no circuit computes. That page proves this for the oracle-free variant of the cell design, whose trees have 64-byte digests. On our formats it is only an idea, and it would remove the inner steps only if their challenges came from that oracle too. Either way the bytes grow with the load, and dropped subtrees show.

## Appendix D. The ledger rules and what they imply

This appendix gives the rules, and then what follows from them given witnesses, that is, when each accepted proof's witness is handed over. Appendix B has the cell's relation E, Lemma E and the formats.

### The idea

With curves, an action shows a value commitment and a randomized key, and validators check sums and signatures on them. Here both jobs move inside the cell's one proof. The device signs every effect of a transaction, except for a later increase of the fee, whose cap it signs. One signed height fixes the anchor, the start of validity and the expiry. So a cell's statement depends only on the transaction's body and on the blocks up to that height.

### Values

As in Appendix B, $\mathrm{KH}$ is keyed BLAKE3 and $\mathrm{Com}$ is a hiding hash commitment. Other digests outside the circuit use BLAKE2b-256, and key derivation uses cSHAKE256. When a secret is expanded, a prime marks the part that serves as a message, and the rest is a mask. That commitments hide under such derived masks is a property of the ideal model.

- **Signature.** The device proves knowledge of a BLAKE3 preimage $ask$ of its public key $kd$. It needs only its seed and keeps no counter, for up to $2^{64}$ signatures per key. A signature has 15,944 bytes and takes 330 hash calls to verify. The protocol is that of [our preimage-proof signature](../signing/one-call-device-signatures.md). Lemma 9 of Appendix A gives its round errors and hiding, and Theorem B(ii) bounds forgery under the assumptions stated there.
- **Key leaf.** A leaf of an account's key tree hashes $kd$ with a 32-byte salt. The salt is derived from the member's seed, and is a free word of E. Members are sorted by $kd$, and the model of Appendix E counts whatever is sorted as read. So it is the salt that keeps a cell's prover from telling another member's leaf from a filler.
- **Policy.** The policy $pol$ commits to $(\mathsf{alg},t,kr)$. Under the root $kr$ are $n\le 15$ key leaves of 64 bytes, and fillers of 32 bytes. The threshold obeys $1\le t\le\min(n,4)$.
- **Note.** From the nullifier key $nk$ and the policy we form $ow=\mathrm{Com}(nk',pol)$. An address has its own blinder $bl$, and $pk=\mathrm{Com}(ow,bl')$. A note of value $v$ has the commitment $cm=\mathrm{Com}(\rho,rcm',pk,v)$, where $\rho$ is the nullifier of the action that creates it.
- **Entry.** The note tree holds entries $\lambda=\mathrm{KH}(cm,\mathsf{mode},\mathsf{amt},\cdot)$, which validators compute. A cell's output is worth $v-\mathsf{amt}$. A coinbase output, or *mint*, is worth $\mathsf{amt}$, and names its height and its rank among that block's mints. An empty position of the tree holds a hash of the empty string.
- **Nullifier.** The nullifier is $nf=\mathrm{Com}(\lambda)$, under a mask derived from $nk'$, $rcm'$, $bl'$ and $\lambda$. It does not change with time.

An account is described by a *text*: its network, key version, kind, index, largest class, $t$, $n$ and members. The text yields the full viewing key. That yields the proving key $pak=(pol,nk)$ and the outgoing, change and incoming keys, all of them static. Proving takes $pak$, the policy's opening, the notes and the signatures. A shared account's members enroll in person and keep a copy of the text off the *host*, the untrusted computer that drives a device, since their seeds alone do not rebuild it. A *single* account has $t=n=1$, an index below 64, and a largest class that the key version fixes for that index. Its one member's values come from the seed, so the seed, the network, the key version and the index give its whole text.

A transaction has $c\le 19$ cells and a transparent part $X$. If $c=0$ it is transparent only, with no fact, no token (defined below) and no outflow from the shielded pool. Each cell shows $nf_0$, $nf_1$, $cm_0$, $cm_1$, a link, a 32-byte nonce $rk$, and an envelope, which holds each output's value under a mask and one KEM ciphertext. Validators read the nonce only through the txid and the sighash (see D7).

An output is either a payment or the payer's *own*, as in A.6 of [the sealed-cell design](sealed-cell-design.md). A payment is output 1, and the ciphertext carries its secret to the payee. An own output needs no ciphertext. Its *note key* is derived from an account's change key and the label $(nf_j,rk,j)$ of its action. That key gives $bl$, then $rcm$ from $pk$, $v$ and $\rho$, and the mask on $v$ from $cm$. A wallet *finds* such an output by trying this on every cell: it unmasks $v$, recomputes $cm$, and compares.

The KEM is a parameter. With those of Appendix E a cell takes 2.3–3.2 kB on chain, as G.6 of [the sealed-cell design](sealed-cell-design.md) counts.

The txid and the sighash $m$ are tagged digest trees over the cells, $X$, the branch id, the expiry and the fee exponent. They leave out the proofs and the token. The sighash also covers the amounts and scripts that transparent inputs spend, as in A.2 of [the sealed-cell design](sealed-cell-design.md).

- **Height.** The expiry is $x=h+64$, for a multiple $h$ of 8. The anchor is the note tree's root after block $h$.
- **Pinned blocks.** A device has no clock, so it signs the hash of a past block, which limits how long its signature can be used. It signs over $`m_{\sigma}=\mathrm{BLAKE2b}(\sigma,m,\text{hash of block }h-\delta_{\sigma})`$, where $`\delta_{\sigma}`$ is 32, 1,216 or 8,192. The *class* $\sigma$, which is 0, 1 or 2, is hidden, and its maximum is fixed with the account. A shared account above class 0 needs $2t>n$.
- **Fee.** The *weight* is $w=4c+1+n_X\le 80$, where $n_X$ is the weight of $X$. The fee is $\phi=w\eta$, where $\eta$ is the fee unit times $2^e$ for an exponent $e\le 5$ that the device signs. The outflow $\mathsf{out}$ is $\phi$ plus the net flow to $X$.
- **Token.** Within the signed cap, a payer can double or quadruple the fee without signing again. The first link $lk_0$ hashes two *fee gates*, which are commitments to amounts $a_1$ and $a_2$, and E bounds both amounts by the value of output 0. An unsigned *token* opens fee gate $j$, outside the circuit, to $(2^j-1)\phi$. This becomes that output's $\mathsf{amt}$. The token holds a seed from which the validator derives the gate's mask, while a witness of E holds only the mask.

For privacy, no hidden field of the note, fact and item hashes may straddle two blocks of the input. So in *the rules' word order* the short fields of such an input are packed into a first word of 32 bytes, padded with zeros, and the 32-byte fields follow in the order of Appendix B, with one zero word of 32 bytes in place of the fact's $0^6$. This takes the same number of hash calls as the prototype's order, where the short fields take 16 bytes. The theorems below use only that each input has one reading, so they hold in either order. The rules also require a secret input to cSHAKE to give its lengths first, in fixed widths.

### Device, wallet and joint payments

The device stores only a 256-bit seed. Its trusted firmware maps each branch to its fee unit, and each branch and key version to a signature *set*, a fixed text of parameters with an id. The bounds on forgery are for a key that is used with one set. A signature's randomness is a hash of the key, the set's text, the firmware, the message, the request and some bits drawn after the approval. Signatures made on the same masks under different challenges reveal the key (Proposition 2 of [the signature's page](../signing/one-call-device-signatures.md)). So a new layout of the signature needs a set of its own. Should two layouts share an id, only the text and the firmware in this hash keep them from drawing the same masks when the source of bits is stuck.

One approval covers one span $\mu$ of cells, for one shared account or up to four single ones. The device adds up the span for itself, so that the host cannot take more than the screen shows.

1. It derives every key of the approval's accounts from their texts, and takes none from the host. The texts share the branch's network and one key version, for which the firmware has a set. It builds the text of a single account for itself, and requires indices below 8, the range that a restore scans, if there are several. It reads the text of a shared account from the host, tests $t$, $n$ and the class, and requires distinct members with itself among them. It then recomputes $m$ and $`m_{\sigma}`$, reading the cells of $\mu$ whole and the others as digests, and refuses a class that exceeds some account's maximum.
2. It recomputes each nullifier of $\mu$ under one of the accounts, and sums the worth of the inputs as $\mathit{in}$. It recomputes each output with its part of the envelope. For an own output it is given only the account and a value below $2^{51}$, and derives the rest. It sums its own outputs as $\mathit{kept}$ and the payments as $\mathit{named}$.
3. If the span holds cell 0, the device opens $lk_0$, requires $`a_j\in\{0,(2^j-1)\phi\}`$, and sets $\mathit{cap}=\max_j a_j$. It requires output 0 to be its own and worth at least $\mathit{cap}$, and counts only its value less $\mathit{cap}$ as kept. It also reads $X$, and adds its inputs to $\mathit{in}$ and its outputs to $\mathit{named}$. It signs transparent inputs only for such a span, and only in an approval for single accounts. In any other span $\mathit{cap}=0$.
4. It computes $\mathit{rest}=\mathit{in}-\mathit{kept}-\mathit{named}-\mathit{cap}$, and refuses if this exceeds the span's *share* of the fee, $`(4|\mu|+[0\in\mu](1+n_X))\,\eta`$.
5. It shows each account, by a digest of its text or by its index, with what that account puts in and keeps, then the sums, the payees and the window of validity. It then signs twice, and releases the signature only if the two results agree.

The device's other commands show, export, enroll and attest. An attestation is a *shadow* cell on a tagged message, which is never mined.

The host's state is a cache, plus a log of pending tries. A retry names the try that it replaces, and must spend one of that try's inputs while the try is live, so that at most one of them is mined. A wallet that loses the log can pay twice. Above class 0, a retry that shares no input relies on finality, so under the rule below a malicious majority can make it pay twice even with the log intact.

The host builds a transaction with randomness that binds the request, though the nonces of joint payments are not fully bound. It collects the approvals, proves once block $h$ exists, and sends the transaction from height $h+10$. It erases the signatures once the wallet proofs are stored as sent, and proving again then needs new approvals.

In a joint payment, each payer holds one span and pays its own share. The payers trade digests, approve, and say that they are ready. At height $h+10$ each proves its own cells, starting with the proposer. The others test the proposer's proofs, transparent inputs and transparent signatures before showing theirs. Only a full validator can test transparent inputs, and a third payer who falls silent locks the others' funds at no cost.

### Consensus

A branch id names one network and fixes a registry by its digests. The registry has one format of wallet proof, the formats of the steps above it, one of block proof and one of cover. At start-up a node runs fixed test vectors, among them accepted proofs.

There is one verification procedure, *Check*, for blocks, transaction pools, wallets and aggregators alike. It tests a proof's length, and then runs the same program by which a parent verifies that format.

**Finality.** A block is *final* for a node once three things hold. The node has adopted it. It lies on the heaviest header chain that the node knows above its earlier final blocks. And it is under a checkpoint, or $\mathsf{fin}=128$ blocks deep (at most 512 in later branches). Header chains count only if they hold the release's checkpoints, and only up to a block that the node has found invalid, meaning that a rule fails on data that the block's hash fixes (C0 in A.4 of the sealed-cell design). Data that does not match the header, or a bad substitute (below), marks nothing. No reorganization replaces a final block, except at a node that joins again without replay, which is a *rejoin* (A.5 of the sealed-cell design).

The second condition protects a node that is catching up, at a price. A majority that shows its headers before depth $\mathsf{fin}$ can reorganize without bound, and wallets pause only if they hear those headers in time. We weigh the two effects below.

**Blocks.** A block at height $y$ obeys these rules. Its *bare list* names the transactions that carry their own wallet proofs, unaggregated.

- **Header.** The header commits separately to the txids, the bare list, the block proof, the bare wallet proofs, the note tree's root, the root of a trie of all nullifiers, the shielded pool's value and a digest for scanning.
- **Caps.** Total weight is capped, and the bare weight is capped at 80. A block has at most 16 mints. Its entries, two for each cell and one for each mint, must fit the $2^{24}$ leaves that the note tree gives a block, so it has at most $2^{23}$ cells.
- **Window.** Each transaction has the branch id of the block. One with cells needs $h+11\le y\le h+64$. Its $h$ lies inside the branch and is at least 8,192, so that every pinned block exists.
- **Evidence.** All transactions off the bare list lie under exactly one block proof, on their items in block order. If there are none, that field is empty.
- **Filing.** A token must open $lk_0$. Each nullifier is nonzero and new, and is *filed* in the nullifier set. Entries are appended to the note tree, with mints last.
- **Balance.** The net flow to $X$ and four times the fee are below $2^{51}$ in absolute value, and each mint is positive and below $2^{51}$. The shielded pool falls by $\mathsf{out}+\mathsf{amt}$ for each transaction, rises by the mints, and is never negative.
- **Issuance.** Only the coinbase has mints. Its outputs and mints add up to the scheduled issuance plus the fees, which are $\phi+\mathsf{amt}$ for a transaction with cells.

The bare list lets a miner with no prover take 16 one-cell payments, or one transaction of 19 cells, for up to 1.2 MB of proofs.

**Substitutes.** Old evidence can be replaced by something shorter, in the spirit of [Bonneau, Meckler, Rao and Shapiro](https://eprint.iacr.org/2020/352)'s succinct blockchain. There are two such *substitutes*. A *range proof* is a block proof that replaces the bare wallet proofs of an aligned group of 64 blocks. A cover spans seven such groups, or 448 blocks. It has one place for each block with a transaction off its bare list, and one for each group with bare ones, so it needs at most $448+7$ of its 512 places. The bare lists stay, and the reader computes every list of items.

A substitute counts only in a step that also makes its range final. The range must then lie under a checkpoint, or under $\mathsf{fin}$ validated blocks (1,280 for a cover). Appendix G states this *receive-depth rule* in full. Each branch needs a software release with a checkpoint, and nothing covers a cover.

**Relay** is policy rather than consensus. It is the plain flood of Appendix F: full validators gossip transactions with their wallet proofs, the first one seen wins a conflict, eviction from a full pool is random by weight and fee, and every block builder proves everything for itself. Archives are unpaid.

**Four points that the rules leave open** would each need a rule of their own.

- Without a cap on $X$ in the transaction pool, transparent parts enter it unpaid, past any cap on transparent-only transactions.
- Unless a proof's malleable nonces are reset, relays can mark proofs.
- Without a least delay before sending, the time of sending can show that a transaction was post-dated.
- Miners need a schedule for fetching blocks. We expect that a poor one could halt them all on one withheld body, after which any share of the work could pass counterfeit value to joining nodes.

### Compared with the sealed-cell design

The rules descend from those of [the sealed-cell design](sealed-cell-design.md), and differ from them in these ways.

| | Sealed-cell | One-proof | Consequence |
| --- | --- | --- | --- |
| Wallet proofs | A value proof per cell, and a recursive authority proof | One non-recursive proof per cell | One cell takes 61 kB in place of 114. One prover sees notes and signatures |
| Spans | Tracked in the authority proof | Hidden in the links | Nobody has to join the payers' proofs, but a span must be an interval |
| Weight | $2c+3+n_X$ | $4c+1+n_X$ | Like the proofs' bytes, it follows the number of cells |
| Largest quorum; most cells | 15; 32 | 4; 19 | Every cell runs all four signature checks |
| Block | Two proofs, and $2^{14}$ to $2^{18}$ cells | One proof, $2^{23}$ cells, and covers | Batches and merges do not hide |
| Finality | 128 blocks under the best tip adopted | Only on the heaviest known header chain | Helps nodes that lag, at the price described below |
| Proving after approval, median | 175 ms | 62–65 ms per cell | Slower from three cells on. Once a transaction is sent, proving again needs new approvals |

### Theorems, given witnesses

Once every accepted proof comes with its witness, what can go wrong is a matter of hashes and signatures. The results here supply hypothesis H5 of Appendix A, and then say what an owner can count on. Fix the finite table of hash calls that validators, devices and the witnesses evaluate, and name two events.

- *Col* says that the table holds a collision, or that a nullifier or the output of the simulation trapdoor's call is zero. Tree digests put data in BLAKE3's key, so this includes collisions across keys. An ideal cipher resists those, though they lie outside BLAKE3's stated claims.
- *Forge* says that a witness holds a valid signature for a member who has not leaked their key, on a message for which that member's device released none.

Every result below holds unless *Col* occurs, and from D4 on we also exclude *Forge*. Hosts, provers, co-payers and miners may all be malicious. We assume honest enrollment, screens that are shown whole, and firmware without faults. In an honestly enrolled account the members' keys are distinct, and each has one leaf. Validators check outside the circuit that amounts are in range, so that $`|\mathsf{out}|<2^{52}`$, and that no nullifier is filed twice. Transparent inputs rest on their own signatures, which we take to be unforgeable. Lemma D2 says when facts have witnesses of E, and the other results are about chains whose facts all do.

**Lemma D1 (nullifiers).** A nullifier determines its entry, note, keys, policy and worth. An entry determines its nullifier, and all entries are distinct.

*Proof.* Open $nf$ to $\lambda$, then to $cm$, $\mathsf{mode}$ and $\mathsf{amt}$, to $v$ and $pk$, to $ow$ and to the policy. Each step is one hash input under one key, so it opens in only one way. Starting from $\lambda$, the same steps fix everything that goes into $nf$. Outputs are distinct because E gives each a newly filed nullifier as its $\rho$, and mints differ from them in mode and from each other in height or rank. ∎

**Lemma D2 (from evidence to facts).** Let a validator have checked the evidence, or a substitute, for every block since genesis. Let the registries be well typed, with witnesses given all the way down. Then, outside the error event of Lemma B12, every accepted fact has a witness of E.

*Proof.* The bare list splits a block in two. So each item lies under a bare wallet proof, a block proof, a range proof or a place of a cover, and in each case the reader computed the statement. A range proof is a block proof, and the witness of a cover holds an accepted block proof for each place. Apply Lemma B12 to each block proof. ∎

A node that joins without replay, or that skips buried evidence even while online, does not meet this hypothesis. For those blocks it trusts the miners' work. A reader of substitutes does meet it, but never sees the proofs to which the headers commit. So it can accept a block that other nodes refused for a bad or missing proof, if the same items have another, valid one. No value is created, and under the receive-depth rule it takes a checkpoint above that block, or $\mathsf{fin}$ blocks (1,280 for a cover) mined over the refused one, on the heaviest header chain that the reader knows.

Covers need the converse of D2: bytes that pass Check should satisfy the constraints of every parent, so that whoever holds a range's evidence can cover it. We expect this under three conditions. The programs must pass the mechanical check of Theorem B11, an admitted wallet proof must not spoil its batch, and each format must have just one verifier program. An attempt at a batch or a recursive step can still stop, with probability at most $2^{-58}$ or $2^{-44.6}$ by Appendix B, and its prover then starts again.

**Theorem D3 (supply integrity).** After each transaction, the shielded pool equals the total worth of the entries whose nullifiers are not filed. Each of these is at least 0, so no block is ever rejected for a negative pool. With the rule on issuance, the pool adds nothing to the scheduled issuance.

*Proof.* E tests that an input's worth is not negative. An input of positive worth has a path of fixed depth to an earlier root. Empty positions hash an input of another length, so it is an earlier entry. By D1 it has that entry's worth and that entry's only nullifier, which is filed once. An input of worth zero removes nothing, since by D1 its nullifier belongs to no entry of positive worth. The fee gate gives $\mathsf{amt}\le v$ for a cell's output, and the balance rule makes a mint positive, so no new entry is negative. By Lemma E(1) the unspent value falls by $\mathsf{out}+\mathsf{amt}$, just as the pool does, and a mint adds its $\mathsf{amt}$ to both. The transparent part gains the net flow to $X$ and the coinbase gains $\phi+\mathsf{amt}$, which together are what left the pool. ∎

Call a policy *honest* if it is that of a single account or of an enrolled shared one, and the number $f$ of its members who have leaked their keys is below its threshold $t$.

**Theorem D4 (spend authority).** Suppose that a nullifier of cell $i$ opens under an honest policy. Then at least $t-f$ members approved one and the same message under that account. It names this sighash $m$, the span $\mu_i$, an allowed class, and this chain's pinned block.

*Proof.* By D1 the witness holds that policy, and Lemma E(3) gives $t$ seats that sign. They are members' seats, since fillers have another length, and by honest enrollment they belong to $t$ distinct members. At most $f$ of these have leaked their keys, so the devices of the others released their signatures. The message determines its tag, $\sigma$, $m$, the pinned block and the span, and the device recomputed the nullifier before signing, under keys that it derived from a text (step 1). The opening of $ow$ fixes both parts of the expansion of $nk$, and hence $nk$ and that text, which is the account's, with its largest class. ∎

Call a span *honest* if one of its nullifiers opens under an honest policy. By D4 it has an approval on $(m,\mu)$. The accounts of that approval are the honest one alone if it is shared, and otherwise single accounts of the same seed. An account *holds* the unspent entries whose notes open under its $ow$, and its loss is the fall in their worth.

**Theorem D5 (loss).** Let the fee unit in the devices' firmware be the branch's, and choose any one approval for each honest span. In that span its accounts together lose at most $\mathit{named}+\mathit{rest}+\mathit{cap}$, as shown on the screen, where $\mathit{cap}\le 3\phi$. Every named output is created, and every kept one is found from its account's text and the chain. The cells outside honest spans, with $X$ if they include cell 0, together pay at least their share of the fee.

*Proof.* The sighash $m$ fixes all effects but the token. By D1, every approval on $(m,\mu)$ opened the same values as the witness, and spans are disjoint. Step 3 makes output 0 one of the device's own, so $\mathit{kept}+\mathit{named}+\mathit{cap}$ counts each output once. A span's rest is therefore its inputs less its outputs, counting $X$ with cell 0. By steps 1 and 2 an own output opens under the $ow$ that its account's text yields, so the account holds it, and the label and the masked value that the device used lie under $m$, so the wallet finds it. The accounts lose at most $\mathit{named}+\mathit{rest}+\mathsf{amt}$, and a token opens a gate of $lk_0$, so $\mathsf{amt}\le\mathit{cap}$. Since $\mathsf{out}$ is $\phi$ plus the net flow to $X$, the rests sum to $\phi$ by Lemma E(1), and so do the shares by Lemma E(2). An honest span's rest is at most its share, so the others make up the difference. ∎

So a host that also mines can gain up to $4\phi$, the fee with its largest increase, and all of it was shown. Both derivations are needed. A device that took keys from the host would count as kept a payment to a second "single" account with another owner or one more member. A device that took $bl$ or $rcm$ from the host would count as kept a note that only the host can open.

**Theorem D6 (horizon).** Let a chain include a transaction with an honest span, and take an approval that D4 gives, of class $\sigma$. The chain holds its pinned block. Up to the inclusion, at most $`64+\delta_{\sigma}`$ of the chain's headers are younger than the approval, which is 96, 1,280 or 8,256 by class. This holds under any host and with no clock, if the header hash is a classical random oracle and no later call on a new input hits the hash of the pinned block or of an ancestor.

*Proof.* By D4 the hash of this chain's pinned block was an input of the approval. A later call on a new input hits it, or a given ancestor's hash, with probability $2^{-256}$. Otherwise those blocks already existed, and the transaction is mined at most $`64+\delta_{\sigma}`$ blocks above the pinned one. ∎

Here a block that was mined and withheld counts as existing.

**Theorem D7 (non-malleability).** A transaction's effects are a function of its txid and its token, and at most three tokens are valid, counting the empty one. Suppose that the hashes outside circuits are random oracles, and that the randomness with which the transaction was built is hidden. Then nobody but the builder can open a fee gate whose token has not been shown, and neither a delegated prover nor a co-payer can complete the transaction's body before the builder has shown its own cells.

*Proof sketch.* Use D4, and that $lk_0$ fixes the fee gates. A token holds a preimage of its gate's mask, which no witness supplies. The nonce $rk$ lies under $m$, and appears in no fact, witness or draft, except as an input of the hashes that derive the secrets of notes. ∎

**Theorem D8 (spendability).** No honest nullifier is filed without the approvals of D4. For the rest, let provers not abort, let the devices' firmware list the branch, and let $h$ obey the rule on the window. Take an approved plan for a payment that passed the host's checks. Once block $h$ exists, each party can prove its own cells alone. The transaction can then be completed, and is valid throughout its window, except through a conflicting spend, a co-payer's silence, a lost session, the loss of block $h$, a tightening of the rules or the start of a new branch. Moreover, $t$ seeds, the account's text and the chain suffice to spend, inside the window, up to 38 distinct unspent notes under the anchor that the account's keys open, if they cover the fee $\phi$.

*Proof sketch.* Every action picks a signature check under its own policy, even for a dummy input, so D4 applies to every nullifier. Lemma E(5) gives the witnesses. ∎

Attestations and payments have different tags, so neither can serve as the other.

### What the finality rule costs

A node that is catching up can be fed a fork with less work than the main chain. If it finalizes by depth alone, as the sealed-cell design does, it may commit to that fork before it has checked the better one. Under our rule, a node does not finalize while it knows of a heavier chain of headers. In [a small model](../../code/systems/one-proof-design/chain/finality.py), a node 2,000 blocks behind is offered a fork with a fifth of the work. Once the fork gets 55% of the node's checking, finality by depth commits to it in 184 of 200 runs. Our rule never does if the main chain's headers arrive before the node has checked $\mathsf{fin}$ blocks of the fork. If they arrive later it does no better, so a race of headers remains.

But to a node, a heavier chain whose blocks do not arrive can mean two things. Either the node is being starved, or a majority is withholding blocks. It is folklore that the node cannot tell which, so no rule of this kind is right in both cases. [Neu, Tas and Tse](https://eprint.iacr.org/2020/1091) study the related dilemma between availability and finality, and [Karakostas and Kiayias](https://eprint.iacr.org/2020/173) protect a chain from a majority by checkpoints.

So our rule is the worse one under a malicious majority. An attacker who shows headers and withholds the blocks stops finality, and can then reorganize to any depth. In the same model, 60% of the work withheld for 1,000 blocks undid a median of 400 blocks, where finality by depth never loses more than $\mathsf{fin}$. Payments can then be lost or paid twice. Under either rule, such a majority can pass counterfeit value to nodes that skip buried evidence.

The choice is independent of substitutes, since Lemma G1 holds under either rule.

### Three barriers

The design proves after signing, has small quorums, and gives the last of several co-payers an advantage. Each of these has a reason.

**Signing order.** Consider proofs that commit to tables, draw challenges and open some positions, with straight-line extraction, and where each oracle call is made by one party. An extractor reads a table from the calls that committed to it, so whoever makes those calls knows the table. [Doerner, Kondi and Rosenbloom](https://eprint.iacr.org/2023/1381) use this to limit how several parties can share the making of such a proof. Following them, we can sketch (a) below, and we conjecture (b).

- (a) The table that holds the last signature is finished after the approval. Otherwise the signature could be extracted before the device had made it.
- (b) To share the work between a prover without signatures and a prover without notes takes a second Merkle root, a reply from one to the other, a child proof, or a check outside the proof.

Here is the start of an argument for (b). A party that made all the tables could extract both notes and signatures. So whoever finishes the proof lacks some table whose positions the proof opens. Either those positions were handed over inside a set fixed earlier, or they are opened later.

Part (a) leaves room. For a single signer, only 330 of a cell's 1,527 hash calls, or 22%, must wait for the approval. As specified all four signature checks do, which is 1,320 calls, or 86%. [Garg et al.](https://eprint.iacr.org/2025/373) study provers that are split in this way.

**Quorum width.** Suppose that statements are fixed before the signers are known, and that each signer takes one of a cell's $r$ signature checks. Then a quorum of $t$ needs $c\ge t/r$ cells.

*Proof.* Witnesses for different cells combine freely. For each cell, take a least set of signers that can satisfy it. The union of these sets has at most $cr$ members, and can pass the whole transaction. ∎

So an account with $t>r$ would show in the number of cells, unless every transaction were padded to that number. Appendix H prices $r=16$.

**The last co-payer.** Suppose that messages arrive whole, one at a time and each to one party, and that there is no third party. Then some co-payer is last, and holds an option to complete the transaction or not, until it expires or a conflicting spend is mined. This is the folklore argument against fair exchange.

*Proof.* Take the first message after which someone can finish. Its sender learned nothing by sending it, and so still cannot. ∎

### What the rules leave unset

The rules leave the fee unit, the block's weight cap, the KEM, the deadlines, the widths of the lengths in inputs to cSHAKE and the keys of network links unset. The theorems above do not cover faults, enrollment, delivery, inclusion in a block, or the relay and pruning rules of Appendices F and G.

## Appendix E. Privacy

A privacy theorem usually comes with a list of leaks written by hand, and for a wallet with many keys and many flows such a list can easily miss something. Here a program computes the leakage. We sketch a theorem that the attacker's view can be simulated from it, even if the attacker makes quantum queries and reveals secrets as it goes.

For this design the results are conditional. Theorem E2 runs hashes block by block, and in that form it reads every key that straddles two blocks of an input, so it gives no useful list of leaks. Everything that we say about the design, including Theorems E3 and E4, the bits and the lists of leaks, rests on a conjecture that inputs may be compared whole, and on a layout of hash inputs that meets its conditions. The prototype's layout does not, and the rules leave one of the conditions open. The theorems are also about ideal ciphers, near copies of our formats, and provers that keep to deadlines. Given all this, we find by inspecting the rules, and by one symbolic run, that they cover spends, change and policies. With a wrapper around the KEM they cover incoming payments too.

The notation is that of Appendix D, and $p=2^{-256}$.

### The idea

An *interpreter* runs the honest programs on symbolic terms, and gives nothing a value until it must. The *leakage* is what it has to expose in order to produce bytes.

Say that a wallet draws a key $k$ and publishes the digest $H(k,0)$. The interpreter leaves $k$ as a symbol. It sends uniform bytes for the digest, and remembers that it has promised them as that call's answer. If the wallet publishes the same term again, it sends the same bytes, so the repetition leaks and the key does not. If the attacker later reveals $k$, the interpreter draws it then, and plants the promised answer in the oracle.

Now say that the wallet sorts a list by $k$. The interpreter has no rule for sorting symbols, so it *reads* the key: it gives $k$ a value and puts that in the leakage. In this way a careless program makes the leakage larger, rather than the theorem false. Where the interpreter reads a key, the theorem says nothing about what that key protects.

### The game

All hashes are modes of ideal ciphers $E_k$ on $N\ge 2^{508}$ points, which can be used in both directions. The attacker issues every command to the honest parties and feeds them any chain. It may restore, clone and roll back their stored state, replay or choose their randomness, and reveal any stored value at any time. Honest network links and mining are ideal.

The attacker makes $T$ queries in $d$ layers, and $T_1$ of them come before its last command. Likewise $C$ and $C_1$ count the classical calls of all parties.

An *atom* is a random value or a slice of a call's output, and it is *unvalued* until the interpreter gives it a value. A call has two points, the forward and the inverse. It is *closed* while each of them holds 256 bits of unvalued atoms that come from randomness or from closed calls, where we take the greatest fixed point. Afterward it is *open*. One atom, call or term is *below* another if the other is computed from it. The interpreter has four rules.

- **Send or read.** Suppose that a word has the form $g\oplus\mathsf{rest}$, where $g$ is such an atom and does not occur below $\mathsf{rest}$. Then the word is drawn uniformly, $g$ is solved for, and the closed calls below it become *named*. Other words are evaluated part by part.
- **Open.** When a named call opens, it passes its role to another atom if it can. Otherwise its input leaks, and its entry is *planted* in a table that is consulted before $E$.
- **Test.** Equal terms are equal, and terms with values are compared. Terms that differ in 128 unvalued bits are declared unequal. Anything else is read.
- **Prove.** A hiding prover leaks its statement, and is simulated until its seed opens, when its witness leaks. Provers and digests that do not hide leak their arguments. All of these, and the KEM, are *boxes*.

The game also has a left-or-right form, in which two runs are coupled and the game ends when their leakage first differs.

### The simulation theorem

To promise an answer is to reprogram the cipher, at a point that a quantum attacker may already have queried in superposition. The first lemma says that this goes unnoticed if the point holds a fresh random word. A *row* is the set of points that hold one such word. For a single point, this is the resampling lemma of [Hosoyamada](https://eprint.iacr.org/2025/1059) (Lemma 3 there), which extends that of [Alagic, Bai, Katz and Majenz](https://eprint.iacr.org/2021/1601).

**Lemma E1 (flip).** After $T_1$ queries and $C_1$ calls, draw $b$ fresh uniform 256-bit words, and let the points $x_1,\ldots,x_m$ lie in their rows. Putting fresh outputs in front of $E$ at these points from then on moves any view, which may show the words, by at most

```math
2\sqrt{2T_1bp}+2C_1bp,
```

plus terms in $m^2/N$ and $(T+C)\sqrt{m/N}$. Each row has density $p$.

*Proof.* Take forward points; for inverse points, exchange $E$ and $E^{-1}$. Draw a perfect matching of the domain, a table, and one bit for each matched pair. Let $E$ be the table after swapping the pairs whose bit is 1. Purify the bits, so that each starts in the state $|+\rangle$. A query or call in either direction touches one pair. So the calls fix at most $C_1$ pairs, and in the Hadamard basis each branch of the state has at most $T_1$ other bits in $|-\rangle$. The words are independent of all this, so a given pair meets a given row with probability at most $2p$. Now flip the bits at the $x_i$. A flip changes only the sign of a branch, and only if one of its bits in $|-\rangle$ is flipped, which gives the square root. The flipped oracle is the one with fresh outputs in front, except at $2m$ points. Change the later oracle at these points first, in the run without the flip, where they are uniform and independent of the view. Then flip the state at the time of the draw. ∎

**Theorem E2 (simulation).** Let provers keep to deadlines, and let the interpreter run hashes block by block. Then the real view is within $\delta$ of a view that is simulated from the leakage, where

```math
\delta=2\sqrt{dTe}+Ce+2\sqrt{2T_1\,p\,n_bB}+2C_1Bp+\delta_{\mathrm{tie}}+\delta_{\mathrm{proof}}+\delta_{\mathrm{test}}+\mathsf{col}+\mathsf{ab}
```

and terms in $1/N$ are omitted. After the last command only the first two terms grow.

Those two are for finding a promised answer before it is planted, and $e$ bounds the probability that a point belongs to a named, unplanted entry. The next two come from Lemma E1, where $n_b$ counts the steps that use it, forward or backward, and $B$ sums the calls over these steps. The terms $`\delta_{\mathrm{tie}}`$, $`\delta_{\mathrm{proof}}`$ and $`\delta_{\mathrm{test}}`$ are linear in the number of pairs of calls, of proofs, and of tests declared unequal. Last, $\mathsf{col}$ is for a collision of digests or chaining values, or a box's call on a named point, and $\mathsf{ab}$ is for a prover that aborts or overruns its deadline.

*Proof sketch.* The hybrid $H_t$ runs the ideal game for $t$ steps. It then draws all unvalued atoms, plants every named entry, and goes on as the real game. Compare neighboring hybrids by the kind of step between them.

At a layer of queries, the two oracles differ only on unplanted entries. A word is fixed by naming its calls from the bottom up, with Lemma E1. An opening is a change of variables, a planting, or Lemma E1 run backward. A test that is wrongly declared unequal is an event, so its bound is a squared amplitude. A proof flips the row of its seed and its columns, and uses its format's hiding theorem from Appendix B. No challenge is programmed. ∎

**Theorem E3 (block proofs).** In the simulated view, let the block prover's randomness be fresh and never revealed, and let only the block proof's program read the bits $s$ under $Cm$. Then, given the rest of the view, the distribution of a block proof and its 160 further bytes depends only on its list of items, whoever made its children. (Boxes do not abort in the simulated view, since Theorem E2 charges aborts to $\mathsf{ab}$.)

*Proof.* The format and length are constants, and the statement is a function of the list and the 160 bytes. The key and the shift are fresh. Each call under $Cm$ holds 256 bits that are never shown at both points: fresh words or a chaining value in its input, and the part of the cipher's output that the digest does not expose. So they stay closed, and $Cm$ is drawn uniformly. The tree, the cuts and the dead slots lie in the witness, and the prover hides. Its seed never opens, so it leaks only its statement. ∎

The time taken to close a block still shows the tree (Appendix H).

### Keys that straddle blocks

Suppose that a 32-byte key straddles two blocks of a hash input, with eight of its bytes in the first. To decide whether that first call repeats one made with another key, the interpreter must compare eight bytes with eight bytes. That is too few to declare them unequal, so it reads them. The key then has fewer than 256 unvalued bits, and every call that it kept closed opens. The rules' word order prevents this only in the note, fact and item hashes.

We would like to compare whole inputs instead, and leave it undecided whether two inner calls *tie*, that is, happen to be equal. Take uniform bijections. Let the hash under one tag be a chain of calls, with a public start state and one predecessor for each call. A call's *prefix* is the blocks absorbed up to it. We ask two things of such a hash, the second after [Bertoni, Daemen, Peeters and Van Assche](https://eprint.iacr.org/2009/210).

- It is *atomic*. No state is stored or shown, inner calls feed only the next block, and 256 bits of the cipher's output at each last call stay unexposed. The exception is a gate of a box, whose whole input is sent before it opens.
- It is *separable*. No input of a last call is an input of an inner call.

The interpreter may then run the hash as one instruction, by these rules.

1. The last absorbing call is tested on whole inputs. Its squeezes are matched by equal terms, and are closed only while it is.
2. Inner calls are tested only by equal terms or by values.
3. Two inner calls join a *tie class* exactly when their predecessors are the same call or lie in one class, and their prefixes are not told apart. Prefixes are told apart by values, by the arguments or fresh randomness of a box, or by 256 unvalued bits of difference on distinct atoms. Joining merges classes, and nothing splits them.
4. A member of a class counts as closed only through its predecessor's chaining value, or through words of its block that are common to the class.
5. A class is named and opened as one, except that a call which is already open when it joins keeps the cipher's value. Calls are ordered by one linear extension of "below" for all classes, and on a tie a member takes the earlier member's output.

**Conjecture (whole inputs).** Theorem E2 holds for this interpreter, with three changes. The term $`\delta_{\mathrm{tie}}`$ omits pairs inside a class. The counts $B$ and $n_b$ include calls that join a named class. And $\mathsf{col}$ also covers two more events: that two distinct pairs of a tag and a prefix reach one chaining value or one input of a last call, and that a call outside the tag, on an input with unvalued atoms, holds the tag's start state or one of its chaining values.

As evidence, [a classical test](../../code/systems/one-proof-design/privacy/ties.py) runs this interpreter as a simulator, on 32-bit words and one tag, for random programs that hash short slices of keys. An attacker calls the cipher on everything that it can guess, and in 100,000 programs the simulator never contradicts itself. Seven variants that each break one rule all fail on some programs.

A layout that meets the conditions must make the inputs under each tag prefix-free, as the rules do by putting lengths first. It must also exclude blocks of equal words. On such blocks BLAKE's cipher has the symmetry of Appendix A and is not uniform, and the rules have no provision for that.

### Incoming payments

Theorem E2 has no term for the KEM, and does not cover incoming payments. For those, give an account a few ML-KEM-1024 keys, its *scopes*, and wrap the KEM as in Appendix D of [the standard-parts design](standard-parts-design.md).

This *standard-parts wrapper* derives the KEM's randomness and the note's secret $\nu$ side by side, neither from the other. It sends a uniform encoding of the ciphertext, which adds 120 bytes and reads no key. It then sends $\nu$ under the shared key $K$, and a tag, and both of these calls under $K$ hash the encoding. We assume that the KEM is IND-CCA secure, has pseudorandom ciphertexts, and is smooth. [Xagawa](https://eprint.iacr.org/2021/1323) treats these notions.

The difficulty is that a simulator who has sent uniform bytes cannot later open them as a ciphertext. So it gets one more bit for each payment, which says whether that payment may ever be opened, and with a bit of 1 it learns which key is paid. The bit may come *late*: after the payment is built, though by the time that its ciphertext is first shown.

**Theorem E4 (incoming payments).** Take the standard-parts wrapper, with $N_s$ pairs of a key and a cell. Let $\mathsf{IND}$ be $p$ plus the advantage against the KEM, taken as a difference of probabilities.

- (a) Any key or other capability may be revealed at any time, at a distance of $`2\delta+2\sqrt{d_1T_1N_s\,\mathsf{IND}}`$ plus $O(N_s)$ terms for the KEM's games. Here $d_1$ counts the layers before the last command, and if a plaintext guards another key, $d$ and $T$ replace $d_1$ and $T_1$. Simulation needs only the late bit and, where it is 1, the name of the key. So it does not hide the key of a payment that may be opened. The left-or-right game needs neither.
- (b) If these are given when the payment is built, the square root is not needed.

*Proof sketch.* While the key and the randomness are closed, a fresh random value stands for $K$. At an opening the simulator swaps the oracle's rows for that value and for $K$. Lemma E1 covers the first row. For the second, apply one-way to hiding, Theorem 3 of [Ambainis, Hamburg and Unruh](https://eprint.iacr.org/2018/904): measuring a random query that lies in the row of $K$, for a random pair, wins the IND game. Pseudorandomness makes the ciphertexts that are never opened uniform, and by smoothness they are rejected under other keys. In the left-or-right game the bit can be read off: keep a ciphertext real exactly when its partner pays the matched key. ∎

The sketch takes the wrapper's hashes as the standard-parts design fixes them, and does not treat those of Appendix D in their place. The wrapper has four scopes, so among any five addresses of an account, two can be linked.

Theorem E4 does not apply to the four KEMs of [the sealed-cell design](sealed-cell-design.md), whose Sections D.1 to D.3 give their own results. Two of them are ML-KEM, one with the uniform encoding and one without. They have eight scopes, and derive the KEM's randomness from the very seed that they encrypt. The other two are sets of [our KEM with unlinkable addresses](../delivery/lwe-diversified-addresses.md).

### Which worlds the theorems need

A circuit proves calls of the real hash, so a simulator cannot plant an answer that a circuit reads. As with supply integrity, we need one of the ideal worlds. Theorems E2 and E3 take signed calls (Appendix C), or offsets in the witness, so they speak of near copies of our formats. Theorem E4 also assumes that the KEM's games stay hard relative to an ideal Keccak-f and to the other ideal ciphers, whose queries the reduction passes on. Simulating one instead would take $\tilde{O}(T(T+C))$ gates, by the machine lemma of Appendix A for BLAKE3's cipher, and the bits below do not charge that. One step lies outside these worlds: that hosts ignore forged spends of their notes rests on spend authority, and so on the heuristic.

On real hashes, privacy would rest on the KEM for incoming payments and their contents, and on BLAKE3 as a PRF for which note is spent. It would also take BLAKE3 and SHAKE128 as PRFs for seeded masks, and the hashes outside circuits as oracles.

### Bits

Privacy has two budgets. The *online* budget counts the queries made before the last command, while the system runs. The *later* budget counts all of them, including those of someone who studies the chain years afterward. The table gives the budgets at which the bounds [reach 1](../../code/systems/one-proof-design/privacy/bits.py).

| Cells; KEM keys | Hash terms, later | Theorem E4(a), later, at $d_1T_1=1$ | Theorem E4(a), online, quantum |
| --- | --- | --- | --- |
| $2^{10}$; 8 | 239 / 118 | 241 / 120 | 60 |
| $2^{40}$; $2^{36}$ | 209 / 103 | 178 / 89 | 44.5 |
| $2^{46}$; $2^{36}$ | 203 / 100 | 172 / 86 | 43 |

For the hash terms we set each of the first two terms of $\delta$ to 1, with $d=T$ and an estimate for $e$ of $2^7p$ per cell. This assumes that no failed trial decryption ties with a named call. Online, collisions matter first. They allow 127.6 classical bits, as in Appendix A, and 78 quantum bits beside $C=2^{96}$ classical calls, where $T\sqrt{12Cp}=1$ by Lemma 2 there with one value for each old entry.

Incoming payments are held to the last two columns, which are the most that the reduction can give. They insert a perfect KEM, with advantage $T^2p$, and take $N_s$ to be keys times cells. Online we solve $4T^4N_sp=1$, with $d_1=T_1=T$. For the later budget we put $d_1T_1=1$, the most favorable case, and solve $4T^2N_sp=1$, or $4tN_sp=1$ for classical work $t$. Against an attacker who also makes queries online, each doubling of $d_1T_1$ takes half a quantum bit from that column. If a plaintext guards another key, the later queries count too, and even at $d=1$ the 89 bits fall to 59. The low online figures come from the square root in E4(a), and E4(b) has the later figures throughout.

The last two columns leave out the classical calls, which the reduction also runs. Charging them makes the advantage $(T^2+C)p$. Mining is ideal in this game, and the $2^{74}$ honest calls that Appendix A counts without it change nothing. At $C=2^{96}$ the online 44.5 and 43 fall to 41 and 38, and the other figures stay.

The published bounds on ML-KEM-1024 that cover quantum queries give far less than a perfect KEM. Appendix D of [the standard-parts design](standard-parts-design.md) evaluates those for pseudorandomness and smoothness at the counts of the second row, with $2^{74}$ trial decryptions spread evenly over the keys. One term starts at $2^{-8}$ and reaches 1 by $2^{48}$ queries, and another reaches 1 by $2^{25}$ quantum queries. Both count later queries too. Theorem A′ there avoids these terms for classical attackers, by opening the KEM.

Four terms that grow with the honest load are not in the table. Tags that are declared unequal add $2^{-128}$ for each pair of a key and a cell, or $2^{-52}$ and $2^{-46}$ in the last two rows. Decryption errors add the KEM's failure rate, once for each hybrid over a pair of a key and a cell. Appendix B puts an abort at about $2^{-58}$ for each wallet proof, counting one attempt at a batch for it, which sums to $2^{-18}$ at $2^{40}$ cells and $2^{-12}$ at $2^{46}$. An attempt at a recursive step with packed layers stops with probability $2^{-44.6}$. That is $2^{-22.6}$ over ten years at one such step per block, or $2^{-67}$ if the deadline leaves room for a second attempt. Each attempt of the block prover adds $2^{-87}$ (Theorem B13(c)), or $2^{-65}$ over ten years at one attempt per block. The last term, for overruns, depends on deadlines that the rules leave unset.

### What leaks

The lists here come from inspecting the rules. Someone who holds only addresses learns a transaction's number of cells, its fee exponent and any increase, its transparent part, its height, and whether it is on the bare list. They also learn their own outputs, which values repeat, which ranges of blocks a wallet reads, whether the wallet's rules succeeded, and everything about timing and relay.

Those last items are catch-alls. In particular nothing follows about where a transaction comes from, for which we assume a stem phase in the gossip or an anonymity network. Amounts that cross to or from the transparent pool are not covered. Revealing more adds the following.

| Revealed | What it adds |
| --- | --- |
| Detection key | Which cells pay the account and, with the address in hand, their values and memos |
| Incoming key | The payments received |
| Outgoing key | The payments that the payer recorded |
| Change key | The account's own outputs and spans, with the running sums at links inside them |
| Full viewing key | Everything but unrecorded payees. Replaying the selection of notes shows the class, and whether the account is shared; $t$ and $n$ show only through plans, whether the wallet's rules succeed, timing and, under chosen or replayed randomness, what repeats |
| The view of a cell's prover | $pak$, four notes, the span, the running sums at its links, the class, $t$, the signers and their signatures, $n$ statistically and, for cell 0, the cap on a fee increase; not $rk$, the memo or the notes of other cells |
| A co-payer's view | The layout and the sums at the borders of spans. If the transaction is built with fresh randomness, nothing more before it is sent, whatever viewing keys the co-payer holds |
| A host's files | Keys, a shared account's text (its largest class, $t$, $n$ and members), address books and post-dated signatures |
| A host's memory | The whole transaction under construction |
| Replayed randomness | Repetitions that link accounts. A wallet proof repeats only if its witness does, so proving a cell again can show whether the signers changed. If the key that is mixed into the randomness is also revealed, we claim nothing |
| An unmasked batch or merge | Its items, including dead ones. An item is uniform to someone without the cell |

Compared with the sealed-cell design, we hide more in two places. The chain does not show how aggregated payments were partitioned or ordered, and a joint payment has no party who joins the proofs. We show more in one: a single prover sees notes and signers, and signatures are stored. The other limits are the same. A retry repeats a nullifier, cloned wallets can pay twice, ciphertexts are not checked, and addresses in one scope are linked. Scanning takes four or eight trial decryptions per account under the wrappers, and a light wallet's server sees its origin and the ranges that it reads.

Timing leaks too. Even with deadlines, the numbers of approvals and of accounts show in the time taken, as does post-dating. The rules give aggregators no deadlines, so the theorem does not cover them, even against an observer who sees only the chain. Any relay can also mark a wallet proof through its last nonce.

The extensions of Appendices F and G leak more. Shared proofs show their lists, so a listener can keep the grouping that the block proof hides. Entry nodes need not all choose among the same aggregators, so the choice of aggregator can link payments. A node without an index of nullifiers gives away its wallets' origin. These lists do not cover spend detection, scanning or the fetching of paths at 50,000 payments per second.

### Tests and related work

[A program](../../code/systems/one-proof-design/privacy/closure.py) writes the wallet and device of Appendix D as symbolic terms, for four mints, one payment and one joint payment, with ideal signatures, proofs and KEM. It computes a static form of the interpreter's closure for 43 observers and all pairs of them. No key opens beyond the lists above, and every public word is a digest of closed calls, masked or boxed. Three faulty variants fail as they should. The closure compares whole inputs, so it cannot see a fault at the edge of a block.

[Micciancio](https://eprint.iacr.org/2009/227) computes what a symbolic expression reveals by a greatest fixed point, and [also treats pseudorandom keys](https://eprint.iacr.org/2009/249). [Carmer and Rosulek](https://eprint.iacr.org/2016/548)'s Linicrypt decides indistinguishability for programs of oracle calls and linear operations, and [Backes, Hofheinz and Unruh](https://eprint.iacr.org/2009/080) give a general framework for the soundness of symbolic proofs. [Jaeger and Tyagi](https://eprint.iacr.org/2020/765) and [Jaeger](https://eprint.iacr.org/2024/727) handle adaptively revealed keys by programming ideal primitives.

## Appendix F. Consensus and relay at scale

With caps sized for 50,000 payments per second, a full block [holds](../../code/systems/one-proof-design/chain/links.py) 8.25 million cells, or up to 26 GB without transparent parts. That is 2.2 times the mean load. A miner cannot extend such a block until it has fetched and checked it. So what limits Nakamoto consensus here is a miner's link and cores, rather than the delay of messages.

We prove safety and liveness under that limit, and then ask how wallet proofs should reach the miners. Every figure assumes a 75 s block interval.

### Safety under bounded capacity

The usual analysis lets every block arrive within a fixed delay. With bounded capacity, blocks queue, and an attacker can release withheld ones to keep honest miners busy and apart. [Neu et al.](https://eprint.iacr.org/2021/1545) and [Kiffer et al.](https://eprint.iacr.org/2023/381) model this, and the latter show that such an attack can beat mining a private chain.

Our idea is to charge each block once for the time that it keeps miners apart. Start from a moment when they all agree. A block mined since then has to be fetched and checked only once, however it is released, so it can cost them at most one block's worth of time. If blocks are rare enough, the miners agree for most of the time, and the usual race is run in those periods. The care goes into choosing the start, since the attacker may have a stock of older blocks.

**The model** is that of Kiffer et al., in the continuous time of [Ren](https://eprint.iacr.org/2019/943). The honest miners are a fixed set, and difficulty is fixed. Time starts at the genesis block, which all miners have checked and which counts as an honest ancestor of every chain. No block is older. Honest and malicious blocks arrive as Poisson processes of rates $a$ and $b$. Whatever an honest miner holds is on offer to all within time $\delta$. The attacker can push content for free, and may offer it to one miner alone. Each miner has one server. Blocks come in chunks small enough to treat their content as divisible. Each chunk has a bound on the time to read and check it, common to all miners, and the bounds of a block's chunks sum to at most $x$. We put $D=\delta+x$. Headers cost no time. Nodes refuse reorganizations deeper than $\mathsf{fin}$.

**The schedule.** A miner follows five rules, and one that does less counts as malicious.

1. Work on known headers in order of the height of their chain's top, highest first. Serve a chunk only after its *ancestors*, the content before it in its block and chain. If a chain has no such chunk on offer, fall through to the next chain.
2. Preempt work at each chunk of a block.
3. Keep partial work.
4. Pass on every chunk that opens under a valid header, before checking it.
5. Do all this ahead of relaying transactions, on a reserved link and cores.

In [randomized tests](../../code/systems/one-proof-design/chain/schedule.py), dropping any of the first four broke Lemma F1 or Lemma F3 below. The schedule is not among the rules of Appendix D, and the model leaves out their relay, so the theorem is not a claim about those rules.

A block is *finished* when it and its ancestors are checked and valid. A miner extends a highest finished block, its *tip*, whose height we call $L$. It never stops mining to wait, and it stops pulling under a header when it reaches the block caps.

Fix a depth $k\le\mathsf{fin}$. Say that a chain *parts* if it forks from an honest tip's chain at least $k$ blocks below both that tip and its own top. Safety fails at $t_1$, the first time that an honest node adopts such a chain, or knows one whose top is above $L$. Until then no miner has to refuse a reorganization, and no $L$ falls. The lemmas speak of times up to $t_1$.

A time is *lit* if every honest tip is finished at all honest miners, and $L$ is at least the height of every honest block. Otherwise it is *dark*. Go through the honest blocks in time order. A block is a *follower* if it is mined within $D$ after a good one, and otherwise it is *good* if it is mined at a lit time. A *loner* is a good block with no follower. As in Ren's proof, loners are the blocks that an attacker must match one for one.

**Lemma F1.** A good block is higher than all earlier honest blocks. A loner $y$ mined at time $t$ may be *spoiled*, meaning that a malicious block of its height is known by $t+D$. (*Known* means known to some honest miner.) If it is not, then every $L\ge\mathrm{ht}(y)$ from $t+D$ on, and $y$ is the only honest block of its height.

*Proof.* The time $t$ is lit, which gives the first claim and shows that all miners have the parent of $y$. Anything served before $y$ lies on a chain at least as high, which has another block at $\mathrm{ht}(y)$. That block is malicious, since $y$ is higher than the earlier honest blocks and has no follower. If there is none, then $y$ is served from $t+\delta$ and finished by $t+D$. ∎

Let $Y$ count the loners and $Z$ the malicious blocks in an interval. For a lit time $s$, put $\eta=L(s)$ if an unspoiled loner is mined at $s$, and $\eta=L(s)-1$ otherwise. The next lemma finds the start. Part (a) says that the attacker has kept pace since then, and part (b) that no older block can cost the miners time.

**Lemma F2 (closure).** If $t_1$ is finite, there is a lit time $s$ with these properties.

- (a) $Y(s,t_1-D]\le Z[s,t_1]$, and at least $2k$ blocks are mined in $(s,t_1]$.
- (b) Take any header chain that is known by $t_1$ and has its top above $\eta$. Each of its blocks that is not finished everywhere at $s$ has height above $\eta$, and was mined at or after $s$.

*Proof.* We pair loners with malicious blocks of the same height, as Ren does. The pairing is injective by Lemma F1. Let $B_0$ be the last honest common ancestor of the two chains that part, and let $s$ be the last lit time up to its mining.

A later unspoiled loner is higher than $B_0$, and both chains reach its height. At that height they hold either a common block, which is malicious, or two blocks, of which one is malicious. Either way that block is younger than $B_0$. A spoiled loner is paired with the block that spoils it, and (b) dates that partner.

While (b) fails for some chain, we move $s$ back. Let $y'$ be that chain's last honest block mined before $s$. The chain's blocks at heights in $(\mathrm{ht}(y'),\eta+1]$ are malicious. (An honest block there would be the loner mined at $s$, whose parent everyone has, and then (b) would hold.) The unspoiled loners mined after $y'$, up to and including $s$, have heights in that range, which the pairing has not used. Pair them, and move $s$ to the last lit time up to the mining of $y'$. Each such step passes a block, so the process ends. ∎

**Lemma F3 (one charge per block).** Let $t\le t_1$, and let $N-1$ blocks be mined in $(s,t]$. Then the times in $(s,t]$ that are dark, or within $D$ after a good block, have measure $U\le DN$.

*Proof.* Call content *high* if its block has height above $\eta$ and is not finished everywhere at $s$. By (b), whatever a miner serves on a chain whose top is above $\eta$ is high or is finished everywhere already, and high content belongs to the $N-1$ blocks and at most one mined at $s$. High content is served first. Date each chunk by the first time that an honest miner holds it and its ancestors, and each block by the first time that an honest miner finishes or mines it.

We cover the times in question from the right by disjoint intervals. Let $t'$ be the last time not yet covered. If it lies within $D$ after a good block $y$, take the interval from the mining of $y$ to $t'$, and charge its length to $y$, all of whose dates lie in it. Otherwise $t'$ is dark, and some miner lacks a block $y$ that another has finished or mined. This block is high, since an unspoiled loner mined at $s$ has lifted every $L$ above $\eta$ by $s+D$. Let $t'-\ell$ be the last time that this miner had no high content to serve. Whatever is dated by $t'-\ell-\delta$ was on offer then, and a block is dated no earlier than its chunks and ancestors. So the date of $y$, and the dates of all that the miner has served since, lie in $(t'-\ell-\delta,t']$. Take that interval, charge $\delta$ to $y$, and charge $\ell$ to the chunks served.

Each date lies in one interval, so each block is charged at most $\delta+x$, whichever miners serve its chunks. Only the leftmost interval can belong to a good block mined before $s$. It contains $s$, and takes the place of the block mined there. ∎

So while safety holds, good blocks arrive in the long run at a rate of at least $a(1-(a+b)D)$. Each has $aD$ followers on average, so loners outpace malicious blocks by at least

```math
\gamma=a(1-aD)(1-(a+b)D)-b.
```

For example, let $D$ be 4.5 s and let the attacker have a quarter of the work. Then $\gamma$ is 0.42 blocks per block time, against 0.5 with no delay. The theorem turns this drift into a tail bound.

**Theorem (safety).** Take $\chi\ge z\ge 0$, and let $\nu,\nu'\ge 0$ solve $\nu=a(e^q-e^p)$ and $\nu'=a(e^r-e^q)$, where

```math
q=z+\nu D,\qquad r=q+\chi,\qquad p=z-\chi+(\nu+\nu')D.
```

If $\kappa=a(e^p-1)+b(e^r-1)\le 0$, then

```math
\Pr[t_1\le T]\le(T/D+1)\exp(-2kz+2\chi+2\nu D+\nu'D).
```

There is such a choice with $z>0$ whenever $`(a+b)D<1`$ and $\gamma>0$.

*Proof.* Round $s$ down to a grid of mesh $D$. From there, count the good blocks $G$, the followers $F$ and the other honest blocks $B$. These fall in disjoint sets of times, each fixed by the past. So $\exp(pG+qB+rF+rZ-\Lambda)$ is a martingale, with a compensator that obeys $\Lambda\le\kappa t+\nu(U+D)+\nu'D(G+1)$ after time $t$.

By Lemma F3 and the choice of $p$, $q$ and $r$, its logarithm is at least

```math
\chi(F+Z-G)+z(G+B+F+Z)-\kappa t-2\nu D-\nu'D.
```

At most one good block falls before $s$ and one after $t_1-D$, so $Y\ge G-F-2$. By Lemma F2 the first two terms are then at least $2kz-2\chi$ at $t_1$. Apply Ville's maximal inequality, and take a union over the grid. For the last claim, expand to first order in $\chi$ and $z$. This gives $\nu'\approx a\chi$, $\nu\approx a\chi(1-aD)$ and $\kappa\approx(a+b)z-\gamma\chi$. ∎

The bound counts time from genesis. If $`\kappa<0`$, it also holds for $`t_0<t_1\le t_0+T`$ at any $t_0$, with $1/(1-e^{\kappa D})$ added to the first factor. For each $j\ge0$ the grid has one point between $jD$ and $(j+1)D$ before $t_0$. There the term $-\kappa t$ gives a further factor $e^{\kappa jD}$, and we sum over $j$.

**Liveness.** Let $`(a+b)D<1`$, and let $H$ count the honest blocks mined after $t_0$ that lie on an honest miner's chain at $t_0+T$. Then for $`g<\gamma`$, uniformly in $t_0$,

```math
\Pr[H\le gT\text{ and }t_1>t_0+T]=e^{-\Omega(T)}.
```

To see this, run the step that moves $s$ back in Lemma F2, starting from the last lit time up to $t_0$. A later unspoiled loner is on the miner's chain or is matched there by a malicious block, so $F+Z-G\ge-2-H$. Take $z=0$ and $\chi$ so small that $-\kappa>\chi g$. From a grid point $jD$ before $t_0$, the logarithm is at least $-\kappa(T+jD)-\chi gT$ less constants. Apply Markov's inequality and sum over $j$.

### What the theorem gives

From here on $a+b$ is one block per 75 s, and we write $b$ as a share of the work. We [compute](../../code/systems/one-proof-design/consensus.py) how many full blocks per block time a miner must be able to fetch and check, at $\delta=0$.

| Attacker's share | 0.1 | 0.25 | 1/3 | 0.4 |
| --- | --- | --- | --- | --- |
| For $\gamma>0$ | 1.4 | 2.1 | 2.9 | 4.4 |
| For $\gamma=1/2-b$ | 3.7 | 4.8 | 6.2 | 9.2 |

The first row is the threshold, where the bound gives no bits at all. The second is for the throughput that Theorem 4.10 of Kiffer et al. guarantees. That theorem asks for 263 to 8,899 blocks over this range, and for a depth quadratic in the security parameter, where ours is linear. Their analysis is the more general one, since it uses only a few basic properties of a schedule, and they expect that using more would improve it. Ours is tied to the five rules above.

Attacks bound the threshold from below. When every block arrives within a fixed delay $\Delta$, [Dembo et al.](https://eprint.iacr.org/2020/601) and [Gaži, Kiayias and Russell](https://eprint.iacr.org/2020/661) find the exact threshold, $b=a/(1+a\Delta)$, which a private chain attains. [Gaži, Ren and Russell](https://eprint.iacr.org/2021/805) compute close bounds on settlement times in that model. Kiffer et al. observe that under bounded capacity a private chain does as well, with $\Delta=x$. This takes full blocks and many small honest miners. At the shares of the table it then wins below 0.11, 0.38, 0.67 and 1.2 blocks per block time, so the true threshold lies between these figures and the first row. Their attack with withheld blocks about doubles these figures for miners who fetch the longest header chain first, as rule 1 does.

The next table gives the bound's exponent in bits, without the factor $T/D+1$, for $\delta=1.5$ s. Each entry is for shares of 0.2, 0.25 and 1/3. Over ten years, that factor costs about 25 or 26 bits.

| $x$ | $k=128$ | 512 | 1,152 |
| --- | --- | --- | --- |
| 10 s | 35, 20, 5 | 147, 87, 25 | 334, 199, 57 |
| 5.5 s | 50, 31, 10 | 207, 128, 44 | 468, 291, 101 |
| 3 s | 60, 37, 13 | 246, 155, 57 | 556, 351, 130 |
| No delay | 82, 53, 22 | 330, 212, 87 | 742, 478, 196 |

The last row is $k\log_2(1/(4ab))$ with $a+b=1$, the familiar leading term for any proof-of-work chain with no delay. The rows above it show what delay and large blocks cost our bound. At $x=3$ s, or 25 blocks per block time, depth 128 keeps 11 bits over ten years against a quarter of the work, and none against a third. The rules set depth 128 and allow a branch with 512, while 1,152 does not fit them.

What does a given $x$ take? It is the time on the slowest miner's link plus the time that the slowest miner takes to apply the block. With caps scaled to the load and a third of $x$ for applying, reaching 3 s [takes](../../code/systems/one-proof-design/chain/links.py) 26 MB per second at 100 payments per second, and 1.3 GB per second at 5,000.

At the full rate, applying a valid block of 8.25 million cells takes 13–21 s of core time, or 16–43 s if an attacker grinds its nullifiers into few leaves of the trie. We scale this from runs of [a parallel validator](../../code/systems/one-proof-design/state/README.md) on $2^{21}$ cells, with 4 and 16 threads, counting the time that cores spend waiting. The runs leave out proofs and transparent parts, and hold $2^{27}$ old nullifiers in place of $2^{32}$. In these runs, a block within the caps whose last nullifier or expiry is at fault is refused in less time than a valid one takes. Other faults are not timed, among them a false proof, under which the nullifiers can be chosen freely. So these times bound $x$ only if blocks with such faults take no longer, and only under a further rule, which rejects a block on the wire once it exceeds a cap.

Assume that rule, blocks of 26 GB, and enough cores that applying takes a third of $x$. Then ten full blocks per block time need 42 Gbit per second, and thirty need 125. To allow for malicious shapes, let applying take anything from a third to two thirds. At depth 512 and over ten years, a link of 3 GB per second then gives 0–41 bits against a quarter of the work. A link of 6 GB per second gives 41–93, and under 15 against a third. On the faster link, with a third for applying, $\gamma$ is 0.45 full blocks per block time at a share of 0.2, which just carries the load if every block is full. But a new tip takes items out of a builder's template, which then needs a new close. That takes 10.8–18.0 s of core time for one part of 4.2 million slots (Appendix H), and a full block has two parts. If the close starts at the new tip, with one core for each part, we [compute](../../code/systems/one-proof-design/relay/load.out) that 13–21% of blocks are mined before it ends.

The theorem is for classical miners. A quantum attacker's blocks need not arrive as a Poisson process, since the success of Grover's search grows as the square of its queries. [Cojocaru et al.](https://eprint.iacr.org/2019/1150) prove the Bitcoin backbone protocol secure against quantum attackers with suitably few queries, at a longer wait for settlement. We have no such result under bounded capacity.

The model leaves out gossip over several hops, limits on upload, and partitions. It also takes honest miners to extend the tip, whereas with fees far above the subsidy a rich tip is worth mining again.

It is open whether the bound extends to miners who join and to blocks of variable work. We conjecture that it does, with bits that fall as the inverse of the heaviest block's work. Under retargeting it would then say nothing without a clamp on work, such as the dampening filter that [Garay, Kiayias and Leonardos](https://eprint.iacr.org/2016/1048) analyze, and that would be a new validity rule.

### The plain flood

The relay of the rules is that of [the sealed-cell design](sealed-cell-design.md). Each transaction is flooded with its wallet proofs, and every *block builder*, who makes a miner's block templates, proves everything for itself. It relies on unpaid nodes that do not mine to take in transactions and relay them. Two transactions are *rivals* if they share a nullifier or an input, and the first one seen wins. Validity reads no transaction pool and no link, so the ledger theorems hold whatever relay does. A pooled transaction that spends an honest note was approved, so strangers cannot place a rival to it.

Nor can an attacker fill the miners' pools with cells for free while every cap has room, since what sits in them gets mined and pays.

**Proposition (pools are priced by fees).** Let builder $u$ have a share $s_u$ of the work and pool a weight $w_u$ of transactions with cells. Let each put what it pools in its template within $\tau$ seconds and keep it there until the next block, and let every cap have room. Then the expected weight of such transactions in the next block, each unit of which pays at least the fee unit, is at least $e^{-\tau/75}\sum_us_uw_u$.

*Proof.* With probability $e^{-\tau/75}$ no block comes within $\tau$. The next block is then builder $u$'s with probability $s_u$, and holds its pool. A transaction with cells pays $\phi=w\eta$ on its whole weight, transparent part included. ∎

These fees are paid only if that block stays on the chain, so an attacker who also mines can escape some of them by a fork. The proposition does not price the resources of relays that do not mine, nor offers that are refused: an invalid proof costs its receiver a download and a check, and pays no fee. So junk can still delay payments. An attacker can also hand the relays rivals of a transaction that it gave the miners first, which are fetched and pooled but never pay (O1 of F.8 and K1 of F.9 in the sealed-cell design). Nor does it price transparent-only transactions, whose fee the rules do not fix, so transparent bytes need a budget of their own. A node that mines gains by keeping the transactions that it is handed, and whether flooding is an equilibrium is open.

From the costs of Appendix H, with a new template every 5 s, we [compute](../../code/systems/one-proof-design/relay/load.py) that a builder needs 6 MB per second and one core at 100 payments per second, and 0.32 GB per second and 16 cores at 5,000. At 50,000 it needs 3.2 GB per second and 114 cores. These figures check each wallet proof once, among others. Checking each one alone on arrival as well adds 7 cores at 5,000 and 70 at 50,000.

### Sharing the proofs

It seems wasteful for every builder to download and batch every wallet proof. So let a transaction's evidence be either its wallet proofs or a *shared proof* that lists its items. This is a masked recursive step above batches, with 4,096 slots, which an aggregator makes once for all builders. A dead slot is cut at the close, so a shared proof survives the loss of any of its transactions. This departs from the rules and from the well-typed registries of Appendix B, and the theorems of Appendices A, B, D and E do not cover it. At 50,000 payments per second we compute that a builder then reads 117–162 MB per second, and that a network with four builders needs about 170 cores in place of 460.

But a builder now depends on how others have grouped the transactions, and two attacks follow ([our models](../../code/systems/one-proof-design/relay/attacks.py)). First, a block proof has a fixed number of places for shared proofs, say 4,096, of which the load fills 916. An attacker makes valid proofs in which one transaction is live and the rest are dead or copies. Each takes a place for one fee, so the spare places cost 0.08% of a block's fees. A builder can regroup thin proofs into fuller ones at 64 ms each, and 32 cores of regrouping raise the price only to 1.1%. The same holds for any batch or merge that a builder takes from a stranger. There a valid merge of copies of someone else's wallet proof takes a place for no fee at all, unless the builder counts the new items on its list before taking it. Second, a miner gains by keeping proofs to itself. Let wallets draw a miner's aggregator in proportion to its share $s$ of the work, and draw again after each block that passes them by. An aggregator that shows its proofs only to its miner lifts that miner's share of the fees to $s/(1-s(1-s))$, or from 30% to 38%.

Neither attack creates, steals or burns value. A relay rule that is cheaper than flooding and resists both is an open problem, and [the page on relaying merged proofs](../wallets/merged-proof-relay.md) proves some limits on such rules.

### What nodes must hold

At 50,000 payments per second, we [compute](../../code/systems/one-proof-design/relay/load.py) these loads, for builders who share proofs.

| Node | Reads, per second | Keeps | Relies on |
| --- | --- | --- | --- |
| Full | 117–162 MB | 184–338 GB of nullifiers at depths 512–1,152 if it prunes (Appendix G), and 10–14 TB of blocks at depth 1,152 | No reorganization below that depth |
| Stripped transactions only, without ciphertexts | 14 MB | The same window | Ciphertexts not being withheld on the fork that it credits |
| Entry nodes, to which wallets hand their payments, in total | 3.2 GB, and they send 4.2–4.7 GB if a quarter to a third of their offers to aggregators fail | Wallet proofs, until mined | Unpaid volunteers, who must pass each payment on |
| Archive | As a full node | 3.6–5.0 PB per year | Unpaid volunteers; recovery from a seed needs one |

At this rate the whole nullifier set grows by 100 TB per year, and a wallet of ours that spends, which scans every envelope, reads 102–147 MB per second.

At 5,000 payments per second, keeping all nullifiers takes 10 TB per year, and a spending wallet reads 10–15 MB per second. Even at 100 payments per second it reads 18–25 GB per day. So we estimate that wallets and state bind first, at a few hundred payments per second. For comparison, the sealed-cell design's note tree has room for 218 payments per second, or about 3,500 at its greatest depth.

### Related work

[Coretti et al.](https://eprint.iacr.org/2025/1115) study high throughput under bursts of withheld messages, for proof of stake. [Garoffolo, Kaidalov and Oliynykov](https://eprint.iacr.org/2024/099) broadcast merged proofs and pay for them, and [Bonneau, Meckler, Rao and Shapiro](https://eprint.iacr.org/2020/352) organize provers in trees. [Yaish et al.](https://eprint.iacr.org/2023/956) study transactions that impose work and never pay.

## Appendix G. Old proofs, old nullifiers and shorter proofs

A chain accumulates proofs and nullifiers, and a node that joins has to catch up with both. This appendix asks how much of each can be thrown away, and then how short a single block's proof can be made. Only covers and range proofs are part of the rules. Everything else here is an extension, outside the theorems of Appendices A and D.

Figures are for one cell per payment and 75 s blocks, and [a script](../../code/systems/one-proof-design/storage.py) computes those for covers, nullifier windows and false positives. As in Appendix D, an adopted block is *final* once it is $\mathsf{fin}=128$ blocks below the node's own tip or under a checkpoint, provided that it lies on the heaviest header chain that the node knows above its earlier final blocks. The extensions use only that final blocks stay.

### Covers

The statement of a block proof follows from the block's transactions and 160 further bytes, and a validator checks the proof with the very program that a parent would prove. So whoever holds the proofs for a range of blocks can merge them without the miners' help, under the conditions that Appendix D gives for the converse of D2.

The rules allow two such *substitutes* for a block's original evidence. A *range proof* is one block proof for a range of 64 blocks, which replaces their *bare* wallet proofs, those that miners included as they were. A *cover* replaces the block proofs and range proofs of 448 blocks. In [the prototype](../../code/systems/one-proof-design/steps/options.out), a cover takes 20 s of core time to make and 15 ms to check. Nobody is paid to make one.

A cover is 222 kB, and its reader keeps 160 bytes for each of the at most 455 proofs that it replaces. That comes to 0.66 kB per block at any load, besides the lists of bare transactions. Without substitutes a block keeps its block proof and up to 19 bare wallet proofs, or 0.06–1.2 MB.

The difficulty is that a substitute proves its range all at once. Suppose that a miner shows two blocks by one substitute, never releases their own proofs, and then forks between them. The first block is still on the chain. But its only evidence also speaks of a block that is gone, and nobody else can make new evidence. We call this a *hole*.

It is not enough to wait for many headers above the range, since headers cost the miner no evidence. Nor is it enough to count the substitute once many blocks above it have passed, and to adopt those blocks later. By then the range may have left the heaviest header chain. So the rules count, adopt and finalize in one step. Let $\mathsf{fin}'$ be $\mathsf{fin}$ for a range proof and 1,280 for a cover, so that $\mathsf{fin}'\ge\mathsf{fin}$ in every branch.

**The receive-depth rule.** A node counts substitutes only in a step that takes a chain $C$ of blocks and a set $Q$ of substitutes with these properties.

1. $C$ holds all the node's final blocks and lies on the heaviest header chain that the node knows above them. It is the node's own chain or has more work.
2. Each substitute in $Q$ passes Check (Appendix D), and its range lies in $C$, under a checkpoint or under at least $\mathsf{fin}'$ blocks of $C$.
3. Every block of $C$ passes every rule, on its original evidence, on substitutes that counted earlier or on those in $Q$.

The step adopts $C$, counts $Q$ and updates finality. A node keeps the evidence on which it passed a block of its chain until a substitute for that evidence has counted.

**Lemma G1 (no holes).** Take a node that never joins again without replay. The range of every substitute that it has counted is final. At all times, every item of its chain lies under evidence that it holds and that speaks only of blocks of its chain.

*Proof.* After the step, the range of a substitute in $Q$ is adopted, lies on the heaviest header chain above the earlier final blocks, and is under a checkpoint or at least $\mathsf{fin}$ blocks below the new tip. So it is final, and no reorganization removes it. An item of the chain passed on original evidence, which speaks only of its own block, or on a counted substitute, whose range is on the chain. The node drops either only for another counted substitute. ∎

The proof holds as well if finality is by depth alone. In [a simulation](../../code/systems/one-proof-design/chain/holes.py), a miner with two thirds of the work made a hole in all of 100 runs under each of the two weaker rules, and in none under this one.

Waiting has its costs. The blocks above a cover may themselves be covered, so a node that replays the chain takes everything above the last checkpoint in one step, up to blocks that still have their original evidence. Archives must keep block proofs 1,726 blocks deep, or more while finality stalls. A majority that shows a heavier header chain forking inside a range, and withholds the evidence, stalls a joining node there until the next checkpoint. If a format is ever replaced, a later checkpoint is needed too. Until then, the history that a joining node accepts still rests on the soundness of the old format, and during a stall so does that of online nodes.

Covers help a joining node less than one might hope. A year of them is 0.28 GB, in place of 26 GB of block proofs. But the node also reads the year's transactions, about 72 GB at one payment per second and 7.2 TB at 100, so it saves 26% and 0.35%. It could skip the replay by starting from a snapshot of the state, trusting proof of work to have kept invalid blocks out of the chain below. Either way it needs an unpaid archive.

### Pruning nullifiers

Our nullifiers are static, so a validator has to remember all of them: 1 PB after ten years at 50,000 payments per second. [One remedy](../sets/static-nullifier-exclusion.md) keeps only roots of the set in consensus, and lets anyone prove insertions and absences. Here we try to take even those roots out of consensus.

The idea is that absence from any *superset* of the old nullifiers is proof enough. Provers therefore need not agree on a data structure. Each may keep a private *index*, arranged as it likes, and prove only that the index holds everything that was filed. "This nullifier is not in such an index" becomes one more item under the block proof, and validators check recent nullifiers themselves. Devices and transactions do not change.

The proofs in this section take the witnesses as given, and exclude hash collisions and calls whose output is zero.

**Tries.** A block at height $t$ belongs to *group* $g(t)=\lfloor t/64\rfloor$. Validators hash the nullifiers filed in group $j$ into *trie* $j$, outside any circuit. A trie has depth 26, with a hash chain of nullifiers, a *bucket*, at each leaf, and goes deeper, by at most 31 levels, wherever a bucket would hold more than 22. After ten years there are 65,700 tries, which is why a prover wants one index for all of them.

**The index.** Every hash in this section is one BLAKE3 call, with its kind in the counter and data in the key. An index is a binary tree. The call at each node hashes the two children, and its 256-bit key has room for eight 32-bit *slots*. An empty subtree is the zero digest.

The index keeps 57 bits of a nullifier $k$. The top 26 select a subtree, its *stratum*. The next 31, followed by a 1 so that the word is never zero, are its *entry* $e(k)$. An entry can *sink* one level: it moves to the child that its top bit names, and is rotated by one bit.

Take entries of four bits, and put 1011 at the top of its stratum. It can sink to the right child, as 0111, and from there to the left child, as 1110. A search for the same bits compares 1011 with the slots of the first node, 0111 with those of the second, and 1110 with those of the third. However far the entry has sunk, the search meets it. The rotation makes sinking the same operation at every depth. Nodes above the strata hold no entries. In tries and in indexes alike they have a kind of their own, which differs from that of the nodes inside a stratum. Below depth 26 a trie branches on the bits of the entry, in order.

An *exclusion path* for $k$ is such a search, proved in a circuit. It opens the path of $k$ down to an empty subtree, with nodes of the upper kind on the top 26 levels and only there. It shows that no slot on the way equals the rotated $e(k)$. For later use we let it *skip* a stated number of slots.

**Lemma G2 (exclusion paths).** If an exclusion path for $k$ skips $m$ slots, then the stratum of $k$ holds at most $m$ entries that descend from $e(k)$ by sinking.

*Proof.* Those entries are the slots on the path that equal the rotated $e(k)$. The circuit multiplies the differences at all slots that it does not skip, and shows that the product is invertible. ∎

**Proving that an index holds everything.** An *inclusion* claims that some map, which only sinks, sends the entries of one tree and the nullifiers in part of a trie into another tree. It names no position, only the number of levels from its roots down to the strata or, if it reads a trie inside a stratum, how far below the stratum's top it lies. Above the strata all three trees have nodes of the upper kind or are empty, and an inclusion splits into its two halves. At $j$ levels inside a stratum, a nullifier enters as its entry rotated $j$ times. Since the trie branches on the entry's bits, that is the same as sinking it $j$ times from the top. So small inclusions can be proved separately and then composed.

**Lemma G3 (inclusions).** The programs that sink entries or insert nullifiers prove only true inclusions. A stack program composes inclusions, and uses each input toward one output.

*Proof sketch.* A nonzero source slot marks its target in a vector of bits. The circuit reads the bits as a polynomial, and requires its product with its own reversal to be a monomial, so exactly one bit is set. The target must hold the entry, or its rotation if the target lies in the child that the entry names. The stack is a hash chain that starts at the zero digest, which is no call's output, so a pop returns the last push. ∎

Each program exports the digests of the inclusions that it assumes, its *needs*, and of those that it proves, its *gives*. Each need lies *under* the one give that uses it. A *linking step* verifies such programs, provided that none of them has a public input shared by all its runs. It then uses a fingerprint, as the close does, to check that the gives equal the needs as multisets. The inclusions that it exports itself count as needs that lie under no give.

Nothing puts the programs in order, so one might fear a circular argument, in which two false inclusions each assume the other. Such a circle passes the check, but it uses up its own gives and has none left to export.

**Lemma G4 (linking).** Every inclusion that a linking step over $n$ digests exports is true, except with probability $n/2^{256}$ for each attempt at the fingerprint's challenge.

*Proof.* Except with that probability the multisets are equal, so each need can be assigned its own give, with the same digest. Start from a false export. A false need is assigned a false give, which by Lemma G3 has a false need under it. So the sequence never ends, and something in it repeats.

The first repeat cannot be a give, since that would repeat the need before it. It cannot be the export, which lies under no give. And it cannot be another need, since that would repeat the one give above it. ∎

A *certificate* claims that a map which only sinks sends all the nullifiers of tries $a,\ldots,b-1$ into the index with a given root. Its kind names the bits that the index keeps, and so do the kinds of its inclusions and of the exclusion paths that use it. A prover extends a certificate one trie at a time, by an inclusion of the old index and the next trie in a new index. The certificate is *exact* if the map is a bijection. Only the constraints of the *open* index enforce that. This is an index that follows a public policy, so that anyone can compute it from the chain.

**The rule for blocks.** A block lists the digests of up to four certificates, with or without a salt. The *context* $cx_g$ commits to the tries below $g-1$, and to the digests listed below height $64g$. A new certificate is proved against a context of the chain below its block, from which it takes the roots of the tries and any older certificate that it extends. Each listed digest has an item under the block proof, which hashes the certificate's kind, its digest and that context.

For each nullifier $nf$ of a transaction with signed height $h$, put $g=g(h)$. Two checks then divide the past between them.

- *Old nullifiers.* The validator computes an *exclusion item*, the hash of $(nf,cx_g)$. It is proved by an exclusion path with no skips, in the index of a certificate from that context with $a=0$ and $b\ge g-2$.
- *Recent nullifiers.* The validator checks directly that $nf$ is new among those filed from height $64(g-2)$ on.

These items lie under the block proof, for transactions on the bare list too. Up to a cap, a block may instead carry the programs' inputs, for validators to run themselves.

A false certificate, once listed, would go unseen and would outlive any repair of the program that let it in. So every software release that corrects a program needs a *reset*. In every context that a later block uses, it replaces the certificates listed so far by a list of its own, with the root of the open index recomputed from all the tries. Spends stall until the certificates catch up.

**Theorem G5 (exclusion).** Assume Lemma G3, and let the registry fix each program's constraints and which of its exports are needs and which are gives. Let every block be given with its witnesses, and let every reset list only true certificates. Then, except with the error of Lemma G4 summed over all attempts at linking steps:

- (i) every listed digest opens only to a true certificate;
- (ii) an exclusion item under $cx_g$ puts its nullifier outside the tries below $g-2$;
- (iii) no nullifier is filed twice.

*Proof.* We use induction on height. The context of a new certificate holds only older ones, which stay true because tries never change. Each extension adds an inclusion on the root of the next trie, which is true by Lemma G4, and composing the maps gives (i). Lemma G2 with $m=0$ then gives (ii). So an earlier filing of the same nullifier would lie at height $64(g-2)$ or above, where the validator's own check refuses it. ∎

Apart from the resets, this uses nobody's honesty, no timing and no agreed layout of the index. A transaction is mined at most 64 blocks after its signed height $h$, and $64(g-2)>h-192$. So a validator needs only a *window* of nullifiers that starts 256 blocks below its last final block. The window grows while finality stalls.

**False positives.** Keeping only 57 bits has a price. A nullifier that was never filed may find its entry in the index, and then it has no exclusion path without skips. Its owner can try a second index, with the same strata and its entries from other bits, or go back to the tries. The tries do not branch on those bits. So for such an index the registry must allow a nullifier to enter only at the top of its stratum, however deep its bucket lies in the trie, and under this rule Theorem G5 holds for it too.

**Lemma G6 (false positives).** Take an index with an exact certificate, and a nullifier $k$.

- (a) The number of entries in the stratum of $k$ that descend from $e(k)$ equals the number of filings in the certificate's tries that share the 57 bits of $k$. So a path with $m$ skips, together with openings of $m$ such nullifiers other than $k$ at distinct positions of the certificate's tries, proves that $k$ is absent from them, and an absent $k$ has such a proof if the caps on the path and on $m$ allow it.
- (b) So does a *direct opening* of the bucket of $k$ in every trie, if the caps allow one.
- (c) Model nullifiers as outputs of a random oracle, with $n_s$ of them per stratum on average. A fresh one is a false positive with probability at most $\varepsilon=n_s2^{-31}$. A payer who knows the payee's viewing key, and makes $Q$ classical attempts, finds a note that is a false positive with probability at most $Ql2^{-31}$, where $l=n_s+Q2^{-26}$. For two indexes with the same strata and entries on disjoint bits, the bound is $Q(l^2+l)2^{-62}$.

*Proof.* Rotation is invertible, so an entry and its position determine the 57 bits that it came from. The bijection gives each nullifier its own entry. By Lemma G2 the path leaves room for at most $m$ such nullifiers, and the openings account for all of them, which gives (a). Part (b) reads the tries themselves. For (c), take a union over the $2^{26}n_s$ values in an index. For the payer, count its other attempts among those values, and take a union over the attempts. With two indexes, the number $N$ of values in the note's stratum has mean at most $l$ and second moment at most $l^2+l$, and given $N$ both indexes hit with probability at most $(N2^{-31})^2$. ∎

Theorem G5 extends to exclusion items that are proved by (b), with this lemma in place of Lemma G2. It extends to those proved by (a) on the open index under three further conditions. The inclusions and certificates of the open index have kinds of their own, which only its programs give, need or extend. Lemma G3 holds for these programs with bijections in place of maps. And the certificate that a reset lists for the open index is exact. Bijections compose, so Lemma G4 and the induction then carry exactness along.

Excluding collisions asks more of BLAKE3 here than its designers claim, since the prover chooses the keys.

**Assumption (collisions across keys).** The keyed calls resist collisions, even between calls under different keys of the attacker's choice.

This holds for an ideal cipher. Appendix D assumes it for the trees inside proofs, and here it also carries hashes that validators compute. With one fixed public key for each kind, the calls of this section would not need it, at a cost given below. The bounds of Appendix A do not cover these formats.

### What pruning costs

| After ten years, at payments per second | 1 | 100 | 50,000 |
| --- | --- | --- | --- |
| All nullifiers | 20 GB | 2 TB | 1 PB |
| A validator's window, with finality at depth 128 | 2 MB | 0.18 GB | 92 GB |
| An index, [simulated](../../code/systems/one-proof-design/state/index.py) | 2.3 GB | 0.19 TB | 61 TB |
| Probability $\varepsilon$ of a false positive | $2^{-28}$ | $2^{-21}$ | $2^{-12.2}$ |

The window does not grow with the chain's age. But 50,000 payments per second need finality at depths of 512–1,152, where the window is 184–338 GB, beside terabytes of recent blocks (Appendix F).

At that load the index takes 15.5 bits of storage per nullifier, since most of the 57 are implied by where an entry sits. This is not far from the least possible. In the model of Theorem 7 of [the page on static nullifiers](../sets/static-nullifier-exclusion.md), all parties together must keep about $\log_2(1/\varepsilon)$ bits per nullifier outside cold storage, or 12.2 here.

In the same simulation an exclusion path then takes 42 hash calls, and updating the index 11 per nullifier, counting three calls for the need, the give and the stack of each new node. With fixed keys these would be 59 and 15. Updates cost more at lower loads: 48 calls at 100 payments per second, and 84 at one. These counts are for uniform nullifiers at a steady load. A full block brings 2.2 times as many, and an attacker who grinds nullifiers into one stratum lengthens its paths and updates.

A withheld index, certificate or path makes no block invalid, and a lost index can be replaced by a checked copy. What the design puts at risk is the ability to spend.

- **False positives.** At the full load, by year ten, one note in 4,600 can be spent only with a second index or an archive. A payer who knows the viewing key can aim for this. About $2^{12}$ attempts defeat one index, and $2^{24}$ defeat two. Where holders keep two indexes, the note then needs the tries, and cannot be spent if the caps allow neither proof of Lemma G6.
- **Storage moves, and does not vanish.** A *holder* of an index who serves every note keeps two of them in fast storage, at about 4 bytes per nullifier, and the tries in cold storage, which is the whole set again.
- **Nobody is paid.** That goes for archives, for building an index and for resolving false positives, and under plain flooding for all holders. If every holder and archive refuses, spends stop.
- **Relay changes.** Aggregators, and nodes that keep a transaction pool, must hold an index or ask a holder. A wallet on a node that holds none reveals where its payments come from, and cannot take part in joint payments.

Behind the hypotheses of Theorem G5 are nine rules, each of which stops a way of spending a note twice.

| Attack on our extension | Required rule |
| --- | --- |
| Link a program that has a public input shared by all its runs | Setup refuses such a registry |
| Carry a false certificate past a reset | The context reads the release's list |
| Use a reset's list on a fork with other tries | The list names a final tree of tries |
| Open a listed digest as an untyped inclusion | The digest is tied to its kind and context |
| End a state proof (below) on tries not tested for repeats | State proofs end at tested groups |
| Get needs through setup labeled as gives | The registry fixes constraints, roles and caps |
| Split an inclusion inside a stratum, so that an entry is not rotated | Kinds mark the 26 upper levels |
| Search an index on other bits than it was built on | The kind names the bits |
| Let a nullifier enter such an index below the top of its stratum | Only the index on the tries' bits allows that |

The trade is a familiar one. [Christ and Bonneau](https://eprint.iacr.org/2022/1478) prove that a chain needs either a large global state or frequent updates to its users' proofs, and discuss *proof-serving nodes*, which our holders resemble. [Szepieniec and Værge](https://eprint.iacr.org/2023/1208)'s mutator sets and [O'Grady, Meier and Policharla](https://eprint.iacr.org/2026/1987)'s Bonsai relieve validators of nullifiers by giving work to users instead. [Tomescu et al.](https://eprint.iacr.org/2018/721) and [Tzialla, Kothapalli, Parno and Setty](https://eprint.iacr.org/2021/1263) have an untrusted service prove that it updates a dictionary correctly. [Armknecht, Bohli, Karame and Li](https://eprint.iacr.org/2017/1067) address unpaid storage by tying it to mining.

### History proofs and joining

The rest of this appendix is a set of sketches. Covers still grow with the chain. A *history proof* merges any two adjacent ranges of blocks, so one proof can stand for them all. It [is](../../code/systems/one-proof-design/steps/options.out) 65 kB, each merge takes 0.5 s of core time, and checking it takes 11 ms. It verifies its own format (Appendix B), so only the single heuristic step of Appendix C applies to it, and the ladder does not.

To tie it to the chain, let the headers carry a running digest of each block proof's format, statement and last transcript state $\tau$. These values stay forever, as the proof's *stub*. A second running digest covers bare items. The stub is enough to identify the proof.

**Lemma G7 (stubs bind).** Suppose that messages have fixed lengths and canonical encodings, and that each is either absorbed into the transcript before $\tau$, or opened under an absorbed root at a position that the challenges fix. Then, barring collisions, the format, the statement and $\tau$ determine the bytes of an accepted proof.

*Proof.* Walk back along the transcript from $\tau$. This fixes the absorbed messages and the challenges, and hence the openings. ∎

This is a form of *unique response*, which [Ganesh et al.](https://eprint.iacr.org/2021/511) study for proofs of many rounds.

**Claim G8 (history).** Let a history proof count only if all its steps have one registry, both its ends are in headers, the reader recomputes the running digest between them from the stubs of its range, every block there with a transaction off its bare list has a stub, the statement in each stub is the one that the block's list and 160 bytes give, its depth is at most its number of steps, and it meets the receive-depth rule for some $\mathsf{fin}'\ge\mathsf{fin}$. Assume the heuristic, and that a proof which passes the validator's check also satisfies its parent's constraints. Then a history proof yields witnesses. Moreover, at a node that does not join again without replay, Lemma G1 still holds, and the node can prove any range that it received.

*Proof sketch.* Open the running digest backward, and apply Lemmas G7 and G1. Neighboring ranges meet at equal ends. Merging them keeps the condition on depth, since $\max(n_1,n_2)+1\le n_1+n_2$ for ranges of $n_1,n_2\ge 1$ steps. ∎

A joining node would still read every transaction, even if it reads them *stripped* of their ciphertexts. A *state proof* would do that reading for it. From the stripped transactions it recomputes the state to which the headers commit, applying the value rules, filing the nullifiers and hashing the transparent lists. It starts at a trusted or replayed state, and ends at a group that has been tested for repeated nullifiers. It verifies no block proof, so the node checks the blocks' evidence separately, through history proofs. For both to speak of the same transactions, the state proof must also tie what it applies to each block's items, through the statement in the block's stub and the digest of bare items.

That gives three ways to join. The table [estimates](../../code/systems/one-proof-design/chain/links.py) what each reads at year ten, at 1, 100 and 50,000 payments per second. The proofs counted for a branch, which runs from one upgrade to the next, are its state proof and its history proofs.

| Node | Reads | Is assured of | Trusts |
| --- | --- | --- | --- |
| Stripped replay | 85 GB, 8.5 TB or 4.3 PB; stubs and history proofs; transparent state | Validity, except of ciphertexts | Checkpoints |
| Full, from state proofs | Three proofs per branch; 4 MB, 0.4 GB or 314–468 GB; transparent state | Supply integrity; no nullifier filed twice | Also the starting state, and proof of work for spend authority |
| Light, from state proofs | Three proofs per branch; a path for each note | The same, with flows from the transparent pool unchecked | Also all transparent value, if cut off from honest peers |

All three also read 6.8 GB of headers and need unpaid servers. To choose among forks they rely on proof of work and one honest peer. A light node credits a payment only when a state proof has reached the end of its group, some time after finality, and it stops if the provers stall.

**Claim G9 (joining).** Let a node check evidence for every block, and let that evidence yield witnesses, as the heuristic and Claim G8 would provide. Assume sound state proofs from a correct starting state, and Theorem G5's conditions on the programs, the registry and resets. Then each node has the assurance in the table on any header chain through the checkpoints, even if it is cut off from honest peers and the attacker has most of the work.

*Proof sketch.* A replay runs every rule that validators check directly. State proofs meet at equal states that are tied to headers. Apply Theorem G5 and supply integrity from there. ∎

Joining by one recursive proof is the idea of Mina, by [Bonneau, Meckler, Rao and Shapiro](https://eprint.iacr.org/2020/352), which also pays its provers. [Kattis and Bonneau](https://eprint.iacr.org/2020/190) and [Chen, Chiesa, Dauterman and Ward](https://eprint.iacr.org/2020/1522) develop such proofs for other ledgers, while [Vesely et al.](https://eprint.iacr.org/2021/1361)'s Plumo syncs Celo through a chain of non-recursive transition proofs. [Campanelli, Fiore and Pancholi](https://eprint.iacr.org/2025/1413) study their security at unbounded depth. Tests for repeats arise in proofs about memory, as in the work of [Ozdemir, Laufer and Boneh](https://eprint.iacr.org/2024/979). So do multiset checks like that of Lemma G4, as in [Arun and Setty](https://eprint.iacr.org/2024/1605)'s Nebula and [Angel et al.](https://eprint.iacr.org/2025/1420)'s Coral.

### Shorter block proofs

The block proof is 61 kB, against [17.7 kB](../../code/shared/tachyon-sizes) for the final proof in a Tachyon block. One modest saving is to use the wallet proof's pin again, on the last level of the block proof's commitment. This follows Section 1 of [the page on the pinned last level](../recursion/pinned-folding-level.md). It [gives](../../code/systems/one-proof-design/steps/options.out) 54.7 kB with a longer code on that level, and the block proof takes 1.6 times as long to make.

**Lemma G10 (pinned last level).** With the pin of Theorem B2 on the last level of a recursive step, Theorem B11 holds if that level is sized for errors of at most $2^{-132}$ after grinding. In the block proof, with five folds in place of four and a code of length $2^{22}$ in place of $2^{19}$, that level then opens 8 columns in place of 20.

*Proof sketch.* Argue as for Theorem B4. Either the set of agreeing columns is small, or all rows are fixed fractions before the next challenge, and then a false row sent in the clear agrees with them at few points. ∎

We can also wrap the block proof in one more recursive step, which needs no masks. That gives 53.9 kB in 1.3 s. With the pinned last level and a code of lower rate, it gives 44.3 kB in 3.7 s, or 43.3 kB in 8.3 s.

One can go much further if no circuit will ever verify the result. A *terminal proof* proves the block proof's verifier in a first layer, which hashes its own openings with SHAKE128. Instead of sending those openings, it proves their Keccak calls in a second layer, and a third layer can do the same for the second. We [ran](../../code/systems/one-proof-design/steps/terminal.sh) the prover of [the tower design's terminal](../short-proofs/recursive-backend-block-proof.md) on our block proof, at shapes for round errors of $2^{-132}$. Times are for one core, and the two terminal sizes leave out the 160 bytes of Theorem B14.

| Proof | Size | Time to make it | Time to check it |
| --- | --- | --- | --- |
| Block proof | 60.9 kB | 1.2–1.5 s | 10 ms |
| Terminal, two layers | 15.3 kB | 10.0 s more | 56 ms |
| Terminal, three layers | 14.3 kB | 9.7 s more | 68 ms |

Under its hypotheses, among them that the circuit files conform and that no other code of the ledger calls the layers' hashes under their tags, Theorem 11 on that page, with Lemma 11′ for the sorted tree of the last layer, extracts a witness of the first layer, for classical attackers and with one use of the random-oracle heuristic per layer. That such a witness holds an accepted block proof, with true values of its tables, would follow the argument for Lemma 14 there. Theorems A and B do not cover terminal proofs.

A terminal proof travels beside the block proof and does not replace it, since a cover could not cross a block whose own proof had been erased. A party reading a terminal proof must hold the transactions. How short such a proof can be is open. Appendix E of [the page on short hash-based proofs](../short-proofs/short-hash-proofs.md) proves lower bounds, which come to 6.5–7.5 kB, for SHAKE128, provers of limited work and restricted classes of towers that do not include ours.

## Appendix H. The prototype

This appendix gives the measurements behind the main text, and the cost of each option. [The code](../../code/systems/one-proof-design/README.md) has the cell's relation, the device and transactions of Appendix D, and the provers and verifiers of Appendix B, with [the wallet proof and the batch](../../code/shared/wallet-proof) and [the recursive step](../../code/shared/proof-node) in shared folders. It runs without a network, a transaction pool or proof of work, and its blocks have no bare list, weight cap, rule on issuance or transparent-only transactions. Transparent inputs carry no signature. Envelopes are random bytes of the right length, but for the masked values of own outputs, so either output of a cell can be a payment, and nothing is delivered to a payee. The device's screen has only the sums. Besides its word order, it computes two things differently from the rules. The signer's randomness reads the set's id in place of its text, so that only the digest of the running program keeps two layouts under one id apart. And inputs to cSHAKE carry no length prefix.

### Sizes and times

A wallet proof is 61,018 bytes, or 63,311 with its transaction of 213 bytes and an envelope of 2,080, and a block proof is 60,939. The table gives the time of each stage on one core of an Intel Xeon Platinum 8375C, for [the wallet](../../code/systems/one-proof-design/cell/bench.out) and for [aggregation](../../code/systems/one-proof-design/steps/bench.out). Times are medians of warm runs, and a range is over several series or blocks. The last merge and the two largest closes were each timed once. Merges and closes over more than four batches run on copies of the same 4,096 wallet proofs.

| Stage | Core time |
| --- | --- |
| Approving and signing, with the device's code run on the host | 12 ms |
| The wallet's work on one cell | 62–65 ms |
| Its prover alone | 56–59 ms |
| [The same](../../code/systems/one-proof-design/variants.out), built for AVX2 or for 128-bit vectors | 155 or 282 ms |
| One proof from a cold start | 98–107 ms |
| Checking a wallet proof among others | 0.26 ms |
| Checking a wallet proof alone | 1.4 ms |
| A batch of 128, per slot, with the check among others | 2.9 ms |
| A batch of 1,024, likewise | 2.1 ms |
| A merge of 16 | 0.9 s |
| A merge of 256 | 7.2 s |
| A close over 1 to 4 batches of 128 | 2.1–2.3 s |
| A close over 2 to 16 batches of 1,024 | 2.7–2.8 s |
| A close over 512 batches of 1,024 | 33 s |
| A close over 256 merges made in advance | 10.8 s, or 18.0 s with the last merge |
| The block proof itself, within a close | 1.2–1.5 s |
| Checking a block proof | 10 ms, plus 15 ns per item |
| Validating a block of 512 payments | 16 ms |
| Validating a block of 4,096 payments | 61 ms |

The time of a close is the sum of its provers' times. It leaves out choosing the live slots and the digests of the first pass. Batches of 1,024, covers and large closes need gigabytes of memory.

The next table adds up the stages from received wallet proofs to block proof, per payment. Each wallet proof is checked once, among others. A node that also checks each one alone when it arrives spends 1.4 ms more.

| Payments in the block | 1 | 75 | 512 | 2,048 | 4,096 |
| --- | --- | --- | --- | --- | --- |
| Time per payment, in ms | 2,550 | 35.3 | 7.0 | 3.5 | 2.8 |
| With the second check | 2,551 | 36.7 | 8.4 | 4.9 | 4.2 |

Our gain over [the sealed-cell design](sealed-cell-design.md) is in the first level, where that design [spends](../../code/systems/sealed-cell-design/tower/bench.out) 19.2 ms per payment in a block of 512 and we spend 2.9. The rest, up to the block proof, takes 4.6 ms there and 4.1 ms here.

### A large block

To see whether the cost per payment holds at scale, [a program](../../code/systems/one-proof-design/steps/large.py) proves one block from 413,696 distinct payments, of which a twentieth are cut at the close. In [one run](../../code/systems/one-proof-design/steps/large.out), with 16 provers side by side, the 404 batches took 970 s of core time, the 26 early merges 28 s and the close 17.5 s. That is 2.59 ms for each of the 393,011 payments in the block. Validating it took 12.7 µs per payment on one core, almost all of it outside the proof.

The run counts the provers' processor time. It has no transaction pool, relay or following block, and the notes that it spends are minted for it. Only 26 of the last merge's 256 children are distinct. Batches are made before the cut, so if half of the payments were cut, the cost per payment would double.

### What the checker trusts

The checker, its loader of tables and its order of inputs are trusted code. The checker binds a statement by its position among the inputs, and not by the digest in its constraints. A forged program can pass the test at setup (Appendix B). So the circuit files, including the last verifiers' programs, must be fixed by their digests.

### Options

Each row is a variant to be compared with the prototype, whose wallet proof opens 26 columns, takes 576 hash calls to verify and 56–59 ms to prove. [A script](../../code/systems/one-proof-design/cell/shapes.py) finds the shapes and sizes of the wallet proofs. Times are medians, for [wallets](../../code/systems/one-proof-design/cell/bench.out), [batches](../../code/systems/one-proof-design/variants.out) and [the steps above them](../../code/systems/one-proof-design/steps/options.out). Shorter block proofs are in Appendix G.

| Option | What it gives | What it costs |
| --- | --- | --- |
| Open 31 columns | The wallet's prover takes 43–45 ms | 66.4 kB and 624 hash calls |
| Split the cell into a value proof and an authority proof | Two provers, and a value proof that need not wait for approval | 99.1 kB and 945 hash calls; 35 ms of work before approval, and still 63–64 ms after |
| Sixteen signature checks | Quorums up to 15 | 111 kB and about 977 hash calls, computed for a circuit of 5,583 calls |
| Published coding theorems in the wallet proof | No need for Theorem B2 | [At least 47 opened columns](../../code/systems/one-proof-design/wallet_proof.py) in place of 26 |
| Round errors of $2^{-136}$ | 66.9 quantum bits in Theorem B(i), in place of 64.9; no change for spend authority | 1.2 kB and 11 hash calls more per wallet proof, and 70–75 ms in its prover; 1.1 times the time for a batch of 1,024, and 1.4 times for one of 128; 1.9 kB more per block proof, and 0.3 s more per close |

The split restores the sealed-cell design's signing order, and sixteen signature checks restore its quorums. The wiring, the merges and the bounds of this page are for neither. With the split, supply integrity would rest on both formats, cells would have to stay masked from peers and delegated provers, and privacy and the ledger would need new arguments.
