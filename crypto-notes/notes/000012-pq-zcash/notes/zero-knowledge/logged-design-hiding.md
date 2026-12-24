# The logged design: what one more proof hides, and what stays visible

[The logged design](../systems/logged-design.md) is our shielded ledger whose hash-based proofs merge with no random oracle in any circuit. It leaves a few digests of every proof on chain, so that validators can derive the challenges themselves. That lets us prove extraction where recursive designs assume it, but it also leaves a trail. A block shows how its proofs were merged and roughly how long each payment waited, and anyone who has handled a proof can find it again on chain.

[Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, has four features that this design lacks.

- **(a) Hidden merges.** A merged proof hides the proofs and the tree below it, even from those who held them.
- **(b) Rerandomizing.** A *stranger*, who shares no secret with the payer, can make a proof [unlinkable to the one it came from](../../goals.md#r18).
- **(c) Blind sync.** A *sync service* can prove the *history* of a note (a coin), that it was not spent in the past, while [staying blind to its eventual spend](../../goals.md#r15).
- **(d) Lifting.** A stranger can [move a proof to a newer *anchor*](../../goals.md#r26), the state of the chain to which the proof refers.

How much of this can we get back by adding one more proof, a server or another primitive?

It depends on who is looking. From someone who reads only finished blocks, one more zero-knowledge proof per block can hide the anchors within a public window, or the merge tree among those that fit some posted sizes. In a full block, either costs at most about three bytes per payment. We prove both for classical attackers, with ideal oracles and correct circuits, provided that everyone who held the hidden data is honest and never shows it. So that data must be handed over privately. The design's wallets normally gossip their payments, and one listener would then learn every anchor.

Those who relay, merge or mine the proofs still see what they saw before. None of the additions here gives (a) against them, or gives (b) or (c) in full. A barrier explains part of the reason: whoever makes a proof knows which oracle queries a validator must repeat to check it.

## The design that we add to

A proof is split in two. Its *stub*, one digest per round, stays on chain, where validators ask the oracle for its challenges. The rest is its *body*, which can be checked with an ordinary hash, and so inside another proof. A wallet *releases* its payment by handing it to strangers, with about 186 kB of proofs. The *wallet proof* shows that the payment is valid, and the *approval proof* gives the signing device's consent.

The ledger has two stages. In the *first stage*, a *block prover* checks all the wallets' bodies inside a *block proof*. In the *second stage*, anyone can be a *merger*, and replace up to four bodies by one *merge proof*. Merge proofs can be merged in turn, and the block logs the resulting tree. A payment can be *cut* out of a tree with no new proof, which leaves a mark in the log.

Time is divided into *epochs* of 28 days, and a note has a different *nullifier*, the value that marks it as spent, in each. To prove its history, a wallet shows that each past nullifier is absent from a sorted Merkle tree of that epoch's published ones. We call each such lookup a *read*.

Unless we say otherwise, our figures are for a payment with two inputs, a payee and change, on a chain 10 to 20 years old. They leave out the memo, which this design requires and which adds 1.7 kB with ML-KEM-1024. A full block has 910 payments, and a block of 75 is one payment per second.

## Hiding from readers of the chain

### The lift hides anchors

A payment proves that its inputs lie in the tree of notes as it stood at some height, and shows that height. By default a wallet picks the tip less ten. So if a payment with anchor 960 is mined at height 1,000, everyone can infer that it waited about thirty blocks.

Tachyon moves an anchor by recursion, but merely hiding one takes much less. Let the wallet proof keep its root of the note tree private, and commit to it under a salt. We hash the commitment into the proof's first digest, which stays on chain anyway. The payment travels with a 34-byte *slip* that opens the commitment. Whoever holds the slips for a list of payments can prove that each first digest commits to *some* root in a public window of recent blocks. This is the *lift proof*, or *lift* for short. It checks a few hash calls per payment, and never verifies another proof.

Theorem L1 of [the page on lifting anchors](../sets/anchor-lifting.md) shows that the ledger stays safe. Theorem L3 shows that an observer cannot tell two choices of anchors apart, if the choices agree in everything public. That includes the window, the anchor's epoch and whether the payment could still be mined in the next epoch. The slip must reach only honest parties, so the theorem does not cover a gossiped one. Nor does it cover a payment whose witness is lent to an outside prover. Against an observer who holds the secret behind the wallet's viewing keys, it holds only if the release's fresh randomness is uniform and unseen. A block prover may also skip the lift and show the anchor, and the theorem needs this never to happen to the payment, even in an orphaned block.

This is less than Tachyon's feature (d), since the lift makes only one hop, needs the slip and does not extend the payment's life. It also has a free competitor. If every wallet rounds its anchor down to a multiple of 8, most of the same information disappears, and new notes take an average of 4.4 minutes longer to become spendable. [In simulation](../../code/sets/anchor-lifting/wait_bits.py), such a grid leaves only 0.1–0.2 bit about an ordinary payment's wait for the lift to hide. The lift matters more for long-delayed payments. An anchor lives for 4,096 blocks, or 512 points of the grid, so for those payments it hides up to 9 further bits. A wallet that is online can instead prove such a payment again at a newer anchor, with no new approval, [by default](../systems/logged-design.md#what-leaks) for 21–43 hours after planning it. The lift spares it that work, and covers longer waits.

### The cap hides the merge tree

The tree is on chain because validators must connect each proof to its parent. The *cap* is a zero-knowledge proof that does this for them. Merge proofs are made in batches that share a stub, and the block lists the payments and the batches without saying what lies under what. The cap shows that *some* wiring of those payments under those batches passes the validator's tests.

Suppose that eight payments were merged in two fours. The plain log shows which four went together, and so hints at when they arrived. Under a cap, each batch still declares the sizes of the subtrees below it, and if those are exact a reader can tell that there were two fours. But all 35 ways of dividing the payments fit what was posted.

The difficulty is in the proof of safety. Our extractor reruns the attacker many times, and it needs the wiring in every run. Without a cap it reads the wiring off the chain, and getting it from the cap by rewinding would add a level of reruns. So the cap carries the wiring encrypted, and we make its prover show the key to the oracle.

The prover commits to a random line whose value at 0 is the key. It must then publish a point of the line at which the oracle's answer has 17 zero bits. One point says nothing about the key, but the search takes about $2^{17}$ queries, and any two of them give the key away. The extractor sees those queries, and the public does not. To keep the key from the extractor, a prover must succeed at its first try, and with seven lines that has probability $2^{-119}$. This is the idea of [Fischlin](https://doi.org/10.1007/11535218_10)'s transform, in the form that [Ganesh et al.](https://eprint.iacr.org/2022/1618) give it after [Kondi and shelat](https://eprint.iacr.org/2022/393). It relies on reading classical queries, and a quantum version of our argument is open.

Theorem H of [the page on the cap](masked-merge-tree.md) shows that a reader of finished blocks cannot tell apart two trees that fit the posted batches and their sizes. The block prover must be honest, and so must the mergers whose work is hidden, who may never show their merge proofs to anyone else. Exact sizes can still betray a cut, and so can a batch that is listed again in a later block.

The cap takes over the lift's job too, and proves that the anchors lie in the window. Corollary A+ there shows that the combination is safe. That it hides the tree and the anchors at once is a conjecture.

Here too there is a simpler way. A block prover who holds every body can prove them directly, as in the first stage, or rebuild a tree that depends only on the list of payments. By the table below, these take 946 and 904 bytes per payment in a full block, the second including a lift. The cap is for a block prover who wants to use the mergers' work instead of redoing it. The sorted covers of Appendix A share out the merging too, if everyone follows one rule.

### Piles hide which inputs and outputs go together

A block normally lists each payment with its nullifiers and outputs. So a payee who finds their own output also learns the payment's fee, anchor and number of inputs. We can instead list each payment's public fields and stubs in one place, and pool the nullifiers and outputs in sorted *piles*. One zero-knowledge proof for every 512 wallet proofs shows that the piles are a rearrangement of the values that those proofs commit to. The two outputs of a wallet proof stay together as a pair.

This goes beyond the four features, and we know less about it. Section 1 of [the supplement to this page](logged-design-hiding-proofs.md) sketches why it is safe. We conjecture that it hides the grouping from readers who never saw the payments being relayed. Even then, a payee who is paid repeatedly can narrow down the payer, if it learns who sent the payments in each pile. And a payment no longer has [a stable transaction id](../../goals.md#r9).

### What the three cost

We compute these bytes from a model fitted to the sizes of measured block proofs, with scripts for [the lift](../../code/sets/anchor-lifting/lift_price.py), [the cap](../../code/zero-knowledge/masked-merge-tree) and [piles](../../code/zero-knowledge/logged-design-hiding-proofs/pile_price.py). Each addition is priced by itself, and the cap includes the anchors.

| On-chain bytes per payment | Block of 910 | Block of 75 |
| --- | --- | --- |
| **Second stage, with no addition** | 902–1,030 | 1,230–1,353 |
| Change with the lift | +2 | +12 to +18 |
| Change with the cap | −7 to +3 | +31 to +58 |
| Change with piles | −9 to 0 | −24 to +37 |
| **First stage, with no addition** | 946 | 1,615 |
| Change with the lift | +2 | +17 |
| Change with piles | +4 | +14 |

With no addition, the second stage ranges from one merger for the whole block to one for every four payments. The cap is priced on the same trees, and its +3 is for the further case of merge proofs that share no stubs, where the design alone takes 1,071 bytes. Its +58 also assumes one circuit size for all blocks. The lift and piles are priced for a single merger, and their ranges depend on how the new proof is sized and where it is checked. Piles are compared with a design that already shows second nullifiers late (Appendix A). Their figures leave out payments that cross an epoch boundary, and 64 more bytes on a payment that moves public coins or has an expiry.

So in a full block the extra proof nearly disappears, because its own body is checked inside the block proof. The cap can even save bytes, since the wiring leaves the chain. Small blocks feel it more. Near 16 payments, where each takes about 2,400 bytes in the second stage, the lift adds 54–67 and the cap 165–325. In the first stage each takes about 3,600 bytes, and the lift adds 85.

The cap also costs work. Merging and proving a full block take about 80 core-seconds in [the design's prototype](../../code/systems/logged-design/chain/run_times.out). [Our prototype of the cap](../../code/zero-knowledge/masked-merge-tree/cap) adds 3–5 for the block prover, and [we compute](../../code/zero-knowledge/masked-merge-tree/cap_tree_bytes.py) up to 32 more for the mergers, who grind longer. Nothing in the rules rewards anyone for this effort.

### What the theorems assume

A proof added for privacy becomes part of what keeps the ledger sound, and a fault in the circuit of the lift or the cap could create money. The theorems take it as a hypothesis that the new circuits express their relations, which [compiled programs check or test](masked-merge-tree.md) on given shapes of the cap's prototype, along with [the design's own assumptions](../systems/logged-design-premises.md).

The theorems also cover only chains that follow the new rules from their first block. For the cap that means merging from the start, whereas the logged design switches merging on later. To add the lift or the cap by an upgrade, a chain must allow more at genesis than Lemma S6.4 of [the design's theorems on pruning and upgrades](../systems/logged-ledger-theorems-pruning.md) does. We sketch this only for the cap.

With either addition, we sketch that trees can still be joined and cut, and that a validator can join late. That a valid payment can still get mined is a sketch for the lift, and open for the cap.

If the new constraints have the same soundness errors as the old, the second stage keeps its 111 bits of *supply integrity* under the lift or the cap. That is, with ideal oracles our bound on the probability of creating value reaches 1/2 at $2^{111}$ work. For the lift in the first stage we prove 117 bits, and expect the design's sharper 120 to carry over if the lift proof grinds as much as a wallet proof.

Both hiding theorems say that an observer cannot tell two given runs apart. The design's general privacy statement, Theorem B of [the ledger's theorems](../systems/logged-ledger-theorems.md), asks for a simulator instead. It is a sketch, and proving it with these additions is open. Neither hiding theorem uses that simulator. The cap's rests on a pseudorandom function and fresh secret randomness. The lift's takes Theorem B's assumptions, but it leaves the memos real, and pays only for the pseudorandom function, collisions of digests, guessed or repeated keys and failed nonces. With ideal values its bound is about $T^22^{-249}$ at total work $T$, which reaches 1/2 near $2^{124}$.

## Blind sync

For blind sync we would like a service's proof to vanish inside the wallet's. In this design its stub would go on chain beside the payment, where the service would recognize it. The service could post its proof separately, ahead of the spend, and the spend could cite the result by a hidden path. But asking is not hidden, and a spend that waits for the post can be dated by the service. Section 5 of [the supplement](logged-design-hiding-proofs.md) argues that this hides no more than asking a server for the Merkle paths of the reads. What we can do is make histories cheaper for the wallet itself, by the half steps of Appendix A.

## Why it is hard to hide a merge from the merger

A merger knows the points at which it queried the oracle, and it can run the validator on any block. If the validator queries a point that only this merger would have asked, the merger has found its work.

So suppose that a merger sends one message, that later steps use no secret key, and that the merger cannot tell whether a block was built on its work. Then validators almost never query the points that are the merger's alone, those that a rerun of the merge would not repeat. Lemma 2 of [the page on steps that leave no trace](untraceable-steps-barriers.md) proves this for an ideal oracle.

A deterministic merger has no such points. With luck, even finding its proof in a block tells it nothing, because someone else would have grouped the same payments and made the very same proof. Lemma 3 there bounds this luck. Let the merger take a random batch of independent payments, and consider those of the merger's points that join one member to the others. Suppose that the batch is a share $p\le 2/3$ of the payments pending, and that merging costs validators $k$ more queries per payment. Then on average validators query such points for a share of at most about $2pk$ of the members. For a batch of 64 among 1,024, that is 3/8 at $k=3$, and it is vacuous at $k=8$. At $k=3$ it is vacuous from $p=1/6$, and larger batches need an assumption on how the added queries are grouped.

For the remaining members, validators repeat none of those queries. So the merger could have made up the answers, and chosen its own challenges. Soundness has to come from somewhere else. Theorem 12 of the same page sketches where, in an ideal world in which a proof is an opaque token that can only be made and checked: later parties must check those members' own proofs or redo them. If the merger's message is all that they get, it must carry about one proof for each such member, which is just what merging was meant to avoid.

Adding another primitive weakens the conclusion. Then only the approval proofs must be handed on, and only for keys that are used once, whereas the design's accounts reuse their keys from payment to payment. Even this needs the hypothesis that the ledger stays safe against someone who holds all the primitive's trapdoors. Without it the theorem is false, because the added primitive could itself be an argument that merges (Section 3 there).

Rerandomizing meets a similar barrier, which is proved as Corollary 4 there. Take a one-message proof whose simulator has no trapdoor, and programs fresh oracle points each time. If later steps hold no key and cannot prove the statement alone, then validators must query one of those points, and a holder of the proof can recognize it in the block. We sketch why the design's wallet proofs are of this kind. Its approval proofs are not, since they repeat exactly when a request is repeated, and Proposition 22 treats them for the design's own validator.

These barriers are partial. Real proofs, including the logged design's, are not opaque tokens, and no lower bound on their size follows. So a hidden merge that hands on less than 2 MB, say, is not ruled out. The hypotheses also leave out round trips, helpers with keys, points that are posted whether or not they are used, stubs that are forced to be unique, and signatures checked inside circuits. Appendix B lists some ideas, most of them with servers or keys.

## Replacing the proofs instead

The widest exit is to let a circuit compute the challenge hash. A proof can then verify earlier proofs whole, and merge or rerandomize them with no stub left behind. On different statements, with randomness expanded from a seed, our prototypes check and rerandomize [a hash-based proof](unlinkable-reproofs.md) of 109 kB in roughly 0.4 s, and [a lattice proof](hiding-lattice-release.md) of 497 kB in 0.13–0.14 s. What we give up is the thing that the logged design was made for, since the soundness of the recursion is now assumed.

Most of our designs take this route. Here are two, both of which lift and rerandomize. [The recursive design](../systems/recursive-design.md) merges hash-based proofs. Its 128 kB variant [takes](../../code/systems/logged-design/bytes/tables.py) 567 on-chain bytes per payment in its largest block of 500, and 1,785 in a block of 75, with three new notes per payment. [The lattice-node design](../systems/lattice-node-design.md) merges by Module-SIS folding, and has a sync service that holds no keys. [Its prototype](../systems/lattice-folding-build.md) takes about 500 bytes in a block of 910 and 1,500 in a block of 75, and extraction through its recursion is assumed too. In both designs we prove on paper that a released proof hides its witness, for true randomness and under hypotheses on the circuits and provers. For the first this is Corollary 10 of [the page on what a step hides](proof-cycle-node-hiding.md), which Proposition B of [the coding page](../short-proofs/self-verifying-proof-coding.md) carries to this variant. It holds up to the probability that an earlier step in making the proof fails. For the second it is Theorem P0 in [its Appendix B](../systems/lattice-node-design.md#5-privacy), which also assumes accurate samplers and unseen timing, and sets refusals aside. Both prototypes expand their masks from a seed. The first then hides computationally, by Theorem 11 of the page on what a step hides, if one string in its seed is uniform, secret and used nowhere else, the prover's run is determined by its strings and its input, and these uses of BLAKE2b are pseudorandom and resist collisions. If the strings repeat, as after a clone or a rollback, it still shows whether the input repeated too. Our evidence for the hypotheses on its circuits and provers is for its 81 kB variant alone. The second also filters its masks in floating point and so falls outside its theorem.

For Tachyon [we estimate](../../code/shared/tachyon-sizes) 775 and 992 on-chain bytes per payment in blocks of 910 and 75 with two new notes, and 967 and 1,184 with three. [Chapter 7](../../07-recursion.md) and [Chapter 8](../../08-zero-knowledge.md) compare the two families.

## Appendix A. Side results

These are separate options, each analyzed alone. The first is in Section 8 of [the page on lifting anchors](../sets/anchor-lifting.md), and the others are in Sections 3 and 4 of [the supplement](logged-design-hiding-proofs.md).

**Second nullifiers shown late.** A payment that might be mined in the next epoch shows each input's nullifier for both epochs. Committing to the second, and showing it only if it is needed, saves 8–9 bytes per payment on average. We prove that this is safe on a chain that uses it from genesis, given correct circuits. Its privacy is open. If someone strips the commitment's salt, the payment is dropped at the epoch boundary, and a wallet that has lost its files cannot send it again.

**Sorted covers.** A block's *cover* is its log of merges together with its block proofs. If everyone follows a fixed rule for sorting payments into a tree, the cover depends only on the chain, the released payments and whether the block is proved directly or by merging, whoever did the merging. We prove this if proofs parse uniquely and provers agree bit for bit. The block must have no cut, no payment checked outside the tree and no maliciously made bytes, and validators do not enforce the rule. [In simulation](../../code/zero-knowledge/logged-design-hiding-proofs/sorted_covers.py), splitting the work sixteen ways under this rule costs 35–36 bytes per payment more than one tree over the whole block.

**Half steps.** A wallet proof has room for a fixed number of reads, so that it hides the age of its inputs, and that room doubles in steps as the chain grows. It allows for both inputs to be as old as the chain. With *half steps*, the two inputs share half the room. Uploads fall from 186 to 157 kB in years 10 to 20, and from 248 to 189 kB in years 20 to 40. They take 253 kB up to year 80, for which the design itself has no parameters. Finer steps alone would get part of this, and leave gains of 14–29 and 28–59 kB.

A payment that does not fit must add a third input and output, or first send a note to its own account, and this shows age. How often depends on how old notes are when they are spent. We use the four distributions in Section 4.1 of [the supplement](logged-design-hiding-proofs.md#41-two-columns-and-two-bits). Three are published fits, which we extend beyond their data, and the fourth is our own assumption, with many more old notes. If half of the payments have a second input, [we compute](../../code/zero-knowledge/logged-design-hiding-proofs/half_step_shares.py) that 0.02–0.7% of payments do not fit under the three published fits, and about 4% under our distribution. [Two other fits](../../code/zero-knowledge/logged-design-hiding-proofs/other_age_fits.py), from Table 3 of [Ronge et al.](https://eprint.iacr.org/2020/1550), give 2–11%. All these shares double if every payment has two inputs. The design's classical bounds on inflation and theft carry over to a chain with no upgrades, if its assumptions hold for the new circuits. Supply integrity keeps its 120 bits in the first stage, and privacy is a sketch.

## Appendix B. Open ideas

An addition would be attractive if it gave one of the four features in full, for less than 300 more bytes per payment on chain, 2 s per merge or lift, and 2 MB relayed. Whether one exists is open. None of these ideas is shown to give a feature in full within those limits, though several give a part. They are sketches, whose safety and hiding are open too. Where validators rely on a tool's own proof, supply integrity rests on that tool as well.

- **Private reads.** Private information retrieval lets a wallet fetch the data for its reads without telling the server its nullifiers ([Chapter 9](../../09-delivery.md)). The server still sees when the wallet asks, for which epochs and how often. Nothing goes on chain, but the wallet still does the proving.
- **Proving under encryption, or on shares.** A server that proves on encrypted data, after [Garg, Goel and Wang](https://eprint.iacr.org/2023/1609), or several servers that prove on secret shares, after [Ozdemir and Boneh](https://eprint.iacr.org/2021/1530), might keep a sync service blind. [Our page on private server proving](private-server-proving.md) explores the first route. The second needs servers that do not collude, and a new proof system.
- **Encrypting to block provers.** A wallet could encrypt its slip to the block provers, to hide its anchor from relays as well as from the chain. That takes one ciphertext for each block prover's key. Relays can no longer check the slip, so they need a lift to check instead, made by the wallet or a helper that it trusts.
- **Piling at a server.** A wallet could encrypt its payment to one chosen server, which gathers a batch and piles it before anyone else sees it (Section 1.3 of [the supplement](logged-design-hiding-proofs.md)). That server still knows the grouping.
- **A proof with no oracle.** Such a proof has no oracle points to recognize. [Peikert and Shiehian](https://eprint.iacr.org/2019/158) construct non-interactive zero knowledge from LWE. The obstacle is size. Our [oracle-free lattice proof](oracle-free-lattice-nizk.md) takes 19–86 MB in a prototype of a close variant, with a reference string of 0.55–1.2 GB. Our rerandomizable arguments, [with](../recursion/self-incriminating-recursion.md) and [without](../systems/ranked-records-ledger.md) circular security, are asymptotic results and far too large to use.
