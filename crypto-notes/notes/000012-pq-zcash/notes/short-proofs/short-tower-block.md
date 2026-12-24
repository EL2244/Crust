# The short tower: a hash-based block proof in four fixed levels

[Tachyon](../../01-tachyon.md) merges the proofs of many payments into one, by recursion to any depth. Hash-based proofs can do the same, but their security arguments do not come along. Those arguments treat the hash as a random oracle, while a circuit that verifies a proof has to compute that proof's hash gate by gate. So recursive designs usually [assume extraction](../../07-recursion.md) rather than prove it.

How much more can we say if the recursion is cut short? Here we fix a *tower* of four levels of proof, and give each level a set of hash inputs of its own. We can then idealize the top level's hash alone, extract the proofs beneath it, and repeat. Each of the four steps is a theorem in its ideal model, for classical and quantum queries. Passing from a real hash to an ideal one is a heuristic, used once per level, and no theorem joins the levels. If we add up the steps' losses anyway, with no charge for the reductions' time, they leave 127.1 bits against a classical attacker who tries to create money. The quantum figures for the whole tower are weak, and rest on a count of the reductions' time that we only sketch below the top level.

The result is the block proof of [the tower design](../systems/tower-specification.md), a shielded ledger built on these four levels. In a prototype it takes 95 kB for up to 512 payments and 126 kB for up to 6,144, and is checked in about 4 ms. In blocks of 1,000 payments or more, making it takes 5 to 8 ms per payment. The price is Tachyon's open merging: a mempool has to keep every payment's own proofs, 145 kB of them.

## The design

### Four levels

A payment is a *group* of up to four *actions*, each of which spends or creates a note. From the bottom up, it passes through these proofs.

1. A *history proof* shows that the notes being spent were not spent in an earlier *epoch*, a run of blocks whose nullifiers validators no longer keep.
2. The wallet makes two *wallet proofs* for the group. The proof V covers values, and shows that the spent notes exist under an *anchor*, a digest of the ledger at some block. It also verifies the history proof, which stays hidden. The proof S covers spend authority: it shows that the owner's device signed.
3. A *batch* verifies the wallet proofs of 1,024 groups, one group in each *slot*. It needs no secrets, hides nothing and stays off chain.
4. The *block proof* verifies up to 64 batches, and is masked so as to hide them. It is the only proof on chain. Other pages call it the *top*, and its maker is the *block prover*.

Each level commits to its data and derives its challenges with one hash, its *oracle*. Wallet proofs use SHAKE128, and the block proof uses BLAKE2b, which none of the circuits computes. Batches and history proofs both use BLAKE3, with *tags* in the input that keep them apart.

![The four levels, each with its oracle and the hashes that its circuit computes. A device's signature enters the wallet proofs, and a validator checks the block proof. A seal can stand in for the last two levels. It is a block proof that verifies the proofs beneath it in a single step.](figures/short-tower-block-1.svg)

All the circuits and verifier programs sit in one *circuit file*. The ledger fixes it by its hash, the *circuit digest*.

### Tying the proof to the block

The statement of a wallet proof is a 32-byte *item*. A block lists its payments, and the block proof must show that their items sit in slots of valid batches. If the list had to match the slots in order, dropping one payment would mean remaking every batch from there on. So the block prover commits to *live bits*, which mark the slots in use.

Suppose that three slots hold the values $s_1,s_2,s_3$, and that the block lists two nonzero values $l_1,l_2$. The prover commits to the slots and to bits $b_1,b_2,b_3$. For a random challenge $\gamma$ it then proves

```math
(\gamma+b_1s_1)(\gamma+b_2s_2)(\gamma+b_3s_3)=\gamma(\gamma+l_1)(\gamma+l_2).
```

An unused slot contributes a bare $\gamma$. The two sides are the same polynomial only if the nonzero live values are the listed ones, in some order, and different polynomials almost never agree at a random point. Here $\gamma$ is one of the block proof's own challenges, so this fingerprint needs no further oracle.

Anchors need more care, because an anchor names a block and so tells when a wallet made its proof. The block proof takes a public table of anchors, and shows that each V's anchor is in the table, at a hidden index. This *anchor lookup* takes the place of moving all the proofs to one newer anchor. Appendix B gives both constructions.

### The signer

The device that approves a payment holds a seed, keeps no count and proves nothing. It signs with a variant of SPHINCS+C, and S verifies the signature. The scheme's digits have a fixed sum, so a verifier walks exactly 71 steps of hash chain in each layer, however they fall among the chains. Our circuit has just 71 such steps per layer, and can route each to one of 15 chains. The signer retries a counter until its digits fit these windows. Routing saves a third of the 1,985 hash calls that an unrouted parameter set of equal signing cost would take, and adds 852 selections (Appendix E). An emulated Cortex-M4 [signs in 3.5 s with two passes and 5.2 s with three](../../code/signing/stateless-hash-signer/device.out), at an assumed 64 MHz and without using floating-point registers.

S can be proved only after signing, so we lose Tachyon's [signing and proving in either order](../../goals.md#r6). [Shifted lattice keys](../keys/either-order-signing.md) keep much of it.

The wallet's computer can rebuild its own state too, if the proofs' masks derive from the seed. Equal inputs then give equal proofs, which an observer can see. The block prover keeps the wallet proofs and a secret for its own masks.

### What it costs

Our programs for [the wallet proofs](../../code/shared/wallet-proof/README.md), [the batch](../../code/shared/wallet-proof/batch/README.md) and [the block proof](../../code/short-proofs/short-tower-block/README.md), referred to as the prototype, supply the sizes and times quoted here. All timings use one core, as Appendix F describes.

| Payments in the block | 75 | 910 | 6,144 |
|-|-|-|-|
| Block proof, kB | 95 | 101 | 126 |
| Batches and block proof, ms per payment | 31 | 7.3 | 5.4 |

The times are sums of timed parts. The block prover needs about 5 GB of memory, and a processor with the GFNI instructions for binary fields. At these sizes, portable code checks a block proof in 6 to 8 ms. A wallet proves in [0.23 s](../../code/systems/tower-specification/times.out), and two ten-year-old notes add [0.6 s](../../code/sets/pruned-epoch-nonspend/child/times.out) for their history.

[Tachyon spends](../../code/shared/tachyon-sizes/README.md) 17.7 kB on each aggregate of up to about 1,800 payments, and 32 bytes more on each merged payment. [That makes](../../code/short-proofs/short-tower-block/figures/blocks.py) 47 kB at 910 payments and 329 kB at 7,500, against the tower's 101 and 138 kB. The two meet near 2,300 payments, mostly because of the 32 bytes.

Memos change the comparison of whole blocks. [The specification](../systems/tower-specification.md) allows a block 2.1 MB of shielded data beside its proof. That holds about 6,000 of our payments with no memo, but about 900 if each carries a memo with an ML-KEM-1024 ciphertext. Our blocks are then larger than Tachyon's in all but the smallest blocks, if its memos average under 1.3 kB per payment (Section 2 of [the block proof for recursive back ends](recursive-backend-block-proof.md)).

The larger loss is that we no longer have a proof that [anyone can merge and take apart](../../goals.md#r26). Anyone can make a batch, but it does not replace the wallet proofs under it, and mempools see anchors and dropped payments. Live bits help only so far, since the length of the list fixes how many batches the block proof verifies. When a rival block takes some payments, the rest can be spread over too many. In [simulated mempools](../../code/short-proofs/short-tower-block/mempool/rival_blocks.out), a block prover that refreshed its candidate block every 5 s needed old wallet proofs again after 98 to 100% of rival blocks. With refreshes every 15 to 30 s the share was 89 to 100% if rivals missed 2% of the payments, and 40 to 99% if they missed none.

## The theorem

### One level at a time

Suppose that an attacker outputs a block proof that passes. Model BLAKE2b as a random function. No circuit computes it, so nothing else has to change. From the attacker's queries we can read off the table that it committed to, and in the table we find batches that pass. We now have an attacker that outputs batches.

The next step looks harder, because the batch's oracle is BLAKE3, and the wallet proofs' circuits compute BLAKE3. We cannot replace the whole function. But the batch calls it only on inputs that carry its tags, a sparse set that we call a *slice*. So we put a random function on the slice and leave the real code everywhere else, including inside every circuit. In this ideal world we can extract wallet proofs from the batch. Two more steps give us the witnesses.

Each step needs its level's proof system to be *round-by-round sound*: in each round only a small set of challenges is *bad*, and from an accepted transcript with no bad challenge we can extract a table that satisfies the circuit. The density of the bad set is the *round error*. We size every round for $2^{-132}$ or less, and the history proof's for $2^{-140}$, with 256-bit digests. This meets [profile P1](../../conventions.md#security-bounds).

The *step theorem* (Theorem 1 in Appendix A) then says that, with its slice ideal, a level can be replaced by a *box*. The box is an ideal verifier that accepts a proof only if it is handed passing proofs for the level below. The replacement barely changes the probability of any event that is stated in terms of public data and of notes whose openings are shown. With $Q$ classical hash calls and round error $2^{-132}$, the loss is about

```math
\frac{Q}{2^{132}}+\frac{Q^2}{2\cdot 2^{256}},
```

the probability of drawing a bad challenge or finding a collision. This reaches 1 at $2^{128.4}$ calls. The quantum bound reaches 1 at $2^{64.9}$ queries, even with $2^{80}$ classical calls beside them.

On this page, "$`b`$ bits" always means that a bound reaches 1, rather than 1/2, at $2^b$ work in an ideal model. We count the calls of all parties and round down.

### The heuristic

Before each step we have to move the attacker from the real hash to the ideal slice. This is a form of the random-oracle heuristic. We take it once per level, for the tower's own circuit files and the event that the attacker wins:

> Whoever can exhibit an attack with the real hash can exhibit an equally successful one with the slice ideal, at equal cost, counting the work of finding the attack.

At the top there is a recipe for the new attacker. One that uses BLAKE2b as a black box can have its calls rerouted to the random function. That it then wins as often is still assumed, and this is the usual random-oracle heuristic, for a hash that no circuit computes. Lower down rerouting fails, because the attacker we hold by then contains provers that work on the hash's code. Some circuits also compute a hash that is an oracle at their own level or above. The wallet proofs compute the batch's hash. The history proof computes its own, and also [TurboSHAKE's](https://eprint.iacr.org/2023/342) permutation, which is 12 of the 24 rounds of SHAKE128's.

The heuristic can hold only for particular circuits. Our proofs leave many of a circuit's wires uncommitted, and [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) show how a crafted circuit can prove false statements in a system of that kind. So we grant the heuristic case by case, to fixed circuits with two properties, which are hypotheses on the circuit file. First, they interpret no program. For ours this rests on their design, and lies outside the mechanical checks of Appendix D. Second, neither a circuit, whatever the witness, nor the tests of its interactive verifier hash an input in the level's own slice, where its challenges are derived. For the history proof, which computes its own hash, the second property needs the circuit to fix the flags of its BLAKE3 calls (Section 2 of [the end-to-end analysis](../systems/tower-design-end-to-end.md)). [A symbolic check](../../code/sets/pruned-epoch-nonspend/child/slice_check.py) of its constraints, outside Lean, finds that it does.

We have no proof that the two properties suffice. The attack's authors suggest a different condition, that the circuits be too weak to compute the hash, for example because intermediate values are committed and what remains is too shallow. They leave open whether that is enough.

At every level, the top included, the heuristic assumes what we want to conclude about that level. The reason is that one collision of note commitments wins every game, real or ideal. To say that some ideal attack does as well as any real one is then nearly to say that no real attack beats a birthday search. Against a classical attacker who tries to create money, the four uses together are equivalent to the conclusion within 1.7 bits at success probability 1/2, and 8.1 bits at $2^{-20}$. Appendix A of [the graded tower](graded-tower-seal.md) proves this under three assumptions. The quantum figures assume more, because they apply the heuristic to the lower levels at the larger budgets that the reductions above them produce.

What the theorem adds is a check on each level's parameters and hash format: with that level's slice ideal, an attack on it is an attack one level down, up to the loss above. Fixing the depth makes the argument end, lets each ideal world use the protocol's real bytes, and leaves room for steps that slow the attacker down. It does not raise the number of bits.

### What the losses add up to

*Supply integrity* here means that the pool covers any distinct, unspent notes on chain whose openings are shown. A second spend of some other note is not by itself a win. The attacker plays every prover and miner. It outputs one chain, which a validator checks from its first block, and at the end it names the notes, with keys that fix their nullifiers.

Adding the four steps' losses, and generic collision terms for the ledger's BLAKE3 and TurboSHAKE128, gives

```math
\frac{3Q}{2^{132}}+\frac{Q}{2^{140}}+\frac{3Q^2}{2^{256}}.
```

[The sum](../../code/short-proofs/short-tower-block/figures/bits.py) reaches 1 at 127.1 bits, and $2^{-20}$ at about 110 bits. Its terms come from four different ideal worlds, so it is not a bound in any one of them. It also ignores the reductions' time. A sketch that charges this time leaves 113.3 to 126.9 bits, depending on guessed prices and on whether honest work is capped (Appendix A).

Like all our sums, this one is for a single circuit file, fixed before the attack. A ledger that accepts several pays the losses below the block proof once for each, which costs 0.9 bit for five (Proposition 2 of [the end-to-end analysis](../systems/tower-design-end-to-end.md)). The sum takes the circuits to be correct, which Lean proves in part, and it uses the constants of the proofs on paper. Lean proves classical extraction at the four levels with larger constants, which give 126.9 bits (Appendix D). Events that read the transparent pool, which hashes with SHA-256, cost 0.1 bit more.

For spend authority [the sums](../../code/systems/tower-design-end-to-end/sums.py) give 126.2 to 126.4 bits, depending on exactly what the device is said to have approved (Appendix E). They treat the signer's BLAKE3 as random even though S computes it. That is a further assumption, and not an instance of the heuristic.

The quantum figures charge the reductions' time, and they are weak. Each step has to simulate an oracle, the next level faces the attacker together with that simulation, and the honest parties' work is carried along too. With a hash call priced at a quarter of its textbook gate count, supply integrity has 55.9 to 58.8 bits at 100 payments per second. At 0.75 to 0.9 of that count, which is too high a price, it has 59.9 to 62.3. These bounds never get small: the one behind 55.9 is already about $2^{-3}$ for an attacker who does nothing. All these figures rest on Theorem 3 and on its extension to the three lower levels, which is a sketch. They give the reduction quantum RAM, and assume caps on verification that no rule enforces (Appendix A). For spend authority under such a load, the quantum bound is vacuous or nearly so (Appendix E).

### Hiding

Underneath each of our proofs is an *oracle proof*: an interactive protocol in which the verifier reads a few positions of the prover's tables, before Merkle trees and Fiat–Shamir are applied. In that form, the wallet proofs and the block proof are perfectly zero-knowledge. For the block proof this covers released proofs, under four hypotheses on its layout, and the simulator needs no batch.

With real hashes and seeded masks, pseudorandomness hides which witness was used, provided that the prover is honest. Zero knowledge takes one more heuristic. Nothing in the prototype hides from an unbounded attacker. Appendix C has the statements.

## Limits

**The round errors rest on our own Reed–Solomon theorems,** on [polynomial multipliers](reed-solomon-polynomial-multipliers.md) and on [folded commitments](folded-tower-openings.md). For the same wallet proofs, published bounds guarantee 37 to 39 bits per round in place of 132. Two arguments of ours built on those bounds reach 45 to 46 bits (Section 6 of [the page on folded commitments](folded-tower-openings.md)) and 53 to 54 (Appendix F of [the graded tower](graded-tower-seal.md)).

**Some properties do not pass through a box.** It never returns a witness, so it does not carry events that read one. It may abort, so it says nothing about liveness. We do not show finality, or balance and single spending as the specification words them. Nor do we have a quantum figure for the whole tower against an attacker who also makes more than $2^{65}$ classical hash calls, since each reduction pays for every call.

**Lean proves the classical extraction at each level,** including the round errors. Its theorems concern verifiers written in Lean, for circuit files that pass a mechanical check, which runs as compiled code. They idealize the whole cipher for batches and wallet proofs. The box, and so Theorem 1 as stated, is proved on paper only, and the four-level sum is no theorem (Appendix D).

**The prototype's code is tested, not proved.** Its safety comes down to the circuit digest, because a loader cannot tell a malicious circuit file from a sound one (Appendix B). The digest covers the verifiers' source and not the provers', on which hiding and completeness depend. One well-placed fault in the signing device can break the signer, and repeating the computation blocks only some faults (Appendix E). Times for devices are estimates from an emulator.

**The signer has limits that nothing enforces.** A key may sign $2^{64}$ times in all, over every clone of its 256-bit seed, and every build of the firmware must sign identically, bit for bit. Appendix E shows how much can be lost otherwise.

## Alternatives

### More merging, or no heuristic

Two other back ends prove the same statements V and S, and restore some of Tachyon's merging. *Ranked merges* stack masked merge proofs over the same wallet proofs, each rank under its own oracle (Section 20 of [the specification](../systems/tower-specification.md)). Mempools can then merge two deep, though they still keep the wallet proofs, and a third rank serves blocks. [The recursive module](../recursion/tower-recursive-module.md) has its own proof system, and merges to any depth.

The table sets these beside two other designs of ours. [The one-proof design](../systems/one-proof-design.md) has one non-recursive proof per payment, under a hiding block proof. [The sealed-cell design](../systems/sealed-cell-design.md) has separate proofs of value and authority for each two-action cell. At these sizes, neither prunes nullifiers or proves history.

| | Wallet's upload, kB | Block proof, kB | Strangers merge | Uses of the heuristic | Supply integrity, bits |
|-|-|-|-|-|-|
| Tower | 145 | 101 | no | 4 | 127.1 |
| Ranked merges | 145 | [62](../../code/short-proofs/recursive-backend-block-proof/ranked/make.out) | two deep | 8 | 126.4 |
| Recursive module | 81 | 60 | any depth | unbounded | none |
| One-proof | 61 | 61 | to a cap | 8 | 126.5 |
| Sealed-cell | 114 | 60 | yes | 19 | 125.8 |

Blocks have 910 payments. The last column gives [classical sums](../../code/short-proofs/short-tower-block/figures/bits.py). The other designs' pages charge more for collisions at each step than Theorem 1 does, and counted in their ways the tower would have 126.9. The sum for ranked merges also takes Assumption RN, from Section 2 of [the page on their formats](../recursion/terminal-proof-joins.md), and the count of collisions conjectured in Section 3.5 of [the block proof for recursive back ends](recursive-backend-block-proof.md). The sums hardly differ, because they count terms and say nothing of how plausible each use of the heuristic is. Depth matters more against quantum attackers, where only the tower has a figure under honest load.

The recursive module has no sum because it assumes extraction through recursion, much like the classical conjecture in Section 2.3 of [Chiesa, Guan, Samocha and Yogev](https://eprint.iacr.org/2023/1646). On the other hand, the merge proofs of [the recursive design's 81 kB variant](../systems/recursive-design-specification.md) [commit to their BLAKE3 wires](../recursion/recursive-build-census.md), most of which the tower's wallet and block proofs leave uncommitted. That may guard against the attack of Khovratovich, Rothblum and Soukhanov, though we have no proof that it does. The variant's history and sync-service proofs still leave their Keccak rounds uncommitted.

At the other end, [a ledger with no oracle in any circuit](../systems/end-to-end-theorem.md) needs no heuristic between levels. It has a single conditional theorem in the classical random-oracle model, but it does not prune, and its theorem does not cover privacy. At 112 bits, for success probability 1/2 and under the hypotheses listed there, it aggregates 1,024 payments into 110 kB.

### A seal in place of two levels

A *seal* is one proof directly over the wallet proofs, in place of batches and block proof. It cuts out a level and must be rebuilt each time the block changes. The sums come out at 127.2 classical bits and between 60 and 64 quantum ones for a seal whose rounds meet $2^{-132}$. Two forms of it appear in Appendix B. [The page on the masked seal](../recursion/masked-wallet-aggregation.md) works one out completely, over wallet proofs with smaller round errors, and [the graded tower](graded-tower-seal.md) compares it with a tower.

## Open problems

- Each level faces a larger quantum budget than the one above, so lower levels want smaller round errors. With $2^{-136}$ for batches and wallet proofs and $2^{-160}$ for history proofs, [we compute](../../code/recursion/short-proof-tower/ladder_bits.py) 59 to 63 quantum bits for the tower and 63 to 65 for a seal, at the same rate of payments, under the same caps and with $2^{102}$ qubits. [The graded tower](graded-tower-seal.md) pursues the idea under another load, and adds tickets to limit the checking of relayed proofs.
- Below the top level, the hiding box and the reduction's time (Theorems 2 and 3) have only sketches of proofs. We would also like better arguments for the heuristic, and rules that enforce the caps.
- Spend authority against quantum attackers under load, privacy in the mempool, a fast verified checker and a signer that isolates faults all remain open.

## Appendix A. Theory

This appendix states the step theorem and the figures that follow from it, and proves one lemma about decoding. The other proofs are in [the theory of the short tower](../recursion/short-proof-tower.md) and [its supplement](../recursion/short-proof-tower-recording.md), whose numbering we keep.

### Model

Each of our hashes is built on a cipher or a permutation, which an attacker can run in both directions. A *slice* is a set of forward inputs of that cipher, of density at most $\nu$ for each key. The ideal world answers on the slice by a random function $f$, and inverts $f$ by look-up. Everywhere else it answers by a fixed *background*, such as the real code.

The block proof's slice has one input per key, and from Lemma 2 on we may put $\nu=0$ for it. By inspection of the formats, we take $\nu=2^{-264}$ for wallet proofs, $2^{-248}$ for batches and $2^{-204}$ for history proofs, or $2^{-208}$ for each shape of history proof. That the tagged BLAKE3 calls of batches and history proofs act as a random function is [an assumption](../systems/hash-modes.md).

A run makes $q$ quantum *queries* and $c$ classical *calls*. We count them apart because honest parties make a great many calls. We follow both in a *record*, which is the compressed oracle of [Zhandry](https://eprint.iacr.org/2018/276): a list of the inputs and answers so far, held in superposition.

Tags sort inputs into ranked classes, such as one class for each position in a Merkle tree. An input *names* the digests that it contains, as a node names its children. It may name only lower classes, and at most one digest in each, and the trees of one transcript together also name at most one digest per class. A *walk* follows names down the record, and this is how we extract a table from a root. The record is *bad* if some class repeats a digest, or some challenge falls in the bad set of the transcript that a walk from it now reads. A new entry can change that transcript only by answering an older name, and the lemmas charge this with the collisions: an older entry bars one value in a class, which is its own digest or its one name there.

Put $p=2^{-256}$, $\eta=(q+c)p$ and $\bar{q}=q+\sqrt{(q+1)c}$. The first two lemmas say that a sparse slice is cheap to model.

**Lemma 1.** Let an event have probability $P$ with an ideal cipher, and $P'$ in the ideal world on a uniform background. Counting all queries and calls, on the slice or off it, $\sqrt{P}\le 2q\sqrt{\nu}+\sqrt{P'+c\nu}$, and likewise with $P$ and $P'$ swapped.

**Lemma 2.** Inverting by look-up in the compressed record moves the state by $\delta_0\le 6\bar{q}\sqrt{\nu}$.

To extract in the middle of a run, we must measure the record without disturbing the attacker. The idea, called *pinching*, is to cut from each step the terms that move amplitude into or out of a small set of digests.

**Lemma 3 (pinching).** Pinching at the digests that the record holds or names moves the state by $\delta_1\le 4.3\bar{q}\sqrt{\eta}$. Pinching at those named on the walks from $n$ listed transcripts moves it by $\delta_2\le 4\bar{q}\sqrt{np}$, and these walks then commute with later steps.

**Lemma 4.** Let each challenge be bad with probability at most $\varepsilon$. At $q=0$ the record is bad with probability at most $c(\varepsilon+\nu)+c^2p/2$. In general its amplitude on bad records is at most about $\delta_0+\delta_1+(2q+\sqrt{c})\sqrt{\varepsilon}$.

Calls enter these bounds as $\sqrt{(q+1)c}$ rather than $c$. The reason is that a pinched call can record a named value only by using up one of the at most $q$ entries that quantum queries made.

### The step

A *format* is a proof system together with its circuit. Its *children* are the proofs or witnesses one level down. A format is *admissible* if

1. it is round-by-round knowledge sound with error $\varepsilon$;
2. its extracted table decodes to children that pass a fixed check; and
3. its circuit, check, bad sets, extractor and decoder do not depend on $f$.

The check is the one stated by the upper circuit, and it applies to a long form of the proof in which the input of every hash call is written out. There is no theorem mapping a long form back to the bytes that a prover sent, and for that reason it is this check that acts as the verifier in the games below that level. That it accepts whatever validators accept on a proof's bytes is a hypothesis on their code, which we [tested](../../code/systems/proof-tower-machine-checks/compare.out); see Section 5 of [the page on machine checks](../systems/proof-tower-machine-checks.md).

The honest parties form a classical *game*, which reaches $f$ by only three operations: to *name* (hash) circuit files or a list, to *check* a proof, and to *make* one. The *box* offers the same three without $f$. In it a string passes only if passing children come with it, and making a proof may abort.

**Theorem 1 (step).** Take a game that names only admissible files and accepts at most $n$ statements, and an adversary $\mathcal{A}$, where $c$ counts the calls of all parties. Then there is a straight-line adversary $\mathcal{B}$ against the box such that, for every event of the game's view,

```math
\sqrt{P_{\mathcal{A}}}\le\delta_0+2\delta_2+\sqrt{P_{\mathcal{B}}+\Phi^2},\qquad\Phi=\delta_0+\delta_1+\gamma(2q+\sqrt{c})\sqrt{\varepsilon},
```

where $\gamma=1+2(\delta_0+\delta_1+2\delta_2+\sqrt{\eta}+2\sqrt{np})$. The same holds with $\mathcal{A}$ and $\mathcal{B}$ swapped. At $q=0$ the two probabilities differ by at most $c(\varepsilon+\nu)+c^2p/2$. If children are owed only at the end of the game (the *deferred* box), the bounds on $`P_{\mathcal{A}}`$ hold with $\delta_2=0$.

With quantum queries the bound says something only if $`qc^2<2^{252}`$.

The proof of Theorem 1, on [the theory page](../recursion/short-proof-tower.md), covers an abstract layout of tags, and the block proof's use of BLAKE2b. Theorem 1 of [the page on graded towers](../recursion/graded-proof-towers.md) extends it to the three lower levels, and [the page on inner protocols](tower-inner-protocols.md) does so for classical calls. The extension has three hypotheses. The circuit files are fixed apart from the oracle, the circuits force the bytes that each format prescribes, and each tag constant serves only one shape of history proof, which we do not test. Unused words of the history proof are left free by V's constraints, and count as bytes of the proof.

Each step then has 128.4 classical and 64.9 quantum bits, except that the history proof has 68.9 quantum bits. V and S share their tags, yet together they pay the loss only once (Proposition 1 of the page on graded towers). With Lean's constants, batches have 128.0 classical bits, and wallet proofs 128.1 (Section 9 of the page on inner protocols), or 128.0 in the end theorem of Appendix D.

**Theorem 2 (hiding box).** Take a masked admissible format under the block proof's oracle, whose salts and nonces do not depend on the maker, the children or the masks, and honest makers. Let it meet conditions (Z1)–(Z3) of the theory page: the masks are drawn from that oracle on fresh seeds that are never revealed, the messages can be sampled from the statement, and the hidden columns are unpredictable. Let $c$ charge each honest proof the most calls that the prover can make. Then Theorem 1 holds for a box that shows the adversary only the statement being proved, which is the list with all other public data that the verifier reads, and extracts on other lists. The bound gains, under the root, the probability that the prover aborts. For at most $m$ proof attempts in all and up to $\ell$ hash calls per column, $\delta_0$ is replaced everywhere by

```math
\delta_h=2(\ell+4)m\sqrt{qp}+4q\sqrt{mp}+\sqrt{(\ell+7)mcp}.
```

At $q=0$ the loss grows by the probability of an abort and by $\delta_h^2$.

For $m=2^{31}$ and $\ell\le 16$, [we compute](../../code/short-proofs/short-tower-block/figures/bits.py) that $\delta_h$ is below $2^{-46}$ at $q=2^{64}$ and $c=2^{80}$, and that $\delta_h^2$ is below $2^{-92}$ at $q=0$ and $c=2^{128}$.

Our block prover takes its masks from a different hash, so it does not meet (Z1) as stated. The proof of Theorem 2 uses the seed and mask calls only to make the masks uniform. So the theorem holds for such a prover with a PRF term added, by a first hop that replaces its masks by uniform values. This hop needs the key of that hash to be uniform, never revealed and read by nothing else, and it needs no input of the hash to be used twice, within an attempt or across attempts. These conditions, what (Z1) asks of the classes of the other calls, and (Z2) and (Z3) are hypotheses for our prover. The box also has each maker hold its proof back until the list is published, a duty that falls to whoever runs our prover. Of the figures on this page, only the 54.8 to 58.7 quantum bits for spend authority under load, in Appendix E, depend on Theorem 2. Hiding is handled directly in Appendix C, as is extraction in the presence of simulated proofs.

For the reduction's time, let a call cost the adversary $g$ gates. One step of the record costs $s=2^{17.3}$ to $2^{19.1}$ gates with quantum RAM, across block proof, batch and wallet proofs (Lemma 5 of [the theory page](../recursion/short-proof-tower.md)). Part of that count is from circuits built gate by gate, and the hashing and the last reading are counted by hand.

**Theorem 3 (time).** Under the block proof's oracle, let $\mathcal{A}$ have $t$ gates. Then Theorem 1 applies with $q=t/g$, up to the error of Lemma 5, and $\mathcal{B}$ takes $\kappa t$ gates, plus $s$ for each call that the three operations make, plus their other work and the work of decoding. If $\mathcal{A}$ calls only the hash, $`\kappa=\max(1+2^{\theta+2}/g,\,s/g)\approx\max(1,s/g)`$, where $\theta$ is a parameter of Lemma 5. If it calls the cipher in both directions, $\kappa=(s+e)/g$, where $e\ge g$ is the price of a call to the background.

Theorem 4 of [the page on graded towers](../recursion/graded-proof-towers.md), a sketch, carries this to the three lower levels, and the quantum figures below rest on both. A hiding box for the wallet proofs is likewise only sketched there.

Three propositions mark out what the step can and cannot do.

**Proposition 1.** There is a contrived admissible batch format that breaks the chain of wallet proofs, batch and block proof when its hash is real. So admissibility and an ideal oracle at the top do not suffice.

That batch also accepts whenever its first message is a program that predicts the next challenge. No program predicts a random function, but BLAKE3's code predicts BLAKE3. The trick is that of [Canetti, Goldreich and Halevi](https://eprint.iacr.org/1998/011). [Bartusek et al.](https://eprint.iacr.org/2019/997) give a contrived oracle proof whose hash-based compilation is unsound for every choice of hashes.

**Proposition 2.** Events on chains whose block proofs and batches were all made honestly need no heuristic above the wallet proofs, up to a collision of names.

**Proposition 3.** In one class of simulators of the oracle, which keep a classical log beside a quantum memory, even classical calls have to touch the quantum memory.

### Figures for supply integrity

A game together with its box is again a game, for the level below. So boxes nest, with one use of the heuristic per step. At the bottom, [an attack yields](../systems/tower-design-end-to-end.md) a collision of BLAKE3 or TurboSHAKE128, or a preimage of 0. The table gives the bits that we compute for three ledgers, which post wallet proofs alone, a seal, or the tower's block proof. Rows include history proofs unless they say otherwise.

| | Wallet proofs alone | Seal | Tower |
|-|-|-|-|
| Classical, without history proofs | 127.9 | 127.6 | 127.4 |
| Classical | 127.4 | 127.2 | 127.1 |
| Quantum, first price, calling the hash | 64.8 | 64.3 | 62.3 |
| Quantum, first price, calling the cipher | 64.4 | 63.1 | 59.9 |
| Quantum, low price, calling the hash | 64.3 | 62.4 | 58.8 |
| Quantum, low price, calling the cipher | 63.4 | 60.9 | 55.9 |
| $\log_2$ of that last bound for an idle attacker, rounded up | −7 | −5 | −3 |
| Quantum, textbook price, without quantum RAM, load or history proofs | 43 | 23 | 13 |

The [classical rows](../../code/recursion/short-proof-tower/level_bits.py) charge all parties' calls in full at each level, and ignore the reductions' time. So they are sums, and not bounds even under the heuristic. Theorem 5 of [the page on graded towers](../recursion/graded-proof-towers.md), a sketch, charges that time at guessed prices, with $2^{159}$ bits of memory and extraction at the end. Counted in BLAKE3 calls, the tower then has 126.3 to 126.9 bits if honest work is capped. That becomes 119.9 to 123.8 if the reductions pay for in-place circuits of the hashes. Without the cap the two ranges are 114.6 to 114.8 and 113.3 to 114.3 (Appendix A of [the graded tower](graded-tower-seal.md)).

The [quantum rows](../../code/recursion/short-proof-tower/ladder_bits.py) count the attacker's whole budget of gates, classical work included, in units of one Keccak call. They depend on the price $g$ of a call, since cheaper calls give the attacker more queries and each query costs the reduction $s$ gates. Textbook circuits for the three hashes take $2^{15.9}$ to $2^{17.7}$ gates. Our *first price* is 0.75 of that for both BLAKEs and 0.9 for Keccak. That is too high, because a sparse input has many fixed bits, which make a call cheaper to compute. The *low price* is a quarter. Both are guesses.

These budgets are small: $2^{60}$ calls at the low price come to about $2^{75}$ gates. One core does that much work in [about 90 years](../../code/short-proofs/short-tower-block/figures/bits.py), at the [$2^{43.8}$ gates per second](../../code/recursion/graded-proof-towers-proofs/product_rate.c) that its field products are worth. Nor do the bounds ever get close to zero, because the reduction also runs the honest parties, whose work we call the *load*. For an *idle* attacker, who spends next to nothing, the bounds behind 59.9 and 55.9 stand at $2^{-8}$ and $2^{-3}$, rounded up. Without quantum RAM, each level roughly halves the bits even with no load, as the [last row](../../code/recursion/tower-step-theorem/step_table.py) shows, and under load the tower's bound is vacuous.

The other quantum rows take the following hypotheses. Section 6 of [the theory page](../recursion/short-proof-tower.md) says what relaxing each one costs.

- **Model.** The box is deferred. The reduction has $2^{100}$ qubits of RAM, mining is not counted, and the attacker has a single budget of gates, worth fewer than $2^{65}$ calls. Calls to the background cost $e=g$. Charging them as counted circuits loses up to 3.9 bits. At the foot of the tower we assume, for each of the real BLAKE3 and TurboSHAKE128, the bound $8q^3p/3$ on collisions of a random function, where $q$ is the number of calls that the last reduction's budget buys.
- **Load.** The ledger runs for 50 years at 100 payments per second, at the costs counted in Section 4 of [the supplement](../recursion/short-proof-tower-recording.md), and one block proof is made per block. With two per block the 55.9 falls to 55.6, with six to 52.8, and with seven that bound is vacuous.
- **Caps on checking.** All nodes together spend at most $2^{50}$ calls on relayed wallet proofs, and as many on relayed batches. [That allows](../../code/short-proofs/short-tower-block/figures/bits.py) about 1,000 wallet proofs per second, at 653 to 670 calls each, and about 50 batches. They also check at most $2^{30}$ further block proofs in all. No rule enforces either cap. Suppose instead that the attacker pays one gate for each bit of the columns and paths checked, and that validators reject any list longer than a block permits and any proof string below a fixed length (Section 4 of [the supplement](../recursion/short-proof-tower-recording.md)). Then the 55.9 falls to 49.4 without the cap on relay. Without both, the tower's four figures lie between 41.1 and 45.4.
- **Decoding.** We charge $2^8t$ gates for decoding under the block proof. The history proof's [erasure decoder](../../code/sets/pruned-epoch-nonspend/child/reference/extractor.h) is charged $2^{40.9}$ gates per item, and the figures hold up to $2^{56}$. These costs rest on the Assumption below.
- **The history proof's record.** Its challenges are drawn in bundles, which the extension of Theorem 3 to the lower levels takes in. The figures hold if a step of this record costs up to $s=2^{26}$ gates.

### Decoding by error correction

To charge the reduction's time, we need an extractor whose cost we know. The natural one is [a Reed–Solomon decoder](../../code/recursion/graded-proof-towers-proofs/locator.c) that corrects errors and does nothing more. Is that enough?

For block proofs, batches and history proofs it is. Their commitments are stacks of folded codewords, and Lemma 2 and Theorem 1 of [the page on folded commitments](folded-tower-openings.md) extract them by unique decoding, one commitment level at a time. Theorem 2 of [the page on the masked seal](../recursion/masked-wallet-aggregation.md) does the same for its seal. A column that the walk does not find in the record is erased, and the verifier rejects erased columns. The found columns are part of each challenge's prefix, and Lemma 4 pays for any later change in them. So the proof for folded commitments also holds if a "valid" row must fit $A$ *found* points, where $A$ is the agreement bound. We just call bad the tuples among the found points that a row fits, when those points number fewer than $A$.

Wallet proofs are different. Their [polynomial-multiplier test](reed-solomon-polynomial-multipliers.md) shows that the committed rows agree, on a large set, with *fractions* $P_i/D$ whose common denominator has degree at most $r$. Its extractor reads the witness from the fractions' polynomial parts. But a row such as $1/(X-a)$ is far from every polynomial of low degree, and a decoder would find nothing in it.

The protocol in fact rejects such rows. Expand the fraction as $X^{-1}+aX^{-2}+\cdots$. The prover must later send a polynomial equal to a random combination of the rows. A polynomial has no $X^{-1}$ term, and a random combination almost never cancels one. The lemma makes this precise.

Its letters follow Sections 2, 4 and 5 of [the page on polynomial multipliers](reed-solomon-polynomial-multipliers.md). The rows $U_i$ take values in a field $B$, and $S(g)$ is the set of columns consistent with the prover's first response $g$. On $S(g)$ the rows give a tuple of fractions $\varphi\in\mathrm{Fr}$, from which the map $\mathrm{Rd}$ reads an array. Each fraction splits into components over a subfield $B_0$, as $`\varphi_i=\sum_ub_u\varphi_{i,u}(\sigma)`$, where $\sigma$ and the $b_u$ are fixed polynomials. An inner protocol $\Pi_0$ ends in weights $`y_{i,u}`$ in an extension $F$ of $B_0$. The prover sends a polynomial $h$ of degree below $H$, and a challenge $\zeta$ tests it against $`h^{*}=\sum y_{i,u}\varphi_{i,u}`$. The extractor holds the columns in $\mathcal{D}'$. A round may *grind* $\mathsf{g}$ bits, which means that its challenge counts only if $\mathsf{g}$ further bits of the hash vanish.

**Lemma (decoder).** Take the test of Section 5.2 of [the page on polynomial multipliers](reed-solomon-polynomial-multipliers.md), in case (b) of its Theorem 1. Let $\theta_1,\ldots,\theta_s$ be challenges of $\Pi_0$, uniform in $F$, one per round. Let the weights $`y_{i,u}`$ be the values at these challenges of polynomials over $F$ that are fixed by the format, linearly independent over $B_0$, and of degree at most $`\bar{d}_l`$ in $\theta_l$. Then Theorems 2 and 3 of that page hold with error $`\max(\epsilon,2^{-\mathsf{g}}\bar{d}_l/|F|)`$ in the round of $\theta_l$, where $\epsilon$ is that round's old error and $\mathsf{g}$ its ground bits, and with all other errors unchanged. Their conclusion is stronger: the witness is the array of rows $`f_i\in B[X]_{<k}`$ that equal the $U_i$ on all but $r$ columns of $S(g)$. So any decoder that corrects $r$ wrong columns finds it on any subset of $S(g)$ with at least $k+2r$ points, and under the hypothesis of Theorem 2 there, $\mathcal{D}'\cap S(g)$ is such a subset. For both wallet proofs, as given in Section 4 of [the page on inner protocols](tower-inner-protocols.md), no round error grows.

*Proof.* Call $\varphi\in\mathrm{Fr}$ *whole* if every $\varphi_i$ is a polynomial of degree below $k$. Put $\mathrm{Rd}'(\varphi)=\mathrm{Rd}(\varphi)$ for whole $\varphi$, and otherwise let it be a symbol that is no witness. We show that the protocol is sound for fixed fractions under $\mathrm{Rd}'$. A whole $\varphi$ keeps its bad sets.

If $\varphi$ is not whole, some component $`\varphi_{i,u}\in B_0(Y)`$ is not a polynomial of degree below $H$, since $k=H\deg\sigma$ and the $b_u$ have degree below $\deg\sigma$. Expand all the components in $B_0((1/Y))$. For some exponent $\iota\notin[0,H)$, the coefficients $`v_{i,u}\in B_0`$ of $Y^{\iota}$ are not all zero. Fix one such $\iota$ by a rule. By independence, $`\Psi=\sum v_{i,u}y_{i,u}`$ is a nonzero polynomial in the $\theta_l$, fixed by $\varphi$. It is the coefficient of $Y^{\iota}$ in $`h^{*}`$.

Call a value of $\theta_l$ bad if $\Psi$, as a polynomial in the challenges not yet drawn, is nonzero before this value is put in and zero after. Some coefficient of $\Psi$ in the later challenges is a nonzero polynomial of degree at most $`\bar{d}_l`$ in $\theta_l$, so at most $`\bar{d}_l`$ values are bad. Use these sets, cut down to challenges whose ground bits vanish, in place of those of $\Pi_0$. Off them, either a check fails, or $`h^{*}`$ has a nonzero coefficient of $Y^{\iota}$ and $h$ has none. Then $`h\ne h^{*}`$, and Theorem 3 of that page gives the bad set of $\zeta$. Each $\varphi$ uses only one family of sets, so the error is a maximum rather than a sum.

Under $\mathrm{Rd}'$, Theorem 2 of that page yields a whole $\varphi=(f_i)$ whose array is a witness. On $S(g)$ we have $DU_i=Df_i$, so $U_i=f_i$ except at the roots of $D$, of which there are at most $r$. Two tuples that each miss at most $r$ of $k+2r$ or more columns agree on $k$ columns, and so are equal. Finally, under its hypothesis on $\mathcal{D}'$, the proof of that theorem shows that $|\mathcal{D}'\cap S(g)|\ge A$, and the test has $A\ge k+2r+1$.

It remains to check the wallet proofs, in the letters of the page on inner protocols. There $B_0=B$, and the weights are products $`y'_iy''_j`$. The $`y''_j`$ are the distinct products of two Lagrange polynomials of degree 3, one in the challenge of each radix round of step 4. On the $2m_0+4$ rows under $\mathsf{d}$, the $`y'_i`$ are distinct products of five Lagrange polynomials, of degrees 4, 3, 3, 3, 1, one in the challenge of each of the last five rounds of step 3. They do not depend on the challenge $b$ of step 4. On the rows under $\mathsf{p}$ and $\mathsf{m}$ they are $`b\,\mathsf{x}^j`$ and $b^2\mathsf{x}^j$, for $`j<8`$.

Sort a linear relation over $B$ by the $`y''_j`$, and then by powers of $b$. Each family of products is part of a tensor product of bases, and so is independent over $F$, and $1,\ldots,\mathsf{x}^7$ is a basis of $F=B(\mathsf{x})$ over $B$, so the relation is trivial. The degrees 4, 3, 3, 3, 1, 2, 3, 3 lie below the degrees 8, 6, 6, 6, 2, 3, 6, 6 already charged in these rounds. The treatment of the query points in the proof of Theorem 1 there holds for this extractor as written. ∎

Theorem 2 of the page on the masked seal treats the seal's last commitment level in the same way. Lemma S1 of [its supplement](../recursion/masked-wallet-aggregation-layouts.md) gives a suitable decoder. On more than $k+2e$ points it corrects $e$ wrong columns, or refuses with probability at most $e/2^{128}$ over fresh mixing weights. What remains concerns the code that runs it and its cost, and every figure that charges the reduction's time is conditional on it.

**Assumption (built decoder).** At every commitment level, our decoder is run on the found columns that fit that level's clear or decoded row. At a wallet proof or a seal's last level these are the columns of $S(g)$, with $e=r$. At a folded level they are those of the set $S$ in Lemma 2 of [the page on folded commitments](folded-tower-openings.md), with $e=Rj$ in its letters, and $e=0$ for the history proof. Suppose that these columns number at least the level's agreement bound $A$, and that rows of degree below $k$ fit all but $e$ of them. Then the decoder returns these rows, except with probability at most $e/2^{128}$ over fresh randomness. It does so within the gates charged above, the search for fitting columns included.

We tested the decoder at these bounds on [wallet proofs](../../code/shared/wallet-proof/tests.out) and on [the four levels of a batch](../../code/shared/wallet-proof/batch/extract.out).

### Related work

The closest result is that of [Chiesa, Di, Hu and Zheng](https://eprint.iacr.org/2025/2166), who prove straight-line extraction from a hash-based proof against quantum queries. That is the case of Theorem 1 with no classical calls and no box. Pinching comes from their work and from that of [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2021/280). [Chiesa and Fenzi](https://eprint.iacr.org/2024/724) treat the classical case, with an ideal functionality in the framework of universal composability.

[Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834) have Lemma 4 for quantum queries alone, and [Zhandry](https://eprint.iacr.org/2021/288) has Lemma 1 for injections. [Hamoudi, Liu and Sinha](https://eprint.iacr.org/2024/360) count classical calls beside quantum queries, and their bound on collisions is tighter than ours. Our count, in which each entry of the record bars just one value, follows the analysis of tree hashing by [Bertoni, Daemen, Peeters and Van Assche](https://eprint.iacr.org/2009/210). Slices let us treat supply integrity without a compressed oracle for permutations. Other events, with all of Keccak-f ideal, use one, such as that studied by [Kim](https://eprint.iacr.org/2026/2135).

Every level compiles an oracle proof in the manner of [Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116). [Chiesa, Ojha and Spooner](https://eprint.iacr.org/2019/1076) recurse on such proofs to constant depth (their Theorem 11.5). They replace the oracle by a real hash and assume that the result keeps its extractor. Our heuristic speaks only of the event that the attacker wins, once per level. [Chiesa, Guan, Samocha and Yogev](https://eprint.iacr.org/2023/1646) bound the security of recursion when circuits may call the oracle. [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) show that succinct arguments for such circuits do not exist in the random-oracle model.

## Appendix B. Constructions

The step theorem asks that each format be admissible. This appendix describes the formats as oracle proofs, and follows a false claim through each round to show that few challenges can rescue it. Letters are local to each appendix.

### Notation and tools

We work over $K=\mathrm{GF}(q)$ with $q=2^{128}$. A *word* is a 128-bit element of $K$, so a 32-byte item is a pair of words. We write $\mathrm{eq}(r,i)$ for the multilinear equality polynomial, and $\tilde{f}$ for the multilinear extension of $f$. A *hash call* is one compression or permutation.

The field alone is a little too small for our target. A quadratic round of sumcheck has two bad challenges, for an error of $2^{-127}$. So the prover grinds: it searches for a nonce that makes five further bits of the hash vanish, which brings the error per query to $2^{-132}$. In general, a round whose bad challenges are the roots of a polynomial of degree $\Delta$ grinds $\lceil\log_2\Delta\rceil+4$ bits, and errs at most $2^{-132}$. "Off $\Delta$ roots" means except on such challenges.

As in [the specification](../systems/tower-specification.md), $D_j$ is the digest of all of V's public words for group $j$ except the anchor, and V's item is $`H_{item}(D_j,\text{anchor})`$. The group's *descriptor* $A_j$ is a public commitment to its actions, and both of its items depend on it.

The formats derive from the ones in Appendix B of [the one-proof design](../systems/one-proof-design.md). They are built from four tools.

- **Four planes.** A circuit for BLAKE3 needs to commit to only a quarter of the carries. Three uncommitted layers recompute the rest, and a fourth closes the circle (Lemma 4 of [the page on inner protocols](tower-inner-protocols.md)).
- **Seeded pin.** Beyond the unique-decoding radius, a committed table can agree on many columns with each of several tables of codewords. A *pin* is an early answer that singles out one candidate. In a [Ligero](https://eprint.iacr.org/2022/1608) commitment, one combination of the rows with polynomial multipliers, sent in the clear, fixes all the rows, even beyond the Johnson radius. The wallet proofs rest on this (Theorems 1(b), 2 and 3 of [the page on polynomial multipliers](reed-solomon-polynomial-multipliers.md)).
- **Pinned folds.** In a folded commitment the pins are evaluations at random *samples* outside the code's domain. Drawn before the first fold, they fix the extracted array. This serves 27 of our commitment levels. Theorem 1 of [the page on folded commitments](folded-tower-openings.md) proves the levels and their composition, on paper and [in Lean](../../lean/short-proofs/folded-tower-openings/TowerOpeningStatements.lean) (`samples_line_folds`, `tower_rbr_sound`).
- **Coset columns.** A column $\mathsf{col}$ is hidden by hashing it as $(s,\mathsf{col}+Hs)$, with $s$ fresh and $H$ a Hankel matrix that travels with the proof. Because the matrix precedes the first challenge, it leaves every round error unchanged (Section 5 of the page on folded commitments).

Each kind of pin narrows the candidates to one table before any round that tests the circuit. Those rounds then need only be *sound for tables*, meaning that for each table that is not a witness, every round has a small bad set, and off these sets either a check fails or the last claim is false. The page on inner protocols proves this for the four levels, in Theorems 1 to 4.

The hashes are BLAKE2b, BLAKE3, SHAKE128 and, inside the history proof, TurboSHAKE128. The shapes of the proofs and their grinding are our own parameters.

### The oracle of the block proof and the seal

The oracle $`G(\mathsf{tag}\,\Vert\,cv\,\Vert\,\mathsf{data})`$ is BLAKE2b-512 of exactly 128 bytes, under one personalization string. The tag takes 8 bytes, the chaining value $cv$ 32 and the data 88. The tag gives the call its class: it holds the kind of call, the tree, the height, the number of ground bits and an index.

The circuit digest is the root of a $G$-tree over the circuit file, hashed with the file's length. Each proof starts from a *session id*. This hashes the circuit digest, a tree over the list and the anchor table, their lengths, the format number and a 32-byte salt. The transcript's calls are numbered and chained from the session id. So are the calls that hash each column, which means that no column can serve two lists. In [traces of honest proofs](../../code/short-proofs/short-tower-block/real.out) in all formats, no tag repeats among the calls that check one proof, and every challenge is ground.

The top step, and only that step, can be read in the plain random-oracle model. This needs every circuit under a block proof to stay free of BLAKE2b. Ours are designed that way, and for the circuit file this is a hypothesis (Section 9 of [the page on hiding](../zero-knowledge/masked-proof-hiding.md)).

### Wallet proofs and the union slot

Each wallet proof commits to a single table, as in Ligero. Its rows are encoded as Reed–Solomon codewords over $\mathrm{GF}(2^{16})$, and the verifier opens a few of its coset columns. Sumchecks reduce the circuit's constraints to a claim about the table, and their messages are hidden by one-time *pads*. Every oracle call is one block of SHAKE128. The transcript starts from the digest of the proof's circuit, which binds its shape, the expanded circuit, the network and the consensus branch.

| | V, four actions | S, two signature checks |
|-|-|-|
| Blocks of the circuit, each with room for one BLAKE3 call, two to a column before encoding | 2,512 | 2,720 |
| Dimension and length of the code | 1,296; 51,200 | 1,392; 51,200 |
| Columns opened | 25 | 25 |
| Computed round error at the seeded pin | $2^{-133.97}$ | $2^{-132.46}$ |
| Computed round error at the openings | $2^{-132.16}$ | $2^{-132.22}$ |
| Verifier's hash calls | 670 | 653 |
| Bytes | 73,326 | 71,966 |

The errors of all the rounds sum to $2^{-126}$, but the step theorem pays only for the largest. [The page on inner protocols](tower-inner-protocols.md) lists every round of all four levels. Its Section 7 treats the history proof, which V verifies inside its circuit.

To check a group, the level above must run two verifiers. We compile each into a straight-line program of Keccak-f calls, field arithmetic and *hints*, which are values that the prover supplies. We then rename their variables apart and join them into one program, the *union slot*. Its public input is the group's two items, as eight 64-bit words.

**Lemma B.1 (union slot).** A table that satisfies the union's constraints gives, for each of the two programs, a table that satisfies its constraints on its own item.

*Proof.* The renaming is injective on wires, Keccak lanes and constraints. Undo it in each constraint. ∎

The slot does not pair V with S, and one group's V passes beside another's S. The pairing comes from the items, which share the descriptor $A_j$.

### The batch

A batch proves that 1,024 union slots accept, with tagged, keyed BLAKE3 as its oracle. Spare slots repeat valid groups. It commits only to the hints and to the inputs of the Keccak-f calls. The other wires lie in *uncommitted layers*, where a sumcheck turns a claim about one layer into a claim about the layer before. The calls' outputs take 24 layers, one per round of Keccak, and the field arithmetic takes five stages of products.

Its first commitment level stays within the unique-decoding radius (Lemma 4 of [the page on folded commitments](folded-tower-openings.md)). So that level needs no pins, and the digest of the batch's items enters the transcript before any challenge. Theorem 2 of [the page on inner protocols](tower-inner-protocols.md) gives every round an error of at most $2^{-132}$, for a schedule of the stages that passes the three tests there. A batch takes 581 kB.

### The block proof

The block proof's circuit consists of $k=2^g$ *clients*, with $g\le 6$. Each is a copy of one program, the batch verifier, and runs on one batch. Together the batches have $N=2^{11+g}$ *positions* for items, of two *types*: even positions for V and odd ones for S.

The idea is to keep items, live bits and anchors in the one table that we commit to anyway, and tie them to the block's list by the proof's own challenges. The verifier runs outside any circuit, so it can evaluate all the public tables itself.

**The statement.** The list holds $D_j$ and S's item for each group $j$. We call these entries $`l_0,\ldots,l_{n-1}`$, with $D_j$ at $`l_{2j}`$ and S's item at $`l_{2j+1}`$, so that the parity of an index gives its type. They must all be nonzero, and $n$ must be even with $2\le n\le N$. Beside the list is a table $T$ of between 1 and $2^{13}$ anchors, which we fill up to $2^{13}$ by repeating one. The claim is that each $D_j$ has a proof V on $`H_{item}(D_j,a)`$ for some $a\in T$, and that each listed item of S has a proof S.

The length of the list fixes $g$, which is the smallest value with room for it. With live bits, a list may fill half the slots at $g=0$ and three quarters otherwise. That gives seven formats, for up to 512, 1,536, 3,072, …, 49,152 groups. We also treat the simpler *list by position*, which must match the slots in order and may fill them all.

**The table.** Position $i$ holds a live bit $b_i$ and a value $s_i$, which is a digest $D$ or an item of S. A position of type V also holds an anchor $a_i$, its 13-bit index $j_i$ in $T$, and one BLAKE3 call that ties $(s_i,a_i)$ to the batch's item. Each of these bits is read from a single committed bit, so it needs no constraint to be 0 or 1.

A constraint is a sum of terms $ab+c$ in words of the table. The products $b_is_i$ and $b_ia_i$ are further such terms that belong to no constraint. Step 4 below gives them weights directly, so we need not commit to them. Values, list entries and anchors are pairs of words. We pack a pair $x=(u,w)$ into the single word $x'=u+\delta w$, under a challenge $\delta$.

**The protocol.**

0. Commit to the table, and draw and answer the pins.
1. Run the four uncommitted layers of the BLAKE3 calls.
2. Reduce the list to a claimed value $v_F$ for $`\Phi=\sum_i\mathrm{eq}(c,i)\,b_is'_i`$, at a random point $c$.
3. Run the anchor lookup.
4. Draw $(\nu,r,\beta)$, which merge into one claim the constraints of all clients, the claims of steps 2 and 3, and the checks that the mask defers. Run cubic rounds of sumcheck over the clients and their terms.
5. Batch the remaining claims. A *ring switch* turns this claim about bits into one about the field elements in which they are packed, and pinned folds open it.

Step 2 is the fingerprint of the main text, with one $\gamma$ for each type. We prove the long product by a *product tree*, whose layer $P_j$ holds the products of adjacent pairs in layer $`P_{j+1}`$. For each layer the prover runs a sumcheck and sends the two factors that are left at its end. The verifier checks their product, and draws a point on the line through them as the next claim.

**Lemma B.2 (list).**

- *By position.* Draw $c$ and $\delta$, and put $`v_F=\sum_{i<n}\mathrm{eq}(c,i)\,l'_i`$. Unless $b_is_i=l_i$ for all $i$, with $l_i=0$ from $n$ on, we have $v_F\ne\Phi$ off $\log_2N+1$ roots.
- *By live bits.* Draw $\gamma_0,\gamma_1,\delta$, and put $`f_i=\gamma_{i\bmod 2}+b_is'_i`$. Suppose that for some type the list is not the multiset of nonzero live values. Then, off $N$ roots, $\prod_if_i$ differs from the public value $`(\gamma_0\gamma_1)^{(N-n)/2}\prod_{i<n}(\gamma_{i\bmod 2}+l'_i)`$. Off the roots of its rounds, a product tree that ends at a point $c$ carries this to $v_F\ne\Phi$, or else a check fails.

*Proof.* By position, the error $v_F+\Phi$ is a nonzero polynomial in $(c,\delta)$ of the stated degree.

By live bits, the forms $\gamma_e+u+\delta w$ are monic of degree 1 in $\gamma_e$. So they are irreducible, and distinct for distinct $(e,u,w)$. By unique factorization, different multisets give different products, whose difference has degree at most $N$. The tree therefore starts from a false claim.

A false claim on $`\tilde{P}_j(c)=\sum_x\mathrm{eq}(c,x)P_{j+1}(x0)P_{j+1}(x1)`$ stays false through a round off 2 roots, since our rounds leave out the factor $\mathrm{eq}$ and are quadratic. If the closing check $v=ab$ passes, one of the two factors is false, and the claim on the line is false off 1 root. The last layer's value at $c$ is $\Phi$ plus a public term. ∎

For the lookup, we compute one sum in two ways. Give each live position the random weight $\mathrm{eq}(c,i)$, and add up the weighted anchors. If every anchor is the entry of $T$ at its index, we get the same sum by going through $T$, and weighting each entry $t$ by the total $M(t)$ of the positions that point to it:

```math
\sum_i\mathrm{eq}(c,i)\,b_ia'_i=\sum_tT'(t)M(t),\qquad M(t)=\sum_i\mathrm{eq}(c,i)\,b_i\,[j_i=t].
```

Here and in the next lemma, $i$ runs over positions of type V only. No Merkle path or sorting is needed, and $M$ is never committed.

**Lemma B.3 (anchor lookup).** The prover sends one value $y$ for both sides. It runs 13 rounds of sumcheck on the right side, ending in a value $v$ at a point $\rho$. It sends $w$, which is checked by $`v=\tilde{T}'(\rho)\,w`$, and runs four layers of a product tree from $w$. Suppose that a live position has $a_i\ne T(j_i)$. Then, off the roots of these rounds and one root for each challenge in $(\delta,c)$, either $y$ differs from the left side, or the tree's last claim, on the index bits and live bits, is false, or a check fails.

*Proof.* The polynomial $`\sum_i\mathrm{eq}(X,i)\,b_i(a'_i+T'(j_i))`$ is nonzero, is fixed by the pins, and has degree 1 in $\delta$ and in each coordinate of $X$. So it stays nonzero as $\delta$ and $c$ are drawn, off one root each time. Its value is the difference of the two sides, so $y$ misses one of them. If $y$ misses the right side, the rounds and the check leave

```math
w\ne\tilde{M}(\rho)=\sum_i\mathrm{eq}(c,i)\,b_i\prod_{e<13}(1+\rho_e+j_{i,e}).
```

This is a false claim on a layer of a product tree with 16 leaves per position: the 13 factors, two ones and $b_i$. At a position of type S the last leaf is 0, so that its product vanishes. The four layers carry it down to the leaves, as in Lemma B.2. ∎

**The mask.** A pad hides a message, but then the verifier cannot check that message. So we commit to the pads and defer the check. Its left side minus its right side, which we call a *residual*, is linear in the pads and their products, and the claim that it vanishes is one more claim about the table. As in Theorem B13 of [the one-proof design](../systems/one-proof-design.md), we mask in three ways.

- The words of steps 1 to 3 carry pads from the clients' tables. Where a check multiplies a pair of factors, the product of their pads is committed too, under a constraint. These residuals join the draw of step 4.
- Words sent later are padded with entries of a uniform row $P$. Because step 1 leaves four claims for step 5, the prover sends their values a second time under such entries, and the four differences enter the draw of step 4 as well. The three residuals from later checks are taken up in the last batching. This continues through the seven folds that combine the table's rows into one, and an eighth fold brings in $P$.
- The last pair of factors, the words of the ring switch and the pins are sent unpadded. They are masked from inside the table, by one product constraint on free words and by five uniform segments.

The full table and rounds, for the list by live bits, appear in Section 6 of [the page on inner protocols](tower-inner-protocols.md). A table is a *witness* when its BLAKE3 calls are true, the constraints of each client hold, the list agrees with the live values as in Lemma B.2, and each live anchor equals the entry of $T$ at its index.

**Theorem B.4 (block proof).** Let live bits, lookup and pads be laid out as above, and let distinct constraints have disjoint sets of terms. With the table and the commitment levels of any of the seven formats, and either kind of list, every round errs at most $2^{-132}$, and an accepted block proof with no bad challenge yields a witness. Let the clients' program be the batch verifier, and let its constraints tie $(s_i,a_i)$ to the batch's items. Then the witness holds $k$ accepted batches, in which every listed item of S occurs, and for every listed $D_j$ an item $`H_{item}(D_j,a)`$ with $a\in T$.

*Proof.* By Theorem 1 and Section 6 of [the page on folded commitments](folded-tower-openings.md), it is enough to show that the rounds are sound for tables. So fix a table that is not a witness. In each round we follow one nonzero polynomial in the round's challenges and call its roots bad, so a round pays for one degree and not for a sum.

An honest prover gives every client the same pads, but a cheat need not. So call a sent word plus client $\kappa$'s pad its *reading* $\kappa$, and read a product of two padded factors through the committed product of their pads. All readings are fixed before the draw of step 4. The merged claim errs by

```math
E=\sum_{\kappa}\mathrm{eq}(r,\kappa)\Big[R_{\kappa}(\nu)+\sum_{0<i<m}\beta^i\,\mathrm{res}_i(\kappa)+\beta^m\big(v_F(\kappa)+\Phi\big)+\cdots\Big].
```

Here $`R_{\kappa}`$ adds up the errors in client $\kappa$'s constraints, each weighted by a sum of values $\mathrm{eq}(\nu,\cdot)$ over its own terms. The $`\mathrm{res}_i(\kappa)`$ are the residuals in reading $\kappa$, and the dots stand for the two claims of Lemma B.3 under two more powers of $\beta$. The degree of $E$ is $g$ plus the larger of two numbers: the 20 coordinates of $\nu$, and the number of powers of $\beta$, which is $19+\log_2N$ with live bits and 19 by position.

Suppose first that some constraint is false. We then call nothing bad before step 4. Distinct constraints have disjoint sets of terms, so their weights are independent, and the coefficient of $\beta^0$ in $E$ is nonzero.

Otherwise client 0's products of pads are right, because constraints enforce them. So reading 0 is an unmasked transcript, in which a failed check is a nonzero residual. If a BLAKE3 call is false, we follow it through step 1, as in the proof of Theorem 3 of the page on inner protocols. That leaves a nonzero residual or a false value among the four claims, and a false value stays false or leaves a nonzero difference when it is sent again. If all calls are true, we follow a false list by Lemma B.2, and if the list is right, a false anchor by Lemma B.3. The roots at $\delta$ and $c$ in that lemma are no more than those rounds are charged for the list. So either one of the four claims is false as it enters step 5, or some term of $E$ at $\kappa=0$ is nonzero. The terms at other $\kappa$ have independent weights $\mathrm{eq}(r,\kappa)$, so unequal pads cannot cancel it.

Off the roots of $E$, step 4 starts from a false claim. Its summand has degree 3 in each bit of $\kappa$ and of the index of a term. From here on the pads come from the one row $P$, so there is a single reading. The rest of step 4 and step 5 do not depend on the kind of list, and the proof of that Theorem 3 carries a false claim or a nonzero residual through them to a false claim on the folded table. The grinding below brings each round to $2^{-132}$.

For the last sentence, each client's part of a witness is an accepting run of the batch verifier. Every entry of the list is nonzero, so it is the value $s_i$ of a live position of its type, and the constraints and the anchor condition give the item. ∎

The round errors with live bits, together with the last sentence, are proved in Lean, for Lean's own text of the protocol and for circuit files that pass a check (`top_verifier` and `top_decodes`, in Theorems 2 and 1(a) of [the page on machine checks](../systems/proof-tower-machine-checks.md)). That check also establishes that the clients' program is the batch verifier. It is run as compiled code (see Appendix D).

The amount of grinding in a round depends on how many roots it has. The rounds are listed individually in Appendix A of [the page on inner protocols](tower-inner-protocols.md).

| Round | Roots |
|-|-|
| Start of a layer | at most 32 |
| Quadratic round; cubic round | 2; 3 |
| List by position; by live bits | $\log_2N+1$; $N$ |
| Draw of step 4, by position; by live bits | at most 26; $2g+30$ |
| Batching of step 5; ring switch; last residuals | 5; 1; 3 |

The seven formats and the batch have 28 commitment levels between them. For their pins, folds and openings we compute errors of $2^{-132.00}$ or less (Section 6 of [the page on folded commitments](folded-tower-openings.md)).

**What live bits buy.** A list by position needs no product tree for the list, which saves [2 to 5 kB](../../code/short-proofs/short-tower-block/figures/blocks.py), and it may fill every slot, so that it often fits a smaller format. But any change to the list spoils the batches from that position on. With live bits we can drop groups and remake only the block proof, provided that the remaining groups lie in at most $k$ batches. The catch is that a shorter list may have a smaller $k$. A list of 513 groups can be spread over two batches, but if one is dropped, the other 512 must sit in a single batch. [At worst](../../code/short-proofs/short-tower-block/mempool/rival_blocks.py), one dropped group sends 81 to 100% of the rest into new batches, depending on the format. So the block prover keeps all the wallet proofs.

It may safely use a stranger's batch, if the batch satisfies a client's constraints and each live group's anchor is in $T$. The second test is left to the ledger, and affects only whether a proof can be made. The ledger must also refuse a list that repeats a group, since spare slots make such a list provable. Provers verify their own proof before releasing it, and retry if it fails. A batch prover stops at certain rare challenges, so each of its tries commits to a fresh salt, which keeps anyone who knows the batch's payments and their order from steering it there. [Our batch prover](../../code/shared/wallet-proof/batch/prove.cc) gives up after four tries. It draws the salt from the system unless `SEED` holds a number, which fixes the salts for tests.

### The seal

A seal is a batch proved under $G$, for validators to check directly. The plainest version takes the batch's protocol as it is, with a list by position and without a mask or an anchor lookup, and it leaves the anchors and the wallet proofs in view. [Ours](../../code/short-proofs/short-tower-block/seal/README.md) takes 416 to 457 kB for 128 to 1,024 groups.

The *masked seal* swaps the batch's layers, which put many bits in each word, for plain ones. Beyond that, it packs the table and brings in a mask and a lookup. The three ingredients come next. [The page on the masked seal](../recursion/masked-wallet-aggregation.md) spells out the full protocol, including formats and sizes for the wallet proofs of a different design.

**The plain layer.** A round of Keccak-f is $`S_{l+1}=\chi(B)+RC_l`$ with $B=LS_l$, where $L$ is linear, $\chi$ is quadratic and $RC_l$ is a constant. Let $I$ range over the calls of all slots. We start from a claim

```math
v=\sum_I\mathrm{eq}(r,I)\langle U,S_{l+1}(I)\rangle
```

with public weights $U\in K^{1600}$, and want a claim of the same form on $S_l$. First remove the constant, and run one round for each bit of $I$. As in the product trees, these rounds leave out the factor $\mathrm{eq}$. This leaves a claim on a single folded state. In each five-bit row of that state, $\chi$ makes five products, which we can group into three:

```math
B_1(U_0B_2+U_4B_0)+B_3(U_1B_2+U_2B_4)+B_4U_3B_0.
```

Over the 320 rows this is an inner product $\langle u,b\rangle$ of length 960, beside some linear terms. We halve it ten times, reading absent entries as 0. Each time, the prover sends the two cross terms $c_0,c_1$, the verifier draws $x$ and sets $v:=c_0+xv+x^2c_1$, and the linear terms are multiplied by $x$.

One product $`a^{*}b^{*}`$ is left. The prover sends just one factor, a value $a$ for $`a^{*}`$, and the verifier draws $\tau$ and adds $\tau a$ to $v$. The product's share of the claim is now $`ab^{*}+\tau a^{*}`$, which is linear in $B$. We collect all the linear terms into public weights $W$, and set $U:=L^TW$. The verifier never makes a check, inverts an element or refuses a challenge.

**Lemma B.5 (plain layer).** A false claim on $`S_{l+1}`$ leaves a false claim on $S_l$, off 2 roots in each round and 1 root at $\tau$.

*Proof.* The map $\chi$ is quadratic with no constant term, and $U$ does not depend on $I$, so without the factor $\mathrm{eq}$ the summand has degree 2 in each bit. The round's polynomial $h$ must satisfy $v=(1+r_j)h(0)+r_jh(1)$, which fixes its constant term, so a false $v$ gives a wrong polynomial. A halving turns an error $\mathrm{err}\ne 0$ into $`d_0+x\,\mathrm{err}+x^2d_1`$, where $d_0,d_1$ are the errors of the cross terms, and this is a nonzero polynomial in $x$. If $`a=a^{*}+d`$, the last error is $`\mathrm{err}+d(b^{*}+\tau)`$, which vanishes for at most one $\tau$. Finally $L$ is $\mathrm{GF}(2)$-linear and acts within one call, so it commutes with folding over $I$. ∎

Absent slots hold zeros throughout, so we weight the round constant by the sum of $\mathrm{eq}$ over the slots in use. To pack the table, we commit only to those input lanes that no fixed constraint determines. Any table still defines full inputs, on which every constraint is proved. The commitment uses pinned folds, and its last level is a Ligero commitment under a seeded pin.

Theorems 1 and 2 of [the page on the masked seal](../recursion/masked-wallet-aggregation.md) combine these layers with the product stages and the commitment levels. If the slots hold a correct program, each round of that seal has an error of at most $2^{-132}$, and an accepted seal that met no bad challenge delivers accepted wallet proofs for each slot. Over the tower's wallet proofs, the table of a seal has a different size. The claim then also assumes that its commitment levels meet $2^{-132}$. Section 4 of that page computes them for its own wallet proofs.

**The mask.** Each word up to the seventh fold carries a pad from a uniform committed row, except for the factors $a$, the words of the ring switch and the pins. The verifier keeps track of the linear form $\lambda$ by which the pads enter $v$. To hide $a$, we give each inner product one *idle* entry, with a pad in $u$ and 0 in $b$. Then $a$ is uniform, and no two pads are ever multiplied.

Near the end of the protocol, the mask adds two rounds and changes a third. Steps 5 to 7 in Section 3 of [the page on the masked seal](../recursion/masked-wallet-aggregation.md) write them out in full.

1. The words of the ring switch are sent unpadded, so we first mix a uniform segment of the table into the claim. The prover sends a padded value $z$ for a public linear form on that segment. The verifier draws $\mu$ and adds $\mu z$ to $v$.
2. Without the mask, the verifier would check $v$ against the words of the ring switch. Now it defers that check. The residual joins the ring switch's claims in the draw that merges them, under a challenge of its own.
3. Seven folds merge the table's rows into one. Then $v$ should equal a linear form in that row, plus $\langle\lambda,\mathsf{pad}\rangle$. This is a sum over one more variable, so an eighth fold mixes in the row of pads, and one opening settles both terms.

**Lemma B.6 (mask of the seal).** Fix the committed table and pads, and read the claimed value as $v+\langle\lambda,\mathsf{pad}\rangle$. A false claim stays false off 1, 1 and 2 roots in these three rounds, and the other rounds keep their numbers of roots.

*Proof.* Each update is affine in the padded words, so $v+\langle\lambda,\mathsf{pad}\rangle$ obeys the unmasked rules. An idle entry adds nothing to its inner product, because its $b$ is 0, and its pad's share of $`\tau a^{*}`$ joins $\lambda$.

The first of the three rounds turns an error $\mathrm{err}\ne 0$ into $\mathrm{err}+\mu d$, where $d$ is the error of $z$. In the second, if the words of the ring switch are all true, the residual is the claim's error. If some word is false, so is one of the ring switch's claims, just as without the mask. Either way the merged error is a nonzero linear form in the challenges. The third is a quadratic round of sumcheck. ∎

**The lookup.** The anchor is a hidden input of its slot. We arrange $T$ as a matrix, and constraints say that the anchor equals $`\sum_{i,j}u_iv_jT(i,j)`$, where the $u_i$ and $v_j$ are products formed from the index bits. Because these are bits, $u$ and $v$ are unit vectors. So the anchor is an entry of $T$, which is hashed before any challenge. This needs a form of V whose public input is $D$ and the anchor, and some constraint must read every word of each item, or a forgery passes.

### The circuit file and its checks

A circuit file holds the formats, all the programs, the circuits of V and S, certificates for the commitment levels, and the verifiers' source code. [A compiler](../../code/systems/proof-tower-machine-checks/image/compile.py) derives it from a short text and the two circuits, reproducibly byte for byte.

On loading a file, [our verifier](../../code/short-proofs/short-tower-block/load.c) checks the circuit digest against the one that it is given, and then also that the file holds the source from which it was built. It makes these two checks only if the environment variable `PIN` gives it a digest, so a validator must set it. It also checks that values are in range, that each word of the clients' program has one location and one definition, and that live bits, lookup and pads are laid out as they should be. But it does not recount the openings, test that a program is the verifier of the level below, or ask what a circuit means. A file with a two-query format, or whose clients do not tie the values to the batch's items, [loads under its own digest](../../code/short-proofs/short-tower-block/run.sh) and accepts a forged item. So does a file whose circuit for S [is empty or lacks the signature verifier](../../code/systems/proof-tower-machine-checks/hollow.out).

A matching digest, by itself, therefore tells us nothing about soundness. So a ledger should adopt a circuit digest only after the compiler has reproduced the file from its sources, and the file has passed both checks in Appendix D and [the checks of its circuits and history proof](../systems/proof-tower-machine-checks.md). Lean's theorems on extraction (Appendix D) hold for such files.

### Related work

Our lookup has the form of [Setty, Thaler and Zhu's](https://eprint.iacr.org/2025/105) Shout, and [Soukhanov](https://eprint.iacr.org/2025/946) gives a related lookup for small tables. The product trees use [Thaler's](https://eprint.iacr.org/2013/351) layered sumchecks, and [Gruen](https://eprint.iacr.org/2024/108) shows how to speed up such rounds. [Kostrzewa et al.](https://eprint.iacr.org/2025/1764) also prove Keccak by sumcheck, without committing to its rounds. [Gabizon, Williamson and Ciobotaru](https://eprint.iacr.org/2019/953) use the trick of sending only one factor of a product in PLONK.

The product test for multisets is what the paper on Shout calls Lipton's trick. Product fingerprints tie proofs together in the work of [Nguyen et al.](https://eprint.iacr.org/2024/416) and of [Arun and Setty](https://eprint.iacr.org/2024/1605). [Chiesa, Fenzi and Weissenberg](https://eprint.iacr.org/2026/391) mask commitments built on interleaved codes, and [Arnon, Boneh and Fenzi](https://eprint.iacr.org/2026/680) survey the coding bounds on which such commitments rest.

## Appendix C. Hiding

What does a proof reveal, and to whom? We answer in three stages. The oracle proofs reveal nothing about the witness, because the masks can move each part of what the verifier sees to any value that its equations allow. With true randomness, long salts then keep the Merkle digests from telling two witnesses apart, whatever the hash. The prototype, though, expands its randomness from short secrets, and so hides only from bounded attackers. We take the wallet proofs through these stages first, and then the block proof, which needs further hypotheses.

We give the statements and the order of each argument. The messages and masks are those of Theorems B5 and B13 of [the one-proof design](../systems/one-proof-design.md). [The page on hiding](../zero-knowledge/masked-proof-hiding.md) proves Theorem C.1 and Lemma C.2 in full as its Theorem 5, Theorem C.5 as its Theorem 14(a), and Theorem C.6 as its Theorem 8.

An *attempt* is one run of a prover, and $N$ counts attempts, including those that abort. A *view* is what the verifier of the oracle proof sees, and it is *released* if the attempt does not abort. The committed table has $n$ columns. As before, $p=2^{-256}$ and $q=2^{128}$.

### The wallet proof as an oracle proof

Whether a mask can reach every value of a message depends on the challenges, through a condition on ranks. So the prover tests each challenge before it sends the word that the test protects, and goes on only with *passing* challenges. The table must also be large enough, and one that is too small does leak. We consider a fixed set of shapes that pass a check of their sizes.

**Theorem C.1 (wallet proofs).** Fix passing challenges. For any table, a fixed set of *free* words of the view is uniform. If the table satisfies the constraints, the verifier's equations fix the other words. For such a table, let any function of the messages choose the challenges, which covers hashes, rules for nonces and caps on grinding. Then each released view has the same probability as under a simulator that runs the verifier on uniform words, solves for the rest, and keeps only passing challenges.

*Proof.* Cut the free words into parts. We can move each part to any value by shifting fresh masks in a way that fixes the earlier parts, so each is uniform given those before it. In order, we use the masks of the ring switch, the pads, one spare column, two spare coefficients, the mask row, the low coefficients for the opened columns, and the uniform row for the seeded pin. ∎

The words that an aborted attempt hashes are independent of the witness too, so it does no harm to show how long grinding took. This needs every passing prefix of challenges to extend to a passing whole, which our rules for nonces ensure (Lemma 6 of [the page on hiding](../zero-knowledge/masked-proof-hiding.md)). With an ideal hash, an attempt aborts with probability at most $2^{-165}$.

A valid witness is needed in only one place. Late in the protocol, the prover sends three cross terms of an inner product, and a challenge $\beta$ combines them with the verifier's running value $v$. A prover that knows $\beta$ in advance can patch one cross term, and do without a witness.

**Lemma C.2 (one challenge).** Fix a passing $\beta$, which is nonzero. Run the prover on the zero table, and let $v_0$ be the true value of the claim $v$ for that table. Shift one cross term by $(v+v_0)/\beta$. Then every released view with that challenge has the probability that an honest prover gives it. Given everything sent before them, the three cross terms take each value with probability at most $q^{-3}$.

### True randomness

The digests of unopened columns could still leak. But a coset column is hashed with a 640-bit salt, and a 256-bit digest is too short to say much about which column went in.

**Theorem C.3 (any hash, true randomness).** Take coset columns and any function in place of the hash. In each attempt let the masks, the salts and the Hankel matrix $H$ be fresh and uniform, and let the hash of a column not read $H$. Then $N$ adaptive attempts, each on a statement and a table that is valid for it, are within $\sqrt{Nn2^{-385}}$ of a distribution that depends on the statements alone.

*Proof.* For $u\ne 0$ the vector $Hu$ is uniform, so the map from the hashed pair, of salt and shifted column, back to the column is a universal hash. Each column by itself is uniform, because the lowest coefficient of every row is a mask. So the digest given $H$ and the column has mean $\chi^2$-divergence at most $2^{256-640}$ from the digest's marginal, and this bounds the relative entropy. Given $H$ and the table, the digests are independent, since each has its own salt. So relative entropies add over columns, and by the chain rule over attempts. Draw each salt given its column and digest, which adds nothing to the relative entropy. Once the digests are drawn from their marginals, Theorem C.1 covers released views and the remark after it aborted attempts. Pinsker's inequality gives the distance. ∎

The theorem hides which valid table was used. It gives no simulator, since sampling that distribution means inverting the hash, and it says nothing about a statement that has only one valid table.

Those salts take over 4 MB of randomness per wallet proof. Yet a proof shows little of them: a subtree with no opened column shows only its digest. So we can expand each subtree's salts from a seed that is somewhat longer than anything the subtree shows, and then do the same for the seeds.

**Lemma C.4 (tree salts).** Let the verifier open one column in each of a fixed set of subtrees. At level $i$, cut these into $G_i$ subtrees of equal height, so that each holds at most one opened column, and give each subtree $g$ a seed $r_g$ of $\ell_i$ bits, made by level $i+1$. Derive the salts or seeds beneath it as $H_ir_g+c_i$, with $(H_i,c_i)$ drawn from a pairwise independent family. Let a subtree show $\lambda_i$ bits if it holds an opened column, and otherwise a digest of $\sigma_i$ bits. What an opened subtree shows determines its digest, and the choice of columns reads the values beneath a subtree only through its digest. Compare the view with uniform seeds $r_g$ to the view in which the values beneath them are uniform instead, both with $(H_i,c_i)$ shown. Their relative entropy is at most $(n2^{\lambda_i}+G_i2^{\sigma_i})2^{-\ell_i}$. By Pinsker's inequality each level then adds the square root of half this bound to the distance.

*Proof.* Fix the table, the keys of all levels and all other randomness. The subtrees are then independent. An *outcome* $w$ of subtree $g$ is a digest, or a column with the bits shown when it is opened, so there are at most $2^{\sigma_i}+2^{\lambda_i}n/G_i$ of them. Let $P_g(w)$ and $Q_g(w)$ be the probabilities that the values beneath $g$ give that digest or those bits, under a seed and under uniform values. A view lists one outcome for each subtree, and the ratio of its two probabilities is $\prod_gP_g(w_g)/Q_g(w_g)$. So the relative entropy is a sum over $g$. Given the other subtrees, the digest of $g$ decides which column is opened, if any, and $w_g$ is a function of the values beneath $g$. Hence the term for $g$ is a mean of relative entropies, each at most $\sum_w(P_g(w)-Q_g(w))^2/Q_g(w)$ over all outcomes. Now $P_g(w)$ is the mean of $2^{\ell_i}$ pairwise independent indicators of mean $Q_g(w)$, over $(H_i,c_i)$. So each summand has mean at most $2^{-\ell_i}$. ∎

With three levels, a [computation](../../code/short-proofs/short-tower-block/figures/hiding.py) shows that the salts of a wallet proof use 38 kB of randomness, on top of 0.11 MB of masks. Proofs from two witnesses of one statement are then no more than $2^{-181.6}\sqrt{N}$ apart. That figure assumes a perfect source; a source with $1-2^{-32}$ bits of min-entropy per bit adds as much as $2^{-11.3}$ per attempt.

### Seeded randomness and zero knowledge

The prototype derives its masks by hashing a long-lived *seed* and a *fresh value*, each of 32 bytes, with a digest of the circuit, the code and the witness. We assume that in each attempt one of the two is uniform, stays secret forever and serves no other purpose, and we do not treat how it is derived. Both may repeat, as they can if a wallet is cloned or rolled back, but a secret that repeats must be the seed. When both repeat, equal inputs give equal bytes, so an observer sees which inputs were equal.

Let attempts be deterministic, in the sense that Theorem C.5 below spells out. If two sequences of valid witnesses for the same statements then have the same pattern of repeats, the bound on telling them apart gains two terms (Theorem 11 of [the page on hiding](../zero-knowledge/masked-proof-hiding.md)). One is for the pseudorandomness of our mode of SHAKE128, which we justify only in an ideal model. The other, $\mathsf{col}$, is for a collision of digests, and arises only if a secret value repeats under another witness.

To show that a proof reveals nothing but its item and such repeats, we need a simulator. Let the wallet proofs' hash be a random function that the simulator can program and that the circuits do not call. The adversary submits statements with valid witnesses, and sees the bytes, the refusals and the grinding time. It makes $T$ quantum queries and $C$ classical calls up to the last attempt, and $T'$ and $C'$ in all, at query depth $d$. The calls of other honest parties, such as verifiers, count as the adversary's. There are $u\le N$ secret values.

The simulator handles each attempt by first sampling an answer that clears the grinding and the tests at the step producing $\beta$. After that it runs the prover of Lemma C.2 with that value of $\beta$. At that step it looks for the smallest nonce that passes, the way a prover does, and puts its own answer at that point. The simulator is informed which attempts reuse the seed, fresh value and input of an earlier attempt, and on those it replays the saved bytes.

**Theorem C.5 (one programmed point).** Let an attempt be a function of its input and its masks, take the least nonces that pass, and suffer no race between threads and no fault. With $\hat{T}=T+C+2N$, the real and simulated views differ by at most

```math
2\sqrt{dT'up}+(C'+N)up+\mathsf{col}+\sqrt{2Nn2^{-384}}+2\sqrt{2N\hat{T}2^{-384}}.
```

The theorem appears as Theorem 14(a) of [the page on hiding](../zero-knowledge/masked-proof-hiding.md), and that page describes the arrangement of hash calls it needs. The argument runs in this order. To begin, the one-way-to-hiding lemma of [Ambainis, Hamburg and Unruh](https://eprint.iacr.org/2018/904) lets us hand the adversary an independent function on the inputs of the mask calls that carry a secret value. The digests are next sampled from their marginal distributions, as in the proof of Theorem C.3. Because the step producing $\beta$ hashes the three cross terms, its input has probability $2^{-384}$ conditional on the prefix, and its answers for every nonce can be resampled without the adversary noticing, with an error bounded by half the last term. Lemma C.2 then exchanges the two provers. After that we put back every one of these answers except one, as well as the real digests, and for this each column of the simulated table only has to be uniform.

For $2^{40}$ proofs and no repeats, [the bound](../../code/short-proofs/short-tower-block/figures/hiding.py) reaches 1 at $2^{216}$ calls or $2^{107}$ sequential queries. With clones, $\mathsf{col}$ limits it to the cost of a collision. If the adversary can also invert Keccak-f, the last term is weaker: $2^{-105}$ in place of $2^{-138}$, at $2^{64}$ queries and $2^{40}$ attempts (Theorem 14(c) there). Part 3 of [that page's supplement](../zero-knowledge/masked-proof-hiding-completeness.md) bounds $\mathsf{col}$ for such an adversary, and shows how a reduction answers its inverse queries.

The simulator programs nothing inside a Merkle tree. So the step theorem still extracts from proofs of other items, up to one more collision term, which takes its 128.4 classical bits to 127.9 (Theorem 15 of the page on hiding).

Carrying Theorem C.5 to the real hash takes one more heuristic, which assumes its conclusion. A batch proves real Keccak-f calls, so it would refuse a simulated wallet proof. We have no version of the theorem from falsifiable assumptions.

Simulators that program a single challenge also appear in the work of [Ganesh et al.](https://eprint.iacr.org/2021/511), [Dao and Grubbs](https://eprint.iacr.org/2023/494), and [Campanelli, Faonio and Russo](https://eprint.iacr.org/2024/1551). [Grilo, Hövelmanns, Hülsing and Majenz](https://eprint.iacr.org/2020/1361) and [Huang et al.](https://eprint.iacr.org/2026/146) treat reprogramming under quantum queries, and [Abdolmaleki et al.](https://eprint.iacr.org/2026/1036) study provers whose randomness can be reset.

### The masked block proof

For the block proof we take hypotheses (P1)–(P4), from Section 4 of [the page on hiding](../zero-knowledge/masked-proof-hiding.md). They say which steps read which masks: for example, that each pad has a location of its own and is used once. Like the wallet, the block prover tests the challenges for conditions on ranks, called (T1)–(T4) there, and it releases a proof only if they pass.

**Theorem C.6 (block proof).** Assume (P1)–(P4). Then in one attempt, two honest tables for one list, one table of anchors and one salt give every released view the same probability, under every rule for choosing the challenges from the messages.

*Proof.* A released view fixes its challenges, which pass the tests, so its probability under any rule is its probability with these challenges fixed in advance. We then argue as for Theorem C.1. In order, we move the early words by their pads, the last pair of factors by the free product constraint, and the words of the ring switch by the last uniform segment. Then we move the later words by the row $P$, the folded row on the columns that hold pads, and the opened columns and pins by the first four segments. The rest of $P$ moves what is left. ∎

Under the same hypotheses, a simulator can sample this distribution without any batch. Uniform challenges fail the prover's tests with probability below $2^{-87}$ (Theorem 8 and Proposition 9 of that page).

For an arbitrary hash, it matters when the prover runs these tests. Suppose that it tests each challenge before the word that the test protects, takes the least nonces that pass, and uses coset columns and true randomness. Then any two choices of batches, live bits and anchors for one statement differ by at most $2^{-179.5}\sqrt{N}$ (Theorem 10 there). That takes [85 MB to 1.4 GB](../../code/zero-knowledge/masked-proof-hiding/digits.py) of randomness.

The prototype's block prover is seeded like the wallet's, and needs attempts that are deterministic as in Theorem C.5, and the same two conditions. One of its two values must stay secret forever, and must be the long-lived one if the prover may be cloned or rolled back. And the two sides must have the same pattern of repeats, since repeats show which inputs were equal. The bound then gains a collision term if the secret repeats, and two terms for the pseudorandomness of our modes of BLAKE3, again justified only in an ideal model. The prover reads the seed from the file that `SEED` names and takes zeros if none is named, so that only the fresh value is then secret. A retry hashes the seed with the old fresh value to make the new one, a further use of the secret that the bound does not cover. `FRESH` fixes that value for tests, and a proof made with both values known has no hiding guarantee.

It [tests early](../../code/short-proofs/short-tower-block/prove.c), as the bound asks. A prover that ran the tests only at the end could hang under some hashes, in a way that depends on the witness.

All this is for an honest block prover, since a verifier cannot test a mask, or how the table of anchors and the session id's salt were chosen. The lookup needs its mask, because an observer could test a guess at the anchors against its unmasked words. For the masked seal, Theorems 5 and 7 of [the page on the masked seal](../recursion/masked-wallet-aggregation.md) prove hiding with BLAKE2b ideal, for the formats and the fault-free prover given there.

### Who sees what

Someone reading the chain sees the table of anchors and the list, including the number and order of its groups. It also sees the session id's salt, and the verifier accepts any salt and any order. Because any freedom in these would be visible, the ledger must fix them from data on the chain, and admit a single kind of evidence for a block.

The block prover sees more. A batch, like an unmasked seal, shows whatever its wallet proofs show, and the digest $D$ and anchor of every slot, live or not. So it shows which groups were dropped, and which copy of a proof was used.

An unbounded reader can try all $2^{256}$ seeds against the matrix $H$ that a seeded wallet proof sends. Behind a masked block proof, the witnesses stay hidden as long as either its randomness or the wallet proofs' does. Copies, dropped groups and anchors depend on the block prover's randomness alone.

### Lean and the prototype

[Lean](../../lean/shared/recursive-ledger/TowerZeroKnowledge) proves Theorem C.1 (`nlZ`, `nlP`), Theorem C.3 at the level of tables (`nlC`) and the bound with tree salts (`nlT`). It proves Lemma C.2 (`view_indep_witness`, `e_mass`), for tables that meet the constraints under all values of the masks, and with the last sentence for the honest prover only. It has Theorem C.6 up to the first commitment level (`hideS`), with the bound on true randomness (`topSA`). Its simulator there is the prover on a second table, which meets the constraints but need not match the list (`zkS`). [A second folder](../../lean/zero-knowledge/masked-proof-hiding) has the later levels for an abstract block proof (`upper_levels`). It also has Theorem C.5, with and without inverse queries, for quantum adversaries of finite dimension and a wallet proof transcribed from the page on hiding (`seeded_wi_leaf_chain`, `inverse_leaf_chain`). For each of the seven formats, the theorems on the block proof take mechanical checks as hypotheses: that the sizes fit, and that the pads are free and read by nothing else. Section 6 of [the supplement on hiding](../zero-knowledge/masked-proof-hiding-completeness.md) gives the exact scope.

That the prototype's provers are the provers of these theorems and satisfy (P1)–(P4) is [tested](../../code/short-proofs/short-tower-block/tests.c), not proved (Section 4 of that supplement). In Lean, the hypotheses are shown to hold together on small circuits at the real sizes (`leaf_chain_instance`, `top_chain_instance`). The results do not address faults, or the provers' caches, branches and memory. In a test of the wallet prover, [Valgrind finds](../../code/shared/wallet-proof/taint.out) no branch or address that depends on a secret once the prover has the witness. The block prover is not constant-time: it branches on live bits and anchors, and uses them as addresses. Its memory holds the live bits and the pads, is not wiped after a run, and has to be kept secret.

## Appendix D. Lean

The main circuit file takes [80 MB](../../code/systems/proof-tower-machine-checks/image/main.out). How can we know that it holds sound protocols? The idea is to write one Boolean check of a file's bytes, and prove one theorem about every file that passes. The verifiers of wallet proofs, batches, seals, block proofs and whole blocks are Lean functions of those bytes, which we can compile and run. The theorems are about these verifiers.

### The end theorem

The check is `okBase`, and the theorem is [`Fin`](../../lean/shared/recursive-ledger/TowerBytes/EndTheorem.lean). Lean exhibits no file that passes, so the outcome of the check is a hypothesis. [Compiled](../../code/systems/proof-tower-machine-checks/test.out), the check passes on the main circuit file, so for that file what follows is proved, trusting the compiled run. The file also passes a second check, on the hash calls made at start-up, and the checks of circuits and history proof from [the page on machine checks](../systems/proof-tower-machine-checks.md).

A *log* is the set of calls made to one hash, with their answers. It *decodes* if, for every proof that passes on those calls, we can read from the log passing proofs of the level below or, for a wallet or history proof, a witness for its circuit. With one hash ideal, Lean bounds the probability that $Q$ classical calls leave a log that does not decode. [We compute](../../code/short-proofs/short-tower-block/figures/bits.py) the bits from its bounds.

| Level | Ideal object | Bound, without negligible terms | Bits |
|-|-|-|-|
| Block proof or seal | the function $G$ | $Q/2^{132}+\frac{1}{2}Q^2/2^{256}$ | 128.43 |
| Batch | BLAKE3's whole cipher | $Q/2^{132}+\frac{5}{6}Q^2/2^{256}$ | 128.08 |
| Wallet proofs | all of Keccak-f | $2Q/2^{132}+\frac{5}{6}Q^2/2^{256}$ | 128.03 |
| History proof | BLAKE3's cipher, read only on its slice | $Q/2^{140}+\frac{1}{2}Q^2/2^{256}$ | 128.49 |

The third row is the bound of `Fin`, which charges V and S separately. For the two formats alone, [`wallets_know`](../../lean/short-proofs/tower-inner-protocols/InnerStatements.lean) gives $Q/2^{132}+\frac{3}{4}Q^2/2^{256}$, or 128.1 bits. The first bound holds at every moment of a run, for all passing files at once. The others are for one fixed file and at most $2^{130}$ calls, and the last is a separate theorem, [`child_fin`](../../lean/shared/tower-history/LedgerRules/ChildStepFromTests.lean), under the history proof's own check of the files (`checkAsk`; its two other premises are proved, as `okAll_chid` and `omOk_true`). As in Appendix A, a decoded proof passes the check that the upper circuit states, on the proof's long form. Lean's formats also omit some fields of the tags.

This is the classical, one-sided part of Appendix A: Lemma 4 without quantum queries, followed by extraction. It has no box, no abort and no running time. For quantum queries, [`FinQ`](../../lean/shared/recursive-ledger/TowerBytes/QuantumAcceptance.lean) covers only the top step, for one proof read at the end of the run, with $G$ a random function and every call counted as a query. It runs the attacker and the verifier on the compressed oracle, which they cannot tell from $G$ ([`view_eq`](../../lean/recursion/ledger-registered-claims/RegisteredClaims/CompressedRunEquivalence.lean)), and bounds the probability that the proof passes while the measured record does not decode. The bound has 64.4 bits.

Lean also joins the upper three levels, for a single program that calls the three real hashes. Each log holds the program's calls to one hash, and those that check the block or the proofs decoded from the log above. Suppose that the program outputs a block that passes, and that some entry of its list has no decoded witness. Then one of the three logs does not decode ([`EndTheorem.wins`](../../lean/shared/recursive-ledger/TowerBytes/AttackerEveryAdvice.lean)), and this needs no assumption about the hashes. Now assume that each log fails to decode no more often than that of some program with $n$ calls in the ideal world, where $n$ counts all parties' calls. Then the probability of such a block, over the program's coins, is at most the sum of the first three bounds at $Q=n\le 2^{130}$ ([`FinYBase`](../../lean/shared/recursive-ledger/TowerBytes/EveryRealPoint.lean)), which gives 127.3 bits.

Unlike the heuristic of the main text, that assumption claims knowledge, and it cannot hold for every program. It fails for one that replays a proof, is given one as advice, or computes the hashes privately. For a block of bare wallet proofs it contains the conclusion. The theorem also leaves out the history proof and the start-up calls, and its extractors are defined by choice rather than by a program.

A further theorem, [`imageBase_end`](../../lean/shared/tower-history/LedgerRules/TowerEndToEnd.lean), goes on through the circuits and the history proof, but it takes the logs as given rather than deriving them from one attacker. Its check has the ledger's parameters as an argument, the choice of signer among them, and the theorem speaks of the ledger that they name. Appendix D of [the graded tower](graded-tower-seal.md) joins the two for its own circuit files.

Outside Lean, we can add up all four bounds and the ledger's generic collision terms, of $\frac{1}{2}Q^2/2^{256}$ each. With one collision term the sum gives 127.06 bits. With two, for BLAKE3 and TurboSHAKE128, it is about

```math
\frac{4Q}{2^{132}}+\frac{11}{3}\cdot\frac{Q^2}{2^{256}},
```

which gives 126.96 bits for supply integrity. That is the main text's 126.9 for Lean's constants. The proofs on paper give the second and third rows the constants of the first, and with the same two collision terms their sum has 127.1 bits. Events that concern repeated values, or funding in the transparent pool, pick up a term for that pool's SHA-256 and come out at 126.88.

### How a step is proved

1. **The log grows harmlessly.** Unless a new entry hits a digest or a name of its own class, it changes nothing that a walk reaches from any input. Lazy sampling then gives the bounds in the table.
2. **Tables can be read out.** On a good log, the table reached at any challenge is part of the final table, and holds every position that is opened. So an accepted transcript has a witness.
3. **The rounds are sound.** One Lean term per format is both the protocol that we prove round-by-round sound and the program that the verifier follows. It takes in the seeded pin, pinned folds, layers, list, lookup and mask. Of the list, the end theorem keeps only membership, without multiplicities.
4. **The constraints run the verifier below.** Symbolic checkers show this, with the right tags. They are guided by advice that need not be trusted.

Lean proves the history proof's round error of $2^{-140}$, with no hypothesis on the files ([`safeH`](../../lean/systems/proof-tower-machine-checks/TowerChecks/HistoryProof.lean), Theorem 3 of [the page on machine checks](../systems/proof-tower-machine-checks.md)). This needs *correlated agreement*: for all but a few challenges, if the combination of two rows agrees with a codeword on many points, then each row agrees with a codeword on those points. Several statements take it as a premise, and we prove it for the history proof's three codes by our own count of bad challenges ([`mca_hcChild`](../../lean/shared/tower-history/TowerProofs/ChildMcaCertificate.lean)), which is related to Theorem 4.12 of [Arnon, Boneh and Fenzi](https://eprint.iacr.org/2026/680). The witness is then one of a list of at most 33 tables ([`list33`](../../lean/shared/tower-history/LedgerRules/PinnedChildStep.lean)). The prototype's decoder is outside Lean.

### What Lean leaves out

We trust Lean's kernel, its three standard axioms and Mathlib. Since the checks run compiled, we also trust the compiler, the runtime, the drivers, the circuit digest and one run of the checks per file. The checks of circuits index their hash tables by Lean's built-in `mixHash`, which is opaque to the kernel, so the theorems hold whatever it returns. The Lean definitions of the three hashes, which we tested on vectors, and of the claims have to be read. The four uses of the heuristic remain. A wrong parser would give true theorems about verifiers other than the prototype's (Section 6 of [the page on machine checks](../systems/proof-tower-machine-checks.md)).

The prototype's verifiers and Lean's [agreed](../../code/systems/proof-tower-machine-checks/compare.out) on each of 465 proofs for the main circuit file, 16 of them honest and the rest altered. On other circuit files they can differ.

The check `okBase` says nothing of what the circuits of V and S mean. A file with an empty circuit passes it and accepts false items, which is why the checks of circuits are needed. Pairing V with S, repeats, anchors and the ledger's rules belong to [the end-to-end analysis](../systems/tower-design-end-to-end.md). Completeness, and upgrades below the top level, are not covered. Nor are a proof's bytes unique: a changed last nonce can pass, so no identifier or cache may depend on them.

Lean's verifier comes in a resident form as well, one that holds its tables in memory. It is proved to accept nothing beyond what the block verifier accepts ([`Im.score_eq`](../../lean/shared/recursive-ledger/TowerBytes/ResidentCheck.lean), [`scoreCount_eq`](../../lean/shared/recursive-ledger/TowerBytes/ResidentCheapFirst.lean)), but its driver remains unproved. It refuses some valid blocks: those that have too many proofs, or in which two proofs list the same word. It checks a block proof in [0.4 to 1.1 s](../../code/systems/proof-tower-machine-checks/resident.out), and junk placed behind 31 valid wallet proofs occupies it for 7 s.

On the file with the unmasked seal, [we ran](../../code/short-proofs/short-tower-block/seal/run.out) only the parts of `okBase` on the header and the seal's formats, so there the outcome of the whole check stays a hypothesis. The masked seal falls outside the check `okBase`. A check for the seal in the form that [the page on the masked seal](../recursion/masked-wallet-aggregation.md) treats appears in Section 7 of that page.

## Appendix E. The signer

We want a device that holds only a seed, keeps no count and proves nothing. It signs with a stateless tree of hash-based keys, and the *host*, the computer that drives it, proves in S that the signature verifies. Each S checks $r=2$ signatures, so that a shared account can require two of its members.

The signature never goes on chain, so the cost to watch is the number of hash calls in the circuit. Our scheme is a variant of the SPHINCS+C of [Kudinov, Hülsing, Ronen and Yogev](https://eprint.iacr.org/2022/778), with our own parameters and our own mode of BLAKE3. Its circuit pays only for the chain steps that a verifier really walks. [The page on the signer](../signing/stateless-hash-signer.md) has the full specification and proofs.

### The scheme

Let $H(w)$ be BLAKE3 of a 32-byte public parameter $P$, a 32-byte identifier and $w$, all in one chunk. The string $w$ starts with an *address*, which names a location in the tree of keys. The tweakable hash $\mathrm{Th}$ is the first 16 bytes of $H$, much as in [Bernstein et al.'s](https://eprint.iacr.org/2019/1086) Construction 7. The identifier hashes a fixed text, the ledger's identifier and the parameters. It does not cover the widths of values, so other widths need a new text.

As in SPHINCS+, a message is signed by a few-time FORS key, here with 23 trees of height 8. That key is certified through 12 layers of Merkle trees of one-time keys: one layer of height 4, five of height 6 and six of height 5. Each one-time key or FORS tree takes its secrets from one output stream of keyed BLAKE3, all under one subkey of the seed. The public key is all 32 bytes of the top node. The device computes it and $P$ from the seed. It must never take $P$ from the host, because a false $P$ makes one-time keys sign new digits. A signature takes 16,736 bytes, including $P$.

A one-time key has 64 hash chains of three steps each. For a message $M$ and a counter $c$, we read the digest $y=\mathrm{Th}(M,c)$ as 64 digits $a_i\le 3$. The signature reveals the value $a_i$ steps before the end of chain $i$. The verifier requires $\sum a_i=71$, walks each chain to its end, and compresses the 64 ends with two hashes, which take 17 calls.

### The circuit

A circuit is fixed before the digits are known. The obvious one therefore computes all three steps of every chain, 192 per layer, although only 71 count.

Instead, list the 71 steps chain by chain, and label each with its *position*, which counts down to 0 at the chain's end. If the digits begin $2,0,3,1$, the list begins like this.

| Step | 0 | 1 | 2 | 3 | 4 | 5 |
|-|-|-|-|-|-|-|
| Chain | 0 | 0 | 2 | 2 | 2 | 3 |
| Position | 1 | 0 | 2 | 1 | 0 | 0 |

Each step's output either feeds the next step or is the end of a chain. And step $j$ usually belongs to a chain near $64j/71$, so it need not choose among all 64 ends. We give it a fixed *window* of 15 chains, and four bits then select among its 16 destinations.

Call a digest *windowed* if its digits sum to 71 and every step that ends a chain has that chain in its window. The signer takes the least counter $c$ that gives a windowed digest. We compute that a try succeeds with probability $2^{-10.46}$. The windows cost little, since four in five digests with the right sum fit them.

In the circuit, step $j$ has an input $v_j$, an output $o_j$, a position $p_j\le 2$, a 4-bit selector and a free 64-bit word $W_j$. An honest prover sets $W_j=2^i$ on chain $i$. The step hashes $v_j$ to $o_j$ under a tweak made of the one-time key's layer and index and of $(W_j,p_j)$. The ends that no step reaches are read from the signature. The constraints are these.

1. If $p_j>0$, then $`(o_j,W_j)=(v_{j+1},W_{j+1})`$. If $p_j=0$, the selector picks a chain $i$ in the window, $o_j$ is the end of chain $i$, and $W_j=2^i$.
2. For each $p$, the XOR of the $W_j$ with $p_j=p$ is the word whose bit $i$ is set exactly when $a_i>p$.
3. The digits sum to 71.
4. The last step ends a chain, and position 2 never follows position 1.

**Lemma E.1 (routing).** A satisfying assignment gives chain values from which the verifier, on the digest $y$, computes the ends that the circuit uses. Conversely, if $y$ is windowed, any chain values give a satisfying assignment, with the ends that the verifier computes from them.

*Proof.* Work down from $j=70$. By constraints 1 and 4, each $W_j$ is $2^i$ for some chain $i$. If $p_j=0$, the step gives the end of that chain. Otherwise step $j+1$ is on the same chain and has input $o_j$.

By constraint 2, each pair $(i,p)$ with $`p<a_i`$ occurs among the steps an odd number of times. There are 71 such pairs and 71 steps, so each occurs exactly once, and no other pair occurs.

It remains to see that a chain's steps come in order. The step after position 1 cannot have position 1 again, or position 2, so it has position 0. A step has only one predecessor, so the step after position 2 cannot be that one, and has position 1. The inputs of the chains' first steps are therefore the values that we want. For the converse, list the verifier's steps chain by chain, as above. ∎

The verifier's other calls are fixed up to index bits and the order of siblings, and need no routing. A signature then costs the circuit 1,348 hash calls, against 2,800 without routing. A fairer comparison is with parameters that need no routing and cost as much to sign, for which [we compute](../../code/signing/stateless-hash-signer/figures.py) 1,985 calls. Routing saves a third of that. These counts leave out the 852 selections that routing adds. With them, on another of our proof systems, a routed S takes about half the proving time of one with 2,800 calls per signature (Section 7 of [the page on the signer](../signing/stateless-hash-signer.md)). We have no timing for the set with 1,985.

The prototype's S uses a leaner form of these constraints, with the same calls. It is laid out from a Lean definition, and Lean proves that its constraints imply the verifier ([`met_verify`](../../lean/shared/recursive-ledger/LedgerRules/SigBytesSound.lean), used in [the page on machine checks](../systems/proof-tower-machine-checks.md); Lemma 5 of [the page on the signer](../signing/stateless-hash-signer.md)).

[Khaburzaniya, Chalkias, Lewi and Malvai](https://eprint.iacr.org/2021/1048) aggregate hash-based signatures inside a proof. [Drake, Khovratovich, Kudinov and Wagner](https://eprint.iacr.org/2025/055) use a fixed digit sum in that setting, and [Khovratovich, Kudinov and Wagner](https://eprint.iacr.org/2025/889) find encodings that shorten the verifier's walk.

### Security

How hard is it to forge? Our attacker holds the public keys and their parameters $P$. It may ask each key for $2^{64}$ signatures, counted over all clones of the device, choose the signer's randomness, and corrupt other keys as it goes. These requests are classical, even if the attacker is quantum. We assume that a signing seed is derived for this purpose alone, and enters only the scheme's keyed calls.

A forger has few choices. It can leave the honest tree somewhere, by finding a second preimage or a secret that was never released. Or it can find a message that is *covered*: its digest selects only FORS leaves that other signatures have opened. We price these choices in two ways, which are Theorems A and B of [the page on the signer](../signing/stateless-hash-signer.md) and are proved in full there.

The first treats BLAKE3 as a fixed function, and reduces to the standard games for SPHINCS+. The game for target collisions allows one query per address, while our signer searches over counters. So we play it on a *swapped* function, in which counter 0 and the counter that the search finds trade places.

**Theorem E.2 (fixed functions).** In the games of Section 3 of that page, the probability of a forgery is at most a collision term plus, for each key, terms for pseudorandomness, interleaved target subset resilience, undetectability, preimages, target collisions (with the swap) and decisional second preimages. Each reduction runs the attacker once, with no ideal oracle and no rewinding, and stores up to $2^{77.7}$ answers.

*Proof sketch.* A forgery with a different $P$, or a different child of the top node, gives a collision on 32 bytes. Otherwise replace the key's pseudorandom values by uniform ones. Its $P$ is now uniform, so subset resilience bounds the covered messages. Addresses are injective, so each honest hash value is a target of its own.

Unless some node of a tree gives a target collision, we can descend through the layers to the first one-time key that signs a new value. If that value's digest is the honest one, we have a target collision on the swapped function. If not, the equal sums force some digit above the honest one, and its chain leads to a step whose input was never released. If no key signs a new value, the message is covered or the forger has opened a new FORS leaf. ∎

The games and the shape of this proof come from [Hülsing, Rijneveld and Song](https://eprint.iacr.org/2015/1256), [Bernstein et al.](https://eprint.iacr.org/2019/1086) and [Hülsing and Kudinov](https://eprint.iacr.org/2022/346), and from the machine-checked proofs of Barbosa et al. for [XMSS](https://eprint.iacr.org/2023/408) and [SPHINCS+](https://eprint.iacr.org/2024/910).

Assume that each game is as hard as we expect for a generic 128-bit function, and leave out the time to compute the stored answers, which would add about $2^{-46}$ per key, or $2^{-16}$ for $2^{30}$ keys. We then [compute](../../code/signing/stateless-hash-signer/figures.py) 124.4 classical bits for one key that is fixed in advance, and 94.4 against a forgery under any of $2^{30}$ keys. The drop of 30 bits is the proof's sum over keys, and not an attack. Deriving the seeds costs 0.2 to 0.3 bits more. Honest signing counts as work here, so the bound for many keys is vacuous past $2^{77}$ signatures in all, and we get no quantum figure at $2^{64}$ signatures per key. With an ideal hash we can avoid these losses.

**Theorem E.3 (random functions).** Model $H$ and keyed BLAKE3 as independent random functions of their whole inputs. For $2^{30}$ keys with $2^{64}$ signatures each, under adaptive corruption, the bound on forgery has 126.99 classical and 62.49 quantum bits. With 128-bit seeds in place of 256-bit ones, it has 97.99 and 47.99.

*Proof sketch.* Sample all the honest outputs independently, and overwrite $H$ at the honest inputs. Take the forgery's first hash input, from the top, that is not a released honest input. If it lies in a tree or chain, it must hit a target or hold an unreleased value, which together have probability at most $2^{-127}$. If it hashes a message under key $u$, its digest must be covered, which has probability $f_u$, the share that this key's signatures cover. An input is of one kind only, so a query succeeds with the larger of these probabilities, and not with their sum. The mean of $f_u$ is $2^{-129.29}$, below $2^{-127}$, and $f_u$ is concentrated: over $2^{30}$ keys, the mean of $\max(2^{-127},\max_uf_u)$ is at most $2^{-127}+2^{-137.8}$ (Lemma 4 of the page on the signer). Guessing a seed, a subkey or an unused randomizer adds $2^{-192}$ per query. For $T$ quantum queries, the square root of the advantage is at most about $2T\cdot 2^{-63.5}$. ∎

These bits count only the attacker's queries, and put no bound on its time. Charging the $2^{111.2}$ calls of honest signing too, as classical calls, [leaves](../../code/short-proofs/short-tower-block/figures/bits.py) 126.99 and 62.49 as they are. The figures also fall to 97.99 and 47.99 for 256-bit seeds that derive from master secrets with only 128 bits of min-entropy. Here the derivation is random too, and $2^{30}$ counts accounts and devices together (Lemma 7(b) of the page on the signer). The model leaves out BLAKE3's 256-bit chaining values, for which we have two estimates from the same script. A generic collision term of $Q^2/2^{257}$ for $Q$ calls takes 126.99 to 126.8. The keyed streams of all the keys start from fewer than $2^{99}$ such values, so a guess at one adds under $2^{-157}$ per query, which moves no figure.

[Hashimoto, Ogata and Sakai](https://eprint.iacr.org/2025/115) study classical bounds of this kind under adaptive corruption. Lean proves both of our bounds for general parameters and without running times, as `forgery_bound_case` and `random_fn_bound` in [the signer's statements](../../lean/signing/stateless-hash-signer/StatelessSigner/Statements.lean), and `random_fn_bound_built` evaluates the second at our parameters. The first is stated for classical attackers, and `forgery_bound_quantum_form` replaces a quantum attacker by a mixture of classical ones. The sketches above give the outline of those proofs, and Section 10 of the page on the signer gives their scope.

A stateless device cannot count its signatures, and beyond $2^{64}$ of them too many FORS leaves are open. At $2^{65}$, $2^{66}$ and $2^{68}$ signatures per key, Theorem E.3's 126.99 bits fall to 119, 108 and 80.

**Under the tower.** An account may require $t\le r$ of its keys to sign. To keep one signature from counting twice, S checks that the first $t$ come from strictly increasing *seats*, which are positions in the account's tree of keys. S also checks that $t\le r$, and that all $r$ signatures verify on one message under keys in that tree. One key in two seats would still count twice, so a device must refuse to enroll an account with equal keys.

S computes BLAKE3, so using Theorem E.3 there is a further assumption, and not an instance of the heuristic. Theorem E.2 needs no such idealization, at the price of its weaker figures. With Theorem E.3, the classical sum for spend authority has 126.4 bits. This says that the device approved spending the note at *some* displayed value, and it does not need the history proof. If we ask that the displayed value be the true one, the sum has 126.3 bits. That assumes that the transparent pool's identifiers never repeat, and a SHA-256 collision term in place of the assumption gives 126.2. Sections 4 and 7 of [the end-to-end analysis](../systems/tower-design-end-to-end.md) give the assumption, N6⁺, and the sums. Under load, the quantum bound is vacuous or nearly so. It has 54.8 to 58.7 bits only at the textbook price, and only if every level is masked, batches are never shown, the caps on checking in Appendix A hold and nothing is charged for decoding (Appendix B of [the theory page](../recursion/short-proof-tower.md)). Those figures take the hiding box of Theorem 2 at the top level, and below it a box that is only sketched.

### The device, faults and builds

As a guard against faults, the device computes each signature in several passes, compares them chunk by chunk, and releases only what agrees. On an emulated Cortex-M4 with no wait states, [our firmware](../../code/shared/hash-tree-device/README.md) signs in [334 million cycles](../../code/signing/stateless-hash-signer/device.out) on average with three passes and 223 million with two, in 4.5 kB of RAM. At an assumed 64 MHz, that is the 5.2 and 3.5 s of the main text. A build that keeps values in floating-point registers takes a tenth less. The firmware is a bare signer, without the checks in Section 7 of [the specification](../systems/tower-specification.md).

The guard is not enough. [On the emulator](../../code/signing/stateless-hash-signer/device_faults.out), one redirected return makes our firmware sign a request that the user declined, and one bit of the message flipped after approval gets a message signed that was never shown. One skipped instruction or one flipped bit of a register can send words of the seed or its subkeys out of the device, the latter even when the user declines. A refusal, or the time that a run takes, also shows whether a fault was *ineffective*, leaving its target unchanged. So a fault that reliably clears a chosen bit of the seed gives the whole seed in 256 runs. [Dobraunig et al.](https://eprint.iacr.org/2018/071) show on AES that noisy ineffective faults also get past redundant computation. A proof of fault resistance would need isolation that the device's flat memory does not give. These tests leave out power analysis.

Repeated passes also miss a fault that strikes all of them alike. Such a fault can change a root that the layer above then signs, so that one of our one-time keys signs twice. An attacker can then graft in a tree of its own, as [Castelnovi, Martinelli and Prest](https://eprint.iacr.org/2018/102) showed. They build on [Groot Bruinderink and Hülsing's](https://eprint.iacr.org/2016/1042) analysis of one-time signatures that sign two messages. For our parameters we [compute](../../code/shared/one-time-key-reuse/two_uses.py) a median cost of $2^{54}$ tries against one key used twice, and under $2^{46}$ for one such key in a hundred. More reuse lowers the cost. These figures take the two digests to be uniform among those with the right sum, although the signer's are also windowed. They leave out the search for a message whose index lies under that key, which [takes](../../code/short-proofs/short-tower-block/figures/bits.py) $2^4$ tries in the top layer, $2^{49}$ in the ninth and $2^{64}$ in the lowest.

The same can happen with no fault, if one seed runs two builds of the firmware that disagree on a counter, or on a root below the public key. They might search for counters in different orders, for example. Both builds' signatures still verify, yet one-time keys in every layer can then sign two digests. So all builds must sign identically, bit for bit, and test vectors can only spot-check that. Suppose that at every one-time key that both builds use, their digests are independent and uniform among those with the right sum. [The script for reuse](../../code/shared/one-time-key-reuse/two_uses.py) then gives a median cost of forgery under $2^{49}$ after one message signed by both builds, under $2^{40}$ after $2^{16}$ messages, and about $2^{35}$ after $2^{64}$, with the search for a message included. All these costs are classical. Grover's search would roughly halve the exponents, so that $2^{54}$ tries become about $2^{27}$ quantum queries.

Whoever proves S sees the key, the policy and the signature, and so can link the account's payments. The prover of V sees none of them. [The recursive design's signer](../signing/recursive-hash-signer.md) is a wider version of this one, with 1,663 hash calls and 29 kB signatures.

### Other signers

S could verify other signatures instead. None of these signatures is posted to the chain, so only the device's reply and the work of proving S change. [ML-DSA-87 inside the proof](../signing/stock-mldsa-proof.md), which we work out for the recursive design, equips the device with a standard signer, whose signatures are 4,627 bytes. This option leans harder on the heuristic, because S would then evaluate Keccak-f, the permutation behind its own oracle, and those calls would need to be kept outside the wallet proofs' slice. With [the preimage-proof signature](../signing/one-call-device-signatures.md), the device signs by proving knowledge of a preimage. The main circuit file holds the hash signer, and our sums and Lean's theorems on the tower cover only that signer.

## Appendix F. Costs

This appendix gives the prototype's costs in full. [A few scripts](../../code/short-proofs/short-tower-block/figures/README.md) compute the figures of this page that need no prover.

### The circuit file

The *main* circuit file uses groups of four actions and the seven formats with live bits; it has no seal.

### Measured costs

We ran the main circuit file on 6,144 distinct payments, and repeated them to fill longer lists. Times are medians of three to five warm runs on one core of a Xeon Platinum 8375C, with real grinding. They come from the runs of [the block proof](../../code/short-proofs/short-tower-block/costs.out) and of [the batch](../../code/shared/wallet-proof/batch/times.out), which [a script](../../code/short-proofs/short-tower-block/table.py) adds up in [one table](../../code/short-proofs/short-tower-block/table.out).

| Payments | 1 | 75 | 512 | 1,536 | 3,072 | 6,144 | 49,152 |
|-|-|-|-|-|-|-|-|
| Block proof, kB | 95.3 | 95.4 | 94.7 | 102 | 108 | 126 | 171 |
| Block proof alone, seconds | 1.1 | 1.0 | 1.0 | 1.7 | 3.0 | 3.7 | 17 |
| Batches and block proof, ms per payment | 2,000 | 31 | 7.7 | 6.2 | 5.8 | 5.4 | 5.1 |
| Memory to make the block proof, GB | 1.2 | 1.2 | 1.2 | 1.8 | 3.1 | 3.3 | 3.8 |
| Check, ms | 4.0 | 4.1 | 4.1 | 4.0 | 3.7 | 4.1 | 6.6 |
| Check in portable code, ms | 6.2 | 6.1 | 6.4 | 6.1 | 6.0 | 7.5 | 17 |

Sizes vary by about 1 kB from proof to proof. The last two columns go beyond the standard size limit of [the specification](../systems/tower-specification.md), which leaves room for [6,026 payments](../../code/systems/tower-specification/tests.out) in a block. From 512 on, each column fills a format, which is the best case. In between, 1,024 payments take 6.4 ms each, 1,025 take 7.4 and 4,096 take 5.7. From the same timed parts, the worst case from 1,000 payments on is [8.3 ms](../../code/short-proofs/short-tower-block/figures/blocks.out), at 1,537. In a large block most of the time goes to the batches, which prove 1,323 hash calls per payment at 3.6 µs each, in 4.9 GB of memory. A full batch takes 0.83 s on eight cores, and the block proof for 6,144 payments [0.45 s on sixteen](../../code/short-proofs/short-tower-block/costs-16.out).

At the rates of the last column, 50,000 payments per second [would need](../../code/short-proofs/short-tower-block/figures/blocks.out) 77 block proofs in each block of 75 s, of 13 MB in all, and about 260 cores if nothing is remade. The payments themselves would take 1.3 GB per block, and their wallet proofs would arrive at 7.3 GB per second. The quantum figures of Appendix A do not cover such a load.

The check hashes the list and the anchors, but not the transactions' bodies. Starting the verifier takes 0.7 s and 0.3 GB.

**In the mempool.** Checking a payment's wallet proofs on arrival takes [4.8 ms](../../code/shared/wallet-proof/batch/times.out) singly, or 0.6 ms if eight payments are checked together. The times above include the second. Before passing a payment on, the prototype runs a further *relay check*, which adds [0.2 to 0.5 ms](../../code/systems/tower-specification/times.out). It tests the rule in Section 3 of [the page on honest provers](../systems/honest-prover-completeness.md), that a wallet proof's last five grinding nonces must be the least ones that work.

Live bits pay off when the block changes. Proving 6,144 payments from their wallet proofs takes 33 s. If a rival block claims 1 to 49% of them, remaking the block proof takes about 4 s, and adding 75 new payments takes 5 s. If the rival claims 60%, two new batches and a block proof take 13 s. But these runs start from tightly packed batches. In [simulated mempools](../../code/short-proofs/short-tower-block/mempool/rival_blocks.out) at 100 payments per second, the median remake takes 1.0 to 2.4 times as long as the block proof alone for 6,144 payments, and the worst up to 15 times. That rate needs blocks beyond the standard size limit. With the limit of 6,026 payments, at 60 and 75 payments per second, the median is 1.5 to 3.6 times and the worst 8.3. Each remake also adds to the load of Appendix A, whose figures allow one proof per block.

**In the wallet.** [V takes 91 ms and S 92](../../code/shared/wallet-proof/times.out), in about [60 MB](../../code/short-proofs/short-tower-block/figures/blocks.out) of memory. With only AVX2 they take 0.25 s each, and with 128-bit vectors 0.46 s. With witness generation, self-checks and a short history proof, of 28 lookups in past epochs on average, a payment takes [0.23 s](../../code/systems/tower-specification/times.out) in all. A cold start adds 0.17 s.

**On chain.** With no memo, our reference payment, which has two inputs, a payee and change, takes 348 bytes beside the block proof. By our count, a merged Tachyon payment adds [755 bytes](../../code/shared/tachyon-sizes/README.md) to its block, or 947 with a third new note, with nothing pruned on either side. So without memos [our whole block is the smaller](../../code/short-proofs/short-tower-block/figures/blocks.py) from about 190 payments in the first case, and from about 130 in the second. [The block proof for recursive back ends](recursive-backend-block-proof.md) gives a replacement for our block proof, of 18 to 24 kB, which takes one more use of the heuristic than our sums include.
