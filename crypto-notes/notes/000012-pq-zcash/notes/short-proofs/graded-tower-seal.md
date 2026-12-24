# The graded tower and the seal: block proofs of fixed depth for the recursive design

Our [recursive design](../systems/recursive-design.md) is a shielded ledger modeled on [Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, but without curves. It checks sums and signatures inside hash-based proofs, which anyone can merge to any depth. That freedom has a price in the analysis. A proof that verifies proofs like itself computes its own challenge hash in a circuit, which takes it outside the random-oracle model ([Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728)), so the design [assumes that witnesses can be extracted](../../07-recursion.md). This page asks what more we can say, especially about quantum attackers, if we give up merging and fix the depth. The result is the design's *bounded-depth variant*.

We give two ways to cover a block's payments with one proof. The *graded tower* stacks four levels of proof, and the *seal* stacks three. Each level draws its challenges from hash inputs of its own, so we can idealize one hash at a time, and turn an attacker on one level into an attacker on the level below. A quantum reduction is expensive, and hands the next level a bigger attacker than it received. The idea is to *grade* the levels to match, giving the lower ones smaller soundness errors. For the same reason we widen the signatures, and make the attacker pay for sending junk.

All this costs 9% more upload than the [short tower](short-tower-block.md), which has the same four levels without the grading. In return we get a quantum bound on *supply integrity*, in a weakened form: the shielded pool can always cover the notes that honest parties hold. The bound has 58 bits for the tower and about 62 for the seal, under assumptions that leave the short tower's bound vacuous. Classically all three have about 127. Here $b$ bits means that a bound on the attacker's success reaches 1 at $2^b$ work, in an ideal model. Each step down is a theorem, but a heuristic connects the steps. The quantum figures also rest on a sketched count of the reduction's time, and they are weak at small budgets: for an attacker who does nothing, the bounds are still $2^{-4}$ and $2^{-10}$.

The seal suits small blocks, with 85 kB for 16 payments against the tower's 95. The tower suits large ones, with 101 kB for 910 payments against the seal's 152.

## Two stacks of proofs

A payment consists of *actions*, each of which spends or creates one note. We divide them into *groups* of four, so an ordinary payment, with two inputs, a payee and change, is one group. The wallet's signing *device* approves the payment, and its *host*, the untrusted computer that drives the device, uploads two *wallet proofs* for each group.

The first, V, is about value. It shows that the amounts add up, and that the spent notes exist as of some *anchor*, a digest of the chain's state. The second, S, is about spend authority, and verifies the device's signatures. Validators [forget old nullifiers](../../05-sets.md), an *epoch* of a few days at a time, so V must also show that its notes were not spent in any closed epoch. It does so by verifying a *history proof*, which is never sent.

A *block prover*, usually a miner, replaces the wallet proofs with a *block proof*. A seal does this in one go, by proving that their verifiers accept. That is mostly a matter of proving Keccak, about 1,400 calls per group, which it does with one sumcheck layer for each Keccak round. The tower takes two stages. It first proves *batches*, each with slots for 1,024 groups, and then a *top*, which verifies the batches. Only the top is sent.

A wallet's privacy rests on its own proofs. The top and the seal are masked as well, to keep each group's anchor from those who see only the chain (Appendix C). They can still prove that a hidden anchor is no later than the group's block, so one proof could later replace those of many old blocks (Appendix B).

Every level is an interactive oracle proof, compiled with Merkle trees and Fiat–Shamir. Its *round error* bounds the probability that any one challenge rescues a prover who has no witness. The error can be lowered by opening more of the committed table, or by *grinding*, which attaches a small proof of work to a challenge.

| Level | What it checks | Challenge hash | Round error | In the short tower |
|-|-|-|-|-|
| top or seal | batches (top) or wallet proofs (seal) | BLAKE2b | $2^{-132}$ | $2^{-132}$ |
| batch, in the tower only | wallet proofs | BLAKE3, on tagged inputs | $2^{-136}$ | $2^{-132}$ |
| wallet proofs V and S | notes, amounts, signatures and the history proof | SHAKE128 | $2^{-136}$ | $2^{-132}$ |
| history proof | absence from closed epochs | BLAKE3, under other tags | $2^{-160}$ | $2^{-140}$ |

All the circuits and verifiers of a stack are fixed in one *circuit file*, which is named by its hash, the *circuit digest*.

## One hash at a time

The batch's verifier calls BLAKE3, and the top's circuit contains that verifier. So the batch's hash cannot be a random oracle while the top is in the picture. But no circuit computes BLAKE2b, and we can begin by taking BLAKE2b alone as ideal.

From the attacker's queries to it, a reduction extracts the batches behind each accepted top. This gives an attacker in a game without tops, who must hand in valid batches. Now that the top's circuit is gone, we idealize the batch's hash and extract wallet proofs. After four such steps, or three under a seal, the attacker hands in witnesses. The ledger's own argument then turns a break of supply integrity into a hash collision, or a preimage of zero.

Each step is a theorem, for classical and quantum attackers (Appendix A), and Lean proves forms of the steps for any circuit file that passes a mechanical check (Appendix D). Before each step, though, we pass from a real hash to an ideal one. That is a random-oracle heuristic, used once per level. At the top it is the familiar one. Lower down it assumes more, because the attacker that we have built contains provers that work on the code of the very hash that we want to idealize.

Appendix A measures how much it assumes. Take classical attacks on supply integrity that succeed half the time, and count their cost in hash calls. Under three stated assumptions, the uses of the heuristic together are then equivalent to the conclusion, within 2 bits. What the theorems add is a check of the parameters: in a world with one ideal hash, no round, tag or layout loses more than we count. Fixed depth also makes extraction terminate, and leaves room for extractors that lose something at each step. And if honest parties made all the chain's block proofs and batches, no heuristic is needed above the wallet proofs, by Proposition 2 of [the theory of the short tower](../recursion/short-proof-tower.md).

## The attacker grows on the way down

### Grading

A quantum attacker can look for a lucky challenge by Grover's search, so our bound for a level with round error $\varepsilon$ reaches 1 at about $1/(2\sqrt{\varepsilon})$ queries. An error of $2^{-132}$ thus bears about $2^{65}$ queries, and a quarter of that error bears twice as many.

It is tempting to give every level that same error, and classically it would do. A classical reduction keeps a table of the attacker's hash calls, which costs little more than the calls themselves. But a quantum reduction must keep its table in superposition, and can spend many times a call's gates on each query. It also runs all the honest parties, whose work is no longer small beside the attacker's. To the level below, the reduction *is* the attacker, and we must allow that all its gates went on queries to the next hash.

Here is how the budget grows in the tower, at the least favorable of the gate prices behind our figures. The attacker starts with the gates for $2^{58.0}$ Keccak calls, and each row counts queries to that level's own hash.

| Level | Queries that it faces | Queries that it bears | At the short tower's error |
|-|-|-|-|
| top | $2^{57.6}$ | $2^{65}$ | $2^{65}$ |
| batch | $2^{63.5}$ | $2^{67}$ | $2^{65}$ |
| wallet proofs | $2^{67.0}$ | $2^{67}$ | $2^{65}$ |
| history proof | $2^{73.8}$ | $2^{79}$ | $2^{69}$ |

At the short tower's errors the two lowest levels would be overrun, while the top has room to spare. This is fortunate, because the top is the only level that stays on chain. It keeps its error and very nearly its size. The wallet proofs pay, by grinding more and opening one or two more columns of their tables.

### A wider signer

The last link in the argument against theft is the signature scheme, which is exposed to $2^{73.7}$ queries in the same setting. The short tower's signer, though, uses 16-byte hash values and tolerates just $2^{62.4}$ (Theorem B in [that signer's page](../signing/stateless-hash-signer.md)), with the result that the quantum bound on theft is vacuous.

So we use a *wide signer*, with 24-byte values. Like the other, it is a stateless variant of SPHINCS+C (Appendix E). With BLAKE3 ideal it bears $2^{74.9}$ quantum queries, and its classical figure rises from 126.9 to 151.9 bits.

### Tickets

An attacker has a second way to swell the reduction. The reduction plays every honest node, so it must check every proof that the attacker sends, and a junk block proof is far cheaper to send than to check. Left alone, this takes about 16 bits off our lowest quantum figures for supply integrity.

To guard against this, a top or seal relayed outside a block carries a *ticket*: a proof of work on its digest, which nodes test before checking the proof. Tickets cost [7.3 kB and 0.17 core-seconds](../../code/recursion/graded-proof-towers/tickets.c) apiece. Now the attacker has to spend hash queries for each check it forces, and a lemma counts them, even if the attacker works on all its tickets simultaneously and in superposition.

Tickets serve the reduction, and would not stop a flood. What they buy is that anyone may gather wallet proofs under a masked proof and pass it on. For the same amount of honest proving, forbidding such relay would gain at most 0.5 bit. But the reduction must still run every honest *attempt* at a top or seal, whether it is made for a block, for relay or as a retry. Our figures assume at most 32 attempts per block, summed over all block provers, and no node can count them.

## What the bounds give

The witnesses that we extract never return to the games above, so the goals have to be stated on public data and on what honest parties hold. This weakens them. Supply integrity here means solvency: the shielded pool covers the unspent notes that are *named*, or opened to the game, as honest parties' notes are. *Theft* means that a named note is spent, at any amount, in a payment that too few of its account's keys approved, where every key but those of uncorrupted accounts on uncorrupted devices counts as approving. This is event (E6) of [the end-to-end argument](../systems/tower-design-end-to-end.md), in which the attacker plays the hosts and names the notes when it hands in its chain. We do not show that each transaction balances, or that an unnamed note is spent only once. Nor do the bounds cover liveness, or agreement among nodes.

| | Classical bits | Quantum bits |
|-|-|-|
| tower, supply integrity | 127.1 | 58 to 63 |
| tower, theft | 127.4 | 57 to 60 |
| seal, supply integrity | 127.3 | 62 to 64 |
| seal, theft | 127.6 | 58 to 60 |
| short tower, supply integrity | 127.1 | vacuous to 54 |
| short tower, theft | 126.4 | vacuous |

The classical column adds up the losses of the levels, counting all parties' hash calls and none of the reductions' time. The quantum column should be compared with 63, which is what $1/(2\sqrt{\varepsilon})$ gives a single proof with round errors of $2^{-128}$. That error and 256-bit digests are [our profile P1](../../conventions.md#security-bounds), which these parameters meet. These figures are what our argument guarantees, and a low one is not an attack.

Each quantum range spans our guesses at the gate cost of a hash call, and two kinds of attacker. The upper end is for an attacker who calls each hash only on that level's tagged inputs, and the lower end for one who may freely call the cipher inside it. All assume 50 years at 6.7 payments per second, those 32 attempts per block, and nodes that keep the relay rules of Appendix B. The short tower is judged here under the same rules, whereas its own page assumes caps on the number of checks. Appendix A lists the other assumptions, and shows where heavier loads make the bounds vacuous.

The quantum bounds are weaker than they look, for two reasons. First, they count the attacker's full budget of gates, including classical work, and measure it in Keccak calls. At [$2^{43.8}$ gates per core-second](../../code/recursion/graded-proof-towers-proofs/product_rate.c), these budgets amount to about 20 to 4,000 core-years, and the bounds make no claim about a quantum attacker who does more classical work than that. Second, the reduction carries out 50 years of honest work and extracts from the complete chain, and the lower levels have to count all of it toward the attack. This explains why the *idle bound*, for an attacker who does nothing, is as large as $2^{-4}$ for the tower and $2^{-10}$ for the seal.

Both columns take the tagged calls of BLAKE2b, BLAKE3 and SHAKE128 as ideal. The batch and the history proof call BLAKE3 under public keys and counters, and [it is our assumption](../systems/hash-modes.md) that such calls act as a random oracle. Supply integrity also needs collision resistance of the ledger's hashes, BLAKE3 and TurboSHAKE128, the twelve-round Keccak sponge of [Bertoni et al.](https://eprint.iacr.org/2023/342) The bound on theft further takes key derivation and the signer's hash as ideal, although S computes that hash.

Finally, the round errors come from our own results on Reed–Solomon codes, chiefly the [polynomial-multiplier test](reed-solomon-polynomial-multipliers.md). Published bounds give the same wallet proofs a weaker guarantee, of 37 to 39 bits per round against our 136 (Appendix F).

## What it costs

The full tables of sizes and times are in Appendix F. The tower and the seal cost a wallet the same.

| Per ordinary payment | Short tower | Graded tower or seal |
|-|-|-|
| upload | 145 kB | 158 kB |
| host's proving time, for recent notes | 0.24 s | [0.29 s](../../code/short-proofs/graded-tower-seal/proofs/wallet.out) |
| signature, which stays off chain | 17 kB | 29 kB |
| device's signing time, in two passes on an emulated Cortex-M4 | [223 million cycles](../../code/signing/stateless-hash-signer/device.out) | [301 million cycles](../../code/signing/recursive-hash-signer/device.out) |

Older notes need a longer history proof, which has one entry for each note and closed epoch. Two ten-year-old notes take about 2,000 entries and [add 0.4 s](../../code/short-proofs/graded-tower-seal/proofs/wallet.out) on small epoch trees, or [0.6 s](../../code/sets/pruned-epoch-nonspend/child/times.out) at full depth. Four notes of about 40 years take 16,380 entries, which fills the proof, and [another prover of ours](../../code/systems/recursive-design-specification/history_times.out) makes that in 3.5 s.

For the block prover, the seal starts cheaper and grows faster. Apart from checking the wallet proofs as they arrive, it takes 1.1 core-seconds for 16 payments, against the tower's 2.2. The two are close at 128 payments, with 2.3 and 2.6. At 910 the seal takes 14, and the tower 6.7.

![Two plots against the number of payments in a block. The seal is smaller than the tower up to 32 payments and larger from there on. Its proving delay is the shorter up to 128 payments and the longer at 910 and 4,096.](figures/graded-tower-seal-2.svg)

The left plot shows the bytes that a block spends on proving its payments. The right plot shows the delay when proving runs on eight cores, not counting the checks of wallet proofs as they arrive. [A script](../../code/short-proofs/graded-tower-seal/figure.py) draws both from the runs of Appendix F.

Fixed depth is cheaper to prove than free merging. The recursive design's 81 kB variant takes more time, both on the host and in the block prover (Appendix F of [its specification](../systems/recursive-design-specification.md)). On the other hand, its upload is about half the size, and its block proofs are 60 kB. Its merge proofs also commit to the intermediate values of their BLAKE3 calls, though their circuits still compute the hash that draws their challenges. The tower and the seal leave hash wires uncommitted, and rely more heavily on the heuristic as a result (Appendix A). What Lean proves in each case is compared in Appendix G.

Compared with Tachyon, whose proof of a merged block takes [17.7 kB](../../code/shared/tachyon-sizes/), both block proofs begin at nearly five times the size, or more. They also forgo [aggregation by anyone](../../goals.md#r26), as no top or seal can be merged with another. Each payment's anchor is visible to mempools. Since S cannot be made until the device has signed, [signing and proving in either order](../../goals.md#r6) is lost too.

## Seal or tower?

The seal has the cleaner argument. It uses the heuristic once less, and the use that it drops is a delicate one, since the wallet proofs' circuits compute BLAKE3 too. Its lowest quantum figure for supply integrity is four bits higher, and survives more attempts per block. Its prover needs a tenth of the tower's memory at 16 payments, about as much at 910, and over three times as much at 4,096.

The tower scales better. It is the smaller from 33 payments on, and at 910 the seal takes 1.5 times its bytes and twice its work. The recursive design's specification also caps a seal at 1,024 payments, so a larger block needs two, which take 304 kB when full. And our proof that the seal's masks hide anything needs BLAKE2b to be ideal (Appendix C).

A rival block appears to give the tower another edge, because the seal then has to be rebuilt in its entirety, whereas the tower could hold on to its batches and redo only the top. The batches seldom survive. In [mempool simulations](../../code/short-proofs/short-tower-block/mempool/) for the short tower, 98 to 100% of rival blocks also forced new batches when the prover refreshed its candidate block every 5 s. At refreshes every 15 to 30 s, 89 to 100% did if rivals missed 2% of the payments, and 40 to 99% if they missed none. The explanation is in Appendix B.

The specification takes the seal as its default, and the tower above 12 payments per second. Such loads lower the tower's quantum figures. At 80 per second and 32 attempts per block, the lower end for supply integrity is at most 56.7 bits, with an idle bound near $1/2$ (Appendix A). The seal and the tower need different V proofs, and no bound here covers a switch from one to the other.

## Appendix A. The steps and their bounds

This appendix states the step theorem and the price of tickets, and works out what they give at our parameters. It ends with two propositions on the limits of the method.

The step is proved for the top's hash in [the theory of the short tower](../recursion/short-proof-tower.md), and for the three lower levels in [the theory of graded towers](../recursion/graded-proof-towers.md) and [its supplement](../recursion/graded-proof-towers-proofs.md). It takes the round errors as given. Those come from the analyses of [the tower's inner protocols](tower-inner-protocols.md) and of [folded openings](folded-tower-openings.md), which treat the short tower's sizes, and from that of [the seal](../recursion/masked-wallet-aggregation.md). The page on [the recursive design's inner proofs](recursive-inner-proofs.md) treats the history proof and the seal's wallet proofs, each with its own hash calls ideal.

The step also requires correct circuits, in the sense that a table extracted from one level must decode to passing proofs of the level below. We rely on the mechanical check of Appendix D for this. Only the seal's level has a pen-and-paper proof, and that proof yields *long forms*. A long form lists every hash input and hint in a wallet proof's check. Lemma S2 of [the seal's supplement](../recursion/masked-wallet-aggregation-layouts.md) establishes a bijection between passing long forms and the bytes that nodes accept with their test for least nonces switched off. The lemma's hypothesis is a finite test of the programs, stated in Section S5 of that supplement, and [a trusted checker](../../code/recursion/masked-wallet-aggregation-layouts/lemma-check/) accepts the seal's two programs. For the short tower, the missing pieces are listed in Section 8 of [the tower design's end-to-end argument](../systems/tower-design-end-to-end.md).

### The model

Each of our hashes is built on a cipher or permutation, which an attacker may call directly, forward or backward. A level's proof system calls it only on inputs that carry certain tags. Such a set of forward inputs is a *slice*, and it has *density* at most $\nu$ if it takes at most that fraction of the inputs under each key.

The ideal world answers on the slice by a random function, and inverts those answers by look-up. Everywhere else it answers by a fixed *background*, such as the real code. This is how one use of BLAKE3 can be ideal while the others stay real. A run makes $q$ quantum *queries* and $c$ classical *calls*, counting all parties. Put $p=2^{-256}$ and $r=q+\sqrt{(q+1)c}$.

A level's *children* are the proofs or witnesses that it checks. Its proofs come in one or more *shapes*, such as V and S. A shape is given by its circuit and verifier, and has a digest of its own, from which its transcripts start. A shape is *admissible* if every round errs at most $\varepsilon$, in the sense of round-by-round knowledge soundness, if extracted tables decode to children that pass a fixed check, and if none of this reads the oracle.

A classical *game* holds all honest parties. A step replaces a level's proofs by an ideal functionality, the *box*, in which a string passes only if the attacker hands in passing children. In the *deferred* box the attacker declares the verdicts, and owes children at the end, for the statements that the game *picks*.

### The step theorem

The following is Theorem 1 of [the theory of the short tower](../recursion/short-proof-tower.md) for top and seal, and Theorem 1 of [the theory of graded towers](../recursion/graded-proof-towers.md) for the other levels, with their terms simplified.

**Theorem (step).** Fix a level's shapes independently of the oracle, and let them be admissible and have distinct digests. Let the circuits force the tagged hash inputs, let $\nu\le 2^{-208}$ and $2^{-160}\le\varepsilon\le 2^{-132}$, and let only one shape of history proof be in use. Take a game that accepts $n$ statements, with $q\le 2^{76}$, $c\le 2^{70}$ and $n\le 2^{40}$. Each attacker $\mathcal{A}$ in the ideal world yields a straight-line attacker $\mathcal{B}$ against the box such that, for every event of the game's view, their probabilities of causing it satisfy

```math
\sqrt{P_{\mathcal{A}}}\le\frac{5}{4}\delta_0+2\delta_2+\sqrt{P_{\mathcal{B}}+\Phi^2+\beta},
```

and the same with $`P_{\mathcal{A}}`$ and $`P_{\mathcal{B}}`$ swapped. Here $\beta$ is negligible, $\delta_0\le 6r\sqrt{\nu}$, $\delta_2\le 4r\sqrt{nmp}$, and

```math
\Phi\le\delta_0+4.3r\sqrt{k(q+c)p}+1.001(2q+\sqrt{c})\sqrt{\varepsilon}.
```

The pair $(k,m)$ is $(1,1)$ for the top, the seal and the history proof, $(2,1)$ for both wallet proofs together, and $(2,2^{21.5})$ for the batch. Against the deferred box, the bound on $`P_{\mathcal{A}}`$ holds without $\delta_2$.

For $q=0$ and any $c$ there is a sharper form, which does not pass through the square roots:

```math
|P_{\mathcal{A}}-P_{\mathcal{B}}|\le c(\varepsilon'+\nu+\tau p)+c^2p/2+\beta.
```

Here $\varepsilon'\le(1+2^{-20})\varepsilon$, and $\tau$ is the number of list lengths in use for the batch and 0 for the other levels.

The last term of $\Phi$ is the search for a lucky challenge, and the middle one is the search for a collision. The term $\delta_0$ pays for backward calls, and $\delta_2$ for the disturbance caused by extracting while the attacker is still running. Our figures use the exact terms, which hold beyond these limits on $q$ and $c$. By them, one level alone has 128.4 classical bits. Beside $2^{80}$ classical calls, round errors of $2^{-132}$, $2^{-136}$, $2^{-140}$ and $2^{-160}$ give 64.9, 66.9, 68.9 and 78.9 quantum bits ([mode_bits.py](../../code/recursion/graded-proof-towers/mode_bits.py)).

The proof uses [Zhandry](https://eprint.iacr.org/2018/276)'s compressed oracle, which keeps a *record* of the attacker's queries in superposition. A *reader* extracts a proof by following digests down the record, from a Merkle root to its leaves. A new entry changes the reader's walk only from the first look-up that it matches. So we cut out the small part of the state in which a new answer hits a digest that the record already holds or names, which we call *pinching*. In what remains, the walks commute with later queries, and the reduction can measure them unnoticed. Nothing here needs the tags to rank the calls, so the argument covers the lightly tagged lower levels too.

Classically, each older entry bars one digest to a new one, which gives $c^2p/2$. Challenges that are squeezed out by further calls become a fixed table, by a Chernoff bound, which gives $\beta$. Calls that make up one challenge together are separated by two uses of a look-up lemma, which gives the $5/4$.

The theorem fixes the shapes in advance. Theorem 2 of the theory of graded towers extends it to shapes chosen later, if their digests are computed by a chain of calls on the slice. Our wallet proofs compute theirs by a chain of calls of four further kinds, which would have to join the slice, and our batch and history proof have no such chain. The layouts that the extension needs, with $k=4$ for the wallet proofs and $k=2$ for the batch and the history proof, are sketched in Section 2 of [its supplement](../recursion/graded-proof-towers-proofs.md). Theorem 3 of the theory page sketches how wallet proofs can be hidden and extracted in the same game, and appears here as Theorem C.5.

### The heuristic

Take one of our own circuit files, a level, and the game that we have reached at that level. The heuristic says that whoever exhibits an attack on this game under the real hash can exhibit one that wins as often, with as many gates, when the level's slice is ideal. A query is then priced at $g$ gates, which must be at most the least amortized cost of a real call. Section 5 of [the theory of the short tower](../recursion/short-proof-tower.md) states it in full, for that tower's circuits. We call each use a *hand-off*. It is not a falsifiable assumption, and it does not say that any real prover knows a witness.

The choice of circuits matters. Our proofs, the wallet proofs included, leave intermediate wires uncommitted. That is the class of protocols in which [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) prove false statements, with a circuit that computes its own challenge. Such a circuit may contain the verifier's hash, or interpret a program that does. Committing to the wires is dear. For the Keccak rounds of the history proof it would take 11 times the committed bits and, by [an estimate from the prover's phases](../../code/short-proofs/graded-tower-seal/committed_rounds.py), 4 to 8 times the time.

For this reason we grant the heuristic only case by case, to fixed circuits with two properties, which are hypotheses on the circuit file. They interpret no program. For ours this rests on their design, and lies outside the mechanical check of Appendix D. Nor does any of them, whatever the witness, or any level's interactive verifier evaluate a cipher on the slice of its own level, from which its challenges are derived, or test such an evaluation that the prover supplies. We have no proof that the two suffice. The batch's circuit computes only Keccak, and the wallet proofs' circuits compute only BLAKE3. The circuit of the history proof computes BLAKE3, which is the hash its own challenges come from. Yet the call it makes for each entry has counter 0 and length 32, or zeros throughout, while the slice puts a tag in the counter and uses the length 64 (Section 6 of [the page on inner proofs](recursive-inner-proofs.md)). The constraints fix these fields, so the call never touches the slice (Section 2 of [the theory of graded towers](../recursion/graded-proof-towers.md)), and [a symbolic check](../../code/sets/pruned-epoch-nonspend/child/slice_check.py) outside Lean agrees.

Only the first hand-off comes with a recipe. No circuit computes BLAKE2b, so an attacker that uses its slice as a black box can be run on a random function. That it then wins as often is still assumed, as in any use of the random-oracle heuristic. The most delicate hand-offs are those where a remaining circuit still computes the hash that is being idealized, on other inputs. The seal has one of these, at the history proof, and the tower has a second, at the batch. The history proof's circuit also computes 12 of the 24 Keccak rounds behind the wallet proofs' challenges. In a recursive proof, by comparison, every step lies beside its own hash's code.

[Chiesa, Guan, Samocha and Yogev](https://eprint.iacr.org/2023/1646) take another route, in their Section 2.3. They state a single classical conjecture for hash-based recursion, by way of an ideal scheme that is not succinct. The recursive design defers part of each verification to a fold of claims, and so [lies outside their setting](../recursion/proof-cycle-twins.md).

### The price of tickets

A relayed block proof's ticket has two parts, and we give each a *price*, in quantum queries. A *pair* ticket is two hash calls on one value whose outputs agree on 37 bits, and its price is $2^{11.3}$. A *tree* ticket is a Merkle tree over $2^{18}$ hash chains, of which a ground challenge opens 16. It takes $2^{22.3}$ calls to make, and its price is $2^{20.4}$ ([ticket_prices.py](../../code/recursion/graded-proof-towers/ticket_prices.py)). The pair takes only two calls to test, and pays for the test of the tree. The tree in turn pays for the check of the proof.

The next two results keep their numbers from [the theory of graded towers](../recursion/graded-proof-towers.md). The first says that tickets come with almost no bulk discount.

**Lemma 9 (price).** Let the top's hash be ideal. For each type $b$ of ticket, of price $\pi_b$, let $J_b$ count the values on which such a ticket passes and which no honest party had made. Let $Q'$ count the queries and calls outside honest proving. In the pinched run, except with probability $2^{-128}$,

```math
\sum_b\pi_bJ_b\le 1.062Q'+377\pi_{\mathrm{max}}.
```

The proof weighs the record by its progress toward tickets. One query raises the weight by a bounded factor, in operator norm, and each passing ticket shows that the weight has gained a fixed factor.

**Theorem 6 (time with tickets; sketch).** Let each bit that the attacker sends cost it a gate, and let nodes keep the four rules of Appendix B. Let mining be free. Let the game halt, and the attacker lose, once honest work passes a stated load, or once more than $n_W$ headers have spared their proofs the ticket under the third rule. Let the attacker win if two inputs share one of the digests that the second and third rules test, which is a collision of BLAKE3. Take an attacker $\mathcal{A}$ of $t$ gates, and defer extraction to the end. Then the step theorem's bound on $`P_{\mathcal{A}}`$ against the deferred box holds for the top or seal at $t/g$ queries, with $\Phi+2^{-64}$ in place of $\Phi$ and with the error of the record's table added, for a $\mathcal{B}$ of at most $\kappa t+t_0$ gates. The factor $\kappa$ is set by the prices of queries, of tickets and of the record, and by the work that nodes do behind each test. The term $t_0$ pays for the load, the checks under $n_W$ headers, the last term of Lemma 9 and the decoding of one chain. $\mathcal{B}$ plays a game that also halts once more tickets have passed than Lemma 9 allows, or more than $t$ bits of messages have come in, and the lower levels play that game, each against its whole budget.

That page's Section 7 derives $\kappa$, $t_0$ and the call count, and outlines the proof. The $2^{-64}$ is the square root of Lemma 9's exceptional probability. Headers appear in the theorem because a proof carried in a block needs no ticket when the header's work passes a threshold. We assign that work no price, which makes $n_W$ an assumption. The stated load is assumed as well, because no node can count how often other parties attempt a block proof or prove a payment again.

### The price of the record

The record accounts for most of $\kappa$, and for that reason we tally the gates $s$ that $\mathcal{B}$ uses for one query to it. We work with the machine of Section 6 of [the theory of the short tower](../recursion/short-proof-tower.md). One-wire and two-wire gates, Toffoli and Fredkin gates, and measurements have unit cost. A swap with quantum RAM is charged one gate per bit of the address and per bit of the word, and memory that sits idle is not charged.

Cells here have $\lambda$-bit inputs and $\lambda'$-bit values. Given $Q$ queries and calls, with $`2^{\mu-1}<Q\le 2^{\mu}`$, the record is kept as a hash table of $2^u$ buckets, where $u=\mu+\theta$. A bucket is divided into $B$ slots of $W=\lambda+\lambda'+K+2$ bits, ordered by a $K$-bit key so that the contents leave no trace of the order of insertion. If a query runs into a full bucket or a repeated key with probability at most $\rho$, then by Lemma 5 of the short tower the table never gets further than $3Q\sqrt{\rho}+2^{-Q/16}$ from the record, and an index adds as much again. A query breaks down into five parts.

| Part | Gates | Source of the count |
|-|-|-|
| find the bucket and the key, and undo this | $2j+3j'$ for each $j'$-bit word added from a $j$-bit address, twice over | Section 3 of [the page on recording](../recursion/short-proof-tower-recording.md), with addresses of up to $\mu+18$ bits |
| take the entry out, and put it back | $2B(W+2u+64)+104K+20u+700$ if $B\le 15$, and otherwise $B(4W+16K+20)+2u+16K$ | Section 3 of [the supplement on graded towers](../recursion/graded-proof-towers-proofs.md), and Lemma 5 of the short tower |
| act on the cell | $2\lambda+17\lambda'+64$ | below |
| a share of the last reading | $2^{\theta+2}+3W+2^{12}$ | two gates per bucket, $3W$ per entry, and $2^{12}$ to file the entry by its digest in an ordinary hash table, for the reader |
| an index by output, for backward queries to BLAKE3's cipher or Keccak-f | two accesses, each with its own first two parts | Sections 1 and 3 of the supplement |

*Acting on the cell.* A removed entry is made up of a flag, an input, a value and a bit marking it as called. It costs $2\lambda$ gates to clear the input under the flag and to restore it afterward. After that, the compressed oracle applies $SOS$: $O$ adds the value to the answer with $\lambda'$ gates, and $S$ exchanges the empty cell $(0,0)$ with the flag 1 on the uniform value. Putting one two-wire gate on the flag and each bit of the value sends both states to the all-ones value: each such gate negates its bit if the flag is 0, and applies a Hadamard gate followed by a negation if the flag is 1. $S$ is then built from $\lambda'$ of these gates, a flip of the flag if the bits are all 1, and the $\lambda'$ inverse gates. The test for all ones is a Toffoli chain followed by its inverse, costing $2\lambda'$. Adding up, a forward query costs $9\lambda'$, plus a few gates to skip $S$ on called cells. Calls are cheaper.

For BLAKE3 and Keccak-f, the gates we count for the index cover both the test for the slice and the choice among the answers. With BLAKE2b there is one point of the slice under each key, so no index is needed for a backward query. The backward query only negates the bits on which $S$ would act, and adds the queried value to the value in the cell before the first test and again after the second, for $2\lambda'$. With the flag added as an extra control, the two tests then set and clear a bit indicating whether the cell is full and the values agree. If the point of the slice has $z$ zero bits, testing a forward input against it costs $2\lambda'+2z$, and adding it to the answer costs $\lambda'-z$. A controlled swap with a uniform register, followed by the swap back, discards the background's answer at a cost of $2\lambda'$. With a shared circuit for both directions, these come on top of the $9\lambda'$ above, for a total of $16\lambda'+z\le 17\lambda'$.

[A script](../../code/short-proofs/graded-tower-seal/record_cost.py) evaluates the five parts at the sizes where the bounds below reach 1, using the parameters that make $s$ smallest with $2^{\mu+30}$ qubits available ($2^{\mu+24}$ for the history proof). The table that follows lists the lowest and highest $\log_2s$ across the cases of 8 and of 32 attempts per block.

| Level | $\lambda$ | $\lambda'$, hash; cipher | Calling the hash | Calling the cipher |
|-|-|-|-|-|
| top or seal | 1,024 | 512; 1,024 | 16.97–17.04 | 17.10–17.26 |
| batch | 774 | 512; 512 | 16.84–16.90 | 17.95–18.03 |
| wallet proofs | 1,336 | 1,344; 1,600 | 17.55–17.62 | 18.65–18.74 |
| history proof | 820 | 512; 512 | 17.26–17.30 | 19.04–19.21 |

As an illustration, the low end of the cipher range for the batch is attained with $\mu=65$, $\rho=2^{-144}$, $B=11$ and $K=136$. In that case, 37,792 gates go to hashing, 52,444 to slots and keys, 26,876 to the cell and the reading, and 135,722 to the index. The tables never go above $2^{103}$ qubits. At both ends of any range that uses the first formula in the second row, the script also runs its circuit on random buckets, and finds 1 to 3% fewer gates.

### The quantum bounds

An attacker with $t$ gates can make $q=t/g$ queries. The step theorem gives that level's loss, a count like that of Theorem 6 gives the gates of $\mathcal{B}$, and these become the next level's $t$. The last attacker must find a collision, and we assume the generic quantum bound for that. Section 8 of [the theory of graded towers](../recursion/graded-proof-towers.md) writes out this recursion. The tables below solve it for $t$ ([graded_bits.py](../../code/recursion/graded-proof-towers/graded_bits.py) and [graded_variants.py](../../code/recursion/graded-proof-towers/graded_variants.py), with further cases in [bounds.py](../../code/short-proofs/graded-tower-seal/bounds.py)). Figures in bits are rounded down.

**Prices.** By the count above, one query to the record costs $\mathcal{B}$ between $2^{16.8}$ and $2^{19.3}$ gates, given $2^{104}$ qubits of RAM for the tables of all levels together. How much that swells the budget depends on $g$, which we do not know. Let $g_0$ be the gate count of a textbook circuit for the call. A heuristic guess is that $g$ is $g_0/2$ or $g_0/4$.

We say that an attacker *calls only the hash* if all its queries are forward queries on the slice, and the upper ends of our ranges are for this restricted class. For an attacker who *calls the cipher*, anywhere and in either direction, $\mathcal{B}$ must also compute the background, at $e\ge g$ gates per query. We try two values. The first is $e=g$, the assumption of priced two-way calls in Section 6 of [the theory of the short tower](../recursion/short-proof-tower.md). The second uses *counted* circuits, for which $e$ is 2.5 to 4.2 times $g_0$. The *low end* of a figure is its least value over these cases.

**Loads.** We take 50 years of blocks, honest clocks, free mining up to $n_W=2^{31}$ headers, and at most $2^{94.4}$ gates of honest work. The costs of proving, checking and decoding are the loads in Section 6 of [the supplement](../recursion/graded-proof-towers-proofs.md). An honest block of 500 payments has one batch, but a malicious one may be packed with tops, so for the tower's supply integrity we charge for decoding 96 batches per block. The first table has 8 honest attempts per block, each on 500 payments, and its idle bounds are for $e=g$.

| | Price $g$ | Hash only | Cipher, $e=g$ | Cipher, counted | Idle bound |
|-|-|-|-|-|-|
| tower, supply integrity | $g_0/2$ | 63.4 | 61.9 | 60.2 | $2^{-10}$ |
| | $g_0/4$ | 61.8 | 60.2 | 58.1 | $2^{-7}$ |
| tower, theft | $g_0/2$ | 60.7 | 60.4 | 59.8 | $2^{-11}$ |
| | $g_0/4$ | 60.5 | 59.8 | 58.0 | $2^{-8}$ |
| seal, supply integrity | $g_0/2$ | 64.4 | 64.2 | 63.7 | $2^{-14}$ |
| | $g_0/4$ | 64.1 | 63.8 | 62.9 | $2^{-11}$ |
| seal, theft | $g_0/2$ | 60.7 | 60.6 | 60.6 | $2^{-14}$ |
| | $g_0/4$ | 60.7 | 60.6 | 60.5 | $2^{-11}$ |

The tower's low end is set by the round error of its wallet proofs. Theft stops at 60.7 for another reason. There the limit is the signer, facing a budget that is swollen by the checks of malicious wallet proofs, which carry no ticket.

Wallet proofs could be given one. Making a 27-bit pair ticket costs $2^{13.9}$ calls, or 0.5 ms, and the ticket occupies 40 bytes per wallet proof, for the digest and two nonces. Nodes would test the digest against the proof, and then the pair, before anything else, and none would make the ticket again. Below the cap of $3\cdot 2^{14}$, around nine pairs of nonces pass, which gives a relay some 3 bits to mark the proof with. The ticket's chief effect is on the seal's theft figures, which rise from 58–60 bits to 62–64 in the next table.

This table is the source of the ranges in the main text. It has 32 attempts per block, and it also lets Keccak, our unit, cost up to $0.9g_0$ while the BLAKEs stay cheap. The ranges are for $e=g$. The last two columns charge the check of a payment to two tickets, one on each wallet proof.

| | Range | Low end | Range, with tickets on wallet proofs | Low end |
|-|-|-|-|-|
| tower, supply integrity | 60.0–63.4 | 58.0 | 60.0–63.4 | 57.9 |
| tower, theft | 58.6–60.7 | 57.7 | 60.0–63.4 | 57.9 |
| seal, supply integrity | 62.3–64.4 | 62.0 | 63.3–65.1 | 62.8 |
| seal, theft | 58.7–60.7 | 58.7 | 62.7–64.9 | 62.2 |

The third table varies the load and the rules, for supply integrity against an attacker who calls the cipher at $g_0/4$. Blocks of 6,000 payments are 80 per second.

| Attempts per block, and any change | Tower, $e=g$ | Tower, counted | Seal, $e=g$ | Seal, counted |
|-|-|-|-|-|
| 8 on 500 payments | 60.2 | 58.1 | 63.8 | 62.9 |
| 32 on 500 | 60.1 | 58.0 | 63.8 | 62.9 |
| 128 on 500 | 59.5 | 57.1 | 63.7 | 62.8 |
| 256 on 500 | 58.3 | vacuous | 63.7 | 62.7 |
| 1,024 on 500 | vacuous | vacuous | 62.9 | 61.7 |
| 2,048 on 500 | vacuous | vacuous | vacuous | vacuous |
| 8 on 6,000 | 60.0 | 57.9 | 63.8 | 62.8 |
| 32 on 6,000 | 59.2 | 56.7 | 63.6 | 62.6 |
| 64 on 6,000 | vacuous | vacuous | 63.2 | 62.1 |
| 32 on 500, with $n_W=2^{35}$ | 59.6 | 57.1 | 63.8 | 62.9 |
| 32 on 500, with $n_W=2^{37}$ | vacuous | vacuous | 63.7 | 62.8 |
| 32 on 500, all loads of gates doubled | 59.6 | 57.6 | 63.1 | 62.5 |
| 32 on 500, all loads of gates times 8 | 56.5 | vacuous | 61.2 | 61.0 |
| 8 on 500, wallet proofs at $2^{-138}$ | 61.2 | 59.2 | 64.0 | 63.5 |
| 8 on 500, wallet proofs at $2^{-140}$ | 62.0 | 60.1 | 64.1 | 63.8 |
| 8 on 500, tickets mined with the block | 60.2 | 58.2 | 63.8 | 62.9 |
| 8 on 500, block proofs never relayed | 60.7 | 58.3 | 63.9 | 63.0 |
| 8 on 500, relayed with padding but no ticket | 45.6 | 45.0 | 49.9 | 49.9 |
| 8 on 500, relayed with neither | 42.7 | 42.1 | 47.0 | 47.0 |

The bounds decline gently with the load and then collapse, once the work that we charge even to an idle attacker exhausts some level. This matters because an attacker can fill honest attempts with payments. At 32 attempts on 500, the tower's low end is also vacuous at the price $g_0/16$, or at 4,096 batches per block in place of 96. The seal's is vacuous at $n_W=2^{42}$, and both are vacuous at $2^{98.4}$ gates of honest work, 16 times our cap. Mining the tickets with the block removes the assumption on headers, at 3.1 GB per year for each proof in a block. The padding in the last two rows is the least length that Appendix B sets for a relayed proof.

All rows take the limits on a block from $2^{21}$ bytes of bodies, which hold about 6,000 payments only without memos. With the default memo, 6,000 payments need 6.5 times the room, and an attacker can fill it too. Take the loads for that room, with 625 batches and still the 27 proofs per block that the third node rule allows. The tower's counted figures at 8 and 32 attempts on 6,000 then fall from 57.9 and 56.7 to 57.7 and 56.1, and the idle bound behind the second rises from $2^{-1.1}$ to $2^{-0.7}$. The seal's counted figures fall by 0.1 ([bounds.py](../../code/short-proofs/graded-tower-seal/bounds.py)).

Grading only the batch and the wallet proofs would not be enough. With the history proof left at $2^{-140}$, the tower's figures for supply integrity run from vacuous to 54, just as the short tower's do. With the short tower's signer, the bound on theft is vacuous.

The tower would gain from still smaller errors, as the third table shows, but the seal has little left to gain, because collisions of 256-bit digests take over. At 32 attempts, with counted circuits and every hash at $g_0/4$, negligible round errors would raise its 62.9 for supply integrity only to 64.4, or to 67.8 with tickets on wallet proofs. With Keccak at $0.9g_0$, they would raise its low end of 62.0 to 62.6, or to 66.6.

**The idle bound.** At 32 attempts and $g_0/4$, the idle bound on supply integrity is $2^{-5}$ for the tower, or $2^{-4}$ with counted circuits, and $2^{-10}$ for the seal. Fewer attempts help, but no number of them brings it to $2^{-20}$. At that price, the $2^{94.4}$ gates that we allow for honest work, counted as a collision search, alone contribute $2^{-12}$.

**What the loads ask of the code.** The reduction runs the honest provers, verifiers and decoders, so their worst cases enter the bound.

- A prover must halt on reaching four times its mean number of hash calls. We charge [the counts derived from the protocols' sizes](../../code/recursion/graded-proof-towers-proofs/load_counts.py), raised by 0.3 bit, under Assumption (program sizes) of the supplement. Of our provers, only the seal's keeps [a budget of nonces](../../code/shared/masked-seal/format.c) for a whole attempt. The others at most cap each search for a nonce, as those of [the wallet proofs](../../code/shared/wallet-proof/transcript.h) and the top do.
- Extraction calls for a fast decoder, which spots a table's wrong columns by taking a randomly weighted mix of its rows. The weights have to be fresh: an attacker who knows them can change a column so that the change cancels out in the mix. Lemma (decoder) of [the supplement](../recursion/graded-proof-towers-proofs.md) proves the decoder correct, and Lemma S1 of [the seal's supplement](../recursion/masked-wallet-aggregation-layouts.md) does so for the seal's levels. The decoder's gates are counted the same way.
- Nodes run a wallet proof's verifier in two passes. The reduction may run it in one, by Lemma (one pass) of the supplement, which holds under Assumption (single programs) from the same page. For each bit of a malicious wallet proof, the charge is $2^{12.8}$ gates.
- Payments may be proved more than once, and only the total rate enters. Without tickets on wallet proofs, the low ends in whole bits stand up to $2^{11}$ payments proved per second.

The tables leave SHA-256 uncharged. It is used by the transparent pool, which holds Zcash's public coins, and claims about repeats and issuance are built on it. Pricing it like BLAKE3, combined with $2^{11}$ proofs per second, puts the seal's supply integrity at 61.9, our lowest figure for it.

### The classical sums

Classically we charge every level for the calls of all parties, and add the losses $c\varepsilon+c^2p/2$ to the generic collision terms of the ledger's hashes, as in Section 5 of [the theory of the short tower](../recursion/short-proof-tower.md). The argument against theft reads no history proof. The sums reach 1 at the following bits ([bounds.py](../../code/short-proofs/graded-tower-seal/bounds.py)).

| | Wallet proofs alone | Seal | Tower |
|-|-|-|-|
| supply integrity | 127.4 | 127.3 | 127.1 |
| the same, with a collision term for SHA-256 | 127.3 | 127.1 | 127.0 |
| theft | 127.9 | 127.6 | 127.4 |
| supply integrity, if each hand-off doubles the calls | 125.6 | 124.6 | 123.6 |

The figures for supply integrity assume that each tag constant serves only one shape of history proof, which no mechanical check tests. A second shape would bring the tower's 127.1 to 127.0.

The reductions' time can also be charged in full at every level, as for the quantum case, using the sketch in Theorem 5 of [the theory of graded towers](../recursion/graded-proof-towers.md). That argument requires $2^{159}$ bits of memory, a cap on honest work and extraction at the end. Counted in the attacker's BLAKE3 calls, which are priced at $g_0/4$ to $g_0/2$, the tower's supply integrity then stands at 126.3 to 126.9 bits. Computing the background with the in-place circuits from Section 7 of [the supplement](../recursion/graded-proof-towers-proofs.md) lowers this to 119.9 to 123.8 ([mode_bits.py](../../code/recursion/graded-proof-towers/mode_bits.py)). The short tower's round errors lead to the same figures once rounded. Dropping the cap makes the honest nodes spend $2^{12.8}$ gates per bit of a junk wallet proof, and the history proof and the collision search must count these gates as the attacker's. This brings supply integrity down to 114.6 to 114.8 bits, or to 113.3 to 114.3 with the in-place circuits ([bounds.py](../../code/short-proofs/graded-tower-seal/bounds.py)).

### How much the hand-offs assume

The hand-offs and the steps together give a bound on supply integrity. For classical attackers the converse nearly holds as well, and for a cheap reason. A birthday search for a note commitment that opens to two values wins every one of our games, real or ideal, in about $2^{128}$ calls. If our bound is true, no real attack is much cheaper than that. So every real attack is matched by an ideal one of slightly greater cost, which is all that a hand-off asks.

To make this precise, number the $d$ levels from the top, with $d=3$ for the seal and $d=4$ for the tower. Take the games in Section 3 of [the end-to-end argument](../systems/tower-design-end-to-end.md), leaving out the batch for the seal. There $`\mathcal{G}_0`$ is the real game for supply integrity, and $`\mathcal{G}_i`$ has deferred boxes at levels $1,\ldots,i$. The event is that supply integrity fails and all the children owed pass.

Fix any set $\mathcal{M}$ of classical machines, which stands for those that can be exhibited. A machine has *cost* $c$ if all parties together call each hash at most $c$ times, on or off its slice. Time is not charged. Each evaluation of a real hash's code counts as a call, and $\mathcal{M}$ holds only machines whose evaluations can be so counted. Chains have a capped length, and $c_0$ bounds the calls that prove or check one chain at all levels.

Let $a_i(c)$ be the supremum of the event's probability in $`\mathcal{G}_i`$, on real hashes, over machines in $\mathcal{M}$ of cost $c$. Let $a_i^{\circ}(c)$ be the same with the slice of level $i+1$ ideal. If level $i$ has round error $\varepsilon_i$ and slice density $\nu_i$, put

```math
\lambda_i(c)=c(\varepsilon_i+\nu_i+p)+c^2p/2,\qquad S(c)=\sum_{i\le d}\lambda_i(c)+c^2p+2cp.
```

These are the loss of one level and the total. Also put $`b(c)=1-\exp(-0.999\,c^2p/2)`$, a lower bound on the success of a birthday search on 256 bits.

Counted in calls, *hand-off* $i$ says that $`a_{i-1}(c)\le a_{i-1}^{\circ}(c)`$ for all $c$. The *conclusion* says that $a_0(c)\le S(c+dc_0)$ for all $c$. We compare them under three assumptions: that the steps hold, that winning a lower game wins the one above, and that a collision wins each ideal game.

**Assumption (down).** Extracted tables decode to passing children, which is (Dec) of the end-to-end argument, and $\mathcal{M}$ holds the reduction $\mathcal{B}$ of each of its machines. The step, in the form of Proposition 1 there, then gives $`a_{i-1}^{\circ}(c)\le a_i(c+c_0)+\lambda_i(c)`$. Moreover $a_d(c)\le c^2p+2cp$, which is the ledger's last reduction with generic values for two hashes.

**Assumption (up).** We have $`a_{i-1}(c+c_0)\ge a_i(c)`$. That is, the event reads no proof string, the provers finish on passing children within $c_0$ calls (we neglect aborts), and $\mathcal{M}$ holds the machine that proves the children handed in.

**Assumption (collisions win).** We have $`a_{i-1}^{\circ}(c+c_0)\ge b(c)`$ for $c\ge 2^{100}$. That is, a search at one call per try opens one note commitment to two values as often as it would on a random function, and two such openings cause the event.

**Proposition (strength of the hand-offs).** (a) Given (down), the $d$ hand-offs imply the conclusion. (b) Given (up) and (collisions win), the conclusion implies every hand-off at probability $P\in[2^{-20},1)$, up to the factor $\alpha(P)=b^{-1}(P)/S^{-1}(P)$ in cost. That is, if $`a_{i-1}(c)\ge P`$, then

```math
a_{i-1}^{\circ}\big(\alpha(P)(c+2dc_0)+c_0+1\big)\ge P.
```

*Proof.* (a) Hand-off $i$ and the step give $`a_{i-1}(c)\le a_i(c+c_0)+\lambda_i(c)`$. All the terms rise with $c$, so these inequalities chain, and end in the bound on $a_d$.

(b) Use (up) $i-1$ times, and then the conclusion, to get $P\le a_0(c+dc_0)\le S(c+2dc_0)$. So $c+2dc_0\ge S^{-1}(P)$, and hence $\alpha(P)(c+2dc_0)\ge b^{-1}(P)>2^{100}$. Now use (collisions win) at $\lceil b^{-1}(P)\rceil$ calls. ∎

The terms in $c_0$ are negligible if $`c_0<2^{100}`$. Here is the gap $\log_2\alpha$ in bits, rounded up ([bounds.py](../../code/short-proofs/graded-tower-seal/bounds.py)).

| | $P=1/2$ | $P=2^{-20}$ |
|-|-|-|
| seal | 1.45 | 6.59 |
| tower | 1.58 | 6.68 |
| short tower | 1.64 | 8.09 |
| short tower, with $\varepsilon_3$ doubled for its two shapes of wallet proof | 1.68 | 8.51 |

A further $c^2p/2$ in $S$, for SHA-256, adds at most 0.13 to the first column.

The proposition covers only classical attacks on supply integrity. For the quantum figures the hand-offs assume more than the conclusion, because they speak of the lower games at grown budgets, of $2^{63}$ to $2^{79}$ queries. Lean connects the levels by a different assumption again, which Appendix D describes.

### Why every payout must be read

Much of the reduction's work lies in extracting from every proof on the chain. The argument against theft avoids this, since it needs only the one payment that spent the note. Could the argument for supply integrity make do with a sample?

It cannot, and the reason is privacy. An attacker can hide one counterfeit withdrawal among many true ones. If spends cannot be linked to the notes that they spend, the game has no way to tell which one to examine.

Take the last game $`\mathcal{G}_d`$ and change only its picks. It checks the strings on the chain and those of the children handed in, and no others. A *payout* is a payment that spends one note to a public output. The game *reads* a payout if it picks its top or seal, its batch if there is one, and then at least one of its wallet proofs, and so gets a witness. Other picks are free, and the game may make them one after another, in the light of all that it has seen.

We measure unlinkability by the following test. A challenger holds two fresh keys. A machine learns the plaintext of a note $X$ of value $v$ under the first key, and funds it. A note $X'$ of value $v$ under the second key is never funded. The machine names the public data (epoch, anchor, payee and fee) of two positions. It gets the public words and the statements of the payouts of $X$ and $X'$ at those positions, in one order or the other, and outputs a bit. Its *bias* is the difference between the probabilities of 1 in the two orders. Let $\delta$ bound the bias of machines that run the game and the attacker below.

**Proposition (no payout can be skipped).** Let the pool hold just one named note, of value $v>0$. For $`m<n`$ there is an attacker with $n$ payouts, each under its own batch and top, or its own seal, that breaks supply integrity with probability at least $1-m/n-m\delta$ if the game reads at most $m$ payouts.

*Proof.* The attacker first funds $n-1$ notes of value $v$ under fresh keys, and makes one more that it never funds. It puts the $n$ payouts in uniform order, with the unfunded one at position $i$. Each batch repeats the two statements of its payout in all its slots, and the attacker declares that its own strings pass. The pool pays out $nv$ and is empty, so it no longer covers the named note. The attacker has passing children for every pick but the wallet proofs of payout $i$, so it wins unless $i$ is read.

Pad the game so that it reads exactly $m$ distinct payouts, or stops at $i$. Let $\tau$ be the turn at which it reads $i$, or $\infty$ if it never does, and put $s_k=\Pr[\tau>k]$. We want a lower bound on $s_m$.

Fix $k\le m$, and build a machine for the test. It draws distinct positions $j,j'$ uniformly, funds $X$ at a uniform turn among the $n-1$, and puts the two challenge payouts at $j$ and $j'$. It outputs 1 if the first $k-1$ reads miss both and the $k$-th asks for $j$. This needs no witness for either challenge payout. If $X'$ is at $j$, the machine outputs 1 with probability $`\Pr[\tau=k](n-k)/(n-1)`$. If $X'$ is at $j'$, it does so with probability $\Pr[\tau>k]/(n-1)$. So $`(s_{k-1}-s_k)(n-k)\le s_k+(n-1)\delta`$, which rearranges to

```math
\frac{s_k}{n-k}\ge\frac{s_{k-1}}{n-k+1}-(n-1)\delta\left(\frac{1}{n-k}-\frac{1}{n-k+1}\right).
```

Summing from $s_0=1$ gives $s_m\ge 1-m/n-(n-1)m\delta/n$. ∎

The proposition counts picks rather than gates, for this event and this box. It says nothing about tops and batches that hold no payout.

### Open problems and related work

We would most like a recipe for the hand-offs below the top. Three more modest gaps are a proof on paper that extracted tables decode to passing proofs at every level, proved costs for decoding, and a way for nodes to count attempts at block proofs. The bounds are also for one circuit file, and do not carry across an upgrade.

Pinching follows the work on quantum extraction of [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2021/280) and of [Chiesa, Di, Hu and Zheng](https://eprint.iacr.org/2025/2166). [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834) show, for one untagged oracle, that a new entry changes extraction only from its first match. The rule of one barred value per call is from the analysis of hashing modes by [Bertoni, Daemen, Peeters and Van Assche](https://eprint.iacr.org/2009/210).

Our tree ticket is a puzzle of the kind that [Coelho](https://eprint.iacr.org/2007/433) proposed. [Chung, Fehr, Huang and Liao](https://eprint.iacr.org/2020/1305) analyze a proof of sequential work against quantum queries, and [Dong, Liu and Wu](https://eprint.iacr.org/2024/831) prove a direct-product theorem for salted collisions, which corresponds to the pair half of Lemma 9. [Bitansky, Canetti, Chiesa and Tromer](https://eprint.iacr.org/2011/443) use a proof of work to bound an extractor's time, and [Fitzi, Kiayias, Panagiotakos and Russell](https://eprint.iacr.org/2021/1379) suggest one to limit the false proofs that their reduction would have to check.

## Appendix B. Constructions

The step theorem takes each level's round error as given. This appendix describes the protocols and shows where those errors come from. The graded tower keeps every protocol of [the short tower](short-tower-block.md) and changes the sizes. [The analysis of the inner protocols](tower-inner-protocols.md) has full proofs for the short tower's four levels, given the coding results below. Letters are local to each appendix.

### Notation and imports

Let $K=\mathrm{GF}(q)$ with $q=2^{128}$. A *word* is a 128-bit element of $K$. We write $\mathrm{eq}(r,i)$ for the multilinear equality polynomial, and $\tilde{f}$ for the multilinear extension of $f$. A *hash call* is one compression or permutation.

In most rounds, the *bad* challenges, which would rescue a false claim, are the roots of some polynomial. If its degree is $\Delta$, the round grinds $\lceil\log_2\Delta\rceil+X$ bits, and so errs at most $2^{-128-X}$. We call $X$ the level's *margin*, and write "off $\Delta$ roots" for "except on those challenges".

An *item* is the 32-byte statement of a wallet proof, and so a pair of words. For group $j$, let $D_j$ be the digest of all V's public words but the anchor. In the tower, item V is $`H_{\mathrm{item}}(D_j,\text{anchor})`$, which lets the top show $D_j$ and keep the anchor hidden. The seal's V instead states $D_j$ and the anchor themselves, in 64 bytes, and this is why the two stacks need different V proofs. The statements of V and S both cover the group's *descriptor* $A_j$, a public commitment to its actions and their keys.

A prover commits to a table by encoding each row with a Reed–Solomon code and hashing the columns into a Merkle tree, as in the Ligero of [Ames, Hazay, Ishai and Venkitasubramaniam](https://eprint.iacr.org/2022/1608). We import the following from the pages on [polynomial multipliers](reed-solomon-polynomial-multipliers.md), [folded openings](folded-tower-openings.md) and [the inner protocols](tower-inner-protocols.md).

- *Four planes.* To prove BLAKE3, only a quarter of its carries need to be committed. Three uncommitted layers recompute the rest, and a fourth closes the circle.
- *Seeded pin.* A *pin* is an early answer that singles out one candidate among the tables that might explain a commitment. Here the answer is one combination of the rows, with polynomial multipliers, sent in the clear. It fixes all the rows even beyond the Johnson radius, which is why a wallet proof can open so few columns. This is the [polynomial-multiplier test](reed-solomon-polynomial-multipliers.md), in Theorems 1(b), 2 and 3 there.
- *Pinned folds.* A larger table is [folded and committed again](multilevel-reed-solomon-rows.md), through several *commitment levels*. Its pins are out-of-domain evaluations, drawn before the first fold, and they fix the extracted table. This is Theorem 1 of [folded openings](folded-tower-openings.md), and `tower_rbr_sound` in Lean. Section 5 there extends it to our masks.
- *Soundness of the wallet proofs and the batch,* round by round.
- *Coset columns.* To hide a column $\mathsf{col}$ behind its digest, it is hashed as $(s,\mathsf{col}+Hs)$, with a fresh random $s$ and a Hankel matrix $H$ that the prover sends.

### The oracle of top and seal

The top and the seal draw their challenges from $`G(\mathsf{tag}\,\Vert\,cv\,\Vert\,\mathsf{data})`$, which is BLAKE2b-512 of exactly 128 bytes under one personalization string. The tag takes 8 bytes, the chaining value $cv$ takes 32, and the data take 88. The tag says what the call is for: its kind, tree, height, ground bits and index. The circuit digest is the root of a $G$-tree over the circuit file.

A block proof comes in several sizes, or *formats*, and its statement is a list of groups with a table of anchors. The *session id* hashes the circuit digest, the list, the table, their lengths, the format and a 32-byte salt. The transcript's calls are numbered and chained from the session id. So are those that hash the columns, and no column can therefore serve two lists.

For the step theorem, the circuits must force the tagged inputs of the lower levels. The mechanical check in Appendix D tests most of the fields, and Section 5 of [the page on machine checks](../systems/proof-tower-machine-checks.md) enumerates the ones that Lean's runs omit. We know by inspection, and not from any mechanical check, that no circuit computes BLAKE2b.

### Wallet proofs and the union slot

V and S are each one Ligero commitment over $\mathrm{GF}(2^{16})$, with masked sumchecks and coset columns, under one-block SHAKE128. The digest of each one's circuit binds its shape, its expanded constraints, the network and the consensus branch.

**Grading.** We raise the margin to $X=8$ in the wallet proofs and the batch, leave it at 4 in the top and the seal, and open enough columns to match. The round error of the history proof, which V verifies inside its circuit, falls from $2^{-140}$ to $2^{-160}$. Its capacity also grows, from 4,096 entries to 16,384, at one entry for each note and closed epoch. Its unused words are unconstrained in V, and count as proof bytes.

| Proof | Columns opened | Bits in the round that opens them | Verifier's hash calls | Bytes |
|-|-|-|-|-|
| V, short tower | 25 | 132.16 | 670 | 73,326 |
| V, graded | 26 | 136.04 | 715 | 78,638 |
| S, short tower | 25 | 132.22 | 653 | 71,966 |
| S, graded | 27 | 136.16 | 717 | 79,326 |
| batch, graded | 228, 72, 48 and 32, by commitment level | 136.65 | | Appendix F |
| top | the fewest that suffice | at least 132 | | Appendix F |
| seal, over its 19 formats | the fewest that suffice | 132.00 | | Appendix F |
| history proof, graded | | 160.00 | 2,797 (short tower: 2,212) | inside V |

Grinding counts toward these bits, and no round grinds more than 24 bits. They come from the scripts for [the short tower's levels](../../code/short-proofs/folded-tower-openings/level_bits.py), [the graded wallet and history proofs](../../code/short-proofs/recursive-inner-proofs/levels.py), [the batch](../../code/short-proofs/graded-tower-seal/levels.py), [the top](../../code/short-proofs/graded-tower-seal/proofs/top_levels.py) and [the seal](../../code/recursion/masked-wallet-aggregation/levels.py). Section 5 of [the page on inner proofs](recursive-inner-proofs.md) lays out the shapes of V and S. The weakest rounds of the batch and the top are their folds, at 136.00 and 132.00 bits, and the seal's weakest rounds have 132.00, so these levels have no slack.

The seal needs one result beyond the imports. At all 51 of its folded commitment levels, Lemmas 2 and 3 of [folded openings](folded-tower-openings.md) give 132 bits for the pins and the folds. But the seal draws its columns modulo the code length, a case that Theorem 1 there does not cover. Theorem 2 of [the analysis of the seal](../recursion/masked-wallet-aggregation.md) gives 132 bits for those rounds, as does `safeX` in Lean.

**Union slot.** A batch or seal proves many copies of one small circuit, and we want each copy, or *slot*, to check both of a group's wallet proofs. So we compile the two verifiers to straight-line programs of Keccak-f calls, hints and field wires, and rename them apart into one program. In a batch, its eight public 64-bit words hold item V and item S.

**Lemma B.1 (union).** A table that satisfies the union's constraints gives tables that satisfy each program's constraints, on that program's own item.

*Proof.* The renaming is injective, so we can undo it on each program's part of the table. ∎

The slot does not itself pair a V with its S. The items do that, because they share $A_j$.

V and S also share their oracle tags, and this does no harm. The step theorem takes both shapes in one application, given that their circuits have distinct digests, which the mechanical check requires. It pays $\varepsilon$ once for the two, and $k=2$ under the root of its collision term (Proposition 1 of [the theory of graded towers](../recursion/graded-proof-towers.md)). A wallet proof is bound only to the digest of its own circuit, and not to that of the whole circuit file. So it passes under any circuit file that shares its circuit.

### The batch

A batch proves 1,024 slots, with challenges from keyed BLAKE3 on tagged inputs. It commits only to the hints and to the inputs of the Keccak calls. Sumchecks recompute the rest: the outputs in 24 uncommitted layers, one per Keccak round, and the field wires in five uncommitted stages. Appendix A explains what such wires ask of the heuristic. A batch hides nothing.

Its first commitment level stays within the unique-decoding radius, and so needs no pins (Lemma 4 of [folded openings](folded-tower-openings.md), and `unique_decoding_line` in Lean). This lets the digest of its list of items precede every challenge.

Because each slot makes $715+717=1{,}432$ calls, the table in Section 5 of [the inner protocols](tower-inner-protocols.md) grows from $64\cdot 23$ to $64\cdot 25$ places per slot, with $64\cdot 23$ of them holding calls. Its rows then have degree below 819,200, on $2^{21}$ points. The later levels use $2^{19}$, $2^{17}$ and $2^{16}$ points. Grinding is 18 bits for pins and folds, and 20, 18, 11 and 9 bits for the four rounds of points ([levels.tsv](../../code/short-proofs/graded-tower-seal/levels.tsv)). The prover salts each attempt to keep anyone from steering it onto a challenge where it stops; see Section 4 of [the page on honest provers](../systems/honest-prover-completeness.md).

### The top

The top verifies $k=2^g$ batches, where $g\le 6$. Its table has one part, or *client*, for each batch, and every client runs the same program, the batch's verifier. Together the batches have $N=2^{11+g}$ positions for items. These are of two *types*, even for V and odd for S.

The top has two more jobs. A batch may hold payments that the block leaves out, so the top must tie the block's list to a subset of the positions. And it must show that each anchor is a valid one, without saying which. The idea is to keep the subset and the anchors in the committed table, beside the items, and to test them against the public list with the top's own challenges.

**Statement.** The list $`l_0,\ldots,l_{n-1}`$ has two nonzero entries per group, $D_j$ and item S. It comes with a table $T$ of $n_T$ anchors, where $1\le n_T\le 2^{13}$, which we fill up by repeating one of them. The claim is that each $D_j$ has a V proof on $`H_{\mathrm{item}}(D_j,a)`$ for some $a\in T$, and that each item S has an S proof. The format is the first with room for the list. The list may fill half the slots at $g=0$ and three quarters after that, which makes room for 512, 1,536 and so on up to 49,152 groups.

**Table.** Position $i$ has a value $s_i$, which is a digest $D$ or an item S, and a *live bit* $b_i$, which says whether the block uses it. A V position also has an anchor $a_i$, the 13 bits of that anchor's index $j_i$, and one BLAKE3 call that ties $(D,a_i)$ to the batch's item. Each live bit and index bit is one committed bit of the table, and so needs no constraint to be 0 or 1. Constraints are sums of products of the table's words. The products $b_is_i$ and $b_ia_i$ are just further such terms, and so need no commitment of their own. A challenge $\delta$ packs a pair of words $s=(s^{(0)},s^{(1)})$ into one, as $s'=s^{(0)}+\delta s^{(1)}$, and likewise for $l'$, $a'$ and $T'$.

**Protocol.** The prover commits to the table and answers the pins. Five steps follow.

1. Check the BLAKE3 calls, in four layers.
2. Reduce the list to a claim that $`\Phi=\sum_i\mathrm{eq}(c,i)\,b_is'_i`$ has a certain value $v_F$, at a random point $c$.
3. Look up the anchors.
4. Draw $(\nu,r,\beta)$, to merge into one sum all the constraints of all the clients, the claims of steps 2 and 3, and the mask's residuals (below). Reduce that sum by a cubic sumcheck.
5. Combine the remaining claims, switch rings to turn this claim on bits into one on committed symbols, and open by pinned folds.

Step 2 is a multiset check. If three positions hold $s_1,s_2,s_3$ and the second is not live, then $\prod_i(\gamma+b_is_i)$ is $\gamma(\gamma+s_1)(\gamma+s_3)$. The verifier can compute that from the list, without learning which position was left out.

**Lemma B.2 (list).** Draw $\gamma_0,\gamma_1,\delta$ and put $`f_i=\gamma_{i\bmod 2}+b_is'_i`$. Suppose that, for one of the types, the list is not the multiset of nonzero live values. Then, off $N$ roots,

```math
\prod_i f_i\ne(\gamma_0\gamma_1)^{(N-n)/2}\prod_{i<n}(\gamma_{i\bmod 2}+l'_i).
```

Run a sumcheck for each layer of the tree that multiplies the $f_i$, ending at a point $c$. Off each round's roots, either a check fails or $v_F\ne\Phi$.

*Proof.* This is the form with live bits of Lemma B.2 of [the short tower](short-tower-block.md). Distinct values or types give distinct irreducible factors, so the two sides differ as polynomials in the challenges. Each layer of the tree then turns a false claim into a false claim. ∎

Step 3 is the *anchor lookup*. It computes one random combination of the live anchors in two ways: from the anchors themselves, and from $T$, with each entry weighted by the positions that point to it. Here all sums over $i$ run over the V positions only. Put $`M(t)=\sum_i\mathrm{eq}(c,i)\,b_i[j_i=t]`$.

The prover sends $y$, as the value both of $`\sum_i\mathrm{eq}(c,i)\,b_ia'_i`$ and of $\sum_tT'(t)M(t)$. Thirteen rounds of sumcheck take the second sum to a point $\rho$ and a value $v$. The prover sends $w$, as $\tilde{M}(\rho)$, and the verifier checks that $`v=\tilde{T}'(\rho)\,w`$. Four product layers then reduce $w$ to a claim on the index bits and live bits.

**Lemma B.3 (anchor lookup).** Suppose that a live V position has $a_i\ne T(j_i)$. Then, off the roots of these rounds and one root for each challenge in $(\delta,c)$, $`y\ne\sum_i\mathrm{eq}(c,i)\,b_ia'_i`$, or the claim on the index bits and live bits is false, or a check fails.

*Proof.* This is Lemma B.3 of [the short tower](short-tower-block.md). The difference of the two sums is a nonzero polynomial of degree 1 in $\delta$ and in each coordinate of $c$, so it stays nonzero as these are drawn, off one root each time. Then $y$ misses one of the sums, and if it misses the second, the later rounds keep the claim false. ∎

The roots in $\delta$ and $c$ need no further grinding, since they are no more than those rounds are charged for the list. If the list is false, we rely on Lemma B.2 only; if it is true but an anchor is false, we charge those rounds only for this polynomial.

**Mask.** Five blocks of the table and one row $P$ are uniformly random, as laid out in Section 4 of [the page on masked proofs](../zero-knowledge/masked-proof-hiding.md). Most words are sent with a *pad* added, which is a uniform committed word, used once. In steps 1 to 3 the pads come from the clients. Where the verifier would multiply two sent words, a client also holds the product of their pads, under a constraint. Later words, up to the seventh fold, take their pads from $P$, and an eighth fold mixes $P$ into what is opened. The last pair of factors, the words of the ring switch and the pins go unpadded. One idle product and the random blocks hide those.

The verifier cannot run a check on padded words. Instead it forms the check's left side minus its right side, a *residual*, which is linear in the pads and their products. That the residuals vanish is then proved along with everything else, in step 4 or step 5.

**Theorem B.4 (top).** Let the commitment levels err at most $2^{-132}$ in each round of Theorem 1 of [folded openings](folded-tower-openings.md). Let the clients' program be the batch's verifier, with the live bits, the lookup and the pads laid out as in Section 6 of [the inner protocols](tower-inner-protocols.md), within the sizes allowed there. Then every round errs at most $2^{-132}$, and an accepted top with no bad challenge yields $k$ accepted batches, with live bits and anchors as claimed.

*Proof.* Theorem 3 of the inner protocols and Theorem B.4 of [the short tower](short-tower-block.md) use the program's size only through the $2^{14}$ calls, $2^{20}$ slots and $2^{26}$ entries that a client may have, so their proofs apply. In outline, the pins fix the table, and a false constraint makes the merged claim of step 4 false. If all constraints hold, the products of pads are true. A cheat may give the clients different pads, so read the words of steps 1 to 3 with those of client 0. This gives an unmasked transcript, in which a failed check is a nonzero residual, and Lemmas B.2 and B.3 apply to it. Step 4 weighs each client's reading separately, so the other readings cannot cancel an error in this one. From step 4 on the pads come from the single row $P$. The claimed value plus its linear form in $P$ obeys the unmasked rules, the last three residuals join the claim under a challenge of their own, and the eighth fold is a quadratic round. ∎

**Live bits and rival blocks.** If a rival block includes some of the payments, it would be convenient to turn their bits off and rebuild only the top. However, $k$ is determined by the length of the list, so this is possible only when the new block's groups fall within at most $k$ existing batches. A shorter list can have a smaller $k$, and new payments come in new batches. The block prover must therefore retain every wallet proof.

### A public bound on each anchor

An archive might want to replace the proofs of many old blocks by one. Since no top or seal can be merged, it needs the wallet proofs, at 158 kB per ordinary payment, or old batches that fit the new top's format. The quantum figures of Appendix A cover such a proof only if its list fits in one block, as the node rules below require. The proof's table of anchors would cover all those blocks, and nothing so far stops a group from using an anchor that is later than its own block.

So we list the anchors in order, and give each group a public bound $u$, computed from the chain. The claim becomes $a=T(x)$ for some $x\le u$. The session id hashes the bounds after the anchors, so they precede every challenge.

To compare $x$ with $u$, we subtract in binary. Beside the bits $x_t$ of its index, a group commits to the bits $u_t$ of its bound and to borrows $h_t$, under the constraints

```math
(x_t+u_t)(x_t+h_t)=h_t+h_{t+1},\qquad h_0=h_{13}=0.
```

In the top, the verifier does not know which position holds which group. So the committed bound must travel with its value through the multiset check. Write $[m]$ for the word with the bits of $m$, and put $e=\gamma_0+\gamma_1$. We replace each factor by $\gamma_0+\lambda e+bs'$, with $\lambda=[2u]$ at V positions and $\lambda=1$ at S positions, and change the list's factors to match. At S positions, and at V positions with $u=0$, this is the old factor. A V position that is not live takes $u=x=0$.

**Lemma B.5 (bound).** If the $x_t$ and $u_t$ are bits, the constraints give $x\le u$. With the new factors, Lemma B.2 holds for the pairs $(\lambda,s)$, and Theorem B.4 holds with the claim that each listed group's anchor is $T(x)$ for some $x\le u$.

*Proof.* If $x_t=u_t$ the constraint keeps the borrow, and otherwise it sets it to $x_t$. By induction, $h_t=1$ exactly when $x\bmod 2^t>u\bmod 2^t$, so $`h_{13}=0`$ says that $x\le u$.

As a polynomial in $\gamma_0,e,\delta$, a factor is monic of degree 1 in $\gamma_0$, and it determines its pair. Bit 0 of $\lambda$ gives the type. So unique factorization applies as before, and $(\gamma_0,e)$ is as uniform as $(\gamma_0,\gamma_1)$. Each listed $D_j$ is nonzero, so it is matched by a live position that has committed to the group's bound. The product tree now ends with one more term, which is linear in committed bits and joins the sum of step 4. The borrows' constraints are among the program's, so the proof of Theorem B.4 stands. ∎

The $x_t$ and $u_t$ are committed bits. The bound costs 13 constraints per group. It adds no round, challenge, sent word or byte on chain, and every round still errs at most $2^{-132}$ (Appendix D). The index needs no lower bound, given two consensus rules of [the recursive design's specification](../systems/recursive-design-specification.md). By [age], a payment must be mined by a deadline that its epoch sets, and by [idx], its anchor lies in that epoch or a later one.

### The seal

A seal is a batch whose challenges come from $G$, so it needs no top. It proves each Keccak round by a simpler, *plain* layer, and it has a mask and an anchor lookup of its own. Groups sit in the block's order, with no live bits, so any change to the list or the table of anchors means a whole new seal. [The analysis of the seal](../recursion/masked-wallet-aggregation.md) writes out the protocol in full.

**Plain layer.** Write a Keccak round as $B_l=LS_l$ and $`S_{l+1}=\chi(B_l)+RC_l`$, where $L$ is its linear part, $\chi$ its quadratic part and $RC_l$ a constant. An *instance* $I$ is one call in one slot. A layer receives the claim

```math
v=\sum_I\mathrm{eq}(r,I)\,\langle U,S_{l+1}(I)\rangle,
```

for a public $U\in K^{1600}$, and must turn it into a claim of the same form on $S_l$.

To begin, strip off the constant and spend a round on each bit of $I$. These rounds are quadratic because they omit the factor $\mathrm{eq}$. Only one state is then left, and on it $\chi$ forms 1,600 products. They fall into 320 sets of five, and within a set the five regroup as three:

```math
B_1(U_0B_2+U_4B_0)+B_3(U_1B_2+U_2B_4)+B_4U_3B_0,
```

where the subscripts now number the five entries. So $v$ is an inner product $\langle u,b\rangle$ of length 960, plus linear terms.

Next halve the inner product ten times, reading absent entries as 0. Each time, the prover sends the two cross terms $c_0,c_1$, and the verifier draws $x$, sets $v:=c_0+xv+x^2c_1$ and multiplies the linear terms by $x$. One product $\bar{u}\bar{b}$ remains. The prover sends its first factor, as $a$. The verifier draws $p$ and adds $pa$ to $v$, and the product is replaced by $p\bar{u}+a\bar{b}$. Now everything is linear in $B_l$, with public weights $W$, and we set $U:=L^TW$.

**Lemma B.6 (layer).** A false claim on $`S_{l+1}`$ leaves a false claim on $S_l$, off 2 roots in each round and 1 at $p$.

*Proof.* This is Lemma B.5 of [the short tower](short-tower-block.md). In each round, the new error is a nonzero polynomial of degree at most 2 in the challenge. Sending $a=\bar{u}+d$ adds $d(\bar{b}+p)$ to the error, which can cancel it for only one $p$. ∎

**Mask.** Up to the seventh fold, each word carries a pad from a uniform committed row, except for the factors $a$, the words of the ring switch and the pins. Every update of $v$ is linear in the padded words, so the verifier can simply carry along the pads' linear form $\lambda$.

A factor $a$ cannot be treated in that way, because it enters the next weights. So each inner product gains one idle entry, with a pad in $u$ opposite a 0 in $b$. This leaves the inner product as it was, but makes $a$ uniform, as long as no halving challenge is zero. No two pads are ever multiplied.

Near the end of the protocol, the mask adds two rounds and changes a third. The words of the ring switch go unpadded, so a new challenge first mixes a uniform segment of the table into the claim. The verifier can no longer check $v$ against those words, so the residual of that check joins the ring switch's draw, under a challenge of its own. Last, an eighth fold brings in the row of pads.

**Lemma B.7 (mask).** Fix the committed table and pads, and read the claimed value as $v+\langle\lambda,\mathsf{pad}\rangle$. A false claim stays false off 1 root at the mixing, 1 at the ring switch and 2 at the eighth fold, and the other rounds keep their numbers of roots.

*Proof.* This is Lemma B.6 of [the short tower](short-tower-block.md). Read in this way, the claimed value obeys the rules of the unmasked protocol. At the mixing and at the ring switch, the new error is a nonzero polynomial of degree at most 1 in the challenges. The eighth fold is a quadratic round of sumcheck. ∎

**Anchor lookup.** Each slot takes its anchor as a hidden input, and reads $T$ as a matrix. Products of the index bits form two unit vectors $\theta$ and $\theta'$, and constraints say that the anchor is $`\sum_{i,j}\theta_i\theta'_jT(i,j)`$. So it is an entry of $T$, which was fixed before any challenge. The same borrows as above compare the index with the bound, which here is a public word. Keccak is the slot's only hash, and its V proof shows $D$ and the anchor themselves in place of their hash. That makes V 32 bytes longer, so a wallet proves either for the seal or for the tower.

The prover commits only to those 64-bit lanes of the inputs that no constraint fixes as a constant or a copy. Any table still defines full inputs, on which all the constraints are proved. The last commitment level uses a seeded pin, and sends its fold in the clear.

To sum up, assume the imports, commitment levels as counted above, and a correct slot program. Then every round errs at most $2^{-132}$, and an accepted seal with no bad challenge yields, for each slot, tables that satisfy both wallet verifiers' programs on true Keccak-f.

Our seal has 19 formats, for 16 to 8,192 groups. In the *thin* formats, for 16, 32 and 64, bits of the call's index stand in for the missing bits of the slot's. This does no harm, since Lemma B.6 takes the bits of $I$ in any order.

### Tickets and node rules

The ticket of a relayed top or seal is made on $\mathsf{v}$, the BLAKE3 digest of the circuit digest, the list, the table of anchors, the bounds, the session id's salt and the proof. It calls $G$ under tags of its own. The sender grows $2^{18}$ hash chains from $\mathsf{v}$, puts them in a Merkle tree and opens 16. It then finds a 37-bit collision on $\mathsf{v}$ and the bytes of that opening. A node refuses plain junk after two calls of $G$, and a false tree after at most 498 ([tickets.c](../../code/recursion/graded-proof-towers/tickets.c)).

Theorem 6 of Appendix A needs four rules, wherever a node receives proofs. The first two make a sender pay for the work that it causes, and the last two limit the work that nobody pays for.

1. Proofs come whole and uncompressed, and an anchor comes by value and is compared first. Batches are not relayed. A wallet proof of the wrong length is dropped unread, and nodes neither search for smaller nonces in it nor reset them.
2. Outside a block, a top or seal comes with its ticket, and is padded to at least 100,000 bytes. The node tests the lengths, the list (which must fit in a block) and $\mathsf{v}$, and looks for a stored verdict. It then tests the collision, then the tree, and last the proof. A failure before the last test stores no verdict.
3. Each software release sets a threshold of work and a block hash. Under a header that passes the threshold, or that is an ancestor of that block, the node tests the work and the digests under the header, and then checks up to 27 proofs with no ticket and no padding. Under any other header the second rule applies.
4. Nodes defer blocks that are far ahead of their clocks. Block provers, senders that remake tickets for their own chain, and any provers that serve strangers work at a stated rate and size. An attempt at a proof stops at four times its mean number of hash calls.

The rules leave consensus bytes untouched. The last two nonetheless bear on which blocks a node accepts, and we have not shown that nodes still agree.

The proofs leave a few more things to the node. A block prover should admit only groups whose anchors are in $T$ and within their bounds. Validators must refuse a group that is listed twice, since spare slots can prove it twice. They must also test the bounds. For a seal, they must test that it is within the cap on its size, and that its salt equals the last anchor of $T$.

Finally, because a different last nonce can pass, a proof's bytes are not unique, and that bars any transaction identifier from being computed from them. The last five rounds of a wallet proof take only public words as input. Any relay can rerun them with different nonces, thereby marking a valid proof or spawning many proofs from one. For this reason a mempool has to key on a digest that skips those rounds.

### The circuit file

One file holds the formats, all the programs, the circuits of V and S, and certificates for the round errors. The tower's file also holds the verifiers' source code. The seal's leaves that part empty, so its digest does not bind the encoding of its proofs in bytes. A compiler derives the file from the circuits and a short description.

A verifier that loads the file must compare its digest with the one that the consensus branch fixes. Our verifier for the tower does so only when it is given that digest, and the one for the seal does not make the comparison. A verifier can also test the ranges of the file's entries and the form of its programs. This is a filter and nothing more. It does not connect a claimed margin to the constraints, confirm that a program is the verifier below, or consider what a circuit means. Of [20 faults planted](../../code/short-proofs/graded-tower-seal/proofs/faults.out) in the tower's file, such as one column or one bit of grinding too few, our verifier loads all. The check of Appendix D refuses all 20, but it shows soundness only, and completeness depends on regenerating the programs from their source. So before a file is released under its digest, it must load, pass that check, and be regenerated from source.

Each consensus branch should accept only one circuit file, and every bound here is for such a chain. Were two files to share one network, branch and set of tags, the bounds would be no better than the weaker file's. The files of [the graded tower](../../code/short-proofs/graded-tower-seal/proofs/graded.txt) and of [the short tower](../../code/systems/proof-tower-machine-checks/image/main.txt) do share them. The digest is silent on provers as well. Hiding, liveness, tickets and timings are all properties of one particular prover, and that prover's code is not part of the file.

### Related work

[Kostrzewa et al.](https://eprint.iacr.org/2025/1764) also prove Keccak by sumcheck, leaving its rounds uncommitted. The ring switch is that of Soukhanov's [Hashcaster](https://github.com/morgana-proofs/hashcaster), which [Diamond and Posen](https://eprint.iacr.org/2024/504) describe beside their own, and [Gruen](https://eprint.iacr.org/2024/108) gives efficient provers for sumchecks like ours. Sending one factor to make a product linear appears in the PLONK of [Gabizon, Williamson and Ciobotaru](https://eprint.iacr.org/2019/953). [Arnon, Boneh and Fenzi](https://eprint.iacr.org/2026/680) survey the coding bounds, unique decoding included.

The top's anchor lookup has the form of [Setty, Thaler and Zhu](https://eprint.iacr.org/2025/105)'s Shout, and [Soukhanov](https://eprint.iacr.org/2025/946) gives another indexed lookup into a small table. Multiset fingerprints tie many small proofs together in the work of [Nguyen et al.](https://eprint.iacr.org/2024/416) and of [Arun and Setty](https://eprint.iacr.org/2024/1605). Attaching a number to each member of the multiset recalls the offline memory checking used by [Setty, Angel, Gupta and Lee](https://eprint.iacr.org/2018/907).

[Chiesa, Fenzi and Weissenberg](https://eprint.iacr.org/2026/391) and [Dalal, Hemo, Rabinovich and Rothblum](https://eprint.iacr.org/2026/683) give lightweight masks for hash-based proofs. [Stebila et al.](https://eprint.iacr.org/2010/649) ask of client puzzles what we ask of tickets, that solving many should cost in proportion.

## Appendix C. Hiding

What do these proofs reveal? There are two things that we might want. A proof is *witness indistinguishable* if it does not show which of two valid witnesses was used. It is *zero-knowledge* if a simulator could have made it from the statement alone, so that a wallet proof shows only its item.

Both come from one idea. Fix the challenges, avoiding a few degenerate ones. Each word that the prover sends is then either shifted by a mask of its own, and so uniform, or determined from such words by the verifier's equations. Either way it says nothing of the witness. With true randomness, this makes wallet proofs witness indistinguishable under *any* hash, and tops too, given some conditions on their layout and their prover. For zero knowledge, and for the seal's masks, we need an ideal hash.

Full proofs are in [the page on masked proofs](../zero-knowledge/masked-proof-hiding.md), and we refer to its results in the form "Theorem 5 there". Those proofs are written for the short tower, but depend on its sizes only via a few inequalities.

**Lemma C.0 (graded sizes).** (a) Lemmas 4 and 6 and Theorems 5, 10, 11, 14(a) to (c) and 15 there hold for V and S at the shapes in Section 5 of [the page on inner proofs](recursive-inner-proofs.md), with $2^{-147}$ in place of $2^{-165}$ in Lemma 6. (b) Theorem 8, Proposition 9 and Theorems 10, 11, 14(a) and 15 hold for a top that meets (P1) to (P4) there and opens at most 64 columns of its first tree. All seven formats of [the graded tower](../../code/short-proofs/graded-tower-seal/proofs/graded.txt) keep to that number.

*Proof.* (a) In the letters used there, the shapes are $(y_0,k,t,n)=(312,1584,26,53248)$ and $(288,1712,27,55296)$. The protocol needs $y_0+4\le 320$, $2(k-32)\le 2^{12}$, $n\le 2^{16}$, and $k\ge 500$ for the pads, whose number does not depend on $k$. The proof of Theorem 5 uses $t\le 31$, and that of Lemma 6 uses that 4 divides $y_0$. All these hold. The seal's V puts weights on four more words of call 0, under a seventh challenge of the same answer. Like the other public words, they add the same amount to $v$ and to the claim, and read no mask.

Four more grinding bits leave $2^{\kappa+8}$ nonces for each search but that of (N2), which has $\kappa=11$ and $2^{32}$ nonces. Cut at the share $1-2^{-14}$ in place of $1-2^{-17}$. A larger share fails with probability at most $2^{-63.9}$, and then six samples all pass with probability at most $2^{-84}$. Otherwise the search runs out with probability below $2^{-184}$. The later theorems use these results, the uniform symbol at place 0 of each row and the layout of the transcript, which are unchanged. A digest of the inputs now takes fewer than $2^{14}$ calls. Theorem 14(c) uses three more sizes. The masks have under $2^{20}$ bits and the salts $640n$, so an attempt reads under 36,000 values of the mask function, where $2^{16}$ are allowed. Nonces keep 32 bits. At the programmed step V and S both grind 10 bits, so a passing answer has mass $\mu\le 2^{11-1600}$, and the two places that use it, $N^2\mu/2\le N^22^{-1300}$ and $2\sqrt{\mu}\le 2^{-790}$, still hold.

(b) The numbers of pads, pins and rounds depend only on $g$. The number $t$ of opened columns enters only Proposition 9(b), through the codimension $t+4\cdot 13$. At $t=64$ this is 116, and Lemma 3(d) there allows 125. ∎

Everything here concerns honest provers, as no verifier is able to check a mask. The theorems treat the provers as described on those pages, and are silent on faults, the adaptive theft of secrets, the host's memory and most timing. That our programs are those provers is tested, not proved (Part 4 of [the supplement on masked proofs](../zero-knowledge/masked-proof-hiding-completeness.md), and Section 7 of [the analysis of the seal](../recursion/masked-wallet-aggregation.md)). In what follows, $N$ is the number of attempts at a proof, including aborted ones, and $n$ is the number of columns in a proof's first tree. We set $p=2^{-256}$ and $\delta=2^{-384}$.

### Wallet proofs

A mask can shift a word only if the challenges give the mask some weight. This forces a few public rank tests on the challenges, and a wallet's prover grinds until they pass. Should the answers of the hash be uniform, the prover exhausts its nonces with probability smaller than $2^{-147}$.

**Theorem C.1 (masking).** Fix challenges that pass the tests. The verifier's view of the oracle proof splits into *free* words and the rest. For any table, the free words are jointly uniform. If the table satisfies the constraints, the verifier's equations determine the rest from them.

*Proof.* This is Theorem 5 there. Order the free words in blocks, so that each block is swept through all its values by masks that leave the earlier blocks fixed. ∎

Any passing prefix of challenges extends to a passing sequence. So aborted attempts reveal nothing of the witness either, and nor does the time spent on grinding.

The validity of the table is used in one equation of the proof and nowhere else. Toward the end, the verifier, holding a word $v$, is sent three words $e_1,e_2,e_3$, then draws $\beta$ and continues with $e_2+\beta v+\beta^2e_1+\beta^3e_3$. A prover that knows $\beta$ ahead of time can patch this equation and get by without a witness.

**Lemma C.2 (one challenge).** Fix a nonzero value for $\beta$ in advance. Run the prover on the zero table, and add $(v+v_0)/\beta$ to $e_1$, where $v_0$ is the true value of the claim on the prover's own folded row and pads. Then every released view with that challenge has the same probability as under the honest prover.

Lemma C.2 appears there as Theorem 5(c). Going from the oracle proof to its bytes also means accounting for the digests of the columns left unopened, and coset columns take care of them. The hash input for a column is $(s,\mathsf{col}+Hs)$, where the salt $s$ is 640 random bits. Since the constant term of every row is a mask, each column is uniform no matter what the witness is. If the column is uniform and $H$ is random, then as $s$ varies the words $\mathsf{col}+Hs$ are uniform and pairwise independent. It follows that the $2^{640}$ salts form a fair sample of the inputs to the hash, and for any hash that does not read $H$ they produce its $2^{256}$ digests in close to their usual proportions. Per column, the mean error in relative entropy is no more than $2^{256-640}=\delta$ by Lemma 2 of [the page on unlinkable re-proofs](../zero-knowledge/unlinkable-reproofs.md), and the errors sum across columns.

**Theorem C.3 (any hash, true randomness).** Let the prover draw its masks, its salts and $H$ afresh from true randomness in each attempt, and take the least nonces that pass. Let the hash be any function, provided that the hash of a column reads neither $H$ nor the transcript. Over $N$ attempts, an attacker with unlimited computation tells apart two valid witnesses of one statement with advantage at most $\sqrt{2Nn\delta}$. This holds for wallet proofs, where it is at most $2^{-183.6}\sqrt{N}$. Under the hypotheses (P1) to (P4) of Theorem C.6 it also holds for tops whose prover tests early, where it is at most $2^{-179.5}\sqrt{N}$.

This is Theorem 10 there. It asks for [a great deal of randomness](../../code/zero-knowledge/masked-proof-hiding/digits.out): with salts and masks, 4.2 MB per wallet proof and at least 85 MB per top, in the short tower.

So our provers use seeded randomness. They expand it from a digest of their inputs and two 32-byte words. One word is long-lived. In a wallet it is derived from the seed by way of the account's viewing secret, so whoever holds the full viewing key holds it too. The other is fresh from the system. One of the two must stay secret forever, and under a stuck or malicious generator, or if a host can be cloned or rolled back, it has to be the first.

Theorem 11 there gives the price. Here and in Theorem C.4, each attempt must be a function of its inputs and its draws: it takes the least nonces that pass, and no threads race. Otherwise one mask could answer two challenges, and show what it hides. We must assume that our modes of SHAKE128 and, for the top, BLAKE3 are pseudorandom functions, and deriving the long-lived word from the seed adds one more such term. If both words repeat, there is also a term $\mathsf{col}$ for a collision in the digest of the inputs, and equal inputs give equal proofs. Repeats then show exactly which inputs were equal.

For zero knowledge, the simulator programs the one hash answer that gives $\beta$.

**Theorem C.4 (one programmed point).** Let the wallet proofs' hash be a random function, on which their relations do not depend. Take $u$ uniform secret words, never shown and used nowhere else. In each attempt, let one of the two 32-byte words be among these, and let the attacker choose the other. Let the attacker make $C'$ calls and $T'$ queries, the queries in $d$ parallel rounds. Let $\hat{T}$ be $2N$ plus the number of queries and calls before the last attempt. Then a simulator that is told which inputs repeat is within

```math
2\sqrt{dT'up}+(C'+N)up+\mathsf{col}+\sqrt{2Nn\delta}+2\sqrt{2N\hat{T}\delta}
```

of the real prover.

The theorem is Theorem 14(a) there; here is an outline of the proof. On the mask inputs that hold a secret word, let the attacker query an independent function, and this step accounts for the first two terms. The digests of the columns are then drawn from their marginal distributions, and the fourth term pays for that. The programmed point absorbs $(e_1,e_2,e_3)$, a triple that is uniform on 384 bits given everything that came earlier. The point thus lands on any given value with probability $\delta$, and the last term covers resampling it twice. Between the two, Lemma C.2 justifies swapping provers.

For $N=u=2^{40}$, the bound reaches 1 at $2^{107}$ queries or $2^{216}$ calls. If both words repeat, $\mathsf{col}$ brings this down to $2^{128.5}$ calls, or about $2^{82.6}$ queries by the collision bound of [Chung, Fehr, Huang and Liao](https://eprint.iacr.org/2020/1305) ([hiding_and_lean.py](../../code/short-proofs/graded-tower-seal/hiding_and_lean.py)). Statements that were never simulated can still be extracted, for one more collision term, which leaves that level 127.9 classical bits.

To carry this to real Keccak takes one more use of the heuristic, and one with no recipe. Real batches and seals prove real Keccak calls, so they would refuse a simulated wallet proof.

If the attacker is also allowed to invert Keccak-f, the terms of Theorem C.4 grow worse (Theorem 14(c) there), and Part 3 of [its supplement](../zero-knowledge/masked-proof-hiding-completeness.md) bounds $\mathsf{col}$. In the model of Appendix A, Theorem 3 of [the theory of graded towers](../recursion/graded-proof-towers.md) sketches a result for such attackers.

**Theorem C.5 (the box; sketch).** Let Keccak-f be ideal on its slice, with backward queries allowed, and fix the circuit files independently of it. Let the masks act as in Theorem C.1, let each attempt have one secret word, and let a prover make only one attempt on given arguments. Then, while the attacker's wallet proofs are extracted, honest ones can be replaced by a box that shows only their items. This adds to the step theorem a term that is under $2^{-35}$ at $2^{40}$ attempts, $2^{70}$ queries and $2^{70}$ calls. It also adds, under the root, the probability of an abort or of a collision in the real digest of the inputs.

The aborts matter. The fourth node rule stops at most one attempt at a wallet proof in $2^{21}$, under Assumption (coin tests) of [the supplement](../recursion/graded-proof-towers-proofs.md), or one in $2^{28}$ by [a closer count](../../code/systems/honest-prover-completeness/wallet_budget.py) for our shapes of V and S. Either rate makes the bound vacuous at $2^{40}$ attempts. The cure is to retry, with the attempt's number among the hashed inputs. Section 4 of the supplement sketches why six numbered attempts leave $2^{-124}$ per proof, plus the collision, even for a cloned host whose seed stays secret. The time taken does show that there was a retry.

### The masked top

The top's masks work in the same way, under four hypotheses on its layout, (P1) to (P4) in Section 4 of [the page on masked proofs](../zero-knowledge/masked-proof-hiding.md). They say which parts of the table each step may read, and that each pad is used once.

**Theorem C.6 (top).** Assume (P1) to (P4), and fix challenges that pass the top's rank tests. Two valid tables for one statement give every view of the top's oracle proof the same probability. That distribution can be sampled in the order of sending, with no table and so with no batch.

It restates Theorem 8 of the masked-proofs page. With uniform challenges, the rank tests fail with probability below $2^{-87}$, in which case the attempt is abandoned. If an abandoned attempt is to reveal nothing, the prover has to *test early*: it checks each challenge before sending the word that the test protects, and caps each search for a nonce (Proposition 9 of the same page). [Our prover](../../code/short-proofs/short-tower-block/prove.c) does. A prover that tests only at the end releases the same bytes, except when it hangs searching for a nonce, a search that under some hashes depends on the witness.

The bound on anchors sends no word and reads no pad, so it leaves the theorem as it is. But the top draws its masks from BLAKE3, which its circuit computes, so the assumption of pseudorandomness stays even when $G$ is ideal.

### The masked seal

A seal is a function of the relayed wallet proofs, the public statement and the block prover's randomness. So it can reveal no more than the wallet proofs did, under any hash and any block prover. Its mask is there for those who see only the chain. It has no coset columns, so to hide what lies behind its digests it needs $G$ to be ideal.

**Theorem C.7 (the seal).** Let $G$ be ideal, and let an honest, fault-free block prover make $m$ attempts, each on 448 truly random bits. Let there be $T$ queries and $C$ calls, and $T_0$ of both together up to the last attempt, counting all parties. Put $p'=2^{-448}$. Two valid witnesses for one statement (list, table of anchors and bounds) and one salt give seals within

```math
2\left(9\sqrt{2mT_0p'}+2T\sqrt{mp'}+Cmp'\right)
```

of each other. A simulator that programs one answer per attempt gives zero knowledge, for a further $4\sqrt{2mT_0p}$.

Theorem C.7 is Theorem 7(a) and (b) of [the analysis of the seal](../recursion/masked-wallet-aggregation.md), and once again the proof below is an outline. $G$ is resampled at nine layers of calls: the layers for the key, the seed and the masks, together with the six that hash each column. Next, every such call that is not opened is decoupled from $G$, and the attacker is unlikely to find these. Because each call's tag identifies its column, a single query can hit at most one such call in any one attempt. By Lemma 4 of that page, the first 704 bits of a column left unopened retain 448 bits of entropy, even if the attempt aborts. At this point the digests no longer depend on the masks, and together with the earlier words they determine every challenge. Hence, in the oracle proof, the entire view has a single distribution. Zero knowledge follows by programming the eighth fold's challenge and using Theorem 5(c) of that page to patch one word of that round.

At $m=2^{31}$ and $T=T_0=2^{128}$, the two bounds are under $2^{-78}$ and $2^{-45}$. If a statement has only one witness, only the second says anything.

Our prover takes its 448 bits from the system, and mixes in a long-lived secret. So we either add a term for the system's generator, or rest on the secrets. With $2^{10}$ secrets in use, and no secret meeting the same system bytes twice, the first bound is below $2^{-56.9}$ at $2^{64}$ queries, and reaches 1 at $2^{121}$. Zero knowledge gains the same terms.

Under a clone or a stuck generator the system's bytes do repeat. The secret must then come from another source, repeats show which inputs were equal, and two collision terms appear. One is for SHAKE128 at 256 bits, which we assume to resist collisions. With the other, for $G$, the bound is $2^{-54}$ at $2^{64}$ queries and calls together, and reaches 1 at $2^{82}$. The collision bound that we use charges a classical call as a query, so $2^{80}$ calls before the last attempt already bring it to about $2^{-6.8}$.

By Proposition 6 of the same page, a seal attempt on uniform challenges aborts with probability below $2^{-32.4}$, and the following attempt samples new masks.

### Who sees what

Relays and block provers see each payment's anchor. A batch also shows which copy of a wallet proof was used, and which groups were left out. Someone who sees only an honest top or seal learns the number of groups, their order, the table of anchors and the bounds, and a tight bound gives away the index. The ledger must fix all these, and the salt, from data on the chain, since the verifier accepts any salt and any order.

For that reader the witnesses lie behind two layers of masks, and stay hidden if either the wallet's randomness or an honest block prover's holds. The anchors, and the way in which the block was assembled, lie behind the block prover's masks alone.

With seeded randomness, [privacy against later readers](../../goals.md#r19) is only computational. A reader with unlimited computation recovers both 32-byte words from the Hankel matrix that a wallet proof sends. Against a quantum reader who comes after the last proof, our bound for wallet proofs reaches 1 at $2^{127}$ queries, if the hash is a random function and no two secret words meet the same digest of inputs (Theorem 14(b) of [the page on masked proofs](../zero-knowledge/masked-proof-hiding.md)). We have no theorem that composes these results with the recursive design's privacy games.

The model hands some duties to an implementation. Our block provers are not constant-time. The top's prover branches on live bits and anchors and uses them as addresses, which reveals them to an observer who can time it. Our provers also leave masks and witnesses in memory after a run, so that memory has to stay secret. If tickets draw their salts only from the system, a stuck generator lets one block prover's tickets be linked. There is also a reason for excluding faults. When a seal's randomness repeats, a fault that alters one nonce yields two accepted seals on the same Merkle root, and adding the two cancels the pads (see Section 6 of [the analysis of the seal](../recursion/masked-wallet-aggregation.md)).

### Related work on hiding

The proofs draw on the one-way-to-hiding lemmas of [Ambainis, Hamburg and Unruh](https://eprint.iacr.org/2018/904), and [Liao, Ge, Xue and Zhou](https://eprint.iacr.org/2025/1998) and [Huang et al.](https://eprint.iacr.org/2026/146) treat reprogramming under quantum queries. Simulators that program few challenges appear in the work of [Ganesh et al.](https://eprint.iacr.org/2021/511) and of [Dao and Grubbs](https://eprint.iacr.org/2023/494). [Bellare and Tackmann](https://eprint.iacr.org/2016/290) derive randomness from two words so that either suffices, and [Abdolmaleki et al.](https://eprint.iacr.org/2026/1036) study zero knowledge for provers that can be reset.

## Appendix D. Lean

The proofs on paper are about protocols, but a node runs a circuit file, which is far too large to check by eye. How do we know that the file is the protocol? The idea is to write one Boolean function of the file's bytes, the *mechanical check*, and to prove theorems in Lean about every file that passes it. The verifiers in those theorems are Lean functions of the same bytes, so they too can be compiled and run.

For a tower the check is [`relSpread`](../../lean/shared/recursive-ledger/LedgerRules/SpreadQuorumEnd.lean), and for a seal it is [`relY`](../../lean/shared/recursive-ledger/LedgerRules/SealPerBlock.lean). Both are in [the recursive ledger's Lean folder](../../lean/shared/recursive-ledger/). The check verifies the round errors, and with symbolic checkers, guided by untrusted advice, it makes sure that each program runs the verifier below. The recursive design's checks of V, S and the history proof are part of it too, since without them an empty circuit would pass. They take the ledger's parameters as an argument, the choice of signer among them, and the theorems speak of the ledger that these name. The check enters the theorems below as a hypothesis. Run as compiled code, it returns true on the files of [the graded tower](../../code/short-proofs/graded-tower-seal/proofs/test.out) and [the seal](../../code/recursion/masked-wallet-aggregation/circuit/release.out), and so what the theorems say of those files is proved, trusting Lean's compiler.

### Single steps

Make one level's hash ideal (below the top or seal, its whole cipher or permutation), and leave the others real. Call a log of that hash's calls *good* if every proof that it supports decodes to passing children. For a file that passes the check, [`relSpread_end`](../../lean/shared/recursive-ledger/LedgerRules/ReleaseEnd.lean) and [`relY_end`](../../lean/shared/recursive-ledger/LedgerRules/SealPerBlock.lean) say that $Q$ classical calls produce a bad log with probability at most $Q\varepsilon+wQ^2/2^{256}$, up to a factor $(1+2^{-256})^2$. The batch adds $Q/2^{215}$.

| Level | $\varepsilon$ | $w$ | Classical bits | Quantum bits |
|-|-|-|-|-|
| top or seal | $2^{-132}$ | $1/2$ | 128.43 | 64.9 |
| batch | $2^{-136}$ | $5/6$ | 128.12 | 66.8 |
| V and S together, in the tower | $2^{-136}$ | $1/2$ | 128.49 | 66.9 |
| V and S together, under a seal | $2^{-136}$ | $3/4$ | 128.20 | 66.9 |
| history proof | $2^{-160}$ | $1/2$ | 128.49 | 78.9 |

The last column comes from quantum forms of the same steps ([hiding_and_lean.py](../../code/short-proofs/graded-tower-seal/hiding_and_lean.py)). For the tower, they allow queries to an ideal cipher in both directions ([`FinGI`, `FinHE`, `FinKE` and `qce`](../../lean/shared/recursive-ledger/TowerBytes/CipherCallerSteps.lean), the first with [`GSeal.qe`](../../lean/shared/recursive-ledger/TowerProofs/QuantumOpenCipher.lean)). The tower's figures hold beside $2^{80}$ classical calls, which alone put the bounds at up to $2^{-11}$, and near $2^{84}$ calls the bounds become vacuous. For the seal, Lean has only forward queries to a random function, with each call counted as a query ([`FinQRandom`](../../lean/shared/recursive-ledger/TowerBytes/OneAttackerQuantum.lean), like [`FinQThree`](../../lean/shared/recursive-ledger/TowerBytes/QuantumFunctionSteps.lean) for the tower).

These quantum forms are weaker than the step theorem. They give one direction of its inequality, on a uniform background, with the record read only at the end, and for the seal they bound only the weight of records that are not good. They count no time and are never added up, so the quantum figures of the main text are not in Lean.

### One attacker across the levels

Lean also chains the classical steps together ([`relSpread_one`](../../lean/shared/recursive-ledger/LedgerRules/OneAttackerSpread.lean) and [`relY_one`](../../lean/shared/recursive-ledger/LedgerRules/OneAttackerSeal.lean)). If one attacker calls all the real hashes and outputs a chain that a node accepts, its run induces a log for each level. The log holds the attacker's calls to that level's hash, and the calls that check the chain or the children decoded from the log above. When the logs are all good, witnesses exist for the chain, and the ledger's theorems hold for it up to a forged signature, or a collision or preimage of zero that a fixed program finds among the validator's calls, those of the notes, keys and device runs that the theorem names, and those of two decoded witnesses. Theorem 5(d) of [the specification](../systems/recursive-design-specification.md) draws the consequences for a node that accepts the blocks from genesis.

But the bounds above are for logs of an ideal hash, and these are logs of real calls. So the theorems make one assumption per level: *this attacker's real log is bad no more often than the log of some program in the ideal world,* where that program may make as many calls as the whole run. The chain then escapes the ledger's theorems with probability at most the sum of the steps' bounds.

This is a knowledge assumption about one run, and so differs from the heuristic of Appendix A. It comes close to assuming each step's conclusion. What the theorems add is that the steps fit together, from the bytes of a block down to the ledger.

The assumption also fails for some attackers. An attacker that replays a proof made by someone else, or that computes a hash in its own code, omits those calls from its log. The assumption is to be read as a claim about the logs an efficient extractor could recover, without a seed and without new replies from a device. The extractors in the Lean files are not bounded in running time, and there is no theorem that a real log is good.

The sum leaves out collisions, forgeries and the transparent pool, whose mints are assumed to be fresh, and it does not count calls of TurboSHAKE128. If we add generic collision terms for the ledger's two hashes, it reaches 1 at 127.1 bits for the tower and 127.2 for the seal, against 127.1 and 127.3 in Appendix A.

A node that syncs from compacted proofs gets the same results, with the bound on anchors. Here [`relSpread_syncA`](../../lean/shared/recursive-ledger/CompactSync/QuorumSyncEnd.lean) and [`relY_syncA`](../../lean/shared/recursive-ledger/CompactSync/CompactSealSync.lean) are the steps, and [`relSpread_oneA`](../../lean/shared/recursive-ledger/LedgerRules/OneAttackerSpreadSync.lean) (for chains in which every block carries a top) and [`relY_oneA`](../../lean/shared/recursive-ledger/LedgerRules/OneAttackerSealSync.lean) are the sums.

### What the check misses

The check shows soundness only. A wallet verifier's program with extra constraints can pass it, and then refuse honest proofs. So completeness rests on regenerating the file from its source, as does the absence of BLAKE2b from the circuits. The seal's protocol is complete on paper, up to its stops and for wallet proofs that pass their programs, by Theorem 4 of [its analysis](../recursion/masked-wallet-aggregation.md), and Lean has part of this, under two further tests (Section 7 there). The check also leaves open some bytes of the tags that the step theorem takes as fixed.

The theorems invoke no axioms beyond Lean's three standard ones. The check indexes its hash tables by Lean's built-in `mixHash`, which is opaque to the kernel, so the theorems hold whatever it returns. The check runs compiled, which means we also trust Lean's compiler and runtime and the programs that feed it, along with the hashes having been transcribed correctly, a point we tested on vectors. For a discussion of this trust, see Section 6 of [the page on machine checks](../systems/proof-tower-machine-checks.md). The theorems concern Lean's verifiers. Any other verifier can be compared with them only by tests. These theorems do not address tickets, the tests of salt and cap, or upgrades.

Lean also formalizes parts of Appendix C. [`fed_coins`](../../lean/zero-knowledge/masked-proof-hiding/MaskedHiding/ChainGoodCoins.lean) states Theorem C.1 for any circuit with eight public words whose forms read only data rows, a class that includes S and the graded tower's V. The proof of Lemma C.0 handles on paper the four extra public words of the seal's V. [`hideS`](../../lean/shared/recursive-ledger/TowerZeroKnowledge/ProductTreeListPhase.lean) and [`zkS`](../../lean/shared/recursive-ledger/TowerZeroKnowledge/MaskedTopZeroKnowledge.lean) cover the first claim of Theorem C.6 up to the first commitment level, the second with a simulator that runs the prover on another table, which satisfies the constraints but need not match the list. Both assume conditions on the format's sizes. They also assume that the program's pads are unconstrained and that nothing else reads them. [`hide_img`](../../lean/shared/recursive-ledger/HidingJoin/ImageHiding.lean) relates such theorems to circuit files that pass two checks, with the pads named by the second check's advice (see Section 9 of [the theory of graded towers](../recursion/graded-proof-towers.md)). [`hideZ`](../../lean/shared/recursive-ledger/HidingJoin/HidingAllFormats.lean) proves zero knowledge for released views of the seal's oracle proof, up to the eighth fold, for files that pass the seal's check. Part 6 of [the supplement on masked proofs](../zero-knowledge/masked-proof-hiding-completeness.md) records the differences between the first three and the statements on paper, and which parts of Theorems C.3 and C.4 Lean covers. Theorem C.5 exists only as a sketch, while Theorem C.7 is proved on paper.

### Lattice signatures in the batch

Appendix E of [the either-order signing page](../keys/either-order-signing.md) describes a variant that verifies lattice signatures inside the batch. This variant adds a separate check, `okM`, which [passes as compiled code](../../code/keys/either-order-signing/lane/check.out) on the one-message and many-message files. For files that pass that check with the short tower's margins, [Lean proves bounds for the classical steps](../../lean/recursion/graded-proof-towers/) at the top, the batch and V (`OneFin`): 128.43, 128.08 and 128.15 bits respectively. By `safeI`, the batch stays sound for V round by round in such files, whatever program checks the signatures, with the same round error as without it. `OneY` and `EndM` add up the steps under a knowledge assumption at each level, but do not reach the ledger. The heuristic additionally assumes that the added programs compute no oracle within their code. The check fixes only the interface of the signature program, so it is silent on spend authority.

## Appendix E. The signer

Spend authority rests on a signature that nobody sees. The device holds a seed and signs, and it proves nothing. The host then proves, in S, that two signatures verify. So we want a scheme that needs no state and takes few hash calls to verify in a circuit. Its length matters much less, since it never goes on chain.

Our two signers are both versions of the SPHINCS+C of [Kudinov, Hülsing, Ronen and Yogev](https://eprint.iacr.org/2022/778), instantiated with BLAKE3. [The short tower's signer](../signing/stateless-hash-signer.md) uses 16-byte hash values. At that width it stays below 127 bits, not enough against the grown quantum attacker of Appendix A. [The wide signer](../signing/recursive-hash-signer.md) uses 24-byte values, and on its page are the scheme with its circuit, the quorum rule and two theorems. The first, Theorem A′, reduces forgery to properties of the actual BLAKE3; the second, Theorem B′, treats BLAKE3 as a random function of its full input. The bound on theft calls for more than these two theorems, and this appendix provides what is missing: a sharper tail for many keys, a version of Theorem B′ for attackers that make calls to BLAKE3's cipher, and the keys that hosts generate.

| | Short tower's signer | Wide signer |
|-|-|-|
| signature, in bytes | 16,736 | 29,436 |
| hash calls to verify it | 1,348 | 1,663 |
| classical and quantum bits, with BLAKE3 a random function | 126.99 and 62.49 | 151.98 and 74.99 |
| the same, with its cipher ideal on a slice | no theorem | 151.99 and 74.95, with idle bound $2^{-57}$ |

The bit figures concern forgery under any one of $2^{30}$ keys with 256-bit seeds, no key signing more than $2^{64}$ messages. Classical figures above 128 bits exceed BLAKE3's target, so they describe only the model, as [the page on hash modes](../systems/hash-modes.md) explains. Wide values need wide seeds: with 128-bit seeds, both signers fall to 97.99 classical and 47.99 quantum bits, because a generic search may hit any one of the $2^{30}$ seeds.

### The game and the table

The attacker is given every public key together with its public parameter $P$, and may request signatures from each key up to that key's limit. The limit counts all clones of a device together, and nothing enforces it. As the game proceeds it may also *corrupt* keys, and corrupting a key hands the attacker that key's seed. It succeeds by producing a signature under an uncorrupted key on a message that this key never signed, and $\mathrm{Adv}$ denotes the probability of success. Requests to the signer are classical even in settings where hash queries are not.

Each key consists of twelve layers of Merkle trees with one-time keys as leaves, stacked over $2^{64}$ instances of FORS, the few-time scheme from SPHINCS+. Each instance holds 26 trees of 256 leaves. The digest of a message selects an instance, its *index*, and one leaf per tree to open. Every hash call begins with an address recording where in the key the call belongs. Even though no one computes all of it, a key in this way determines a *table* with an input and an output at each address. The input at an address is its *message*, and the output is its *value*. Just two parts of the table must stay secret, namely each chain of a one-time key before the point at which that chain is opened, and the secrets of those FORS leaves not yet opened. Everything else is treated as public. An address is an *edge* if its value is public while its message is not. Lemma 2′ on the wide signer's page shows that an accepted signature exhibits a second input for the public key, a second message for a public value, a preimage at an edge, or a message digest that selects only opened leaves.

The verifier accepts a message digest only if it *passes*, meaning that its 11 test bits are 0. The signer looks for such a digest by ranging over randomizers $R_j(m)$, for $`j<2^{16}`$, and counters $`\gamma<256`$. A list of digests *covers* a digest when the list opens all 26 leaves selected by that digest. For each key $u$, sample a list of uniformly distributed passing digests, one per message the key may sign, and define $f_u$ as the fraction of all passing digests covered by that list. The main term of Theorem B′, for $U$ keys, is

```math
e_2=\mathbb{E}\max(2^{-152},U2^{-256},2^{-11}\max_uf_u).
```

### Many keys

Once $2^{64}$ signatures have been made, an index has signed once on average. Roughly one index in nine million has signed ten or more times, though, and those indices account for most of the covered digests. Moreover, the attacker may choose the unluckiest among $U$ keys, so bounding the mean of $f_u$ does not suffice. We handle the very busiest indices through their mean, and prove that the sum over the remaining ones is concentrated.

**Lemma (cover, many keys).** Let each of $U$ keys have a list of at most $2^{64}$ uniform passing digests. Let $\pi_g$ be the Poisson distribution of mean $1+2^{-20}$, and put $w_g=\pi_g(1-(1-1/256)^g)^{26}$ and $X=\sum_gw_g$. For $g_0\ge 1$ and $y>0$, put $\theta=(g_0/256)^{26}$, $s=2^{64}y/\theta$ and $x_0=X(e^y-1)/y$. Then for every $x\ge 0$,

```math
\mathbb{E}(\max_uf_u-x)^{+}\le U\Big(\sum_{g>g_0}w_g+\frac{e^{-s(x-x_0)}}{es}+e^{-2^{22}}\Big).
```

*Proof.* We bound $\mathbb{E}(f_u-x)^{+}$ by the bracket, and sum over $u$. Draw a Poisson number of digests, of mean $2^{64}(1+2^{-20})$. That number is below $2^{64}$ with probability under $e^{-2^{22}}$, and otherwise the longer list covers at least as much. The covered shares $Y_I$ of the $2^{64}$ indices are now independent, and an index with $g$ draws has mean share $w_g/\pi_g$. The indices with $g>g_0$ give the first term.

For the others, $`Y'_I=Y_I[g\le g_0]`$ is at most $\theta$ and has mean at most $X$. By convexity, $`e^{yY'_I/\theta}\le 1+Y'_I(e^y-1)/\theta`$. Multiplying over the indices gives $`\mathbb{E}\exp(s2^{-64}\sum_IY'_I)\le e^{sx_0}`$. Now use $z^{+}\le e^{sz}/(es)$. ∎

At $x=2^{-141}$, $g_0=28$ and $y=1.6$, the bracket is below $2^{-187.8}$ ([signer_and_lines.py](../../code/short-proofs/graded-tower-seal/signer_and_lines.py)). So for $2^{30}$ keys, $e_2\le 2^{-152}+2^{-168.8}$, and what sets the bound is the 152-bit digest that a one-time key signs. The wide signer's own page uses a second moment, which gives $2^{-158.7}$ for the second term and the 151.98 bits of the table above. The sharper tail is what keeps the bound near 152 bits up to $2^{34}$ keys, in the table below.

### The signer on the cipher's slice

Theorem B′ treats a whole BLAKE3 input as one point. But the low ends of Appendix A are for an attacker who calls the cipher inside the hash, in either direction. That attacker sees the 256-bit chaining values between blocks, and can make two of them collide in $2^{128}$ calls. Can the bound still have 152 bits?

It can, because a forger has to land on a value that a key has fixed, and a collision among its own values helps little with that. The delicate case is an input of many blocks, where the forger may pass through chaining values of its own before it aims at a target. But the input starts with an address. So by tracing the blocks back, we learn which one value the last block has to hit. Collisions make the trace ambiguous, yet as long as no three values collide, a last block has fewer than $2^{15}$ possible targets. That still leaves 177 of a value's 192 bits.

**Notation.** We follow the pages on [the short tower's signer](../signing/stateless-hash-signer.md) and [the wide one](../signing/recursive-hash-signer.md). Write $\mathsf{vk}$ for a public key, $\mathsf{id}$ for the identifier and $`V_{\mathsf{a}}`$ for the value at an address $\mathsf{a}$, and put $p=2^{-256}$. The hash $H$ is BLAKE3 of $P$, $\mathsf{id}$ and the rest of the input, all in one chunk. Keyed BLAKE3 is $\Lambda$. Under the seed, on two inputs, it gives $P$ and two keys: $K_1$, for the table's secrets, and $K_2$, for the randomizers.

The uses of $H$ come in eight *types*. Type 1 is a chain step, 2 hashes a one-time key's chain ends, 3 is a tree node, and 4 is the digest that a one-time key signs. Types 5 and 6 are a FORS leaf and node, 7 hashes the FORS trees together, and 8 is the message digest. After the block that holds $P\Vert\mathsf{id}$, type 2 takes 15 blocks and type 7 takes 10. All the others take one.

**The slice.** A call of BLAKE3 runs a cipher, whose key is the 64-byte block. The cipher's input is a chaining value $\mathsf{cv}$, a constant, a counter, a length and flags. From the result $y=(y_0,y_1)$, the call outputs $\mathsf{lo}=y_0\oplus y_1$ and $\mathsf{hi}=y_1\oplus\mathsf{cv}$, and $\mathsf{lo}$ becomes the next chaining value. Our slice holds the following points, for every $\mathsf{cv}$.

| Honest use | Counter | Length | Flags |
|-|-|-|-|
| first block of $H$ | 0 | 64 | 1 |
| inner block of $H$ | 0 | 64 | 0 |
| last block of $H$ | 0 | 40, 56 or 64 | 10 |
| first block of $\Lambda$, with the key as $\mathsf{cv}$, which gives a *subkey* | 0 | 64 | 17 |
| *output block* of $\Lambda$, with the subkey as $\mathsf{cv}$ | below $2^{16}$ | 8 | 26 |

The first four rows are taken under every block. The last is taken only under the block that holds the 64-bit word 1, with which every input of $\Lambda$ ends. So the slice has density $\nu\le 2^{-239.9}$.

**The game.** All parties run in the ideal world of Appendix A, and $\mathsf{id}$ is a constant. The seeds are independent, uniform on 256 bits, and enter only $\Lambda$. Key $u$ has a cap of $Q_u\le 2^{64}$ messages, fixed in advance. Every key keeps its cap, and a corrupted key is asked for no more signatures.

Now $T$ counts the queries and $C$ the calls that are backward or on the slice. That includes the verification of the forgery and all other honest hashing. The signer's own calls are free, as are those that repeat the verification of one of its signatures.

**Theorem (cipher form of Theorem B′).** Take this game with $U$ keys, and let $f_u$ be the covered share for a list of $Q_u$ digests. Put

```math
n_1=\sum_u\min(2^{69.6},2^{13.9}(Q_u+1)),\qquad n_2=\sum_u\min(2^{68.9},2^{9.1}(Q_u+1)),
```

and suppose that $\sum_uQ_u\le 2^{105}$ and $n_1\le 2^{110}$. Put

```math
\epsilon_1=5Up,\qquad\epsilon_2=p\sum_uQ_u,\qquad\epsilon_3=2^{-176},\qquad\epsilon_4=\mathbb{E}\max(2^{-152},n_1p,2^{-11}\max_uf_u),
```

and $\lambda_i=\epsilon_i+\nu+10Up$ and $h=(n_1^2+n_2^2+2Un_1+5U^2)p/2$. Then for every background,

```math
\sqrt{\mathrm{Adv}}\le 2T\sum_{i\le 4}\sqrt{\lambda_i}+\Phi+\sqrt{C\sum_{i\le 4}\lambda_i+h},
```

where $\delta=(T+C)\sqrt{128p}$, $\eta=2.01(T+C)p$, $\delta_1=4T\sqrt{\eta}+4.3\sqrt{(T+1)C\eta}$ and

```math
\Phi=\delta+\delta_1+\big(1+2(\delta+\delta_1+\sqrt{\eta})\big)(2T+\sqrt{C})2^{-95.9}.
```

At $T=0$ we also have

```math
\mathrm{Adv}\le C\Big(\sum_{i\le 4}\lambda_i+2^{-177}+\nu\Big)+C^2n_12^{-437}+C^3p^2/5+h.
```

The first three $\epsilon_i$ are for guessing a secret, the fourth is for hitting a target, and $\Phi$ is for the inputs of many blocks. The numbers $n_1$ and $n_2$ bound the honest chaining values and subkeys. Two of those may coincide with no help from the attacker, which gives the idle bound $h$. With the cover lemma, [we compute](../../code/short-proofs/graded-tower-seal/signer_and_lines.py) the following.

| Keys, with $2^{64}$ messages each | Classical bits | Quantum bits, beside $2^{72}$ calls | Idle bound |
|-|-|-|-|
| $2^{30}$ | 151.99 | 74.95 | $2^{-57.3}$ |
| $2^{34}$ | 151.97 | 74.8 | $2^{-49.3}$ |
| $2^{40}$ | 146.3 | 72.0 | $2^{-37.3}$ |

The first row stands if we add $2^{46}$ keys with $2^{20}$ messages each. So short a list has $`\mathbb{E}f_u<2^{-251.9}`$, and the largest of these shares is at most their sum, which, times $2^{-11}$, adds under $2^{-216}$ to $\epsilon_4$. With a uniform background, the theorem also gives a bound for an ideal cipher, at the cost of the terms in Lemma 1 of [the theory of the short tower](../recursion/short-proof-tower.md). That lemma counts all queries and calls, including the free ones and those off the slice.

*Proof.* Four hops hide what the attacker should not be able to find, and then a compressed oracle deals with the long inputs. Each hop uses Lemma 3 of [the page on the short tower's signer](../signing/stateless-hash-signer.md). Suppose that two worlds agree off a hidden set, and that in the later world each query, if measured, and each counted call lies in that set with probability at most $\lambda$. Suppose also that the free calls miss the set. Then the hop costs $2T\sqrt{\lambda}$ outside the root and $C\lambda$ under it. The signer is part of the game, and the free calls that repeat a verification do miss our hidden sets, since signing releases their points.

Start from a uniform function $f_0$ on the slice. To *overwrite* some points is to give them independent uniform values in place of $f_0$'s. This keeps the distribution, as long as the points are distinct. To *hide* them is to answer the attacker as if we had not, until they are *released*. Corruption releases all the points of a key.

A *tie* is any of the following: two equal seeds, $K_1$, $K_2$, $P$ or $\mathsf{vk}$; two equal subkeys among the at most $n_2$ drawn below, under seeds, $K_1$ or $K_2$; two equal members of the set $\mathcal{C}$ below, which has at most $n_1$; or an honest last block of type 2 or 7 whose $\mathsf{lo}$ is a $\mathsf{vk}$. A tie counts as a win and halts the run, which only removes branches. Once all these values are drawn independently, ties cost $h$.

*Hop 1: the keys.* Overwrite the first blocks of $\Lambda$ under each seed, $K_1$ and $K_2$, and the two output blocks under the seed's subkeys. Overwrite also the point of $P_u\Vert\mathsf{id}$, whose $\mathsf{lo}$ we call $k_u$. The game reads the rest from $f_0$. Hide all these points but the last. To find one, a point must hold one of $5U$ chaining values that nothing has read, which gives $\epsilon_1$. These are the seed, its two subkeys, $K_1$ and $K_2$ of each key.

*Hop 2: the messages' subkeys.* Now only the signer reads the subkey of $K_2$ for a message $m$. So we may draw $Q_u$ such subkeys first, and give the $j$-th to the $j$-th new message. Overwrite their output blocks and hide these, which gives $\epsilon_2$.

*Hop 3: the randomizers.* Now only the signer reads those blocks, so we may index them by the message, as $R_j(m)$ for all $m$. Overwrite type 8 at $(k_u;R_j(m),\gamma,m)$, for $`j<2^{16}`$ and counters $`\gamma<256`$. We use one uniform function of the point for this, so that equal randomizers do no harm. Hide these points until $m$ is asked. A point fixes $u$ and $m$, and must then meet one of $2^{16}$ values of 192 bits, which gives $\epsilon_3$.

*The tables.* Draw each key's list of $Q_u$ digests in advance, as in Theorem B′. The lists fix the *paths* through the layers that can ever be signed. Go through the top tree and the trees on those paths, from the bottom up. Overwrite their output blocks under subkeys of $K_1$, all their one-block calls (at type 4, for all counters) and every block of types 2 and 7. A one-time key off the paths never signs. Give it no message and the digits 0, so that Lemma 2′ ends there, at the last step of a chain.

Let $\mathcal{C}$ hold all the $k_u$ and all the inner chaining values just drawn. A path has 512 one-time keys with 28 inner values each, 18 more inner values at type 7, and at most 539 subkeys of $K_1$. A whole key has under $46.5\cdot 2^{64}$ inner values and $28.1\cdot 2^{64}$ such subkeys. With one subkey of $K_2$ for each message and the seed's two, these counts give $n_1$ and $n_2$. Add $\mathcal{C}$ to the public data. Release the points of $P_u\Vert\mathsf{id}$, and the blocks of types 2 and 7, whose messages are public.

*Hop 4: the targets.* Give each point $x$ a set $Y(x)$ of target values, fixed by the public data.

- At flags 0 or 1, the targets are the values whose $\mathsf{lo}$ is in $\mathcal{C}$.
- At flags 10 under $k_u$, they are those of Theorem B′, for type 8 and for the addresses drawn: the covered digests, or the outputs that start with the address's public value.
- At flags 10 under the last inner value of an address $\mathsf{a}$, they are the outputs that start with $`V_{\mathsf{a}}`$.
- At flags 10 on a block that starts with the top address, under any $\mathsf{cv}$, they also include the values whose $\mathsf{lo}$ is a $\mathsf{vk}$.

Other points have no targets. To draw $f_0(x)$, first mark $x$ with probability equal to the density of $Y(x)$. A marked point gets a uniform target, and any other gets $Z(x)$, which is uniform off $Y(x)$. In the new world, answer all unreleased points by $Z$.

The hidden set $\mathcal{S}$ now holds three kinds of unreleased point: the marked ones, the honest ones of type 1 or 5, and the output blocks under subkeys of $K_1$. The last are found with probability at most $n_2p\le n_1p$. Marks, hidden messages and subkeys are never read, and are independent of the public data and of $Z$. So the mean probability of lying in $\mathcal{S}$ is at most $\epsilon_4+Up$.

*Backward steps.* So far we have counted forward points. In any hop, let the two worlds agree off a set $\mathcal{S}$ of forward points, and let each point lie in $\mathcal{S}$ with probability at most $\epsilon$, given all that the later world reads. The worlds answer a backward point $(k,y)$ alike, with two exceptions. The least preimage in the later world may lie in $\mathcal{S}$, which has probability at most $\epsilon$. Or $y$ may be the earlier world's value at a point of $\mathcal{S}$ under the block $k$. There are three kinds of such point.

A given point is marked and takes the value $y$ with probability at most $2^{-512}$, so marked points give $\nu$ in all.

The output blocks under subkeys of $K_1$ and $K_2$ number under $2^{122}$, so four of them share a $\mathsf{lo}$ with probability under $p$. Otherwise $y$ fixes $\mathsf{lo}$, which leaves at most three points, and through $\mathsf{hi}$ it then fixes their unread $\mathsf{cv}$. This gives $4p$.

Of the other hidden honest points, at most $5U$ share a block, and each has an unread half of its value. This gives $5Up$. So Lemma 3 applies with $\epsilon+\nu+9Up$, which in hop $i$ is at most $\lambda_i$.

*What is left of a forgery.* Take a win on key $u$, with no tie and no call in the hidden set. Any call whose value is a target is then a released point. The verifier's last call gives $`\mathsf{vk}_u`$, so it is the top point of key $u$. The first block of that hash therefore gives $k_u$, and the forgery uses the true $P_u$. At the one-block types, the cases of Lemma 2′ are calls in $\mathcal{S}$, as in Theorem B′.

There remains a second message for some $`V_{\mathsf{a}}`$ at type 2 or 7. Its first block that differs from the honest message has an honest chaining value of $\mathsf{a}$, but is not an honest point. It is not the last block, or it would be marked, and for the same reason its $\mathsf{lo}$ lies outside $\mathcal{C}$. So every later block has a $\mathsf{cv}$ outside $\mathcal{C}$ and is answered by $Z$, and the last one gives $`V_{\mathsf{a}}`$.

*Long inputs.* This is the situation of the step theorem: a chain of calls, like a transcript, ends in one that must be lucky, like a challenge. Fix all randomness but that of $Z$ on two kinds of point, which will be the cells of the record. *Class A* holds the points with flags 0 that are not honest, and such a cell's digest is its $\mathsf{lo}$. The *challenge cells* have flags 10, length 56 or 64, a $\mathsf{cv}$ outside $\mathcal{C}$, and no digest. Together they have density at most $3p$ under each block.

All other points are answered from the fixed randomness and the history. Count them as already called and as having no class, so that their terms vanish in the proof of Lemma 2 of [the theory of the short tower](../recursion/short-proof-tower.md). Compress each cell over the values off $Y(x)$, which scales densities by at most $1+2^{-140}$. Now pass to the *look-up run*, which answers backward steps from the record. It is within $\delta$ of the true one, by the step-by-step form of that lemma, remark (X3) in [the theory of graded towers](../recursion/graded-proof-towers.md).

In the terms of Section 3 there, a cell with $\mathsf{cv}$ outside $\mathcal{C}$ names $(\mathrm{A},\mathsf{cv})$, so the layout has $k=2$. The reader of a challenge cell follows at most 14 names, back to a cell with $\mathsf{cv}$ in $\mathcal{C}$. That value and its block give the address $\mathsf{a}$, and the bad values of the challenge cell are those that start with $`V_{\mathsf{a}}`$. The verifier's calls are in the record. So after a forgery, either two cells of class A share a digest, or a challenge cell has a bad value. Lemma 2(b) there bounds this, and with $\delta$ it gives $\Phi$. Along the whole chain of hops, the terms outside the root add up, as do those under it.

*No queries.* At $T=0$ the costs of the hops simply add. Pass to the look-up run, for $C\nu$, and sample $Z$ lazily. Three cells of class A share a $\mathsf{lo}$ with probability at most $C^3p^2/5$, and we halt if they do. Among the verifier's cells, from the first that differs, take the one whose first call came last, at its last position in the chain.

If that is the challenge cell, then at most $2+\ldots+2^{14}$ cells lay behind it when it was called. So it had under $2^{15}$ addresses to hit, which costs $2^{-177}$ per call.

If it is in class A, then its $\mathsf{lo}$ met one of the $1+\ldots+2^{13}$ chaining values at or behind a challenge cell whose output already started with some $`V_{\mathsf{a}}`$. There are at most $n_1/9$ addresses of types 2 and 7, and so at most $C(n_1/9)2^{-192}$ such challenge cells in the mean. In all, this case costs $`C^2(n_1/9)2^{-192+14}p<C^2n_12^{-437}`$. ∎

### Hosts' keys

A payment that spends no note still has an S proof, but there is no owner to ask for a signature. So the host signs, under an account made for that *plan*, or payment as laid out for approval. In the steps Draft and Close of [the specification](../systems/recursive-design-specification.md), the account's secret $\mathsf{sk}'$ comes from

```math
\mathsf{ck}=H_{\mathrm{ck}}(\mathsf{hk},z,w),\qquad\omega=H_{\mathrm{view}}(\mathsf{ck},o),\qquad\mathsf{sk}'=H_{\mathrm{coin}}(\mathsf{ck},\omega,\langle 2\rangle).
```

Here $\mathsf{hk}$ is the host's key, $z$ is a fresh 32-byte word, $w$ is the digest of the request to pay, and $o$ is the order of the plan's actions. The same $\mathsf{ck}$ supplies the rest of the plan's randomness. We want $\mathsf{sk}'$ to be safe even if all that is shown, as long as either $\mathsf{hk}$ or $z$ stays secret.

Lemma 7′(b) of [the page on the wide signer](../signing/recursive-hash-signer.md) extends Theorem B′ to keys that devices derive from their users' seeds. We add hosts to its game as follows.

- The three functions above are random on whole inputs. Hosts' keys are independent, uniform on 256 bits, and enter only $`H_{\mathrm{ck}}`$. A $\mathsf{ck}$ enters only $`H_{\mathrm{view}}`$ and $`H_{\mathrm{coin}}`$. An $\mathsf{sk}'$ plays the part of an account's $\mathsf{sk}$, and enters only the hash $\Psi_4$ that gives the signing seed.
- For each plan, the attacker names the host, $w$ and $o$. It either supplies $z$, or names a *drawn word* of that host, which may be new or used before. A drawn word is uniform on 256 bits, and only $`H_{\mathrm{ck}}`$ reads it.
- The attacker sees the public key, $\omega$, and the plan's other randomness: $`H_{\mathrm{coin}}(\mathsf{ck},\langle i\rangle)`$, $`H_{\mathrm{coin}}(\mathsf{ck},\mathsf{ck},\langle i\rangle)`$, $`H_{\mathrm{coin}}(\mathsf{ck},\omega,\langle i\rangle)`$ for $i\ne 2$, and $`H_{\mathrm{coin}}(\mathsf{ck},\cdot)`$ at longer arguments. It may name $o$ after seeing the values that do not depend on it, and each draft counts as a plan.
- The attacker may take any $\mathsf{hk}$, drawn word, $\mathsf{ck}$ or $\mathsf{sk}'$ at any time. If it holds both $\mathsf{hk}$ and $z$, the triple (host, $z$, $w$) is *open*. A plan's key is corrupt once its triple is open, or its $\mathsf{ck}$ or $\mathsf{sk}'$ is taken. If a new plan's triple is open or its $\mathsf{ck}$ is taken, the attacker runs that plan itself, and its calls count.
- Plans with the same host, $z$, $w$ and $o$ have one key, whose limit counts all the messages signed under it.

**Lemma (hosts' keys).** Fix bounds on the numbers of devices, accounts, hosts and plans, and let $N$ be their sum. Put $p=2^{-256}$. The bound of Lemma 7′(b) holds for all keys, those of plans included, at this $N$, with three more terms $Np$ beside its $\varepsilon_0$, $\varepsilon_1$ and $\varepsilon_2$, and with the idle bound raised by $4N^2p$.

*Proof.* Halt if two hosts' keys or two drawn words agree, if two of the game's values $\mathsf{ck}$, $\omega$ or $\mathsf{sk}$ agree, or if $\omega=\mathsf{ck}$. This costs at most $5N^2p/2+Np$. Then use Lemma 3 of [the page on the short tower's signer](../signing/stateless-hash-signer.md) three times.

First, overwrite $`H_{\mathrm{ck}}(\mathsf{hk},\cdot,\cdot)`$ by a function $G_a$ that is indexed by the host's name $a$, and hide it until $\mathsf{hk}$ is taken. A hidden point must hold one of $N$ unread keys.

Second, draw $N$ words in advance. At the word named $j$, overwrite $G_a(z,\cdot)$ by a function $`G'_{a,j}`$, and hide it until that word is taken. A hidden point must hold one of $N$ unread words. The game itself reads $G_a$ at the words that the attacker supplies, which makes at most $N$ more calls and costs $N^2p$.

Third, only the game now reads the $\mathsf{ck}$ of a triple that is not open. So draw $N$ values in advance, and give the $j$-th to the $j$-th new such triple. Overwrite $`H_{\mathrm{view}}`$ and $`H_{\mathrm{coin}}`$ at all points whose first argument is one of these values, indexing the new outputs by $j$ and the form of the other arguments. Hide them until the triple is open or $\mathsf{ck}$ is taken.

The arguments listed in the game are distinct. So the $\mathsf{sk}'$ of an uncorrupted key is uniform, independent of $\omega$ and of the randomness shown, and read by the game alone. Draw these values in advance too. They join the values $\mathsf{sk}$ in the proof of Lemma 7(b) for the short tower's signer, where a key that turns corrupt counts as one whose $\mathsf{sk}$ is taken. ∎

Take $2^{46}$ plans and hosts in all, with at most $2^{20}$ messages for a plan's key, beside $2^{30}$ devices with 256-bit seeds and $2^{30}$ accounts. The cover lemma handles the accounts' keys. A plan's list is so short that $`\mathbb{E}f_u<2^{-251.9}`$, and the largest of these shares is at most their sum, which, times $2^{-11}$, adds under $2^{-216}$ to $e_2$. So the bits of Theorem B′ do not move, and the idle bound stays under $2^{-160}$ ([signer_and_lines.py](../../code/short-proofs/graded-tower-seal/signer_and_lines.py)).

The lemma gives unforgeability on new messages. It does not ensure that a key signs only one, because the message also covers data that are chosen after the key. It takes $\mathsf{hk}$ as given, whereas the specification derives it from the account's viewing secret, so whoever holds that secret holds $\mathsf{hk}$. And it does not cover plans that hash $z$ or $\mathsf{hk}$ in any other way.

### What the bound on theft assumes of the signer

These bounds are for the signer alone. The bound on theft uses them although S computes the signer's hash, and so it assumes that this hash and those of key derivation may still be read as ideal. That is a further assumption, of a different kind from the hand-offs of Appendix A, and all our quantum figures for theft rest on it. The argument reads no history proof. So it shows that the devices approved spending the note, but not that the value they displayed was the true one.

For keys derived from users' seeds, Lemma 7′(b) needs the seeds to be independent of each other, of the attacker and of the hashes, and to enter nothing but the derivation in Section 5 of the page on the wide signer. Then, for $2^{30}$ devices and $2^{30}$ accounts, 192 bits of min-entropy in each keep 151.9 and 74.9 bits. It models the derivation, which begins with SHA-256, as random. The cipher form works on 256-bit seeds as given, and does not cover derived keys or the keys of hosts. Accounts' keys are derived, so the figures for theft against callers of the cipher, among them the low ends of Appendix A, assume that the form extends to derived keys. It is also stricter than Theorem B′ about the limit on signatures: as soon as any key exceeds its cap, its hypothesis fails for all keys. Because the message signed in the ledger is itself a 256-bit hash, collisions limit any classical use to 128 bits.

All the theorems assume that no one-time key signs more than once, and a fault or a second firmware build can break this. So a ledger must fix a single definition of the signer, which every build follows bit for bit. The device must also keep the host from mixing a word of its own into the randomizers, or the term $2^{-176}$ for guessing one becomes $2^{-112}$.

The theorems give neither strong unforgeability nor a single key for each signature. The message digest omits the public key, so anyone who has seen a signature can change one leaf of the top tree and get a *mirror key*, to which 31 in 32 of the honest key's signatures convert. This forges nothing under the honest key, and the bound on theft counts the mirror as corrupt. But if both keys enter a shared account, one member's signature fills two *seats*, or positions in the account's list of keys. The mirror must exist before the account is founded, which takes a reused account label or an exported test signature. The wallet's rules ask for fresh labels, which a stateless device cannot check. Hashing the key into the digest would repair this, and so would refusing two members with the same $P$. A proof of possession would not. Neither repair is part of the design: [the device's enrollment](../../code/systems/tower-specification/src/device.rs) asks of the other members' keys only that they rise, and so differ. Founding a shared account also rests on duties of its members that nothing enforces and no theorem covers (Appendix I of [the recursive design's specification](../systems/recursive-design-specification.md)). Section 7 of [the page on the wide signer](../signing/recursive-hash-signer.md) treats reuse and mirror keys in full, and says what Lean proves about the signer. The lemmas and the theorem of this appendix are proved on paper.

An account may need one or two members to sign. If it needs two, S checks that its two signatures come from seats in increasing order. A larger quorum goes through the *spread rule* (Section 6 of the page on the wide signer), which distributes up to 16 signers among the groups of a payment, two per group. Lemma 6″ there proves it sound. Lean's [`met_iff`](../../lean/shared/recursive-ledger/LedgerRules/SpreadEvidence.lean) writes the ledger's form of the rule out in numbers, which for two slots are the lemma's conditions, and the check of Appendix D ties the circuit to that form. The rule works only if all groups on a consensus branch use the same S, and an observer can narrow down the threshold from how many groups there are. The plan also fixes bounds on the signers' seats, so one silent member can force a new plan (Section 5 of [the page on honest provers](../systems/honest-prover-completeness.md)). The prover of S sees the members' keys, the account's policy and the signatures, and the prover of V sees none of them.

Another option is for S to verify [a lattice signature](../signing/stock-mldsa-proof.md). Devices that do their own proving are the subject of the pages on [hash-based key blinding](../keys/hash-key-blinding.md) and on [either order under recursion](../keys/either-order-under-recursion.md). Our circuit files hold the wide signer, and the bounds on theft and Lean's theorems on those files cover only that signer.

The hops above extend the approach of [Hashimoto, Ogata and Sakai](https://eprint.iacr.org/2025/115), who study hash-based signatures in the multi-user setting with adaptive corruption, against classical adversaries.

## Appendix F. Costs and published bounds

What do these proofs cost, and how much of their soundness rests on our own coding theorems? This appendix gives the measurements. It then sets our round errors beside those that published bounds give, and proves a lemma that narrows the gap a little.

### Measured costs

The times are for a Xeon Platinum 8488C, with real grinding. They come from [the tower's scripts](../../code/short-proofs/graded-tower-seal/proofs/README.md) and [the seal's](../../code/recursion/masked-wallet-aggregation/prototype/README.md). The figures measure our provers (the circuit digest leaves the prover open) and do not count tickets. The timed lists carry no bounds of their own, so every group is bounded by the last anchor of its table. The tower's times add the top's to those of its batches, and batches of one size are timed once.

**Seal versus tower.** These runs do not include *admission* (checking wallet proofs as they come in). *Delay* is elapsed time on eight cores. The figures are medians of warm runs of [the seal](../../code/recursion/masked-wallet-aggregation/prototype/summary.out), and of the tower on [one core](../../code/short-proofs/graded-tower-seal/proofs/costs1.out) and on [eight](../../code/short-proofs/graded-tower-seal/proofs/costs8.out).

| Groups | 16 | 32 | 64 | 128 | 910 | 4,096 |
|-|-|-|-|-|-|-|
| seal, kB | 85 | 91 | 103 | 114 | 152 | 171 |
| tower, kB | 95 | 95 | 96 | 95 | 101 | 128 |
| seal, core-seconds | 1.1 | 1.2 | 1.5 | 2.3 | 14 | 57 |
| tower, core-seconds | 2.2 | 2.2 | 2.4 | 2.6 | 6.7 | 24 |
| seal's delay, seconds | 0.23 | 0.25 | 0.28 | 0.41 | 2.1 | 8.8 |
| tower's delay, seconds | 0.42 | 0.44 | 0.46 | 0.52 | 1.0 | 3.6 |
| the same, for the top alone | 0.17 | 0.18 | 0.19 | 0.19 | 0.27 | 0.57 |
| seal's memory, GB | 0.4 | 0.4 | 0.5 | 0.8 | 4.9 | 18 |
| tower's memory, GB | 5.0 | 5.1 | 5.1 | 5.1 | 5.2 | 5.2 |

Up to 128 groups the tower's costs barely change, since even the smallest block must have a batch and a full top. The seal is cheaper at first and grows with block size. The last column has one seal for all 4,096 groups, past the specification's cap. That is also over four times the [923 payments with the default memo](../../code/systems/recursive-design-specification/bytes.out) that a block's $2^{21}$ bytes of bodies hold, so such sizes serve blocks without memos, larger blocks, or one proof over many blocks (Appendix B). Seals stop at 8,192 groups, where one is 188 kB. Tops continue to 12,288, 24,576 and 49,152 groups, at 139, 164 and 174 kB. A batch is never sent. Its size is 613 kB, and the short tower's is 581 kB.

**Cost of grading.** These timings include admission.

| Groups | 1 | 75 | 910 | 6,144 |
|-|-|-|-|-|
| short tower, kB | 96 | 96 | 101 | 126 |
| graded tower, kB | 95 | 96 | 101 | 128 |
| short tower, core-ms per group | 2,060 | 34 | 7.6 | 5.7 |
| graded tower, core-ms per group | 2,190 | 37 | 8.2 | 6.1 |

Grading adds little to the block prover's work. Once the smaller errors, the wide signer, the bound on anchors and the spread rule are all counted, the graded tower is [6 to 8% slower](../../code/short-proofs/graded-tower-seal/proofs/costs1.out) than the short one and at most 1.5 kB larger. Sizes vary by about 0.7 kB from proof to proof. Our block provers need AVX-512 with GFNI and VPCLMULQDQ.

**Wallet.** [V and S run](../../code/short-proofs/graded-tower-seal/proofs/wallet.out) in 129 and 124 ms on one core with AVX-512 and GFNI, compared with 99 and 102 ms for the short tower. Including the host's other work, a payment from recent notes finishes in 0.29 s, and one from two ten-year-old notes, with 2,033 entries in its history proof and small epoch trees, in 0.68 s.

**Node.** At the sizes of the first table, a node verifies a top in [3.2 to 4.1 ms](../../code/short-proofs/graded-tower-seal/proofs/costs1.out) and a seal in [3.9 to 5.7 ms](../../code/recursion/masked-wallet-aggregation/prototype/summary.out). Admitting a group by itself costs [4.6 ms](../../code/short-proofs/graded-tower-seal/proofs/wallet.out). Checked eight at a time, groups cost 0.58 ms each.

### Published bounds

Our proofs are sized by our own theorems on Reed–Solomon codes. What is left if we keep the same opened columns and the same grinding, but count bad challenges by published theorems? The table gives the bits of the weakest round that we count, rounded down. The published counts are chiefly those of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056), which in characteristic 2 reach the Johnson radius. The last column tunes the integers in such a count, by Lemma 5 of [folded openings](folded-tower-openings.md), as Section 6 there explains.

| | Our bounds | Published bounds | With tuned integers |
|-|-|-|-|
| history proof | 160 | 159 | 160 |
| batch, after its first commitment level | 136 | 116 | 119 |
| top, at the short tower's formats | 132 | 108 | 113 |
| seal, its 51 folded commitment levels | 132 | 108 | 112 |
| seal, the last commitment levels of its 19 formats | 132 | 76 to 84 | |
| wallet proofs | 136, or 132 in the short tower | 37 to 39 | |

The history-proof row comes from [the page on inner proofs](recursive-inner-proofs.md), the second and fourth rows from [levels.py](../../code/short-proofs/graded-tower-seal/levels.py), and the third row and the last from Section 6 of folded openings. Every commitment level is counted separately, and we supply the arguments that combine the levels. For the history proof and the wallet proofs, the published counts therefore guarantee less about the same protocols. For the batch, the top and the seal, we lack a proof that the levels compose under these counts, and their figures cover only part of the rounds.

The reason is that such a count leaves a list of candidate tables, where our analysis of the pins leaves one. The figures for the batch, the top and the seal's folded levels balance the folds against the opened columns, and charge nothing for that list. Theorem 1 of [folded openings](folded-tower-openings.md) deals with a list by one more challenge between levels, which the history proof draws and these three do not. The 76 to 84 bits of the seal's last levels, from part S3 of [its supplement](../recursion/masked-wallet-aggregation-layouts.md), do pay for lists, but leave out the round that draws the seeds, which we describe next.

The last two rows fall furthest because they use the [polynomial-multiplier test](reed-solomon-polynomial-multipliers.md), which works far beyond the Johnson radius. We take its notation from Sections 2 and 4 of that page. The prover commits to $w\ge 2$ rows $U_i$ over a field $B$, which should be polynomials of degree below $k$ on a domain $\mathcal{D}$ of $n$ points, and to a mask $U_0$. The verifier draws $r+1$ pairs of *seeds* $(\xi_j,\alpha_j)$ from a field $K\supseteq B$ with $Q$ elements. They define the multipliers

```math
z_i=\sum_{j\le r}\xi_j\alpha_j^{i-1}X_j,
```

where the $X_j$ are a basis of the polynomials of degree at most $r$. The prover's *response* is a polynomial $g$ of degree at most $d=k+r-1$. It should equal $U_0+\sum_iz_iU_i$, and $S(g)$ is the set of points where it does. After an inner protocol $\Pi$, the verifier opens a few random points, and checks that they lie in $S(g)$ and satisfy $\Pi$'s final equations $E_l$.

The analysis picks a threshold $A$. A response that agrees on fewer than $A$ points should be caught by the opened points. One that agrees on more should reveal the rows, unless the seeds were unlucky. So lowering $A$ helps the round of points and hurts the round of seeds, and the weaker of the two is what counts. Theorem 1(b) of that page, which Lean checks as `basic_powers_form`, uses all the seeds together, and lets the seal's V take $A=2{,}225$ out of 53,248 points. Unique decoding would need more than half the points. The published bounds also apply to one seed at a time, and a wallet proof's seeds have only 64 bits each and no grinding.

We extract more from the published bounds with two short arguments. Lemma 6 of [folded openings](folded-tower-openings.md) contains the first, a product over the seed pairs, and the second appears below. Both arguments also cover the proofs of the 81 kB variant of the recursive design, which conclude with the same test. The table's first three rows were produced by [seed_pairs.py](../../code/short-proofs/folded-tower-openings/seed_pairs.py).

| Bits per round | Wallet proofs | Recursive design, 81 kB variant |
|-|-|-|
| one seed pair, by unique decoding alone | 36 to 39 | 31 to 43 |
| one seed pair, also using counts up to the Johnson radius | 37 to 39 | 38 to 43 |
| product over seed pairs | 45 to 46 | 44 to 47 |
| lossy lines | 53 to 55 | 52 to 54 |
| Theorem 1(b) | 132 to 136 | 132 |

### Lossy lines

The seed $\alpha_j$ picks a word from the family $\sum_i\alpha^{i-1}X_jU_i$, which we call a *curve* of degree $w-1$ in $\alpha$. The seed is *good* if, whenever this word matches a polynomial on a large set, every $X_jU_i$ matches one on all of that set. This property is *mutual correlated agreement*. The product over seed pairs needs only one of the $\alpha_j$ to be good, which is almost certain. What then limits it is the matching seed $\xi_j$, which picks a word $u+\xi v$ on a line, and must be good in the same sense for $u$ and $v$.

This is a fragile thing to ask. Let $u$ and $v$ be polynomials, each with an error at the same point. One value of $\xi$ cancels the two errors, and so counts as bad. A thousand such points can make a thousand bad seeds, which costs ten bits. Yet each of those seeds gains the prover only one point. So we forgive the loss of $\lambda$ points. To be bad, a seed must then cancel more than $\lambda$ errors at once, and few seeds can do that.

Fix integers $`d<b\le A\le n`$ with $b^2>nd$ and $\eta=(A/n)^3-d/n>0$, and put $\lambda=A-b$. Take words $u,v\in K^n$. Call $\xi\in K$ *lossy-bad* if two things hold. Some polynomial $`P_{\xi}`$ of degree at most $d$ equals $u+\xi v$ exactly on a set $`S_{\xi}`$ of $A$ or more points. And every pair $(f,f')$ of such polynomials differs from $(u,v)$ on more than $\lambda$ points of $`S_{\xi}`$.

**Lemma (lossy line).** The number of lossy-bad $\xi$ is at most

```math
E_{\lambda}=\frac{1}{\eta}\Big(1+\frac{n-d-1}{\lambda+1}\Big).
```

*Proof.* We follow the proof of the cube-root bound, Lemma 4(i) of [the page on coding bounds](self-verifying-proof-coding.md). Let $M\ge 1$ values be lossy-bad, and draw three of them, $\xi_1,\xi_2,\xi_3$, uniformly and independently. By convexity, the mean size of $`S_{\xi_1}\cap S_{\xi_2}\cap S_{\xi_3}`$ is at least $A^3/n^2$. So it exceeds $d$ with probability at least $\eta$.

Now fix $\xi_1\ne\xi_2$, and let the line $f+Zf'$ pass through $`P_{\xi_1}`$ and $`P_{\xi_2}`$. The set $T$ on which $(f,f')=(u,v)$ contains $`S_{\xi_1}\cap S_{\xi_2}`$. If the three sets share more than $d$ points, then $|T|>d$ and $`P_{\xi_3}=f+\xi_3f'`$. Such a $\xi_3$ has at least $\lambda+1$ points of $`S_{\xi_3}`$ outside $T$. But a point outside $T$ satisfies $u+\xi v=f+\xi f'$ for at most one $\xi$. So at most $(n-d-1)/(\lambda+1)$ values of $\xi_3$ qualify. Since $\xi_1=\xi_2$ has probability $1/M$, we get $\eta\le\big(1+\frac{n-d-1}{\lambda+1}\big)/M$. ∎

[Ben-Sasson, Goldberg, Kopparty and Saraf](https://eprint.iacr.org/2019/336) and [Zeilberger](https://eprint.iacr.org/2024/1843) prove related bounds at the same radius, for any linear code.

For the seal's V at $A=19{,}290$, the lemma's count is about $2^{22}$ with no loss, and about $2^9$ if we give up nearly half of the $A$ points. We can afford that, because the test needs only enough points to recover the rows and to force the final equations. Write $`\deg^{*}E_l`$ for the degree of such an equation once denominators are cleared. The price is that the extractor no longer knows which points of $S(g)$ to trust, and so has to list-decode.

**Proposition (composition on lossy lines).** Take $b$, $A$ and $\lambda$ as in the lemma. For each curve of degree $w-1$, let at most $E_c$ challenges be bad for [mutual correlated agreement](johnson-correlated-agreement.md), at degree bound $d$ and agreement $b$. Let $`b>\deg^{*}E_l`$ for all $l$. Then Theorem 2 of [the page on polynomial multipliers](reed-solomon-polynomial-multipliers.md) holds for $\mathcal{D}'=\mathcal{D}$, with an extractor that list-decodes at agreement $b$ in place of its linear solver. The seeds have error

```math
\epsilon_1=E_{\lambda}/Q+(E_c/Q)^{r+1},
```

the rounds of $\Pi$ are unchanged, and $\Theta=A-1$. That is, the points have error $q(A-1)$, the largest probability that they all fall in a fixed set of $A-1$ points.

*Proof.* We start as in Lemma 6 of [folded openings](folded-tower-openings.md). Call $\alpha_j$ bad if it is bad for the curve $\sum_i\alpha^{i-1}X_jU_i$. These bad sets are fixed by $U$, and the seeds are independent, so all $r+1$ are bad with probability at most $(E_c/Q)^{r+1}$. Otherwise take the least $j$ with $\alpha_j$ good, and fix all the seeds but $\xi_j$. Then $U_0+\sum_iz_iU_i=u+\xi_jv$, where $u$ is fixed and $v=\sum_i\alpha_j^{i-1}X_jU_i$.

Unless $\xi_j$ is lossy-bad, each response with $|S(g)|\ge A$ has a set $T\subseteq S(g)$ that omits at most $\lambda$ points, and on which $v$ is a codeword. Since $|T|\ge b$ and $\alpha_j$ is good, $X_jU_i=P_i$ on $T$, for polynomials $P_i$ of degree at most $d$.

There may be several pairs $(j,P)$ whose equations hold on all but $\lambda$ points of $S(g)$. Take the least in some fixed order, with its set $T$. The equations are homogeneous over $B$. So we can write $(X_j,P)$ in a $B$-basis of $K$, and take the first component $(D,P')$ with $D\ne 0$. This gives fractions $\varphi=P'/D$ over $B$, of the degrees that Theorem 2 allows, with $DU=P'$ on $T$. They depend only on $(U_0,U,z,g)$, and so are fixed before $\Pi$ starts. If they do not read as a witness, use $\Pi$'s bad sets for $\varphi$.

Suppose that the accepted tuples of points have probability above $q(A-1)$. Then at least $A$ points of $S(g)$ pass, and so at least $b$ points of $T$ do. As $`b>\deg^{*}E_l`$, each $E_l(X,\varphi)$ is zero, and as in the proof of Theorem 2, $\varphi$ reads as a witness unless a challenge was bad.

The extractor finds all the pairs $(j,P)$, one row at a time. Since $b^2>nd$, the algorithm of [Guruswami and Sudan](https://doi.org/10.1109/18.782097) list-decodes each word $X_jU_i$ in polynomial time. Lemma 3 of [the page on coding bounds](self-verifying-proof-coding.md) bounds the number of partial tuples that must be kept. ∎

We apply this to the eight shapes in Section 6 of [folded openings](folded-tower-openings.md), with $Q=2^{64}$ and $b=\lceil 1.05\sqrt{nd}\rceil$, which exceeds $`\deg^{*}E_l`$ in all of them. Part 2 of [the theorem on mutual correlated agreement](johnson-correlated-agreement.md), at $m=10$, gives $`E_c<2^{44}`$. There are about a hundred pairs of seeds or more, so the second term of $\epsilon_1$ is negligible. The table shows the weaker of the rounds of seeds and of points, with grinding counted at the points ([signer_and_lines.py](../../code/short-proofs/graded-tower-seal/signer_and_lines.py)). The last four rows are the last commitment levels of [the recursive design's four shapes of proof](../recursion/self-verifying-proof-format.md), whose Seal is not this page's seal.

| Proof | $n$ | $A$ | Bits on lossy lines | By the product over seed pairs |
|-|-|-|-|-|
| short tower's V | 51,200 | 16,627 | 53.5 | 45.6 |
| short tower's S | 51,200 | 17,304 | 54.1 | 45.8 |
| seal's V | 53,248 | 19,290 | 55.0 | 46.1 |
| seal's S | 55,296 | 19,904 | 54.8 | 46.0 |
| Pool | 131,072 | 26,557 | 52.8 | 44.6 |
| Seal | 229,376 | 44,333 | 53.1 | 44.2 |
| Big | 16,384 | 6,848 | 54.2 | 47.3 |
| Mid | 43,008 | 12,345 | 53.8 | 46.0 |

This route cannot pass 64 bits, since it still rests on one seed $\xi_j$. Even at 64 bits a round, wallet proofs bear only $2^{31}$ queries, far fewer than honest work alone hands their level. So at these sizes the quantum bounds of Appendix A are vacuous without Theorem 1(b) of the multiplier test, and at 55 bits a round the classical sums reach 1 by $2^{55}$ calls.

## Appendix G. Without a fixed depth

As a point of comparison, Lean handles the 16 circuits of the recursive design itself with the method of Appendix D. The theorem [`rec_chainP`](../../lean/shared/recursive-ledger/RecursiveGate/RegistryTestEnd.lean), Theorem 5(c) of [the specification](../systems/recursive-design-specification.md), starts from a mechanical check of the circuits with the ledger's parameters, a chain that Lean's verifier accepts, and a collision-free log of real hash calls on which extraction works. That is, each proof met on the way down yields an assignment, no fold loses a false claim, the descent ends, and every history proof and sync service's proof in the log decodes. From these it concludes that the ledger's safety theorems apply, up to a collision, a preimage of zero, or a preimage of the *simulation trapdoor*, a public constant that the design uses for zero knowledge. Not every such outcome comes with a program that finds it.

The theorem is about soundness, for one chain from the empty state on one test network, with the wide signer, one account per payment, constant issuance and no forks or upgrades. It takes signing devices to follow their rules, and bounds no probability. Its clauses on devices are for approvals that meet the hypotheses of the specification's Theorem 6, among them the user's test of the screen. They hold up to a forged signature or enrollment tag, a lost key or a failed decapsulation, and the security of the signatures is a separate question.

Lean takes the log as given, at any size. To bind an attacker, it must list the calls of the provers and of an efficient extractor, which has no device's seed and gets no new reply from a device. As in Appendix D, the assumption about the log almost amounts to the conclusion. With a fixed depth, by contrast, the descent ends by construction, and the assumptions are phrased so that the per-step bounds sum to a figure in bits. [The page on the design's machine checks](../systems/recursive-machine-checks.md) and Section 8 of [its proof format](../recursion/self-verifying-proof-format.md) treat this in full.

[The page on twins](../recursion/proof-cycle-twins.md) proves extraction at any depth for non-succinct relatives of these circuits, which send their hash calls along for the verifier to check against a random oracle. It holds against classical attackers. It assumes correct circuits that are fixed in advance and, for two of the four twins, a uniform trapdoor constant. For the real circuits that is evidence, and extraction remains an assumption.

That theorem leaves a question about upgrades. The proofs name their circuits by a hash, the *registry key*, which does not cover the ledger's parameters. So one would like an upgrade that changes only parameters to keep the key, and with it the proofs that wallets have cached. But the theorem needs each consensus branch to have a circuit digest of its own, and takes that digest to be the registry key. It therefore allows only one set of parameters per key.

**Question (shared keys).** Does the theorem extend to branches with distinct circuit digests that share one registry key, given a trusted map from digests to keys?
