# Relaying merged proofs: three rules that fail and four limits that hold

When anyone can merge proofs, a miner should not have to download them all. In our [prime design](../systems/prime-design.md), which keeps Tachyon's layout on hash-based recursive proofs, each payment leaves its wallet with a *wallet proof* of 128 kB. At three payments per second, that comes to 29 MB for each 75-second block. A stranger can [merge those proofs](../../07-recursion.md) into one of 128 kB, and a miner that took merged proofs could skip almost all of the downloading and most of the proving.

Can a peer-to-peer network deliver this saving under attack? We want a *relay rule*, a policy for passing on payments and proofs, under which miners take merged proofs without the wallet proofs behind them, and a flood pays in fees for the work that it wastes. This goal is our own. The one that we take from Tachyon, that [anyone can aggregate](../../goals.md#r26), does not ask miners to go without wallet proofs.

We have neither found such a rule nor proved that none exists. The proofs do their part: a merge may drop any payment, so one bad payment need not spoil the rest. The network is harder. Three rules devised for this note, run on a simulated network of twenty nodes, each fail. Under the most developed one, when nobody attacks, merging reduces a miner's traffic about twentyfold at three payments per second and ninefold at seven, leaving aside the payments' own data. But the rule falls to attacks that pay nothing. A variant with random links comes closer. Against it, our attacks with small payments go over the bar of Appendix A only on a network with no merger: by a point at three payments per second, which is within the spread of the seeds, and sevenfold at seven. At seven it also fails that appendix's side tests in two runs with no attack. We also prove four simple limits, which show what a rule is up against without ruling one out.

## One bad payment in a merge

A payment has a *body*, the public data that go on chain. The prime design hashes the public values of the payment's *bundle*, its shielded part, into one 32-byte *word*. A *stamp* is a proof together with the list of words that it covers, made at some *anchor*, a point in the chain's history. A wallet proof is a stamp on one word. Validators recompute a stamp's list from the bodies that it covers in the block, so the list must match them exactly.

Suppose that a *merger*, a node that volunteers to merge, makes one stamp for 225 payments. At the prices that we assume in Appendix A, this takes 26 core-seconds. One of the payments belongs to an attacker, who now sends miners a *rival*, a second payment that spends the same note. Once a miner has chosen the rival, the stamp lists a word that cannot go in its block. If nobody could remove that word, the whole merge would be lost for the price of one fee.

The prime design lets anyone remove it. A merge takes one or two stamps and outputs a stamp on any of their words. Dropping words in this way is a *cut*, and at the same prices it repairs the stamp in 2.3 core-seconds.

Cuts are sound because each word is true alone. Balance and signatures are checked bundle by bundle, before each is hashed into its word, and no later step opens a word. So if we follow a body's word down through any tree of merges, we arrive at a proof of that bundle by itself, which owes nothing to its neighbors. Theorem M1, in Appendix B, proves this given the witnesses of the steps, and barring a collision or a zero output of the hash.

Cuts have a price, which is that anyone can drop a merger's own bundle from the merger's stamp. And a long list proves little, since anyone can prove, at no fee, *junk* words that belong to no body.

## What it means for a flood to pay

Appendix A turns the goal into a game on a simulated network of twenty honest nodes: four miners, three mergers and thirteen *relays*, which check payments and pass them on. Its prices are assumed, and it models no real network. It also assumes a *roll*, a public list of addresses that are costly to obtain, so that nodes can tell an old peer from a fresh one. The attacker joins with addresses of its own: one listed address at *level 1* and seven at *level 2*, besides some unlisted ones.

All costs go into one currency. A *point* is one proof's bytes moved, or 0.15 core-seconds of work, or one small payment waiting for 75 seconds, or the fee $m$ of such a payment.

Each kind of cost has an *allowance*. If $n$ payments are mined per block, a miner may move $0.2n$ points and prove $0.7n$. The other allowances keep a rule from shifting too much onto relays, mergers or wallets, or from making payments wait. The *damage* is the total excess over the allowances, per block.

An attacker that pays $F$ points in fees per block may do damage up to the *bar*, $4F + n/10$. At three payments per second $n$ is about 225, so an attack that pays nothing breaks a rule if it does more than about 22 points of damage.

## Three rules

The figures in this section come from [our simulator](../../code/wallets/merged-proof-relay/README.md) of the game. They are means over six or twelve seeds, in points per block, and are for three payments per second unless we say otherwise. A run with no attack is *quiet*. The quiet runs ([quiet.out](../../code/wallets/merged-proof-relay/quiet.out)) cover both of the game's rates, mute attackers, a reorganization, a change of mergers and a network with no merger. The 36 *standard attacks* ([standard.out](../../code/wallets/merged-proof-relay/standard.out)) are fixed scripts at levels 1 and 2: floods of payments, rivals, raised fees, invented offers and merged stamps that are stalled, refused or padded.

### Fetch everything

Our [recursive design](../systems/recursive-design.md), whose proofs the prime design uses, comes with a rule for a node's *pool* of pending payments, in Appendix G of [its specification](../systems/recursive-design-specification.md). A node accepts a merged stamp only over payments that it already holds. So miners still fetch every wallet proof, and exceed their allowances even in quiet runs. The busiest moves 376 points against 45, since it also serves proofs to its peers, and proves 452 against 157.

One might hope that this caution at least buys safety. But in 18 of the 36 standard attacks, the damage that the attacker adds is by itself over the bar. At level 2 it adds 94 points just by linking to the miners and fetching proofs from them, and about 1,270 by pushing a proof that the pool refuses.

### Let old peers vouch

A miner that fetches no wallet proofs cannot tell a real payment from an invented one, so it cannot tell which merger's stamp is worth fetching. Relays can tell, because they check the wallet proofs. Our main attempt, the *vouching rule* of Appendix C, lets miners borrow their judgment.

Relays and mergers send miners a short summary of each payment, its *head*. A miner takes a head as *vouched* once most of its old peers have sent it. Each merger keeps one running stamp, and offers miners short ids for the words in it.

About every ten seconds a miner fetches one stamp, choosing by turns the one that best covers the vouched payments still waiting and the one that brings the most fees. After a single check, it pools the bodies under that stamp. It joins the stamp to its own and cuts the words that it does not want. For payments that the mergers leave waiting, it falls back on wallet proofs. So a miner either fetches wallet proofs or trusts that most of its old peers are honest.

Cuts keep the miner's work predictable. Let the miner keep a fetched stamp that is at its own anchor, with no other work pending. Unless a block comes or the pool changes, the proof for a block is then about 5 core-seconds away at the game's prices, however many of the stamp's words are junk or outdated (Lemma T, in Appendix C).

When nobody attacks, this works well. Here is the load on the busiest miner, not counting the bodies, which it downloads in any case.

| | Bytes | Proving |
|-|-|-|
| Allowance | 45 | 157 |
| Vouching rule | 11 | 66 |
| Vouching rule, with no merger on the network | 227 | 650 |

At seven payments per second the rule's two figures for bytes are 52 and 492. At three, the bodies, fetched once each, would add about 5 points to both figures, and bring their ratio from about 20 down to 15 ([figures.out](../../code/wallets/merged-proof-relay/figures.out)).

With no merger a miner must do everything itself, so the game lifts the miners' allowances there and their load is not counted as damage. The rule keeps within every allowance in the game's quiet runs. It fails two of them on the side tests of Appendix A, both at seven payments per second, where more arrives than blocks hold. With no merger, too many payments are late and too many raised fees are passed over, and with a reorganization slightly too many are late (413 per block against 411). At one payment per second, which is below the game's rates, it exceeds the allowances for proving at miners and mergers.

The saving goes to miners. Relays still carry every wallet proof, wallets upload theirs 1.3 times on average, and each merger proves everything, about 580 points per block, without pay. The rule also gives up part of open merging. Miners accept only listed mergers, a merged stamp travels just one hop, and a miner adds proving steps of its own to whatever it mines.

We have proved no bound on the rule's load or on what an attack must pay, and 13 of the standard attacks go over the bar. We also varied scripts that use only bodies of the smallest size, took the worst of each family on three seeds, and ran it again on twelve others ([tuned.out](../../code/wallets/merged-proof-relay/tuned.out)). The game treats ids and the tags of keys as unique, so its runs leave out attacks that give two payments one id or two keys one tag; Appendix C gives the cost of finding such a pair. In these runs the rule breaks in three ways.

- **Crowding the links.** Nodes link to the longest listed addresses first, so a few old relays serve most proofs. At level 2 the attacker lists its seven addresses as mergers. They take up the miners' links, so the relays spend their own links on the miners and keep only two for the oldest relays. The attacker also asks the honest mergers for every proof until they may serve no more. The old relays then carry the rest, and the damage is 107 against a bar of 22, with no fee paid. If the attacker's addresses were the longest listed, which the game excludes, they would take all the links between relays and mergers, and the damage would be about 1,900.
- **Keeping the miners slow.** With no merger on the network, miners speed up once offers stop. One listed address prevents this by posing as a merger and serving a true stamp on two payments every 20 or 30 s. At seven payments per second the damage is 279 against 40, about seven times the bar, with no fee paid. It varies widely with the seed, and was about 1,100 on the three seeds of the search. At three payments per second it is 8 against 22.
- **Large payments that are never mined.** This standard attack needs large bodies, and so lies outside the goal's levels. The attacker serves miners small payments under its own stamp, and hands relays large rivals of them, which fill the pools until the small ones are mined. It does about 2,030 points for fees of 21, against a bar of 109. The recursive design's rule has the same fault, though there the attack adds only 119 points to its damage.

Two changes show where the rule is tight. If nodes link to random old addresses, crowding does no damage at three payments per second, whenever the attacker was listed, nor at seven with mergers on the network. At three payments per second our attacks with small bodies then stay far under the bar, except for those that keep the miners slow. These do 9 to 15 points in the tuned runs, and one standard attack does 23 against 22, though it is over the bar on only two of its six seeds. That attack also fails the side test on late payments (6.8 per block against 5.4). At seven, the slow miners still cost 285, and the same two quiet runs fail. The second change concerns a limit in line 19, under which a miner with two blocks' worth of payments fetches no more wallet proofs. Without it the worst attack of that family does 61 against 40, but miners move 115 points against 79 in a quiet run at seven payments per second.

The tuned families also include payments proved at older anchors, each of which could force a gather, a lift and a join of its own. Lines 8 and 12 admit only two anchors and one extra group per block, and these attacks stay under the bar.

### Never cut

Our third rule never drops a word. A merger extends one stamp, by joins, on up to a block's worth of payments, and refuses rivals of them. When a block mines one of them or a rival, it starts again from wallet proofs. A miner mines one merger's list whole, with a second proof for the wallet proofs that it has fetched. Links, pools and rounds are those of the vouching rule.

This rule fails without an attacker. While mergers rebuild, or once their lists are full, miners fall back on wallet proofs. In a quiet run they move 60 points against 45, and the damage is 18, or 77 with a reorganization and about 2,400 at seven payments per second. The attacks on links and on slow miners work here too. Since the rule with cuts also fails, the runs do not settle whether relay needs cuts, though they show what cuts save.

## Four limits

Could it be that no rule works? The four propositions below are not tied to any one rule. But each either needs a hypothesis that the game lacks or is too weak at the game's numbers.

### Paying the mergers

Mergers do most of the proving, so one would like consensus to pay them. But a proof that hides how it was made also hides who helped. Before mining a stamp, a miner can [*rerandomize*](../../08-zero-knowledge.md) it, by proving it once more with fresh randomness. The miner then *wraps* the result into a final proof, the form that goes in a block.

**Proposition B1 (the chain cannot enforce pay for merging).** Fix the chain so far, and the next block's bodies, its anchor and the grouping of the bodies into final proofs. Let the miner cut each stamp to the list of its group and rerandomize it. Let the rest of the block, including the wraps and the header, be computed from the rerandomized stamps, the fixed data and fresh randomness, independent of all else. Assume that rerandomizing hides: for any two histories of merging, these stamps, which have the same lists and anchor, are jointly within statistical distance $\varepsilon$. Then a payout between 0 and $P$ that is computed from the chain up to that block has the same expectation, to within $\varepsilon P$, whoever merged.

*Proof.* The block is computed from the fixed data, the rerandomized stamps and independent randomness, so the two histories give chains within distance $\varepsilon$. The expectations of a function with values in $[0, P]$ then differ by at most $\varepsilon P$. ∎

Corollary 10 of [what one recursive step hides](../zero-knowledge/proof-cycle-node-hiding.md) gives such hiding for the released steps of the recursive design's 81 kB variant, jointly and under its assumptions on the circuits and provers, with an $\varepsilon$ that includes the probabilities that an earlier step fails. It needs true randomness, and the miner must have checked each stamp. Section 4 of [the page on their coding](../short-proofs/self-verifying-proof-coding.md) carries it over to the 128 kB proofs used here, by a proof on paper and under the same assumptions for their circuits. Apart from those probabilities, $\varepsilon$ is then at most $2^{-116.0}\sqrt{g}$ for $g$ stamps, or $2^{-113.9}$ for the 18 whose final proofs fit in a 2 MB block ([figures.out](../../code/wallets/merged-proof-relay/figures.out)).

A prover that expands a seed hides only computationally, under the further hypotheses of Theorem 11 of the first page. The proposition then holds with $\varepsilon$ the advantage of one distinguisher, which submits the stamps of both histories, receives the rerandomized stamps of one, finishes the block, computes the payout $x$ and accepts with probability $x/P$. Its time includes the wraps and the header's proof of work.

A merger might leave a mark among the bodies instead, by adding a bundle of its own. But a miner can cut that word as it rerandomizes. At the game's prices this is free if a cut or join was due anyway, and otherwise costs at most 1.53 core-seconds more.

Some kinds of pay remain possible. A willing miner can tip, and a wallet can sign pay into its body. Since the proposition fixes the chain so far, it also leaves room for pay for a merge that an earlier block records, though that pay cannot depend on whether the miner used the merge. The proposition does not cover claims made in later blocks. The vouching rule uses none of these, and the game does not ask that mergers be paid.

### Saving fetches

A merged proof saves a fetch only when an early payment waits for a later one.

**Proposition B2 (saving costs waiting).** Suppose that a merge takes $p$ seconds, and that a miner pools every payment within $W \ge p$ seconds of its release by the wallet, under a proof that the miner has fetched. Then payments released more than $W - p$ apart enter under different proofs. If releases form a Poisson process of rate $\lambda$, then in the long run, compared with one fetch per payment, the fraction of fetches saved is at most

```math
1 - \frac{1}{1 + \lambda (W - p)}.
```

*Proof.* The proof that admits a payment released at time $t$ exists by $t + W$, so it lists only payments released by $t + W - p$. Pick the first payment, then the first one released more than $W - p$ after it, and so on. These all need different proofs. The gaps between them have mean $W - p + 1/\lambda$, against $1/\lambda$ between consecutive payments. ∎

At the game's rates the limit is mild. The allowance of $0.2n$ asks a miner to save four fifths of its fetches, and at $\lambda = 3$ the bound permits that once $W - p$ is $4/3$ of a second.

### Offers from strangers

A fee deters a flood only if it gets paid. In the prime design, a shielded body carries no signature that can be checked outside the circuit; only inputs from the transparent pool, Zcash's public coins, do. If bodies hide their contents perfectly, then anyone can invent one that looks real and promises any fee, and a node finds out only by fetching the proof.

**Proposition B3 (no fee backs an unchecked proof).** Suppose that a node has $N + 1$ fresh links, of which one is honest and $N$ are the attacker's. Suppose that the honest link is uniform among them, that their offers look alike, so that nothing but a fetch singles it out, and that the attacker answers every request with an invalid proof. If the node fetches $q$ proofs from these links, it gets the honest one with probability at most $q/(N + 1)$. The attacker pays nothing, since its invented bodies are never mined.

*Proof.* Until the node asks the honest link, that link is uniform among those not yet asked, given all that the node has seen. So it is equally likely to come at any of the $N + 1$ places in the order of asking. ∎

Where fresh addresses are unlimited, a node therefore needs at least one link that is old, costly or chosen. The roll is a source of such links, though we have proved it neither necessary nor sufficient. In the game the attacker's addresses are limited, and at level 1 five bans end this attack.

### A split network

Suppose that some relays keep offering a miner payments that no merger's stamp covers. Perhaps the mergers are censoring those payments, and the miner should fetch them. Or perhaps the relays are hiding them from the mergers, just to make the miner fetch. An attacker can make the two cases look the same.

**Proposition B4 (two sides look alike).** Split the listed relays and mergers into a set $X$ that contains every merger and a set $Y$ of relays, and suppose that the attacker can hold either, with the dates on the roll, the links and the provers that honest nodes would have there. In world 1, $X$ is honest and the attacker runs the rule on $Y$. In world 2, $Y$ is honest and the attacker runs the rule on $X$. In both, the attacker refuses links from the other side, and acts as if its own attempts to link to that side were refused. Then all that miners and wallets see has the same distribution in the two worlds.

Suppose also that relays are too slow to merge, that a share $s$ of the $n$ payments per block is handed only to $Y$, and that miners fetch wallet proofs for a fraction $t$ of these. Then in world 1 the miners together move at least $tsn$ points for them, and in world 2 there are at least $(1 - t)sn$ payments that honest relays hold but that wait until wallets send them again. The attacker pays no fee in either.

*Proof.* In both worlds the same code runs on $X$ and on $Y$, with no link between them, so $t$ has the same distribution in both, and the bounds hold in each run for its own $t$. Until it is sent again, a payment handed only to $Y$ can reach a block only if a miner fetches its wallet proof. ∎

The share $s$ depends on where the rule tells wallets to hand in their payments. If sixteen addresses are split evenly, it is $1/10$ for three distinct random addresses, $0.42$ under line 3 of the vouching rule, and 0 if wallets always include a merger. Whenever $s > 0$, such an attacker forces a rule to make payments wait, have miners fetch, have relays prove, or trust one side.

The proposition's first bound is a sum over the miners, while the game meters the busiest (G1, in Appendix A). With four miners it forces only $tsn/4$ on the busiest. At $s = 0.42$ this is at most $0.105n$, under the allowance of $0.2n$. If each miner fetches the same proofs for itself, then each moves $tsn$, which is over the allowance once $ts > 0.2$.

The game's attacker, moreover, cannot play both parts, since it has at most 7 listed addresses, against 16 honest relays and mergers. Nor does the game blame a rule for the delay to payments that wallets handed only to the attacker.

## An open problem

Is there a rule that wins the game? Two control rules suggest that the allowances are within reach at three payments per second. One is the vouching rule with access to the simulator's state: nodes refuse the attacker's addresses, and miners know which heads are real. It passes the quiet runs and all 36 standard attacks. The other has miners trust a single merger, and fails only the runs in which mergers leave or are absent. The vouching rule with random links comes near at that rate, against our scripts only. At seven payments per second neither control goes over the bar where it did not before. But the first fails a side test in three of the standard attacks and the second in two more than before. Both also fail one in the quiet run with a reorganization, and the first in the one with no merger. The controls have faced only these scripts.

Or is there a barrier? It would be a proof, with the game's numbers as parameters, that every rule fails in expectation, while some rule fails only the miners' allowances. The second condition makes sure that it is the miners' saving that cannot be had. The reference rule of Appendix A is a candidate. At three payments per second it exceeds only the miners' allowances in the standard attacks with small bodies, but we have no proof that it always does, at either rate. A barrier for the game without cuts would show that cuts are needed.

A winning rule would still have more to face. The game leaves out scale, large bodies in the attacker's hands, an attacker that mines, expiry, the boundaries between epochs (periods of a few days), miners that deviate, and what peers learn about payments. Nor does it test strangers merging a stamp again, taking it apart or attaching it to another transaction.

## Related work

[Tachyon's documentation](https://github.com/tachyon-zcash/tachyon) discusses merging and unmerging, caching, and transparent aggregates. A merge with cuts is like the subset mutation in the mutable batch arguments of [Goyal](https://eprint.iacr.org/2024/737), which turns several batch proofs into one for any subset of their statements.

[Garoffolo, Kaidalov and Oliynykov](https://eprint.iacr.org/2024/099) design Snarktor, a decentralized service that merges proofs and pays its provers on chain. Their provers are registered, and each merged proof carries a record of who is owed for it, so the design lies outside the hiding hypothesis of Proposition B1. Their Section 5 is the closest to our goal. It passes on base and merged proofs unchecked, and deters floods by a deposit: the sender signs the proof and locks a sum, which it loses if the proof is shown to be invalid. This gives an offer the backing that it lacks in Proposition B3, but needs accounts on chain, which a rule of our game may not add.

Earlier, [Bonneau, Meckler, Rao and Shapiro](https://eprint.iacr.org/2020/352) had block producers pay the provers of Mina's tree of proofs, by a fee request that a signature of knowledge binds to each proof. [Bearer et al.](https://eprint.iacr.org/2024/1189) separate building a block from proposing it in the Espresso network, and [Wadhwa et al.](https://eprint.iacr.org/2025/194) design inclusion lists that resist censorship among rational parties.

For our logged design, which records merges in a public log, [the page on pools and floods](pool-relay-flooding.md) outlines another way to lighten a miner's load, by pulling whole templates from agreed peers.

## Appendix A. The game

The game takes its moves from [the builder variant of the prime design](../systems/prime-consensus-rules.md), at assumed prices.

1. **Bodies.** A body has a transaction id, a 32-byte word, a fee, and a size of $u$ *units* of 2,272 bytes. It also has $2u$ *keys*, one for each note that it spends, and bodies that share a key are rivals. Anyone can make a body, but only its owners can prove it.
2. **Stamps.** A stamp is an ideal proof of 128 kB, of a list of words at an anchor. A wallet proof has one word.
3. **Moves,** priced in core-seconds. Checking a stamp against its words costs 0.017. A *step* costs 0.77, and makes a wallet proof, rerandomizes a stamp or *lifts* it to a newer anchor. Cutting one stamp, or joining two at the same anchor and dropping any words, costs 0.77 up to 50 words and 2.3 beyond. Gathering $j \ge 2$ wallet proofs at one anchor costs $7.5 + 0.082j$, or $0.77(j - 1)$ by joins in pairs if that is less, and a single one takes a step. These prices include the masking that the variant's rule N4 asks for. A wrap costs 0.37 and gives a final proof of 107 kB, which cannot be merged again.
4. **Honest blocks** take up to 500 units of bodies that the miner holds. Their proofs, at most two on average, are wraps of moves that the miner made itself and never released. So a miner cannot mine a public stamp as it is.
5. **Parties.** The honest nodes are 4 miners, 3 mergers and 13 relays. Each has 100 Mbit/s with delays of 50–250 ms, 8 outbound and 32 inbound links, and 1 GB of memory. It has one core for checks, and a prover that makes one move at a time, on two cores if the move is a gather. Each address on the roll declares its role once. Blocks come 75 s apart on average. A random miner finds each one, with the last template that it has closed, or with none if a block has since spent one of its keys. The block reaches every node at once.
6. **Wallets** make three or seven payments per second, and pay $m$ per unit. The size $u$ is 1, 2, 4, 16 or 64, with probabilities 0.95, 0.035, 0.012, 0.002 and 0.001. As in [the recursive design's specification](../systems/recursive-design-specification.md), a wallet sends a payment again four blocks and 30–90 s after its last try, to another address. It then doubles the fee, up to $4mu$, if one of those blocks held over 436 units.
7. **Rules.** A rule is a program for each role, covering links, messages, refusals, pools, moves and templates. It gives a wallet up to three addresses at which to *hand in* a payment. It adds no move, no condition on blocks and no pay. Parties share no state, and each acts on its own view of the network.
8. **The attacker** is adaptive, and knows the rule, the roles, the graph and the chain. It reads its own links (10 ms, 1 Gbit/s), may lie and stall, and has 4,000 notes and 300,000 messages. At level 1 it has one listed address, four others, 1,000 hand-ins per block and ten cores. At level 2 it has seven listed addresses, 128 others per block, 4,000 hand-ins per block and forty cores. At levels 1u and 2u its real bodies have one unit. Its listed addresses join the roll after the honest nodes and well before the run. Its cost $F$ is its fees that are mined, per block, counting the blocks that drain the pools after a run. Its addresses, notes and cores are not charged.
9. **Costs.** A point is one stamp's bytes moved, 0.15 core-seconds, one unit waiting for 75 s, or a fee of $m$. The bytes of bodies take time on a link but are not metered. Bytes on the attacker's links, and checks of what they carry, count only at miners, though they take time everywhere.
10. **The reference run.** Each run is compared with one on the same payments, delays and blocks, under the *reference rule*: nodes link at random and fetch every wallet proof, nobody else merges, and a miner gathers its wallet proofs every 10 s. In it, ordinary wallets send those of the attacker's bodies that were mined. The attacker's listed addresses are shut there or, if the attacker takes hand-ins, *mute*: they take them and pass nothing on. Per block, $n$ payments are mined in the reference run and $a$ arrive, with the attacker's mined units added.

A run has three blocks to warm up, twenty that are metered and ten to drain the pools, each group at uniform times within its span. Eight costs are metered, in points per block: bytes and proving at each of miners, relays and mergers, the wallets' costs, and waiting. Costs and allowances are averaged over the seeds before they are compared. A rule meets the goal if the following hold at levels 1u and 2u.

- **G1 (light miners).** The busiest miner moves at most $0.2n$ and proves at most $0.7n$.
- **G2 (no shifting of the load).** The allowances for bytes and proving are $2.5a$ and $0.2a$ at relays, and $3a$ and $3a$ at mergers, read on the mean or on half the worst, whichever is larger. On uploads, new proofs and raised fees, wallets spend at most what they do in the reference run, plus that run's uploads once more.
- **G3 (service).** Waiting exceeds the reference run's by at most 10 s per unit. There are three *side tests*. Late payments (375 s), and raised fees that are passed over, each number at most $F + n/100$ more than in the reference run; as many bodies of 64 units are mined; and 1 GB suffices. A raised fee is passed over if it is 60 s old when a block takes a lower class and leaves it out. Quiet runs at both rates keep within every allowance, pass the side tests and mine at least $0.97n$ payments, also when level 2's addresses are mute or shut.
- **G4 (price).** Against every attacker of the level, the damage is at most $4F + n/10$, and the side tests hold.
- **G5 (open entry).** The same holds if all the mergers leave and new ones join. Miners' bytes then count from the third block, and their allowance for proving is $n$. With no merger at all, miners' costs are unlimited and the 10 s of G3 become 30 s.
- **G6 (reorganization).** The same holds when two blocks above the anchors are undone and three empty ones take their place, with miners' allowances of $0.3n$ and $n$. The share of the undone payments that are mined again before their wallets resend them is at most 0.02 below the reference run's.
- **G7 (leakage).** Line 4 is kept. The attacker's share of the hand-ins is at most twice its share of the listed relays and mergers, and no node gets more than 20%. The rule lists what peers see that they would not see under the reference rule.

The prices of a step, a check and a wrap agree with [the times measured](../systems/prime-measured-costs.md) on one core with GFNI, for a prototype of the prime design itself: 0.8 s, 17 ms and 0.4 s. Other moves differ there. A released merge of two proofs takes 1.6 s for up to 128 payments and 2.8 s beyond. And 910 wallet proofs reach a block proof in 42 s, where line 3 charges 82 core-seconds for the gather. A payment from a note over 18 epochs old takes more than one step. The runs use the prices of line 3 only.

We set the point at 0.15 core-seconds so that, at three payments per second, a miner that proves everything itself even once fails G1. Gathering 225 wallet proofs costs 173 points, against an allowance of 157. All our rules hand payments in at random addresses and close a template from a move of the miner's own, as G7 asks. Under the rules that use the roll, everyone sees each node's role, and a miner sees which payments a merger's stamp lists. A merger sees which of its bodies a miner asks for, and a relay which wallet proofs.

## Appendix B. Why cuts are sound

We use the steps in Section 4 of [the builder variant of the prime design](../systems/prime-consensus-rules.md), and its rules C4, C5, N2 and N5. A list of words is named by a Merkle root, hashed with the list's kind and depth, and $\operatorname{mem} L$ is the multiset of nonzero words in the list $L$.

Let a body $b$ have $k$ *actions*, each a spend or an output. From $b$, a validator computes its *roots*: $d_1, \dots, d_k$ for the actions, $f$ for the fee, and an approval root for each action and for the fee. Each kind of root is a hash under its own tag. The roots form a canonical list $A_b$, and the body's word is $`H_{\mathsf{wd}}(A_b)`$ (rule C5). The steps build the same list from below.

- An $\mathsf{Act}$ holds a list of action roots and their net value modulo $2^{72}$. It starts from a single action, and two can be added.
- FeeJoin checks that an $\mathsf{Act}$'s net value is $\mathsf{vBal} + \mathsf{feemax}$, the bundle's public balance plus its fee cap. It adds the fee root to the list and outputs $\mathsf{Bun}(a, A)$, an unclosed bundle with list $A$ at anchor $a$. (We leave out the field that orders its approvals.) FeeStart makes a $\mathsf{Bun}$ with no actions and all amounts zero.
- AuthWalk adds approval roots to an $\mathsf{Auths}$ list once the signatures have been checked, and AuthJoin adds that list to a $\mathsf{Bun}$'s.
- Close turns $\mathsf{Bun}(a, A)$ into a stamp on the one word $`H_{\mathsf{wd}}(A)`$. Anyone can run FeeStart and then Close, which gives a junk word.
- Gather turns one or two stamps at anchor $a$, with lists $L$ and $R$, into $\mathsf{Stamp}(a, Y)$. It checks that $\operatorname{mem} Y + \operatorname{mem} D = \operatorname{mem} L + \operatorname{mem} R$, where the prover chooses the list $D$ of dropped words.
- A lift changes only the anchor, and Id changes nothing.

A *derivation* is a finite directed acyclic graph of that variant's steps, with their witnesses, in which every child is the output of a step. Circuits fuse these steps, and by rule N5 they hold no trapdoor. If they meet that page's rules (X1)–(X4), its expansion lemma turns their witnesses into a derivation of the stamp that rule C5 names, barring a collision, an output of zero or a slip of a multiset test.

**Theorem M1 (a word is true alone).** Take a derivation of $\mathsf{Stamp}(a, Y)$ and a body $b$ whose word, as rule C5 computes it for the epoch of $a$, lies in $Y$. Unless the hash calls of the derivation and the validator include a collision or an output of zero:

1. the derivation contains $\mathsf{Bun}(a', A_b)$ for some anchor $a'$, and lifts from $a'$ to $a$;
2. the values of $b$'s spends, less those of its outputs, equal $\mathsf{vBal} + \mathsf{feemax}$ over the integers, where an action's kind and value are those under its root in the derivation, and $\mathsf{feemax}$ is the amount there under $b$'s fee-cap word; and
3. each approval root of $b$ was added by an AuthWalk.

Close and the same lifts then derive the stamp on $b$'s word alone. The same holds for [the steps of the prime design itself](../systems/prime-design-rules.md), where the transaction id in the action and fee roots is $b$'s own, and the value $w$ of the fee note, which may also hold change, takes the place of $\mathsf{feemax}$.

*Proof.* Two openings of one list, or a Merkle path and an opening, either agree or show a collision at the first preimage where they differ. So $\operatorname{mem}$ is well defined.

Walk down from $\mathsf{Stamp}(a, Y)$. Id and the lifts keep the list. At a Gather, $\operatorname{mem} Y \le \operatorname{mem} L + \operatorname{mem} R$, so the word lies in a child's list, and we go there. (The prime design's step Keep is a case of Gather, and Shut is a form of lift.) The derivation is finite, so the walk ends at a Close, where $`H_{\mathsf{wd}}(A) = H_{\mathsf{wd}}(A_b)`$ and hence $A = A_b$. This proves the first claim.

Below that Close, the steps Id, lift and AuthJoin lead by their left child to one FeeJoin or FeeStart. So $\operatorname{mem} A_b$ is the sum of one $\mathsf{Act}$ list (empty, for FeeStart), one fee root and some $\mathsf{Auths}$ lists. By induction, $\mathsf{Act}$ lists hold only action roots, and $\mathsf{Auths}$ lists only approval roots added by AuthWalk. Tags do not collide, so the fee root is $b$'s, the $\mathsf{Act}$ list is $d_1, \dots, d_k$, and the rest are $b$'s approval roots. This proves the third claim.

For the second claim, note that the fee root hashes $\mathsf{vBal}$ and the fee-cap word. It has only one opening, so FeeJoin or FeeStart computed $b$'s word and used $b$'s $\mathsf{vBal}$, and the $\mathsf{feemax}$ in its witness is the amount under that word. If the step is FeeStart, then $k = 0$ and both amounts are zero, and the claim holds. Otherwise, unfold the derivation of the $\mathsf{Act}$ into a tree. Each leaf adds one root to the list and its signed value to the net, so there are $k$ leaves. A root has only one opening, so the leaf with root $d_i$ adds the signed value of action $i$. FeeJoin checked the balance of these values against $b$'s amounts, modulo $2^{72}$. Every amount is at most $`\mathsf{MAX} < 2^{51}`$ in absolute value and a list holds at most $2^{13}$ words, so $`(k + 2)\,\mathsf{MAX} < 2^{71}`$ and the balance holds over the integers.

Finally, the fee root depends on the anchor's epoch, but the stamp on $b$ alone has the same anchor $a$, so the validator computes the same word for it. ∎

So merging proves nothing that separate stamps would not, and dropping words is sound. The theorem takes the witnesses as given, whether a classical or a quantum prover made them. It does not cover their extraction, or whether circuits enforce the steps, singly or fused.

One point in those circuits needs care. If Gather's equation is tested by comparing random products, then the challenges must bind $D$, as rule N2 requires. A list chosen after the challenges has more freedom than the field has elements, and could be picked to make a false equation pass. The prime design itself tests the equation without challenges.

Gather opens all its lists in full, so it pays even for the words that it drops. A step could instead look only at the words that it keeps.

**Proposition M2 (picking words).** Add a step Pick, which takes 1 to 64 stamps as children, where other steps have at most two, and outputs $\mathsf{Stamp}(a, Y)$. Each child is at anchor $a$, or is lifted to it along ticks in the step's witness, as in that page's rule (X3)(b). The step opens $Y$ in full, and shows by a Merkle path that each nonzero word of $Y$ lies in some child's list. Then a derivation that uses Pick can be turned into one of the same stamp without it, unless their hash calls include a collision or an output of zero. Theorem M1 applies to the result.

*Proof.* Replace each Pick in turn, from the leaves. Every stamp's list opens in full, since Close computes it, Gather and Pick open theirs, and the other steps keep it. A path agrees with that opening. A child's ticks give a lift to $a$, as in the proof of the expansion lemma. For each word of $\operatorname{mem} Y$, repeats included, a Gather with one child cuts a lifted child that holds the word down to that word. Gathers that drop nothing add these stamps up. Each partial sum fits in a list, since $Y$ does, and a last Gather with one child outputs $Y$ itself. If $Y$ has no nonzero word, one Gather drops all the words of a lifted child. ∎

The expansion lemma extends to a circuit that runs Pick on named lists. The same replacement is made on the children's matches, with the stray words of $Y$ left out. Pick needs no challenges, and changes the circuits without adding a byte to a block. It lets $Y$ repeat a word, but validators reject such a list (rules C4 and C5). A dropped word costs nothing. Count one hash call for 64 bytes, with tags at no cost. A kept word then takes at most 18 calls to place in a child's list: 8 for its chunk of sixteen words, 9 for the path and one for the list's name. Opening a full list takes 9 calls per chunk, or 0.56 per word, and that is the word's share of opening $Y$. Gather opens each of its children's words twice, once in $L$ or $R$ and once in $Y$ or $D$, at 1.13 calls. So in hash calls Pick gains when it keeps under $1.13/18.6$, or about 6%, of its children's words, as when a few payments are taken from a long or padded list. If the tags of chunks and nodes take a call each, the figure is $1.38/28.7$, or about 5%.

## Appendix C. The vouching rule

The rule is policy only, and changes neither consensus nor the circuits. The simulator runs these lines: 1 to 12 in [relay.rs](../../code/wallets/merged-proof-relay/src/relay.rs), and 13 to 21 in [miner.rs](../../code/wallets/merged-proof-relay/src/miner.rs). Two clauses never arise in the game's runs, those on malformed messages and bodies (line 4) and on anchors that are undone (line 8).

A head holds a 16-byte id of the payment's word, two bytes for its fee and size, and an 8-byte tag for each key. The game treats ids and tags as unique. Two payments with one id take about $2^{64}$ classical hash calls to find, or $2^{43}$ quantum ones with as much quantum-accessible memory. Tags are weaker, and payments whose keys share a tag look like rivals on their heads though they are not. Two keys with one tag take about $2^{32}$ classical calls or $2^{21}$ quantum ones. A key whose tag is among the 4,000 of a full pool takes about $2^{52}$ or $2^{26}$, made while those payments wait. Among the 6,000 keys of a full pool and shelf, two share a tag by chance with probability about $2^{-40}$ ([figures.out](../../code/wallets/merged-proof-relay/figures.out)).

A *bump* is a new version of a payment, with the same keys and a higher fee. An address is *old* after 150 s on the roll. It is *warm* if it is old or has proved itself by serving a merged stamp, unless line 4 has *cooled* it. Rate limits belong to addresses and outlive any one link. A link closes when its address leaves the roll.

### Links

1. Each node opens up to eight links, to the longest listed addresses first, and tries an address at most once in 30 s. A miner links to mergers and then to old relays, and keeps one link free while some merger is unlinked. A merger links to up to five miners, one merger and then relays. A relay links to up to four miners, two mergers and then relays.
2. Miners accept links only from listed mergers and old relays. Relays and mergers accept every listed address. An unlisted one gets one visit, for one payment, which holds an inbound link until the proof is checked, and ends if it idles for 0.5 s. A wallet that finds no link free tries another address after 0.2 s.
3. A wallet hands in a payment at one random relay or merger, or with probability 0.3 at two.
4. A malformed message, an invalid proof, a stamp that lacks an id of its offer, or a body that was not requested or differs from its head bans the sender. An answer that is late, short or at an anchor that line 8 refuses cools the sender for 150 s, and so does an unrequested one at relays and mergers. A refusal cools it for 30 s, or for 150 s if a miner's request for a stamp or for bodies is over 0.6 s old. Cooling cancels the requests for wallet proofs that are open with the sender. The answer to an open request is always checked if its anchor passes, and the answer to a cancelled one if the node still wants the body.
5. A miner reads heads and offers at 1.5 kB per second from each address, which starts with 1.5 kB and may save up 20 kB, and it reads one answer per request, of no more than the request allows. Senders keep the same count. The miner allows 1 kB more in savings and a margin of 1.5 kB, and bans an address that sends more or sends an unrequested answer. Relays and mergers read 33 kB per second with the same margin, skip a message that exceeds it, and queue at most 2,000 heads per link.

### Pools and wallet proofs

6. Pools hold 2,000 units of bodies, ordered by class of fee and then by age. This is the recursive design's rule, with three changes. Evicted bodies wait on a shelf of 1,000 units, a body has at most 64 units, and a replacement does not inherit its rivals' room. As there, an eviction closes its class until the next block, when the shelf is offered again, latest first, and only a pool within 64 units of full shelves a body once more. Admission is tested on heads. A refusal stands until the next block, when the head is tested again if the body is under 300 s old.
7. A relay replaces a body only by a bump, and fetches one bump per chain of replacements. At relays and mergers, a version held for under 180 s gives way at most once per block, and only at a merger or to a bump that is handed in. So a relay fetches a bump only once the version that it holds is 180 s old.
8. Stamps are made at anchors on a grid of eight blocks, at least six deep. A hand-in is at the current anchor, or at the last one until a block has followed the move. A wallet proof is served and taken on request at the current anchor or the one before. A miner takes merged stamps at an anchor that was current two blocks ago or later. Relays and mergers keep wallet proofs, and miners their stamps, for three blocks. The bodies of an undone block return at their old age to the pools of the nodes that kept them, and a miner queues the kept stamps that cover them for joining. A body returns to a miner's pool, from an undone block or from the shelf, only under its stamp or a queued one, or with its wallet proof. If a reorganization reaches an anchor, the stamps at that anchor are dropped, and the bodies that only they cover leave the pool.
9. A relay offers a new head at once to four relays or mergers, and within 1.5 s to all. A merger does so a second later, except for hand-ins. Both offer heads to miners every second, highest fee first. A new link is offered the pool at twenty heads per second.
10. Relays and mergers request a wallet proof at once from a warm peer that offers it, and after 0.9 s from any other. They work on the first 64 heads of each queue, keep at most six requests open per address and one per key, and ask a peer at most three times for one head. Warm peers overtake the others. An answer is due in 1.5 s, also to a miner.
11. A wallet proof is served once per address, and once more if its body returns at a block, at 1 MB per second (0.7 to a new address) and with a queue under 0.3 s. Hand-ins apart, a merger serves 0.8 wallet proofs for each one that arrives on an open request, starting from none.

### Mergers

12. A merger keeps one stamp. Every 11 s, or as soon as 700 units are new, it gathers up to 700 units of new wallet proofs, joins them to its stamp and drops the words that have left its pool. With nothing new to gather, it only cuts. A gather takes the largest group of proofs at one anchor, and once in a block the next group follows without waiting. The older side of a join is lifted. The merger offers miners up to 850 ids, those not yet requested first, as far as line 5 allows. It serves each address a stamp once, at the rate of line 11, and a body twice.

### Miners

13. A miner keeps one head per key and address, and at most 2,000 per address. A head is *vouched* once a copy arrives that more than half of the old links hold, and *ripe* 19 s later. For each head beyond 100 that was vouched in the last 10 s, ripening takes 0.04 s longer, up to 31 s. A head is *open* while the pool would admit it.
14. A miner reads offers only from mergers. Call an id of an offer *backed* if it is vouched or among the merger's own heads. The offer *counts* its backed ids that are open, one per key. Its *fees* are theirs and those of its ids for which the miner holds an unmerged wallet proof. It *covers* those wallet proofs, the ripe and open heads that share a key with a counted id or with a backed id that the miner has pooled, and, if the merger is warm, the counted ids that are unvouched, 19 s old and would replace a pooled body.
15. An offer is *fresh* until it is requested. A *round* starts 10 s after the last if there is a fresh offer, and 13 s after it otherwise. Rounds also start at a new block and after a failure. A round requests one stamp, from a warm merger whose fresh offer brings fees. It chooses by cover and then by fees, except that every other round goes by fees alone.
16. A merger that is not warm is tried in two cases, longest listed first, and success warms it. One is that it covers more, in a round that goes by cover; this is allowed once in 20 s, or once in 4 s if it covers 16 more. The other is that line 15 finds no warm merger and no stamp has come for 20 s, or for 4 s after a failure.
17. The answer holds the stamp, up to 2,000 words and 48 units of bodies (or one larger body), highest fee first. The miner requests only bodies that the offer counts. After one check, those whose words are in the stamp's list and that are still open enter the pool with no wallet proof. For up to 6 s the miner then requests more, each batch twice the last and at most 192 units. Each answer is due in 2 s. The exchange fails if a request does, or if the bodies that an answer finds closed before they were requested hold more than half of the counted ids' fees, which also cools the merger for 150 s. If it fails with fewer than 48 units entered, they leave the pool again, and the miner proves nothing. With 48 or more it keeps the stamp, as after a success. A stamp that brought no body and lists no unmerged wallet proof is dropped.
18. A miner works on one stamp. The fetched stamp replaces it if no join is running or waiting and it lists every pooled body but those held by unmerged wallet proofs. Otherwise one move joins the two, after a lift if their anchors differ, and keeps the words of pooled bodies. The template takes the bodies under the stamp in the pool's order. It is closed by a wrap, after a cut if it is not the stamp's whole list, or after a step if the miner did not make the stamp itself. If that cut or step keeps every pooled body of the stamp, its output becomes the miner's stamp. The prover closes a template first after a new block, and otherwise joins first, closes next and merges wallet proofs last. After each move, a body leaves the pool unless it lies under the miner's stamp, a stamp that waits to be joined or that of the exchange in progress, or has an unmerged wallet proof.
19. The miner fetches wallet proofs from random warm relays that hold the head, highest class first, four at a time and at most two per relay. It asks a relay once for each head. It does so for the ripe heads that a round by cover left open, unless the round failed, and for those outside the best warm offer's cover, after any round or 15 s after they ripen. It also does so for open heads that are 29 s old, still unvouched and in no merger's offer. For these it waits until most of its links each hold 60 units of open heads that are 29 s old and unvouched, whether offered or not, so that a minority cannot invent a backlog. It fetches nothing for a head while 1,000 units of its pool are in that class or above. Once in 20 s, or in 60 s if it has fewer than 30, it merges up to 300 wallet proofs, grouped by anchor as in line 12.
20. After 40 s with no stamp and no warm offer that brings fees, the miner speeds up. The waits of 19 s in lines 13 and 14 become 2 s, the limit of 1,000 units is lifted, wallet proofs are merged every 10 s, and a fresh offer starts a round in 2 s.
21. Miners serve nothing.

### What a miner must still prove

**Lemma T (closing a template).** Under the vouching rule, whenever a miner's prover ends a move, every body in its pool lies under its stamp, under a stamp that waits to be joined, under the stamp of the exchange in progress, or has an unmerged wallet proof that the miner holds. Suppose that an exchange ends with a stamp that the miner keeps, at the anchor of its own, that the prover is idle with no other stamp waiting to be joined, and that no block comes and the pool stands still until the template is closed. Then the template closes in at most two moves of at most 2.3 core-seconds each and a wrap, whichever of the fetched words are outdated or junk. It is drawn, in the pool's order, from a list that holds every pooled body but those held by unmerged wallet proofs.

*Proof.* The first claim is the last sentence of line 18. It stays true while the prover is idle, since lines 8, 17 and 19 admit a body only with such cover, and line 17 discards a stamp only if no body entered under it, or after removing those that did. Line 18 replaces the miner's stamp only by one that lists every pooled body not held by an unmerged wallet proof. For the second, line 18 has two cases. If the fetched stamp replaces the miner's, then it lists all those bodies, and one cut or one step precedes the wrap. Otherwise a join makes a stamp on the pooled bodies under either stamp, and by the first claim, with no other stamp waiting, these include all those bodies. The miner made that stamp, so a wrap closes the template if it takes the whole list, and a cut and a wrap if it does not. By line 3 of the game, a join or a cut costs at most 2.3, whatever it drops. ∎

At the game's prices, which are flat beyond 50 words, that is $2 \cdot 2.3 + 0.37 \approx 5$ core-seconds. At the 2.8 s measured for a large merge (Appendix A), it is about 6. Line 17 caps the fetched list at 2,000 words. A lift, a merge of wallet proofs and the joins after a reorganization, one for each of up to three stamps kept by line 8, cost extra.
