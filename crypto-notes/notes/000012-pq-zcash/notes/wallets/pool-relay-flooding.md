# What a flood must pay: a mempool and relay policy for the logged design

In [the logged design](../systems/logged-design.md), a shielded ledger built on hash-based proofs, a payment takes about 189 kB to relay, and under 3 kB of that stays on chain. The fee pays for the part that stays, and only if it is mined. So a flood of payments could use a great deal of bandwidth for very little. Can nodes relay in such a way that crowding out an honest payment takes a whole block of fees?

The idea is to turn bandwidth into fees at a fixed rate. A miner fetches the best-paying payments first, and its *pool* of pending payments takes a replacement only at a markedly higher fee rate. The traffic that has entered the pool is then backed by fees that are still in it. Once 635 MB have gone ahead of an honest payment, the miner holds a block's worth of fees. Given time, it mines either the payment or that much in fees.

We prove both the accounting and the timing, on paper, for a miner and the peers that it has chosen. With honest peers on uplinks of 0.6–1 Gbit/s and a miner that can build a block in 15–25 s, the time needed is 96–143 s. Blocks come 75 s apart on average, so the guarantee covers 15–28% of that miner's blocks. It also needs the payment to have reached the miner or one of its peers, and an attacker who simply occupies a node's connections keeps wallets out for free.

## The setting

In the logged design, validators derive the challenges of wallets' proofs from digests on chain. A transaction, or *bundle*, consists of *groups*, each with two inputs, two outputs and its own proofs. A *default payment* has one group, and encrypted *memos* by which wallets find their notes. Of each proof only the digests, the *stub*, stay on chain. The long *body* travels to a miner, who replaces many bodies by one *block proof*. A bundle with its stubs and bodies is a *release*. A wallet can instead make a *lone block proof*, for its own bundle only.

That is the design's first stage. In the second, anyone can replace bodies by a tree of *merge proofs*, which the block records in a log.

A miner's candidate block is its *template*. Since a template includes block proofs, a full one takes tens of seconds to build, and the work starts again at each new *tip* of the chain. Our miner builds half first, and mines on that meanwhile. We call nodes *fat* if they hold bodies, and *thin* if they hold almost none.

Consensus burns a minimum fee, at a fixed price per byte of bundle and stubs. We measure all fees in bytes at that price. The rules here change nothing in consensus, and replace only the plain relay rules in Appendix A of the logged design. We model proofs, chain and links as ideal, and attackers as classical.

## The policy

Appendix A gives the rules in full. Four ideas carry them.

### One weight

A block has caps on several things, among them bytes, checking time and the number of block proofs. An attacker would exhaust whichever is cheapest. So we set aside six budgets, called *rooms*, and give each item in the pool one *weight*: its largest share of any room, scaled so that a whole block weighs $W\approx 3.6$ MB. For example, there is room for 60 lone block proofs, so each weighs at least $W/60$, however short it is.

Items of total weight $W$ then always fit the rooms, and filling any room takes weight $W$. Every group also weighs at least $u=2{,}560$ bytes, which is about the size of a default payment on chain. This ties weight to bandwidth, since even the smallest bundle needs a full body.

### Replacements climb a steep ladder

Two items that spend the same input are *rivals*. If any higher fee could oust a rival, an attacker would add one byte of fee at a time, and have a fresh 189 kB relayed for each. So we sort items into *bands*, which start at fees of 1.1, 1.4, 2.6, 7.4, … times the weight, and a replacement must lie in a higher band than its rivals. To have four versions of one payment relayed, the attacker must end up offering 7.4 times its weight.

One bundle can have many rivals. An attacker could fill a pool, push the honest payments out, and then withdraw the fillers with a few small bundles. So a replacement must also pay at least the sum of the fees that it ousts.

Under these two rules, a byte of fee now in the pool has been used at most once in each band since the last block. It has bought entry for at most

```math
\frac{1}{1.1}+\frac{1}{1.4}+\frac{1}{2.6}+\frac{1}{7.4}+\cdots\approx 2.19
```

bytes of weight. Each group that entered is therefore backed by $u/2.19$, or about 1,170 bytes of pooled fees. This lasts until the pool overflows, and by then it holds a block's worth of fees anyway.

### The receiver decides what to fetch

Each node dials eight peers, its *chosen* peers, and each of them *grants* it an upload rate. Whoever dials the node is a *stranger* to it. A node sends short *offers* of its pooled items to those who chose it, and they ask for what they want. In the other direction go only wallets' own payments.

A node spends three quarters of its incoming bandwidth on its chosen peers, highest band first. So their items can hold up an honest payment only by paying its band or more. The last quarter goes to strangers by turns, regardless of fee, so a flood cannot outbid a wallet for its turn.

### Merged proofs are pulled, never pooled

Trees of merge proofs would save bandwidth, but they spoil the accounting. When a rival ousts one bundle of a tree, that bundle is *cut* out, leaving a digest, and the merge proofs above it remain. The remaining bundles must then bear the weight of those proofs on the same fees (Proposition S6.6 of [the theorems on pruning and merging](../systems/logged-ledger-theorems-pruning.md)).

So pools hold only releases and lone block proofs, and strangers' merges are not relayed. A thin miner instead pulls whole templates from peers who have agreed to serve it. In case they omit payments, it also fetches a few releases for a small reserved *lane*.

## The guarantee

Suppose that a fat miner follows the policy. One of its chosen peers keeps offering it an honest payment that stays valid and has no rival, and answers on time at 43 Mbit/s or more. The theorem *Served*, in Appendix B, says that any block that the miner finds late enough holds the payment or at least 3.8 MB of fees. The figure is 3.5 MB for a miner that packs its own trees whole. Honest users' fees count toward it, so an attacker pays only for the space that they leave.

How late is late enough? Fees of 3.8 MB back about 3,300 groups, which with overheads is the 635 MB. The miner may have to fetch all that, finish the template that it is building, and build another. The table gives [the time needed](../../code/wallets/pool-relay-flooding/served_bound.py), counted from the previous block, if the peer offers the payment as soon as it has checked that block. In parentheses is the share of gaps between blocks that are so long, if gaps are exponential with mean 75 s.

| | Template built in 15 s | In 25 s |
| --- | --- | --- |
| Payment already in the miner's pool at the previous block | 24 s (73%) | 39 s (60%) |
| Peer's uplink 6 Gbit/s | 62 s (44%) | 82 s (34%) |
| 1 Gbit/s | 96 s (28%) | 116 s (21%) |
| 0.6 Gbit/s | 123 s (19%) | 143 s (15%) |

Here the peer grants an eighth of its uplink. The miner's incoming bandwidth, beyond offers and blocks, is a third more than that uplink, so that it can receive eight such grants at once beside the strangers' quarter. The payment is in the lowest band, a round trip to the peer takes 0.2 s, and the previous block takes 1 s to check. The first row also assumes that the miner's partial first build at a tip takes half the time of a full one.

Each chosen peer that lies adds 4–5 s, and each further second of checking adds one. By scaling, a block of payments at the cap on checking time would take one core up to 7.2 s with the GFNI instructions. With AVX2 alone it would take 33–144 s in the same validator, and 10–18 s in the design's second one (Appendix B of [the logged design](../systems/logged-design.md)). Bodies grow with the chain's age, and at 251 kB they add 13–22 s on the two slower uplinks and raise the 43 Mbit/s to 56.

The shares also depend on the gap between blocks. At the 25 s of [ZIP 218](https://zips.z.cash/zip-0218), with the same block size, 28% and 15% fall to 2% and 0.3%. Smaller blocks would shorten the check, the fetch and the builds. But the round trip, the deadline for an answer and two waits for the policy's 10 s clock take 24 s at any size, so the last three rows would stay under 38%.

The build time is a parameter, and it depends on how many cores share the block proofs. A full template has about 1,330 groups. In the first stage these make two lists, and [we measure](../../code/wallets/pool-relay-flooding/build_times.py) 7.2 s for the block proof of each on six cores and 11.5 s on three, on a Xeon 8488C with the AVX-512 and GFNI instructions. With a second for the test, the template takes 15 s or 24 s. A miner of the second stage that has no tree ready, and merges the whole template, needs 27 s or 50 s. With AVX2 alone, a block proof of the first stage takes [four times the work](../../code/systems/logged-design/chain/run_times_avx2.out).

## What honest users pay

[We compute](../../code/wallets/pool-relay-flooding/served_bound.py) these weights and fees, in bytes.

| | Default payment | Without memos |
| --- | --- | --- |
| Weight | 2,696 | 2,560 |
| Minimum fee in consensus | 2,568 | 838 |
| Least fee that is relayed | 2,966 | 2,816 |
| Least fee with a lone block proof | 66,124 | 66,124 |
| Payments per second that fit 4 MB blocks, by bytes | 20 | 58 |
| The same, by weight | 17.8 | 18.8 |

The default payment, here with the 30-byte random values of [the bounds for many approvals](../systems/approval-count-bounds.md), pays little more than before. One without memos pays over three times its minimum, because it now pays for its body. A lone block proof costs them 26 and 79 times the minimum. At a fat node that has already pooled the wallet's release it must also climb a band, which takes 84 kB of fees or more.

The policy costs some privacy too. A wallet offers only its own payments, so the node that it dials can tie its network address to the bundle. Those who chose a node see the order in which items enter its pool. The chain shows bands, fee increases, lone block proofs, the lane, half-size templates and how a thin miner's block divides among its suppliers. A block proof that is made early and kept also shows which payments had arrived by then, even in the first stage. So these miners fall outside rule 0 in Section S8 of [the theorems on pruning and merging](../systems/logged-ledger-theorems-pruning.md), under which a block's layout depends only on its payments.

## Under load

Can miners who follow the policy keep up with twelve payments per second, or 900 in an average gap between blocks? [Our load runs](../../code/wallets/pool-relay-flooding/load.py) have a relay, a fat miner and a thin miner, who take turns to find blocks. There is no flood. The rules are those of the prototype, proofs are ideal, and computing is charged to a model clock. Each proof is charged [the time that the real prover takes](../../code/wallets/pool-relay-flooding/build_times.out) for that many groups, on six or three cores. In the second stage, for example, merging 176 groups into a tree takes 3.3 s or 5.7 s, and the block proof on a tree of 1,330 takes 1.7 s or 2.5 s. A check costs 0.8 ms per group, as rule 8 charges it.

All runs share 20 random gaps between blocks, of 2 to 403 s. On those gaps, even a miner with no delay and no cap would give a mean wait of 91 s. A full block [holds](../../code/wallets/pool-relay-flooding/load.out) about 1,250 payments, a few of which have several groups.

| Stage | Cores | Sent per second | Longest build | Largest backlog | Mean wait, lowest band |
| --- | --- | --- | --- | --- | --- |
| First | 6 | 10 | 15 s | 2,895 | 150 s |
| First | 6 | 12 | 15 s | 3,822 | 175 s |
| First | 3 | 10 | 24 s | 2,880 | 172 s |
| First | 3 | 12 | 24 s | 3,768 | 194 s |
| Second | 6 | 10 | 8 s | 2,889 | 147 s |
| Second | 6 | 12 | 14 s | 3,835 | 175 s |
| Second | 3 | 10 | 40 s | 2,871 | 157 s |
| Second | 3 | 12 | 37 s | 3,799 | 192 s |

The gap of 403 s makes the backlog. Every run brought it back under 500 payments, in 5 to 8 blocks at ten per second and in 9 to 14 at twelve. The waits in the two stages differ by at most 15 s. On six cores the second stage's longest build is the shorter, because trees outlive a tip and block proofs do not. On three it is the longer, and comes when few trees are ready and the miner has to merge most of a template at once.

The fat miner's blocks met the last step of Served in every run: no payment that had been in the pool for $10+2t_c$ seconds was left out of a block without the fees $F_j$ of Appendix B. That step relies on merging ahead giving way to each rebuild, as rule P5 prescribes. Under honest load the clause does not shorten waits. At twelve per second, dropping it leaves the second stage's wait on six cores unchanged, and on three it cuts the wait to 175 s and the longest build to 10 s.

Twenty blocks say little about the long run, so we also use [a queue model](../../code/wallets/pool-relay-flooding/queue_model.py) of the first stage, in which all miners are fat. At twelve per second, the mean wait depends sharply on how fast a template is built.

| Template built in | 15 s | 20 s | 25 s | 32 s |
| --- | --- | --- | --- | --- |
| Ten per second | 143 s | 155 s | 173 s | 210 s |
| Twelve per second | 243 s | 312 s | 498 s | unbounded |

The table assumes that a block takes 1 s to check, and that no replacement ever voids the first half of a template. Anyone can void that half, by paying a higher band to get into it and then replacing their own payment, which takes 6.7 kB of fees each time in [our prototype](../../code/wallets/pool-relay-flooding/relay_cases_all.out). If it is always voided, the waits at twelve per second become about 300 s, 540 s and unbounded for builds of 15, 20 and 25 s. At that rate and 20 s, a check of 4 s raises the wait to about 450 s, and to about 1,500 s if the half is voided as well.

## Where it stops

**Connections are free.** A node has 128 links for strangers, one per network address. So 128 idle addresses can take all the links of every node, and shut out every wallet that dials later. On a 1 Gbit/s uplink, 10 to 80 dialers take all the grants, depending on the size of a grant. Nobody breaks a rule, and our policy has none that frees a place. This is the well-known attack of connection starvation, which [Heilman, Kendler, Zohar and Goldberg](https://eprint.iacr.org/2015/263) discuss in their study of eclipse attacks.

**The guarantee reaches one hop.** Served covers a miner and its eight chosen peers. Appendix B has a weaker bound for the next hop, and there is none beyond. In [a simulation](../../code/wallets/pool-relay-flooding/reach.py), a wallet's eight random dials hit a given miner or one of its peers with probability about 30% among 200 listening nodes, and 7% among 1,000. A wallet server that nobody dials has only a stranger's allowance of offers, and repeats the same ones until they are mined. So it passes at most 85 default payments per link and block, and about 70 in [our prototype](../../code/wallets/pool-relay-flooding/relay_cases.py).

**Grants can run out with no attacker.** If only a fifth of 1,000 nodes listen and each gives ten grants, then in the same simulation 65% of nodes get none, and 73% of wallets have no route to a given miner. With 128 grants each, both figures fall to zero. But 128 grants of 43 Mbit/s need an uplink of over 5 Gbit/s.

**Miners may prefer the flood.** Bands go by weight, but the burned fee goes by bytes. In the lowest band, a bundle of 16 groups without memos [leaves the miner](../../code/wallets/pool-relay-flooding/served_bound.out) 0.98 per byte of weight, and a default payment leaves 0.15. Served counts only miners who keep to the policy against this interest.

**Pooled fees may never be paid.** Rivals planted at other nodes, a malicious block, expiry or a network upgrade can void the items that backed a node's traffic. We have no bound on such traffic. Nor do we treat eclipses, withheld blocks, forks, links that share a wire, rivals made by someone with spend authority, or thin miners' proving time. Bundles of more than 16 groups are not relayed at all.

## Related work

Replacement by fee and eviction by weight follow Bitcoin's BIP 125 and Zcash's ZIPs 317 and 401. [Yaish et al.](https://eprint.iacr.org/2023/956) show how Ethereum transactions can impose work and evict others while paying little, which is the kind of attack that we try to price. They credit the first attacks that evict pending transactions cheaply to [Li, Wang and Tang](https://doi.org/10.1145/3460120.3485369). The lane is a simple relative of inclusion lists, whose incentives [Wadhwa et al.](https://eprint.iacr.org/2025/194) analyze.

## Appendix A. The rules in full

Rules 1–10, Theorem A and the oracle $G$ are those of [the logged design](../systems/logged-design.md), which uses "weight", "room" and "item" for other things. A bundle has $C$ groups and $\mathsf{coins}$ transparent inputs, and its hash with its stubs is its *wtxid*. Its *anchor* is the chain state that it proves against. We write $\mathsf{body}$ for the bytes relayed per group, bundle and memos included. This is 159, 189 or 251 kB when proofs reach over $K=128$, 256 or 512 epochs of history.

The *cover* of a set of bundles is formed by the block proofs and logged merge proofs that vouch for it. A block proof checks one *list*. The entries of a list are groups and *tops* (roots of trees). A block proof's *slow* entries are the tops in its list and the unmerged groups that it does not batch. A *tick* lasts 10 s. [Our prototype](../../code/wallets/pool-relay-flooding) runs these rules on a simulated network, in which scripts choose the peers, links and grants and start the builds. It simplifies a few clauses of P4 to P6: a served template is honored until the next one is shown rather than for 14 s, blocks take time on a link only in one of the [relay cases](../../code/wallets/pool-relay-flooding/relay_cases.py), and merging ahead yields to rebuilds only in the load runs. Its README has the full model.

**P1 (Weight).** Let $`W=4\,\mathrm{MB}-3\cdot 2^{17}=3{,}606{,}784`$ bytes, which holds 1,408 units of $u=2{,}560$, and let $`w^{*}=W/24`$. A bundle weighs

```math
w=\max\big(\text{bytes}+128C,\ u(2C+\mathsf{coins})/2\big).
```

A cover on whole bundles uses six rooms.

| Room | Size | What counts |
| --- | --- | --- |
| Weight | $W$ | The bundles' $w$ |
| Bytes | $W$ | Bundles, log and block proofs, plus 40 per merge proof and 2 per group. A list still without a block proof adds 256 per top and 8 per group |
| Block proofs | 60 | Their number |
| Slow entries | 96 | Their number |
| Merge proofs | 224 | Their number, plus the tops still without a block proof, less the number of groups |
| Checking time | 5 s | The time that rule 8 charges |

A release uses $w$ of each of the first two rooms, and its checking time plus $1{,}100C$ microseconds. An item weighs $W$ times its largest share of a room, and from here on $w$ means this. Its band is the largest $b$ with

```math
\mathsf{fee}\ge w(\mathsf{price}+r_b),\qquad r_b=\mathsf{price}\cdot 4^b/10.
```

Its *tags* are 12 bytes of $G$ on each nullifier and each transparent input. A shielded input shows one or two nullifiers. Rivals are items that share a tag.

**P2 (Items).** An item is a release or a lone block proof. Only fat nodes pool releases, whose id is the wtxid. A lone block proof covers one bundle, has no cut and is valid as a block, and its id hashes all its bytes. Every item must be valid by itself for the next block, with $b\ge 0$, $`w\le w^{*}`$ and $2C+\mathsf{coins}\le 32$. No rule looks at how soon an item will expire, or at a coming upgrade. A miner may add longer bundles of its own, by band, but they yield to pooled rivals.

**P3 (Pools).** *Light* items, with $w\le 3u$, have a pool of size $6W$. *Heavy* items have one of size $W$. An item of band $b$ enters if and only if its rivals all lie in lower bands, its fee is at least the sum of theirs, and its pool holds less than its size at bands $\ge b$. Its rivals then leave. After that, the newest item of that pool's lowest band is evicted, for as long as the rest weighs at least the pool's size.

**P4 (Gossip).**

- *Offers.* An offer states the tip, id, $w$, fee, tags and $C$, which counts as 2 for a lone block proof. A node sends it to those who chose it when the item enters, and again at every tip and tick until asked. The receiver ignores an offer on a tip other than its own, and otherwise keeps it for a tick. The sender must honor it for 14 s.
- *Wallets.* A wallet repeats offers of its own items to the nodes that it dialed. Nothing else goes in that direction, though nodes cannot test this and no result relies on it.
- *Volume.* An offer counts 4 plus its number of tags. A link's allowance per tick is $2^{18}$, or $2^9$ from a stranger.
- *Grants.* Within its uplink, a node grants those who choose it rates of $k'\ge 8(\mathsf{body}+u)$ bytes per second, which is just over 12 Mbit/s, or 16 at $K=512$. Granted traffic goes first, and blocks for others last.
- *Asks.* A node applies P3 to the offer when it asks, and again at entry. It discards an offer that it has asked for or, parking aside, that P3 refuses. An *ask* names its tip, fetches the whole item and reserves $z=w+C\cdot\mathsf{body}$ bytes of the node's *intake*, which is $k$ bytes per second. The intake can be saved up or overdrawn by at most one ask. Each link is read only at its share.
- *Chosen peers* get three quarters of the intake, by band. A peer is asked at most once per item and tip, and its later offers of that item on that tip are ignored. An open ask *locks* its tags against other asks. No ask overtakes a higher unlocked offer of the same peer, or one that waits only for intake. A peer's *window* of open asks holds $2k'$ bytes, each ask counting until its last byte is in, or else a single ask. An answer is due in $D=4$ s, including the time to check it.
- *Strangers* get one quarter, by turns. Next is the stranger with the least $\lceil(\text{bytes served}+z)/(3(\mathsf{body}+u))\rceil$, and among equals the oldest offer. Each has one ask open, due in 30 s. These asks lock nothing, and yield to chosen peers' open asks.
- *Parking.* If a stranger's item is refused or evicted only for lack of room, it is *parked*: the node checks it, and offers it on for as long as the stranger repeats it. A parked item enters at a tick if it has room, no pooled rival and no locked tag. A link can park one item per tick.
- *Penalties.* A peer is banned for an item that is false, malformed or unequal to its offer, even if the item was pooled in the meantime, and for offers beyond three times the allowance. It is also banned, before any ask, for an offer that has $b<0$, $C>16$, more than 64 tags, or $w$ above $`w^{*}`$ or below $uC$ or $u/4$ per tag, and for an answer longer than its ask allows, which is read no further. A late peer is muted until the next tip. Either penalty drops its open asks. There is none if the asker's own new tip voided the item.

**P5 (Fat miner).** The miner goes through its pool by band, as the pool stands when the build starts. Within a band it takes first what it has already proved, and then follows a secret random order. It takes each item that still fits all rooms. It splits the groups into lists of fewer than $2^{21}/(1{,}536+2K)$, or merges them into trees of its own, and keeps the coinbase within 96 kB. It tests the template against rules 1–10, and on failure tries again with a random half.

- At each tip it builds one list first. This is the whole template if one list suffices, and otherwise half of it, by band and the secret order. The rest follows at once. When idle, it rebuilds at each tick.
- It keeps that first list as long as two lists are needed and suffice, and the order above still takes all of it.
- It mines on the whole of its last finished build, even if some items have since been replaced, or after a tip on those of its lists that are still valid. It adds lone block proofs that rival none of this and fit P6's rooms beside it.
- A node that merges on a clock keeps its trees. Each has one band, at least 32 groups and weight at most $W/8$. It makes them ahead when idle, and this work yields to the rebuild at each tick.
- Each build first cuts its trees down to the bundles whose releases are pooled. A tree counts as one item for as long as it weighs what its bundles weigh, and otherwise its releases count singly. A tree takes no slow entry, since the build merges the other bundles that it takes and joins all trees, as far as rules 5 and 6 allow, in one list. The first build at a tip takes the trees and $W/8$ of unmerged bundles, and the rest follows at once.

**P6 (Pull).** A thin node pulls from $c\le 8$ peers, by agreement on both sides. A peer serves its last template as it stands after cuts, less its lane, and must honor it for 14 s. Trees come without a block proof, and other lists with theirs. The template may have 16 tops without a block proof, and must fit the larger rooms $`(W,\ W+100\,\mathrm{kB},\ 63,\ 120,\ 256,\ 6\,\mathrm{s})`$. Their excess over P1's rooms is the *slack*.

- The thin node bans a peer whose template is not valid at the tip, both as a whole and bundle by bundle. It pools none of it.
- For each peer it forms a candidate set within these rooms and the same limit of 16 tops: that peer's template first, then the others, then lone block proofs. It cuts out whatever repeats a tag, or a merge proof's first query to $G$ (rule 5). A list with a block proof cannot be cut, and is dropped whole.
- It adds a cover only if the bundles pay band 0 and the set still weighs what its bundles weigh. This test leaves out lone block proofs that pay as items, and allows the slack once for the whole set.
- From the second cover on, the 40 bytes per merge proof and 2 per group count again, so that the set can pass as one cover.
- It keeps the set with the most fees. If it can merge, it joins the tops, provided that these conditions still hold.

**P7 (Lane).** The lane has weight $48u$, apart from the rooms. The thin node shows each fat peer in turn the tags of its set and of earlier peers' answers. The peer names $48u/c$ of light releases that are at least 50 s old, half by age in ticks and half by band. The thin node tests each as an item, and bans the peer if one fails, is not light, or shares a tag with what was shown or with another of them, or if together they weigh more than $48u/c$. It puts the lane in one list with the tops that have no block proof, and proves that list itself.

**P8 (Tip).** At a new tip, offers and mutes are cleared. An item, pooled or parked, leaves if it now fails rule 1, 2 or 9, or if its anchor's block was undone. Items that left in the last 14 s, or were mined in the last 10 blocks, return through P3 if they are valid and their anchor's block stands.

**P9 (Merges from anyone).** This is an option for the second stage, and is off everywhere else on this page. Any peer may offer a tree on pooled releases that lie under no tree that the node holds. A fat node asks for it out of idle intake, and bans the peer unless the tree has the honest shape, weighs what its bundles weigh and verifies. A thin node pulls once per tick from the caller who has waited longest, and adds those trees last.

P9 saves a fat miner only first merges. The miner still fetches the bodies, nothing ensures that a tree arrives, and any stranger gets to choose how an honest block is partitioned. Whether Served holds with P9 on is an open question.

## Appendix B. What the rules guarantee

Let $V_j$ be the sum of a node's pooled fees at bands $\ge j$, and put

```math
F_j=(W-w^{*})(\mathsf{price}+r_j),\qquad a_j=\sum_{i\ge j}\frac{\mathsf{price}}{\mathsf{price}+r_i}.
```

At $j=0,1,2$, the fees $F_j$ are 3.80, 4.84 and 8.99 MB, and $a_j$ is 2.19, 1.28 and 0.57. Where trees count as items, $7W/8$ replaces $`W-w^{*}`$, and $F_0$ is 3.47 MB.

### Three lemmas

**Lemma (Keep).** Between tips, $\min(V_j,W(\mathsf{price}+r_j))$ never falls. It equals the second term once an item of band $\ge j$, as offered, has been refused or evicted for lack of room.

*Proof.* A replacement lies above its rivals and covers their fees, so it lowers no $V_j$. A refusal or eviction for room at a band $\ge j$ leaves weight $W$ or more at such bands. One at a band below $j$ does not change $V_j$. ∎

**Lemma (Relay).** Between a tip and the next, and until such a refusal or eviction, the weight that P8 left in the pool at the tip or that has entered since, at bands $\ge j$, is at most $a_jV_j/\mathsf{price}$. An item that enters twice counts twice. A *full* build, in which a fat miner runs P5's order on its whole pool, selects fees of at least $\min(V_j,F_j)$ at bands $\ge j$, with $V_j$ read as the build starts.

*Proof.* Make each ousted item a child of the item that ousted it, with a new node for each entry. The items at bands $\ge j$ then form a forest whose roots are still pooled. Bands rise toward the roots, so no item is an ancestor of another in its own band. Each fee covers its children's, so the fees in any one band $i$ sum to at most $V_j$, and the weights to at most $V_j/(\mathsf{price}+r_i)$. Now sum over $i\ge j$.

In a full build, either all items at bands $\ge j$ fit, or one of them meets a room with less than the share $`w^{*}/W`$ left. That room was filled from bands $\ge j$, by items that together weigh more than $`W-w^{*}`$. ∎

Some traffic needs no fee. This includes the strangers' quarter, idle intake and 128 checks of repeated offers per tick. A chosen peer can send 9 MB of offers per tick, and waste $2k'$ bytes before it is banned. A pull can waste 8 MB and 6 s, and whoever chose a node can draw its pool twice per tip.

A template also has to be a valid block, or a flood could cost the miner its work. The rooms leave enough under rule 8's caps for all that the miner adds:

| | Bytes | Block proofs | Slow entries | Merge proofs | Seconds |
| --- | --- | --- | --- | --- | --- |
| Items (P1) | $W$ | 60 | 96 | 224 | 5 |
| The miner's own cover | 100 kB, beyond 128 bytes per group | 2 | 16, or 13 tops | | 1 |
| A served template (P6), which holds both | $W$ + 100 kB | 63 | 120 | 256 | 6 |
| Lane | 193 kB | 1 | 8 | | 0.4 |
| Coinbase; closing an epoch | 96 kB | | | | 1.6 |
| Caps of rule 8 | $W$ + 393 kB | 64 | 128 | 256 | 8 |

**Lemma (Fit).** Take these caps and $K\le 512$. Assume that a list within P5's limit, or of a miner's joined trees, fits one of the design's shapes of block proof and has a block proof of at most 100 kB, and that a thin node's own list fits and has one of at most 70 kB beyond what the room for bytes charges it. Assume that closing an epoch is charged at most 1.6 s, and that the miner's own cover, the lane and the coinbase stay within their rows of the table. Then items within the rooms, together with a tested lane, make a valid block, provided that there are no rivals among them and no merge proof's first query occurs twice.

Here "valid" means rules 1–10 and, for transparent coins, C1–C7 in Section S6 of [the theorems on pruning and merging](../systems/logged-ledger-theorems-pruning.md). We take block proofs and merge proofs to be complete, as Proposition S6.1 there does. The lemma then holds for all the blocks of a run, up to that proposition's error with its part (d). We call this error $`\varepsilon_{\mathrm{op}}`$, and its main term is the bound of Theorem A(a).

*Proof.* Rules 1–3 and 9 depend only on single bundles and on their tags, apart from the test that the shielded pool's balance is not negative. Bundles that spend distinct notes can fail that test only by creating value, which Theorem A(a) bounds. Clause C6 also refuses two bundles that make the same transparent coin. Such bundles have one txid, and so the same descriptors and transparent inputs, short of a collision of truncated hashes that the bound of Theorem A(a) already counts. If they share no tag, they spend a note twice or pay with no input, which Theorem A(a) bounds in the same way. Uses of the rooms add. Joining logs changes only the order, the pointers (under 32 bytes per merge proof) and the bytes for roots (8), and joining trees trades tops for a merge proof. In trees with no cut, equal first queries mean equal groups, and P6 tests the trees with cuts.

A thin node makes one block proof, the one in the lane's row. A fat miner that merges makes one list. Its block proof and its new merge proofs are its own cover, and the tops that stay unjoined are the slow entries of that row. Otherwise the miner's lists are split by groups. P5's limit is at least 819 groups, or 804 if up to 15 are given up so that a list ends with a whole bundle. So a second list is needed only past 804 groups, whose 128 bytes each in $w$ pay for its block proof, and two lists hold all 1,408. So the sums meet the caps, as in the table. At most 1,456 groups, with 2,912 actions, and the coinbase's $2^{10}$ notes stay far below the cap of $2^{13}$ groups and the room of $2^{14}$ new notes per block. Transparent inputs count only toward bytes and checking time. The end of the pool's life depends only on the height. ∎

The assumptions leave a margin. In [the logged design's byte model](../../code/shared/logged-design), a group takes at most 1,600, 1,856 or 2,304 of the largest shape's $2^{21}$ hash calls, which is less than the $1{,}536+2K$ that P5 allows it. For the longest list of one proof type, the model gives a block proof of 92 kB at each $K$. On real proofs, with up to four types mixed and every epoch full, [we measure](../../code/wallets/pool-relay-flooding/list_lengths.py) 89–93 kB for such lists, 45 kB for 13 tops on 1,408 groups, and at most 56 kB beyond the charge for a thin node's own list. At $K=512$, [we compute](../../code/wallets/pool-relay-flooding/served_bound.py) that rule 8 charges 0.43 s for the miner's own cover and 0.26 s for the lane. The design's prototype charges under 0.7 s for closing an epoch (Appendix B of [the logged design](../systems/logged-design.md)). Lower caps would need new rooms: if an upgrade allowed only two block proofs, a template could fail its test and be halved.

### The payment or a block of fees

The theorem needs a model of time. The intake $k$ is what the miner's downlink carries beyond offers and blocks. The chosen peers' share of it is an account $\beta$, which gains at least $3k/4$ bytes per second and loses $z$ at each ask to a chosen peer. The largest ask is $`z^{*}`$, which is 3.2 MB at $K=256$. An ask needs $\beta>0$, so $`\beta\ge-z^{*}`$, and the miner asks as soon as P4 lets it. Checking the parent block takes $\mathsf{check}$ seconds, between 1 and 8 on a core with GFNI. Any build takes at most $t_c$ with its test, on cores that do nothing else, and a new tip aborts whatever those cores are doing.

A peer *answers in turn* with delay $\lambda$ if it sends the answers in the order of the asks, and the $i$th ask, made at time $s_i$ for $z_i$ bytes, has its last byte in by a time

```math
f_i\le\max(s_i+\lambda,\ f_{i-1})+z_i/k'.
```

**Theorem (Served).** Let $x$ be an item that stays valid for $n_0$ blocks, or until it is mined. Suppose that every item which spends one of its inputs or shows one of its nullifiers, and is valid at one of these tips or at the tip before, carries the same bundle as $x$. Count all these *versions* as $x$, and let $j$ be the least band among them. Call a block *good* if:

1. its miner runs P1–P5 and P8, adds no longer bundles of its own, and the assumptions of Fit hold;
2. there are a time $\tau$, no earlier than the parent's arrival at the miner, and a peer $h$ that the miner chose, such that an offer of $x$ on that parent reaches the miner from $h$, within the link's allowance, at each tick after $\tau+\mathsf{check}$, until the miner asks $h$ for it on that parent. The peer is never muted or banned, and answers in turn with a delay $\lambda$ and a grant $k'$ such that $`(2-\lambda)k'\ge 3z^{*}`$, with $\lambda$ in seconds; and
3. it is found at the time $\tau+t_b$ or later, where $t_b=t_f+10+2t_c$.

Here, with $`k^{*}=\min(3k/4,k')`$ and with $L$ chosen peers muted or banned between the parent and the block,

```math
t_f=\mathsf{check}+10+(D+\lambda)(1+L)+\frac{1}{k^{*}}\left(\frac{a_jF_j(\mathsf{body}+u)}{u\cdot\mathsf{price}}+3z^{*}(1+L)\right).
```

Now let $\tau$ be the parent's arrival. If $x$ is in the miner's pool once P8 has run on the parent, then condition 2 is not needed and $t_b=\mathsf{check}+2t_c$ is enough. This falls to $\mathsf{check}+1.5t_c$ if the first build at a tip takes at most $t_c/2$ whenever it is not the whole template.

A good block holds $x$, or fees of at least $F_j$ at bands $\ge j$, honest ones included, up to two errors. Suppose that while $x$ is unmined, each block of the final chain is good with probability at least $\varrho$, given the past. Then within $n_0$ blocks, $x$ is mined or $n_1$ blocks have each carried $F_j$, except with probability $`\Pr[\mathrm{Bin}(n_0,\varrho)<n_1]`$ plus those errors. One is the error $`\varepsilon_{\mathrm{op}}`$ of Fit. The other is $2^{-90}$ per query to $G$, for a collision with the tags of this one $x$.

*Proof.* We set the two errors aside first. A bundle has at most 64 tags of 96 bits, so a query to $G$ on a new value hits a tag of $x$ with probability at most $2^{-90}$. Outside that event, the valid rivals of $x$ are its versions. Outside the error $`\varepsilon_{\mathrm{op}}`$, Fit holds, so every build passes its test and none is halved.

Fix a good block, and consider only the time from when the miner has run P8 on the parent, which is by $\tau+\mathsf{check}$, until the block. Say that the miner is *done* once $V_j\ge F_j$ or $x$ is pooled. We show that it is done by $\tau+t_f$, and then that this is enough.

*Step 1: good times.* Put $s=\tau+\mathsf{check}+10$. By then the miner is at the parent, every ask to a chosen peer on an earlier tip is closed since $D<10$, and an offer of $x$ from $h$ has arrived. From here on, asks are those made to chosen peers on this parent, since strangers' asks lock nothing. Suppose that the miner is not done by $\tau+t_f$. Then by Keep no item at a band $\ge j$, as offered, has been evicted or refused for lack of room, whether at the ask or at entry.

An ask *fails* if it is late, false or dropped. It is then followed within $D$ by that peer's first penalty, because a muted or banned peer is asked no more. Remove from $[s,T]$, where $T=\tau+t_f-D$, the $D$ seconds before each of these $L$ penalties. At most $1+L$ intervals remain, of total length at least $T-s-DL$. We call them *good times*. An ask that is made at a good time does not fail, and no ask that fails is open at a good time.

Take an ask at a band $\ge j$ that is made by the time $T$ and does not fail. Within $D$ the true item is in, and it is valid and equal to its offer. No rival has entered since the ask. An ask for one to a chosen peer would have been locked out, or would have locked this ask out, and strangers' answers and parked items wait for the lock. Rivals that left only ease P3. So the item passes P3's tests on rivals again, and since it is not refused for room it enters. An ask with a tag of $x$ that does not fail is for a version of $x$, and so has a band $\ge j$. There is none by the time $T$, or $x$ would be pooled by $\tau+t_f$.

Hence at good times the tags of $x$ are unlocked, and $h$ has not been asked for $x$, so its offer stands, being kept for a tick and renewed at the next. That offer passes P3, because $x$ has no pooled rival and is not refused for room. Let the *head* be the highest unlocked offer of $h$ that the miner holds, after discarding as P4 says. Only the intake or the window can keep the miner from asking for it. Its band is $\ge j$, and so is the band of every ask to $h$ at a good time.

*Step 2: asks grow at the rate $`k^{*}`$.* Fix one interval $[p,q]$ of good times. For moments $p\le a\le b\le q$, ordering simultaneous asks as they are made, let $S(a,b)$ be the bytes reserved by asks at bands $\ge j$ between them. We claim that $`S(p,b)\ge k^{*}(b-p-\lambda)-3z^{*}`$ for all $b$, by induction on the number of asks to $h$ before $b$.

Call a moment *slack* if $\beta>0$ and the miner asks nothing, or if it asks at a band below $j$. Let $a$ be the last slack moment up to $b$, or $p$ if there is none. (If a stretch of slack moments ends with an event, take $a$ just before it.) After $a$ the account is never left positive and all its asks are at bands $\ge j$, so $`S(a,b)\ge\tfrac34k(b-a)-z^{*}`$. If there is no slack moment, the claim follows.

At a slack moment the head does not fit the window of $h$. Otherwise it would be waiting only for intake, so the miner would ask at its band or above. So the window holds more than $`2k'-z^{*}`$ bytes. These are the asks $i_0,\ldots,m$ to $h$ whose last bytes are still out at $a$, and those after $i_0$ hold more than $`2k'-2z^{*}`$. Unroll the bound on $`f_{i_0}>a`$ backward. There are two cases.

- Some ask $i\le i_0$ has $s_i\ge p$ and $`s_i+\lambda\ge f_{i-1}`$. For the last such $i$, we get $`a<f_{i_0}\le s_i+\lambda+(z_i+\cdots+z_{i_0})/k'`$. So the asks $i,\ldots,m$ hold more than $`k'(a-s_i)-\lambda k'+2k'-2z^{*}\ge k'(a-s_i)+z^{*}`$. This makes up for the $`z^{*}`$ lost after $a$, so the asks from $i$ on, up to $b$, reserve at least $`k^{*}(b-s_i)`$. The moment just before ask $i$ has fewer asks to $h$ before it, and the induction applies.
- There is no such ask. Let $i\le i_0$ be the first ask that is still in the window at $p$. Unrolling down to it gives $`a<p+\lambda+(z_i+\cdots+z_{i_0})/k'`$, so the asks $i,\ldots,m$ hold more than $`k'(a-p-\lambda)+2k'-2z^{*}`$. Those made before $p$ filled one window, of at most $2k'$ bytes. So $`S(p,a)\ge\max(0,k'(a-p-\lambda)-2z^{*})\ge k^{*}(a-p-\lambda)-2z^{*}`$, and the claim follows.

*Step 3: the miner is done.* Sum the claim over the intervals. By the choice of $t_f$, asks at bands $\ge j$ that are made at good times reserve at least $a_jF_j(\mathsf{body}+u)/(u\cdot\mathsf{price})$ bytes. A true item has $w\ge uC$, with $C=2$ for a lone block proof since $W/60>2u$, so its ask reserves at most $w(\mathsf{body}+u)/u$. All these items enter by $T+D$, with weight at least $a_jF_j/\mathsf{price}$. Relay then gives $V_j\ge F_j$, against our supposition.

*Step 4: the template.* The miner stays done. Keep preserves $V_j\ge F_j$. A pooled version of $x$ leaves only for another version, or for lack of room, which gives $V_j\ge F_j$. Take a full build that starts when the miner is done. Its trees hold pooled bundles only, so it selects no rivals. If $V_j\ge F_j$, it holds $F_j$ by Relay. Otherwise $x$ is pooled, and is either taken or meets a nearly full room. As in the proof of Relay, that room was filled from bands $\ge j$, with fees of at least $F_j$.

Under P5, every build after the first at a tip is full. Once the miner is done, the running build ends within $t_c$, and the next starts within a tick, since merging ahead yields to it. That build and all later ones are full, and the miner mines on the whole of the last one that it finished. So a block found after a further $t_c+10+t_c$ holds $x$ or $F_j$. If $x$ is pooled once P8 has run, the miner is done when its first build starts, by $\tau+\mathsf{check}$. That build is full, or a full one follows at once.

*Step 5: many blocks.* Count every block after $x$ is mined as good. Then the number of good blocks among $n_0$ dominates $\mathrm{Bin}(n_0,\varrho)$. If $x$ is unmined and $n_1$ of them are good, each of those holds $F_j$. ∎

An honest peer with a large enough grant meets condition 2 from about the time at which it has both $x$ and the parent, for as long as $x$ stays pooled or parked there. P4 makes it offer $x$ at the tip and at each tick, and it can tell an ask on this parent from an earlier one because asks name their tips. It stays on time if the miner reads its link at $k'$ and checks bodies as fast as they arrive, since its window is sent in 2 s and $D$ is 4. The other chosen peers can hold their answers back and send them together without being late, so the miner has to carry all eight links at once. With equal grants, $3k/4\ge 8k'$ is enough.

A relay admits a payment in 2.5 ms (Appendix C of [the logged design](../systems/logged-design.md)), so an intake of 1 Gbit/s keeps about two cores busy, beside those that build. For a round trip of $\lambda=0.2$ s, a grant of 43 Mbit/s is enough at $K=256$, and one of 56 Mbit/s at $K=512$. These are the least whole numbers. This is a rate for answers. The peer's offers come on top, and those of full pools take up to 1 MB per link and tick.

A first build in $t_c/2$ is natural for half a template. A miner that keeps trees may need longer, since its first build also merges $W/8$ of new bundles. With no liar, the bytes in the large parentheses of $t_f$ come to 635, 476 and 394 MB at $j=0,1,2$.

The hypothesis on versions allows for someone who wraps the bundle in a lone block proof. That can make a version in a lower band, but only if the fee is 66 kB or more. A wallet's [host](../../conventions.md#wallets) can also prove an approved payment again at another fee or anchor, which makes another bundle. The proof uses only that all versions show the same tags. So it covers such bundles as versions when they show the same nullifiers, with $j$ still the least band among them.

The error for colliding tags counts classical queries. A search with $q$ quantum queries would raise it to the order of $q^2\cdot 2^{-90}$, which says nothing from about $2^{45}$ queries. Tags of 17 bytes would give $2^{-130}$ per query, within the round error of [our usual profile](../../conventions.md#profiles-p1-and-p2), at the price of longer offers.

### From the wallet to the miner: a sketch

Let a wallet have a link to a node $N$, and repeat its offer of one light item or lone block proof. If $N$'s strangers do not change, the item is pooled or parked within the time for 0.3 GB of $N$'s intake, plus $DL$ and its own upload. A long bundle can need six times that intake. What happens next depends on where $N$ is.

- **$`N`$ is the miner, or the miner chose it.** Served applies. Parking ensures that $N$ offers the item on, even from a full pool.
- **One node lies between them.** An attacker can build a *wall*. It fills that node's pool, and plants cheaper rivals at the miner so that the fillers never pay. A heavy item is walled off for 37 kB of fees, by one rival with an input for each of 25 fillers. A light one does better, provided that all offers are read. A full light pool holds at least $2W/u$ bundles, and each input of a rival blocks only one of them and weighs at least $u/2$. So either Served applies, or the miner gets fees of $W/a_0=1.64$ MB, counting honest ones and all bands. We have no bound on the time.
- **$`N`$ is further out, or nobody chose it.** There is no guarantee. With two nodes between, the planted rivals can have rivals of their own, and [such a wall](../../code/wallets/pool-relay-flooding/pool_cases.py) holds in our prototype for [0.2 MB of fees](../../code/wallets/pool-relay-flooding/walls.out) per block. Renewing the two layers of rivals [takes](../../code/wallets/pool-relay-flooding/served_bound.out) about 1,500 group proofs per block.

### Thin miners: a sketch

Suppose that one of a thin miner's peers is a fat node that follows P1–P6. A tick and $c$ pulls after that peer builds a template, the miner's set has at least the template's fees. So another peer that wants all these payments omitted must match their fees, apart from one tick's arrivals. There are two gaps in this. Pulls have no deadline, and an honest tree with cuts can fail P6's test of weight, and go unmined until the peer rebuilds.

Omitted payments fall back on the lane. A light item that stays pooled at the fat peer, behind $o\le 8{,}456$ older units of weight, waits $o/\max(24/c-3,1)$ blocks of such miners. From $c=5$ on, that can exceed a bundle's life of 4,096 blocks.

In the first stage, thin miners also do poorly when their peers' pools differ. Each peer's list brings a block proof, and two lists use up the slack. With eight disjoint pools of five payments and no attacker, [our prototype](../../code/wallets/pool-relay-flooding/relay_cases.py) mines 10 of the 40 in a block.

## Appendix C. Attacks on our policy

These seven attacks explain clauses that might look arbitrary. [In our prototype](../../code/wallets/pool-relay-flooding/relay_cases.py), each fails under the rules and succeeds once its clause is switched off. The figures are from the runs with the clause off.

- **Borrowed tags.** A chosen peer offers a real item's id under its victims' tags, which locks them, and has the item reach the pool by another route before it answers. If the node then ignored the answer, one liar could keep the victims out and never be banned. So P4 compares an item with its offer even if it was pooled in the meantime.
- **Muting honest peers.** On grants of 8 Mbit/s, valid bundles of 16 groups make honest peers late, and eight such bundles mute all eight peers. Hence the least grant of about 12 Mbit/s, at the price that slower nodes relay nothing. At that rate the largest answer takes 2 s of the 4 s allowed, so offers that share the link can still make honest peers late on a long round trip.
- **Bunched answers.** Strangers hold back their answers and send 72 MB at once. All eight chosen peers become late and are muted, and only 88 of 256 payments are mined. So P4 reads each link at its share.
- **Blocks ahead of grants.** At 1 Gbit/s, sending a full block on all 136 links takes 4.4 s, which is longer than $D$, so the sender's answers come late and it is muted. P4 sends blocks for others last. On the 128 links without a grant they then take 20 s, if the grants fill four fifths of the uplink.
- **Buying a place in the first list.** If the first list were picked by wtxid, a payer could prove four times and keep the least. Of 60 such payments 57 get in, against 123 of 300 others. P5 uses the miner's secret order instead.
- **Using the slack twice.** Two peers each use the slack in what they serve to a thin node that merges. The joined template is then too heavy for the next thin node, and none of its payments is mined. So P6 allows the slack once for the whole set.
- **Riding on honest fees.** A peer pads a template of well-paying honest bundles with bundles that pay only the minimum, or with needless block proofs. So under P6 every bundle must pay band 0, and a lone block proof must either pay as an item or count in the test of weight.
