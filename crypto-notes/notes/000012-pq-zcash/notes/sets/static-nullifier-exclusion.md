# Static nullifiers, with exclusion proved by anyone

A shielded ledger stops double spends by remembering. Spending a note reveals its *nullifier*, and validators refuse any nullifier that they have seen before. In [Ben-Sasson et al.'s Zerocash](https://eprint.iacr.org/2014/349), and in Zcash's Sapling and Orchard, the nullifier is *static*: a note has only one, and it matters forever. At 100 transactions per second the set grows by 0.2 TB a year. How can validators forget it?

[Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, answers with the evolving nullifiers of [Bowe and Miers](https://eprint.iacr.org/2025/2031). A note gets a new nullifier in each *epoch*, a fixed run of blocks, and a service extends each note's *exclusion proof*, which shows that none of its old nullifiers has appeared. Here we keep the static nullifier and take exclusion out of the wallet altogether. A nullifier is public once its transaction is broadcast, so proving that it is absent from history takes no secret. Anyone can do it, in the clear, after the wallet has finished.

Hashes and hash-based proofs are enough for this. At the same load a validator keeps about 0.3 GB of nullifiers, provided that untrusted helpers keep up with their proving, and a wallet's proof costs no more for a year-old note than for a new one. In return, somebody must keep all history at hand, wallets scan every transaction, and a dropped transaction can always be linked to its retry.

## The idea

Think of the nullifiers on chain as one log. We say that consensus *files* a nullifier when it appends it. A *pointer* divides the log in two. The entries before it have been inserted into a hash trie, of which a validator keeps only the root. Other parties, the *holders*, keep the trie itself. The entries after the pointer lie in the validator's *window*, where it keeps them in full. With seven nullifiers filed and five inserted, the log looks like this:

    n1  n2  n3  n4  n5 | n6  n7
      under the root   | in the window

A new nullifier must be absent from both parts. The validator searches the window itself, and a holder supplies a *path* for the rest. A trie places each value by its own digits, so there is only one leaf where the nullifier could be. The path opens that leaf and shows that it is not there. The same path also gives the root that the trie would have with the nullifier added. So from time to time anyone can prove a batch of insertions, and validators move the pointer on. This is how they *prune*. A ledger can start with pruning off, so that the window is the whole set, and turn it on later.

The difficulty is that roots change while transactions wait. Suppose that a transaction gets its path, and n6 and n7 are inserted before it is mined. Its path is now for an old root, and says nothing about those two. So the validator keeps the old root for as long as the transaction may live, and keeps n6 and n7 in the window for as long as it keeps that root. Whichever of its roots a path is for, that root and the window cover the whole log between them. [Leung et al.](https://eprint.iacr.org/2020/975) treat stale proofs this way in Aardvark, and the nullifier queues of [Light Protocol](https://github.com/Lightprotocol/light-protocol) are close to the whole arrangement.

Which root should a transaction use? It already names an *anchor*, the recent block whose note tree it spends from, and on our ledger it expires 64 blocks after that one. We take the trie's root after the same block. A path then lasts as long as its transaction, and nobody has a choice of root that could mark it.

Two more steps make this scale. The log is split into *shards* by the nullifiers' first digits, each with its own root and pointer, so a holder can keep as little as one shard, which grows by about 5 MB a year. And the *aggregators*, who merge wallets' proofs into a proof for the block, check paths inside their merge proofs, so that the paths need not go on chain.

A wallet still has to learn which of its notes are spent. It reads every nullifier in the stream of blocks that it already scans for incoming payments. It never asks about a particular nullifier, and so has no questions to keep track of. For exclusion and syncing, then, it can be *stateless*: as long as some archive serves the stream, [its files are only a cache](../../goals.md#r39), which may be lost or copied.

## What we prove

We assume that hash collisions are hard to find (error $\mathrm{Adv}^{cr}$) and that witnesses can be extracted from the recursive proofs (error $`\varepsilon_{ext}`$). The second result also assumes that an owner's signed approval cannot be forged ($`\varepsilon_{auth}`$) and that nobody finds a preimage of zero ($\varepsilon_0$).

1. **No double spend** (Theorem 1). Even if every miner, holder and prover is malicious, no nullifier is filed twice, no note is spent twice and no two notes share a nullifier. This holds on every fork, except with probability $`\varepsilon_{ext}+\mathrm{Adv}^{cr}`$.
2. **A path always exists** (Theorem 2). Except with the error of Theorem 1, every unfiled nonzero value has a path of at most 10.3 kB, valid for its transaction's whole life. Nor can anyone *burn* an honest owner's note by filing its nullifier without approval, except with probability $`\varepsilon_{ext}+\mathrm{Adv}^{cr}+\varepsilon_{auth}+\varepsilon_0`$.
3. **Sync traffic depends on no key** (Theorem 3). Once a session has started, what a wallet sends while it syncs, and when, can be simulated exactly from its starting height, a speed setting and the refetches that its user asks for. This survives restores, clones and rollbacks. If the wallet scans faster than blocks arrive, its anchor depends only on the chain tip that it was served just before releasing the transaction.
4. **Pruning gives a strong observer almost nothing** (Theorem 4). Take an observer who is handed every transaction as the wallet releases it. Its privacy advantage is at most $`2(\varepsilon_{ext}+\mathrm{Adv}^{cr})`$ above what it has when validators check the unpruned set and ignore the data of pruning.
5. **Three barriers** (Theorems 5 to 7), each in its own model. If a stateless wallet looks up values that its spends may show, in the background and in the clear, then an early lookup, a race between two of its transactions, or a drop and a retry that a miner can time, can link it to a mined spend. Next, suppose that, as here, a spend is one message, that what it reveals depends only on the note's key and the height, and that anyone can show from this and the chain that it is new. Then a dropped spend stays linkable to its retry. And if such a scheme hides the ages of notes and seldom reads cold storage, then the data kept at hand must grow linearly with the number of nullifiers.

Section 9 gives a variant in which a spend inserts its own nullifier. Theorem 8 carries Theorem 1 and the existence of paths over to it.

## What it costs

We work at two loads, a *small scale* of 100 transactions per second and a *large scale* of 50,000. Each transaction has two inputs and two outputs, and blocks come every 75 seconds. These figures are [computed](../../code/sets/static-nullifier-exclusion/costs.py), and section 10 explains them. Hash calls, times and cores are for the *keyed-data mode* of section 1, which saves calls by asking more of BLAKE3.

| | Small scale | Large scale |
| --- | --: | --: |
| The unpruned set: growth per year | 0.2 TB | 101 TB |
| A validator's nullifiers, with prompt insertions: mean | 0.29 GB | 144 GB |
| The same: upper bound at this load | 0.45 GB | 229 GB |
| Holders' nullifiers, all shards together: growth per year | 0.18 TB | 88 TB |
| CPU cores kept busy proving exclusion and insertion | 0.09–0.14 | 46–72 |
| A wallet's daily scan, with ML-KEM-1024 ciphertexts | 15 GB | 7.7 TB |
| The nullifiers within that scan | 0.55 GB | 276 GB |

A spend puts its 32-byte nullifier on chain, and pruning adds about 0.3 byte to that. Its path, typically 0.7–0.9 kB, travels with it between nodes. For each nullifier the helpers prove [82–114](../../code/sets/static-nullifier-exclusion/keyed-data/run.out) *hash calls*, or compressions inside a circuit, which take about 0.5–0.7 ms. In the cell design's default, the standard mode, they prove 126–174. The wallet's whole proof [takes](../../code/systems/cell-design/bench/table.out) about 0.08 s and has 59 kB, in either mode.

Tachyon's validators keep two epochs. Counting nullifiers alone, at four per transaction and 4,096 blocks per epoch, that window comes to 8 GB at the small scale, against our 0.29 GB. But its older history can stay in cold storage, whereas ours is consulted on every spend. Its transactions also survive one epoch boundary, whereas ours live for 47 to 54 blocks after release.

The construction has these limits.

- **It never heals.** A scheme *heals* if a retry shows nullifiers that cannot be linked to exposed ones, as [pairs of epoch nullifiers do](healing-exposed-nullifiers.md) once the anchors are two epochs apart (section 9 there). Here, whoever saw a dropped transaction recognizes its retry, and a miner can refuse its nullifier forever. This is a known property of Zerocash-style nullifiers. Once pruning is on, a dropped transaction's nullifiers may also leak onto the chain, since merge proofs are not hiding. Two copies of a wallet that race to spend the same note cause just such a drop.
- **It needs unpaid helpers.** Every spend needs a live holder of its shard, who sees the nullifier early. If nobody proves insertions the ledger stays safe, but windows grow as the unpruned set does.
- **Wallets scan everything.** Before each spend a wallet must have scanned to the live tip without gaps, or its anchor would show how long it had been offline. The scan must outpace full blocks, which at the large scale takes 7 to 8 CPU cores per account for trial decryption alone.
- **Our trie can be deepened by grinding.** Merge proofs check paths of up to 17 levels. Pushing a chosen nullifier's path beyond that by brute force takes $2^{68}$ trials at the small scale and $2^{77}$ at the large, or about $2^{35}$ and $2^{39.5}$ steps of Grover's algorithm, for an attacker who knows the nullifier in advance. The path must then go on chain, where it competes for 65,536 unpriced bytes per block.
- **A new validator replays the chain.** The rules give no way to join from a snapshot.

## 1. Notation, parameters and assumptions

This construction is the nullifier set of [the cell design](../systems/cell-design.md), which builds each transaction from identical cells of two inputs and two outputs. That design has [its own specification](../systems/cell-specification.md). Here we fix our own copy of the rules that exclusion needs, and argue from those.

A *word* is a 64-bit integer, and $[x,y,\ldots]$ is a list of words. A *value* is a 32-byte string, and $0$ is the all-zero value. For a list $L$, the sublist $L[i,j)$ has the indices $i,\ldots,j-1$, the sublist $L[i,\cdot)$ runs to the end, and $L+k$ is $L$ with $k$ appended. A subscript $a$ names an action (an input paired with an output), but in sections 2.5 and 6, $a$ alone is a height. Figures are for [profile P1](../../conventions.md#security-bounds), with round error $2^{-128}$ and 256-bit digests.

| Symbol | Meaning | Small scale | Large scale |
| --- | --- | --: | --: |
| $c$ | Octal digits that name a shard, fixed when pruning is turned on | 5 | 8 |
| $B_c$ | Cap on cells per block | 15,000 | 7,500,000 |
| $\delta_b$ | Depth of one block's subtree of the note tree | 10 | 15 |
| $\delta$ | Depth of the note tree | 31 | 36 |

The cap $B_c$ is a constant of the *consensus branch*, the stretch of chain between two upgrades. Fees adjust so as to keep blocks half full, so we set the cap at twice the load. At the large scale a block's subtree fills slightly before the cap is reached, so these parameters sustain 47,800 transactions per second rather than the full 50,000.

### Hashes

A circuit saves hash calls by using every input of the compression function. BLAKE3's compression takes a 32-byte key and a 64-byte block, so by putting data in the key slot we can hash three values in one call. We call this the *keyed-data mode*, and our rules and figures are for it.

The *unit* $`h_{\tau}(x,y,z)`$ is one compression with tweak $\tau$, the value $x$ in the key slot and $y\Vert z$ as the block. Trees are built from units. A *domain hash* $`H_{dom}`$ is keyed BLAKE3 under a constant key $`K_{dom}`$, on inputs whose length is fixed by the domain and below 1,024 bytes. A *hash chain* starts from $`K_{dom}`$ and absorbs zero-padded 64-byte blocks, with a tweak that names the domain, the block's index and whether it is the last. Its first block or its length fixes the number of fields. The functions $`H_{stmt}`$, $H_U$ and $`H_{kd}`$ are hash chains. All the $`K_{dom}`$ are distinct, and tree nodes, hash chains and domain hashes use disjoint families of tweaks. Outside the circuit we also use $B$, which is personalized BLAKE2b-256.

An *evaluation* is a function's name together with an input. A *collision* is a pair of different inputs to the compression (key slot, block, tweak, length and flags) with equal outputs, each having the tweak, length and flags of some evaluation. A collision of $B$ or of the header hash also counts.

**Lemma 1 (modes).** Two different evaluations of units, domain hashes or hash chains with equal outputs yield a collision.

*Proof.* Compare the inputs to the last compressions. If they differ, they are the collision. If they are equal, the tweak family is the same. For tree units the input is the whole evaluation, so the evaluations coincide. For domain hashes and hash chains, the flags or the index say whether this is the first block, so both are first or neither is. If both are first, the key slots are equal constants, so the domain and all blocks agree. Otherwise the key slots are equal outputs of the previous compressions, and we repeat the argument there. ∎

From now on, "equal" in a proof means that the two things are equal, or else the reduction can compute a collision and output it.

### Assumptions

**Collisions.** $\mathrm{Adv}^{cr}$ bounds the probability of outputting a collision. For a random function it is at most $q^2/2^{257}$, where $q$ counts the evaluations made by the adversary, by the extractor and in one incremental rebuild of all the trees.

Since tree nodes put free data in the key slot, this is *free-start* collision resistance of the compression. That is a stronger assumption than collision resistance of keyed BLAKE3, and goes beyond BLAKE3's stated goals. By default the cell design uses a [*standard mode*](../systems/cell-standard-blake3-mode.md) instead, which calls keyed BLAKE3 only through its public interface and needs only collision resistance under each public key. That mode takes [126–174](../../code/sets/static-nullifier-exclusion/keyed-data/run.out) hash calls per nullifier, against our 82–114. The end of section 3 carries our lemmas over to it.

**Zero.** $\varepsilon_0$ bounds the probability of outputting an evaluation whose output is $0$. For a random function it is $q/2^{256}$.

**Extraction.** A block carries *stamps*, which are recursive proofs over trees of digests. For each stamp it also carries a *map*, which names the digests that the block relies on. These are *active*, and the other subtrees are each *cut* down to one digest. We assume that every algorithm that outputs chains has a straight-line extractor. Except with probability $`\varepsilon_{ext}`$, the extractor outputs either a collision or, for every active digest, a witness for one of the three relations Cell, Cleared and Update of section 2.

This assumption covers the correctness of the circuits, and the random-oracle heuristic at [each level of recursion](../../07-recursion.md). It also covers the wallet proofs' [*simulation trapdoor*](../../08-zero-knowledge.md). Following [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010), these proofs accept a hash preimage of a public constant in place of a witness. Nobody generates that preimage, and whoever found one could forge proofs. Appendix C.11 of [the cell design](../systems/cell-design.md) puts figures on the resulting bounds, with the hashes modeled as oracles.

**Authorization.** Every note names a *policy*, which says who must sign to spend it. A policy digest $pol$ is *honest* if its signing quorum is not corrupt. The quorum *approves* an action by signing the transaction's signature hash, which covers every nullifier, for a range of actions that includes this one. $`\varepsilon_{auth}`$ bounds the probability that an accepted action has an honest $pol$ in its extracted witness although the quorum did not approve it. This is all that we use of the authorization layer, which is the subject of Theorem 2 of the cell design.

### Quantum attackers

Theorems 1, 2, 3(a), 3(c) and 8 argue about chains together with their witnesses, the simulation in Theorem 3(b) is exact, and the reduction in Theorem 4 runs the adversary once. By [the one-run lift](../../12-quantum-proofs.md), they therefore hold against quantum adversaries that send classical messages. For this the four errors must be taken against such adversaries, and the extractor must return its witnesses beside the messages of one run, leaving the distribution of those messages unchanged.

The tests behind the barriers of section 8 are classical, so a quantum observer can run them too, and the barriers stand for schemes whose wallets and helpers are classical.

The two random-function values above count classical queries. If $q$ counts quantum queries in the same way, [our oracle lemmas](../quantum-proofs/quantum-oracle-kit.md) give at most $3q^3/2^{256}$ for a collision (K4c and K4e) and $(2q+1)^2/2^{256}$ for a preimage of zero (K2). These [reach 1](../../code/sets/static-nullifier-exclusion/bounds.out) at $2^{84.8}$ and $2^{127}$ queries. Lemma 6 also counts classical queries, and its quantum form follows its proof.

## 2. The construction

We start from a shielded ledger with static nullifiers (sections 2.1 and 2.2) and add the pruning (sections 2.3 and 2.4), which the wallet's proof never sees.

### 2.1 Notes and the wallet's relation

A note's *opening* is $\omega=(pol,nk,bl,v,\rho,rcm,\mu,amt,w_2,w_3)$. Five of these fields are values: the policy digest $pol$, the nullifier key $nk$, the address's blinding value $bl$, a value $\rho$ that makes the note unique, and the commitment randomness $rcm$. The bit $\mu$ marks a *mint*, a coinbase note whose value is public. The rest are words: a committed amount $v$ and a public amount $amt$, both below $2^{51}$, and $w_2$ and $w_3$, which locate a mint on the chain.

An opening defines an owner digest $ow$, an address key $pk$, a commitment $cm$, a leaf $\lambda$ of the note tree and a nullifier $nf$:

```math
ow=H_{ow}(nk\Vert pol),\quad pk=H_{pk}(ow\Vert bl),\quad cm=H_{cm}([0,v]\Vert\rho\Vert rcm\Vert pk),
```

```math
\lambda=H_{leaf}(cm\Vert[\mu,amt,w_2,w_3]),\quad nf=H_{nf}(nk\Vert rcm\Vert\lambda\Vert bl).
```

If $\mu=0$, we require $amt\le v$, and the note is worth $val=v-amt$. This lets consensus take a fee out of a committed amount. If $\mu=1$, we require $v=0$, and the note is worth $val=amt$.

A transaction has $m$ *cells* of two *actions* each. Action $a$ spends one note and creates another, showing $nf_a$ and $cm_a$. These fields and $m$ form the transaction's *core*, which is signed. The anchor height $h$, a salt and the *links*, which commit to the hidden state passed from cell to cell, are not signed. A transaction together with a choice of these is a *version* of it.

The fee is $`\varphi=2m\,\pi(h)+n_X\pi_X`$, where $\pi(h)$ is the public price after block $h$, $n_X$ counts transparent items (public coins) and $\pi_X$ is a constant. A cell's statement $x$ holds $h$, the note tree's root $\mathrm{root}(h)$, the cell's two nullifiers and two commitments, the salt and other fields.

**Relation Cell.** A witness for a digest $d$ gives a statement $x$ with $`d=H_{stmt}(x)`$, and satisfies these rules for each action $a$ of the cell.

- **S1.** An opening $\omega_a$ gives $nf=nf_a$.
- **S2.** Either $val=0$, or a path of depth $\delta$ leads from $\lambda$ to $\mathrm{root}(h)$.
- **O.** $`cm_a=H_{cm}([0,v']\Vert nf_a\Vert rcm'\Vert pk')`$ for witnessed $`v'<2^{51}`$, $rcm'$ and $pk'$. As in Orchard, the new note's $\rho$ is the nullifier just shown.

The relation also has authorization rules, which we use only through $`\varepsilon_{auth}`$, and balance rules, among them $\varphi\le v'$ for action 0. The balance rules serve supply integrity, which is Theorem 1 of the cell design, and we do not use them. Nothing in the relation concerns exclusion. An action with nothing to spend takes a *dummy* input, a zero-value opening under the account's own policy.

### 2.2 Common consensus rules

Throughout, $t$ is the height of the block being validated.

- **Leaves.** For each action, consensus appends $`\lambda=H_{leaf}(cm_a\Vert[0,amt,0,0])`$, with $amt=\varphi$ for action 0 of a transaction and $amt=0$ otherwise. A mint $(value,cm)$ gives $`H_{leaf}(cm\Vert[1,value,t,rank])`$, where $rank$ is its rank among the block's mints.
- **Note tree.** The tree is ternary, of depth $\delta$, with the level in each node's tweak and $`H_{empty}()`$ at unused positions. Block $t$ fills the subtree of depth $\delta_b$ at a slot fixed by $t$, and that subtree's root is the *block root*. Slots rise with $t$, and the $\delta-\delta_b=21$ levels above the block roots have room for more than 15,000 years of blocks. We write $\mathrm{root}(h)$ for the whole tree's root after block $h$, and $\mathrm{ctx}(h)=(\mathrm{root}(h),\pi(h))$.
- **C1.** Header $t$ commits under $B$ to $\mathrm{ctx}(t-1)$, and to a list of the block's transactions and mints. For a transaction the list gives $m$, $n_X$, $h$, a digest of the core and a digest of the ciphertext fields. The header commits separately to the *evidence* and to the *durable section*. The evidence consists of the stamps and any *raw paths*, which are trie paths that the validator checks outside the circuit. It enters no transaction identifier. The durable section consists of the maps and the *update items*, each of which announces a batch of insertions.
- **C2.** Every anchor satisfies $8\mid h$ and $t-64\le h\le t-11$, and is at least the first height of the consensus branch of $t$.
- **C3.** The stamps verify. Every cell is active under the digest that the validator recomputes, which is $d$ or the $d'$ of rule N2, and every update item is active. Raw paths appear only where N2 needs them, and take at most 65,536 bytes per block, which we call the *raw-path space*. A block has at most $B_c$ cells and $3^{\delta_b}$ leaves.
- **C4.** Each $nf$, in order, is nonzero, passes N1 and N2, and is filed.

The cell design's rules on encodings, transparent data, fees and pool value play no part in exclusion. Consensus branches start at multiples of 64. An upgrade keeps the hashes of section 2.1, rules S1, S2 and O, the list of filed values, the anchors' grid of 8 and life of 64, and $c$.

### 2.3 The trie and two facts about it

A leaf of the trie holds up to three values, and an inner node has eight children, one for each octal digit. Say that a leaf holds three values whose next digits are 2, 2 and 5, and a fourth arrives with digit 7. The leaf becomes an inner node. Its children 2, 5 and 7 are leaves with two values, one and one, and its other five children are empty leaves. A value with digit 3 is now absent because child 3 is empty, and a value with digit 2 is absent if it differs from both entries of child 2.

Precisely, read a value $k$ as a little-endian integer and group its bits in threes from the top. The digits $`k_{(0)},\ldots,k_{(84)}`$ have three bits each, and $`k_{(85)}`$ is the lowest bit. The value's *shard* is its first $c$ digits. A list is *good at level* $i$ if its entries, which we call *keys*, are distinct and nonzero and share their first $i$ digits.

Let $L$ be good at level $i$. If $\lvert L\rvert\le 3$, its root is the leaf $`R_i(L)=h_{lf}(k_1,k_2,k_3)`$, with the keys in list order and padded with $0$. Otherwise let $L^{(j)}$ be the sublist whose digit $i$ is $j$, put $`y_j=R_{i+1}(L^{(j)})`$, and hash these eight children in two tiers of units:

```math
R_i(L)=h_{top,i}\big(h_{0,i}(y_0,y_1,y_2),\ h_{1,i}(y_3,y_4,y_5),\ h_{2,i}(y_6,y_7,0)\big).
```

The tweaks $lf$, $(0,i)$, $(1,i)$, $(2,i)$ and $(top,i)$ are all distinct. The empty list has the root $`Z=h_{lf}(0,0,0)`$, a [nonzero](../../code/sets/static-nullifier-exclusion/keyed-data/run.out) constant.

A *path* for $k$ consists of a depth $\ell\le 85-c$, a triple $(k_1,k_2,k_3)$ and four siblings per level, two for each tier. To *climb* from a value $y$, take each level $i$ from $c+\ell-1$ down to $c$, with $`j=k_{(i)}`$. Put $y$ at position $j\bmod 3$ among two of the siblings, and hash under the tweak $(\lfloor j/3\rfloor,i)$. Put the result at position $\lfloor j/3\rfloor$ among the other two, and hash under $(top,i)$ to get the next $y$.

One path supports two facts: that $k$ is absent, and what the root becomes when $k$ is inserted.

- **Fact $X(rt,k)$.** Climbing from $`h_{lf}(k_1,k_2,k_3)`$ gives $rt$, and no $k_j$ equals $k$.
- **Step $rt\to rt'$ on $k$.** $X(rt,k)$ holds, and climbing from the new subtree with the same siblings gives $rt'$. The new subtree is the leaf with $k$ written in its first zero slot. If no slot is zero, it is $`R_{c+\ell}([k_1,k_2,k_3,k])`$, and that list must be good at level $c+\ell$.

Helpers prove these facts through two relations. Neither fact involves a secret or any randomness, and the proofs are not hiding.

**Relation Update.** A witness for a digest $y$ gives keys $k^1,\ldots,k^n$, and steps on them, in order, that lead from $rt$ to $rt'$, where

```math
y=H_U([n+2^{32}c],rt,rt',kd),\qquad kd=H_{kd}(k^1,\ldots,k^n).
```

There are three circuits for it. Two take $n=256$ keys, at depth 9 and at depth 17. The third takes $n=16$ keys at the full depth $85-c$, so that no trie is too deep to update. A circuit's depth bounds the inner levels of both the old path and the new one. A circuit that accepts shorter paths must split a leaf at the true $\ell$, as the step says, because splitting at its own depth would give a false $rt'$.

**Relation Cleared.** To *clear* a nullifier is to show that it is absent from the pruned history. A witness for a digest $`y=H_{cl}(d\Vert k_0\Vert r_0\Vert k_1\Vert r_1)`$ is a Cell witness for $d$, together with a path for $X(r_j,k_j)$ of depth $\ell\le 17$ for each $r_j\ne 0$. The merge proof that verifies the cell's proof checks this, with $c$ as a constant of its circuit.

### 2.4 The pruning rules

$`\mathrm{Log}_s`$ is the list of the filed values of shard $s$, in chain order. At block $t$, a validator holds four things for each shard:

- the current root $rt$ and pointer $F$, which we call a *pair*;
- the pairs $(rt_g,F_g)$ as they stood after each of the eight blocks $g\in[t-64,t-1]$ with $8\mid g$;
- the *window* $`\mathrm{Log}_s[F_{min},\cdot)`$, where $`F_{min}`$ is the least pointer held;
- the log's length after each of the last 192 blocks.

Initially every pair is $(Z,0)$. Rule N1 checks the recent part of the log, N2 checks the old part, and N3 moves the boundary between them.

- **N1.** The nullifier $nf$ is not in the window of its shard, and is then appended to it.
- **N2.** Let a cell show $nf_0$ and $nf_1$, and let $rt_j$ be the root of the shard of $nf_j$ after the version's anchor block $h$. A leaf of the map may carry two bits $(e_0,e_1)$, which say which of the two the aggregator has cleared. It then stands for $`d'=H_{cl}(d\Vert nf_0\Vert e_0rt_0\Vert nf_1\Vert e_1rt_1)`$, where $`e\,rt`$ is $rt$ if $e=1$ and $0$ otherwise. The value $nf_j$ passes if $rt_j=Z$, or if an active $d'$ of the cell has $e_j=1$, or if a raw path for $X(rt_j,nf_j)$ verifies.
- **N3.** An update item is $(s,n,rt')$, with $`n\in\{16,256\}`$ and $rt'\ne 0$. The 256 keys from $F$ on must exist, and must have been filed at heights at most $t-128$, or at most $t-192$ if $n=16$. The validator computes $kd$ over $`\mathrm{Log}_s[F,F+n)`$ and requires $H_U([n+2^{32}c],rt,rt',kd)$ to be active. It then sets $rt:=rt'$ and $F:=F+n$. Items apply in order after the transactions, and a block has at most $\lceil B_c/64\rceil+1{,}024$ of them.
- **N4.** The state is a function of the chain prefix. A node keeps whatever leaves the state for 128 more blocks, and uses this *undo data* to rewind. After a deeper reorganization it replays the chain from an archive.

The ledger starts with *pruning off*: N3 is disabled, and cleared leaves, update items and raw paths are invalid. Every root is then $Z$ and the window is the whole log, so this is the ordinary unpruned set. Validators keep the filed list in order, with heights, and split it into shards when an upgrade enables N3 and so turns *pruning on*. The wallet rules are the same either way.

Nobody is paid for updates. How to pay for them is open.

**Relay.** The wallet *releases* a version by handing the whole of it to an *entry node*. That node checks the proofs, and then gets paths under the roots after block $h$ from any *holder*, a party that keeps $`\mathrm{Log}_s`$ as a trie. A holder that answers "already filed" must give a membership path. Paths travel onward with the version. A node drops a bad path without condemning the version, and caches the failure by $(rt,nf,\text{path})$.

A wallet's own node never fetches paths, since that would show the holder its network address beside the nullifier. It passes the version on without them, along a *stem* of nodes, one after another. Each node of the stem ends it with a fixed probability, and then acts as the entry node. This is the anonymity phase of Dandelion, by [Bojja Venkatakrishnan, Fanti and Viswanath](https://arxiv.org/abs/1701.04439). At 1/4 a stem has four nodes on average. Its other rules are open.

### 2.5 The wallet rules

These rules have two aims. What the wallet knows should be a function of its key and the chain, so that lost or stale files can be rebuilt. And what it sends while syncing, and when, should not depend on its notes. Theorem 3 makes both precise. A *host* is a computer that runs the wallet, and an account may have several.

The account has a static viewing key $K$, derived from its seed, and a *birthday* $a_0$, the height from which it scans. The birthday lies at least 128 blocks below the tip at which the first address is issued, since a reorganization can move a first payment below that tip. If the birthday is lost, the genesis height serves. The *frontier* at $a_0$ is the list of left siblings on the path from the slot of block $a_0+1$ to the note tree's root. It is all that the wallet needs of the older tree.

The delivery layer supplies a deterministic function *Detect*. It takes $K$, the core and ciphertext fields of one cell or mint, and $amt$, and returns either nothing or an opening of the leaf. It does constant work and sends nothing.

For a chain $C$ and a height $a\ge a_0$, the wallet's *record* $f(K,C,a)$ has two parts. The *public part* holds the block hashes of $[a_0,a]$, the cumulative work at $a$, the frontier at $a_0$ and the block roots of $(a_0,a]$. The *private part* has an entry for each leaf of $(a_0,a]$ that Detect opens. The entry holds the leaf's height, position, opening, $nf$ and path to the block root. If that $nf$ occurs in a core at a height above the leaf's and at most $a$, the entry holds this height too. The procedure *Sync* brings the record up to date.

- **W1 (read ranges).** Sync reads headers up to the tip $b$, finds the newest block $a$ of its record in that header chain, and truncates a working copy of the record to $a$, within the pace of W3. If there is no such block, then $a=a_0$ and the copy starts empty. Sync then reads $\mathrm{ctx}(g)$ for $`a-64<g<b`$, the frontier if $a=a_0$, and the lists of C1 for $(a,b]$ with their cores, ciphertext fields and mints. It reads this *stream* in ranges that are divided at fixed heights. Every Sync repeats this pass until a read of the headers finds $a=b$.
- **W2 (public acceptance).** Headers must chain from a built-in block and meet the work and difficulty rules. (Otherwise a false claim of work would lock the record under W3.) A range passes if all its fields match the headers, and the frontier, with empty subtrees to its right, hashes to $\mathrm{root}(a_0)$. A failure voids that range and all later ones.
- **W3 (pace).** At a time determined by public sizes and a fixed *setting*, a range closes, the record is replaced atomically and the next read starts. This *pace* leaves enough time for the worst case, in which every leaf is detected, and takes less than one block interval for a full block. A record is never overwritten from a chain of less work. Space for the public part is reserved, and the setting fixes room for $M_0$ private entries. Beyond that, the host drops first the entries spent at least 128 blocks below $b$, and then those of least (value, position). It raises a local flag and sends no message. A *refetch* happens only when the user asks, and starts at $a_0$.
- **W4 (status).** A note is spent if all 32 bytes of its $nf$ occur in a later core.
- **W5 (spend).** The proof is made after approval, which is possible because the anchor is unsigned, and after a Sync that ends with $a=b$. The anchor is the greatest multiple of 8 that is at most $b-10$. The version is released at a delay after that last header read which is the same for all hosts, and a host that misses the moment syncs again. No message but a released version holds a nullifier, a position or a function of either. No wallet rule reads the evidence, the durable section or a holder's answer, and a refusal is treated as a drop.

Three conditions fall on the neighboring layers of our design. First, the signer recomputes every $nf$ in the range that it signs, dummies included, since otherwise a host could pass off a real input as a dummy. Second, a dummy's $(\rho,rcm,bl)$ are derived from an account key and a nonce that is bound to the full view of the transaction being built, so that replayed randomness does not repeat a dummy beside other notes. Third, there is the usual domain separation. The derivations of $nk$, $K$ and the dummy key name the network and its parameters, so that one seed does not repeat $ow$ or its dummies across networks, and $nk$ is used only in $ow$ and $nf$, as Lemma 6 needs.

## 3. Basic lemmas

Nearly everything here uses one move: if two hashes are equal then so are their inputs, so we can walk down from a digest that we trust. For notes, this shows that a leaf and a nullifier each determine the whole opening.

**Lemma 2 (names).** Two openings with equal $\lambda$ are equal. Two openings with equal $nf$ are equal.

*Proof.* By Lemma 1, equal $\lambda$ gives equal $cm$ and equal words $\mu,amt,w_2,w_3$. Equal $cm$ gives equal $v,\rho,rcm,pk$; equal $pk$ gives equal $ow,bl$; and equal $ow$ gives equal $nk,pol$. Equal $nf$ gives equal $\lambda$. ∎

**Lemma 3 (note paths).** If a path of depth $\delta$ leads from an output $\lambda$ of $`H_{leaf}`$ to $\mathrm{root}(h)$, then $\lambda$ equals a leaf appended at a height at most $h$. A frontier that passes W2 equals the true one.

*Proof.* From the root down, each node of the path has the same output as a node of the tree, so its three inputs equal the tree's. After $\delta$ levels, $\lambda$ is a value at level 0. That is either a leaf or $`H_{empty}()`$, and the latter would be a collision across domains. The same descent, along the path to the slot of block $a_0+1$, fixes all the siblings in the frontier. ∎

An adversary can grind nullifiers, so we cannot count on the trie being balanced. But it stores whole values, and these run out of digits.

**Lemma 4 (depth).** If $L$ is good at level $i\le 85$, then $R_i(L)$ is defined, and has inner nodes only at levels up to 84.

*Proof.* The sublists are good at the next level. At level 85 the entries share 255 bits, so there are at most two of them and they form a leaf. ∎

The next lemma says that the two facts mean what they should, provided that the root they start from is a true one. Part (c) then makes the next root a true one, which is how a validator can trust a trie that it has never seen.

**Lemma 5 (facts).** Let $L$ be good at level $c$, let $rt=R_c(L)$, and let $k\ne 0$ be in the same shard.

- (a) If $rt=Z$, then $L$ is empty.
- (b) If $X(rt,k)$ holds, then $k\notin L$.
- (c) A step $rt\to rt'$ on $k$ gives $rt'=R_c(L+k)$.
- (d) If $k\notin L$, then a path for $X(rt,k)$ and a step on $k$ exist within depth $85-c$, and they are functions of $(L,k)$.

*Proof.* (a) $R_c(L)$ is not an output under a $top$ tweak, since the tweaks differ. So it is a leaf whose padded triple is $(0,0,0)$, and the entries of a good list are nonzero.

(b) Let $L_i$ consist of the entries of $L$ that agree with $k$ on all digits before digit $i$. Let $y_i$ be the value that the climb reaches at level $i$, so that $`y_{c+\ell}`$ is the path's leaf. We show that $y_i=R_i(L_i)$, by induction from $i=c$.

For $`i<c+\ell`$, the value $y_i$ is an output under $(top,i)$. So $R_i(L_i)$ is an inner node, $\lvert L_i\rvert>3$, and the path and the trie agree on the top unit's three inputs. With $`j=k_{(i)}`$, they then agree on the inputs of the unit at position $\lfloor j/3\rfloor$, whose input at position $j\bmod 3$ is $`R_{i+1}(L_i^{(j)})=R_{i+1}(L_{i+1})`$. This completes the induction, and shows too that all the siblings are the true ones.

At $i=c+\ell$, the value $y_i$ is the output of a leaf, so $\lvert L_i\rvert\le 3$ and $(k_1,k_2,k_3)$ is $L_i$ padded. If $k$ were in $L$ it would be in $L_i$, but no $k_j$ equals $k$.

(c) By (b), $L+k$ is good. Let $i=c+\ell$. If $`\lvert L_i\rvert<3`$, the first zero slot follows the last entry, so the new leaf is $R_i(L_i+k)$. Otherwise the new subtree is $R_i(L_i+k)$ by definition. At each level above, the list still has more than three entries, and only the sublist on the digit of $k$ has changed. So the climb gives $`R_{i'}(L_{i'}+k)`$ for $i'=i-1,\ldots,c$.

(d) Follow the digits of $k$ down the trie of $L$ to a leaf. By Lemma 4 there are at most $85-c$ inner levels, both in the trie of $L$ and in that of $L+k$. The leaf's triple holds entries of $L$ and zeros, and none of these equals $k$. ∎

**The standard mode.** In that mode a leaf is one keyed hash of 96 bytes, and an inner level is a binary tree of 64-byte nodes under the same key. There are no tweaks, and some domains share a key and differ only in length. The proof above uses tweaks only to tell leaves from inner nodes and to align levels. Here lengths do the first job, and counting down from the root, starting at level $c$, does the second. Equal outputs on inputs of different content or length are a collision. So the descent from $rt$ matches the true trie node by node, three nodes to a digit, and ends in a leaf exactly where the true trie does. Parts (a) to (d) follow, with paths of at most $96(85-c)+96$ bytes, which is 7,776 at the small scale and 7,488 at the large. Lemma 3 descends by position at a fixed depth, and Lemma N of [the page on the standard mode](../systems/cell-standard-blake3-mode.md) takes the place of Lemma 2.

One thing must be added, because no tweak now binds $c$. A Cleared circuit with another $c$ would read the wrong digits and could clear a filed key. So in this mode the cell design hashes $c$ into $`H_{cl}`$, as well as into $H_U$.

## 4. No double spend

Suppose that a nullifier sits at index $i$ of its shard's log, and that a transaction with anchor $h$ shows it again. Let $F'$ be the pointer after block $h$. If $`i<F'`$, the nullifier is under the root after block $h$, so N2 refuses it. If $i\ge F'$, it is still in the window, because the validator still holds that pointer, so N1 refuses it. The theorem makes this precise, and goes on from nullifiers to the notes behind them.

**The game.** The adversary plays every miner, holder, prover, aggregator and wallet. It outputs chains that are valid under sections 2.2 and 2.4, along with any openings it likes, and the extractor runs on all of them. The adversary wins if extraction fails, or if any of the following is false for one of the chains.

- (a) No value is filed twice, and every pair ever held for a shard $s$ has the form $`(R_c(\mathrm{Log}_s[0,F)),F)`$.
- (b) Leaves at different positions of the note tree differ, and openings of them have different nullifiers.
- (c) Every action with $val>0$ opens a leaf that was appended at a height at most its anchor, and opens it at the value fixed when it was created: $v'-amt$, or the mint's value.
- (d) No two actions have the same $\lambda$, and every opening of a leaf gives the same $nf$.

**Theorem 1 (no double spend).** The adversary wins with probability at most $`\varepsilon_{ext}+\mathrm{Adv}^{cr}`$. While pruning is off, the first half of (a) holds with certainty.

Extraction supplies a witness for each digest separately. What the theorem adds is that the rules fit those witnesses together without a gap. It assumes nothing about honesty, finality or liveness, and uses no wallet rule.

*Proof.* Suppose that there is no collision among the evaluations of consensus, the witnesses, the openings and the tries $R_c$ of all good prefixes of the logs, and fix one of the chains with its witnesses. By Lemma 1, an active digest that the validator recomputes as $`H_{stmt}`$, $`H_{cl}`$ or $H_U$ then has a witness for the matching relation, with the fields that the validator used.

(a) We induct over filings, update items and ends of blocks. The invariant is that each $`\mathrm{Log}_s`$ is good, and that every pair held has a nonzero root and the form stated in (a), with $`F\le\lvert\mathrm{Log}_s\rvert`$. It holds initially, and when the list is split into shards, since all pairs are then $(Z,0)$.

*A filing.* Let $nf$ be filed with anchor $h$. By C2, $h$ is one of the eight heights whose pairs are held. Let its pair be $(rt,F')$, so that $`F'\ge F_{min}`$, and put $`L=\mathrm{Log}_s[0,F')`$. There are three ways to pass N2. If $rt=Z$, then $L$ is empty by Lemma 5(a). If a raw path verifies, then $nf\notin L$ by Lemma 5(b). If $e_j=1$, the Cleared witness has $r_j=rt\ne 0$ and $k_j=nf$, so it contains a path for $X(rt,nf)$, and again $nf\notin L$. By N1, $nf$ is not in $`\mathrm{Log}_s[F_{min},\cdot)`$, which contains $`\mathrm{Log}_s[F',\cdot)`$. So $nf$ is new in its shard, and hence in all shards, and it is nonzero by C4. No prefix of a log changes.

*An update item.* The Update witness has the validator's $n$, $c$, $rt$, $rt'$ and $kd$, so its keys equal $`\mathrm{Log}_s[F,F+n)`$. Applying Lemma 5(c) $n$ times gives $`rt'=R_c(\mathrm{Log}_s[0,F+n))`$, and N3 gives $rt'\ne 0$.

*The end of a block.* A pair is copied or dropped. Pointers only rise, so $`F_{min}`$ only rises, and the new window is a suffix of the old one.

(b) Let two positions hold equal $\lambda$, and so equal $cm$ and equal words. A mint and an action differ in $\mu$, and two mints differ in height or rank. For two actions $a\ne a'$, rule O opens the same $cm$ with $\rho=nf_a$ and with $`\rho=nf_{a'}`$. These are then equal, which contradicts (a). Openings of different leaves with equal $nf$ would contradict Lemma 2.

(c) Rule S2 and Lemma 3 give the leaf, and its words equal those of $\omega_a$. If $\mu=0$, the witness that created the leaf opens the same $cm$, so $v=v'$. If $\mu=1$, then $val=amt$ is the mint's value.

(d) By Lemma 2, equal $\lambda$ gives equal openings, and so equal $nf$. For two actions this contradicts (a).

The argument holds for each chain, and the two bad events are counted once for all of them. With pruning off, the window is the whole list, and N1 alone gives the first half of (a). ∎

A node that follows N4 has exactly the right state after any reorganization of at most 128 blocks, since it kept everything that left the state in those blocks. The theorem does not cover a node that imports its roots from peers.

Because every nullifier is public, anyone can also check part (a) without relying on the proofs at all.

**Corollary 1 (public check).** On any chain, a double filing can be found from public data alone, by sorting the nullifiers in the cores and finding two equal values. A holder of shard $s$ detects the first false $rt'$ by recomputing $R_c$.

*Proof.* Logs and pointers can be read from the cores and the update items, and (a) is a statement about them. ∎

This check is an audit, which lies outside the consensus and wallet rules.

**Rules that cannot be dropped.** Each of these four changes would let a key that has left the window be filed again.

- If $r_j$ were not tied to the root at the anchor, the root of another list would clear the key.
- If the window followed only seven of the eight heights, keys inserted just after the oldest allowed anchor would be in neither that anchor's trie nor the window.
- If a node rewound its pairs without restoring the keys that it had dropped, the same would happen to keys above the restored pointer.
- If the prover could choose $kd$, an update with junk keys would move the pointer past 256 real ones.

Allowing a free choice among the recent roots would be safe. But the choice would mark retries on chain, and a relay could attach a path that is about to expire.

## 5. Completeness, no burn and state size

Safety would be easy if the rules could refuse honest spends. We next show that an unspent note stays spendable: its nullifier has a path however others have shaped the trie, later updates cannot spoil that path, and nobody can file the nullifier without its owner's approval.

**Theorem 2 (completeness and no burn).** In parts (a) to (e), fix valid chains with their witnesses and with no collision.

- (a) If $nf\ne 0$ is unfiled, then for every anchor $h$ that C2 allows there is a path for $X(rt_h,nf)$, where $(rt_h,F_h)$ is the pair of its shard $s$ after block $h$. The path has at most $85-c$ levels and $128(85-c)+96$ bytes, and is computed from $`\mathrm{Log}_s[0,F_h)`$ alone.
- (b) Take that path, either raw or, if $\ell\le 17$, inside a Cleared digest of the version's cell. With it, $nf$ passes N1 and N2 in every block $t$ that C2 allows, on every chain that contains block $h$ and on which $nf$ is unfiled, whatever others file or update.
- (c) If pruning is on and the 256 keys from $F$ on were filed at heights at most $t-192$, then an update item with $n=16$ has a witness, unless its new root is $0$. The witness depends only on $`\mathrm{Log}_s[0,F+16)`$.
- (d) No block needs an update item.
- (e) While pruning is off, C4 accepts exactly the nonzero unfiled values, with no evidence.
- (f) Let $\omega$ be an opening with an honest $pol$, chosen by an adversary that knows every secret but the quorum's signing keys. Except with probability $`\varepsilon_{ext}+\mathrm{Adv}^{cr}+\varepsilon_{auth}+\varepsilon_0`$, its $nf$ is nonzero, and is filed only by an action that the quorum approved and, if $val>0$, only after its leaf was appended.

*Proof.* (a) This follows from Theorem 1(a) and Lemma 5(d). A level has four siblings, and the leaf has three values.

(b) The pair after block $h$ is a function of the prefix up to $h$, and is held while $t\le h+64$. Update items change only the current pair. N1 passes because $nf$ is unfiled. By C2, $t$ and $h$ lie in one consensus branch, so the circuits are unchanged.

(c) Apply parts (d) and (c) of Lemma 5 sixteen times to a good list.

(d) No rule requires one.

(e) All roots are $Z$, and the windows are the whole logs.

(f) If $nf=0$, we have a preimage of zero. An action that files $nf$ has the witness $\omega_a=\omega$ by Lemma 2, and so has the same $pol$ and $val$. Apply the definition of $`\varepsilon_{auth}`$, and Theorem 1(c). The adversary cannot use the waiver that S2 grants to dummies, since $nf$ fixes $val$. ∎

Theorem 2 says that the evidence exists. To be included, a version also needs a willing miner, and one honest copy of each shard that it touches, those of its dummies included. A path deeper than 17 levels also needs room in the raw-path space. That space is unpriced and open to any cell with $e_j=0$, so shallow paths can fill it without any grinding. Deep inputs therefore need miners to adopt a policy of preferring paths with $\ell>17$.

It remains to bound what a validator keeps. A nullifier stays in the window while its batch fills, while the batch ages enough for N3, and until the last root without it has expired. If insertions keep up, that comes to less than a batch per shard, plus a few hundred blocks' worth.

**Proposition 1 (window).** Let $\kappa\ge 0$. Suppose that after every block $g$, each shard has fewer than 256 keys from $F$ on that were filed at heights at most $g-192-\kappa$. Then all the windows together hold at most $255\cdot 8^c$ keys plus those of the last $256+\kappa$ blocks, or of the last $384+\kappa$ blocks if we count undo data.

*Proof.* At block $t$, we have $`F_{min}=F_g`$ for some $g\ge t-64$. From $F_g$ on, at most 255 keys were filed at heights at most $g-192-\kappa$, and the rest were filed in $(g-192-\kappa,t]$. With undo data we have the same set for block $t-128$, plus the later keys. ∎

The hypothesis needs provers who work unpaid, miners who carry their items, room under the cap on items, and no backlog left from the time when pruning was off. Here $\kappa$ is their delay: how many blocks an item with $n=16$ may wait after N3 first allows it. If the hypothesis fails, the windows grow toward the unpruned set, and safety is untouched.

## 6. No lookups and no marks

A wallet's files get lost, restored from old backups and copied to other computers. A wallet that asked about its own notes would then ask again, and a server could recognize the questions. Ours has no such questions. Say that a host is restored from a backup made at block 900, on a fork that left the main chain after block 890. It truncates its record to 890, reads everything from there on at a fixed pace, and ends with the same record as any other host of the account at that tip. Started at the same moment, it would have sent the same messages at the same times if it had owned nothing.

**The game.** The adversary serves all reads, and calls Sync on named hosts with any headers and answers that it likes. Concurrently it may *Restore* a host to an empty disk, *Clone* it, *Rollback* its disk to any earlier content, or *Crash* it. It may pay the account any number of notes, and it sees every message and its time.

**Theorem 3 (stateless sync).**

- (a) *Exactness.* Let every chain fed be valid with witnesses, with no collision and with at most $M_0$ detected leaves. Let Sync pass to the tip $b$ of a chain $C$, with W3 allowing the overwrite. Then the record is $f(K,C,b)$, whatever disk the game had left the host with. A detected note with $val>0$ is marked spent if and only if an action of $C$ has its $\lambda$. For every $h\le b$ from the note's height on, its path to $\mathrm{root}(h)$ is a function of the record.
- (b) *Traffic.* For every adversary, even one that forges data, there is a simulator without $K$ whose messages and times equal those of all the Sync calls exactly. It is given the setting, the user's refetch requests and the birthday in force at the start and after each Restore.
- (c) *No marks.* Under the hypotheses of (a), take an input that spends a detected leaf. Its nullifier and its witness for S1 and S2 are functions of $(K,C,\text{leaf},h)$, and the witness has the same shape whatever the note's age. The anchor $h$ is a function of the tip that was served a fixed delay before release.

*Proof.* (a) The invariant is that every disk is empty, or holds $f(K,C',a')$ for some chain $C'$ fed earlier. It does not say how recent $C'$ is, and writes are atomic, so Restore, Clone, Rollback and Crash all preserve it.

Let $a\le a'$ be the height found in W1. Equal block hashes give $C'=C$ up to $a$. Every entry of a record carries its height, and the work can be read from the headers, so truncation gives $f(K,C,a)$. An empty copy becomes $f(K,C,a_0)$ once the frontier passes, since the frontier is then the true one by Lemma 3.

By W2 and C1, every field read equals that of $C$, and none is omitted. A transaction in a block $t>a$ has $h\ge t-64>a-64$ and $`h<b`$, so the host has read $\pi(h)$ and can compute $\varphi$, every $amt$ and every $\lambda$. Hashing a block gives its root and all the paths to it. So at the end $g$ of each range the copy is $f(K,C,g)$, and only such copies are written.

In the note tree after block $h\ge a_0$, the nodes above the block roots are functions of the frontier and the block roots of $(a_0,h]$, which gives the paths. By Lemma 2, an action has the note's $\lambda$ exactly when it shows the note's $nf$. If $val>0$, such an action lies above the leaf's height by Theorem 1(c), so the record notes it.

(b) The simulator keeps the public part of each disk, and applies the four disk operations to it. In W1, the height $a$ and the names and lengths of the reads depend only on the public part and the answers, and whether a pass repeats depends only on $a$ and $b$. Acceptance (W2), the times of writes and the rule on overwriting (W3) use only public data, and the public part written is a function of the accepted answers. Private work ends within the pace, dropped entries cause no message, and W5 allows no other message.

A finite pace exists. The worst case for a cell is two runs of Detect, two openings of eight compressions each, two copied paths, and six operations on search trees of at most $M_0$ entries. A truncation is one pass over $M_0$ entries.

(c) The nullifier and the witness are read from $f(K,C,b)$, and the path has depth $\delta$ for every leaf. The last sentence is W5. ∎

**Why Sync repeats.** Suppose that a host took its anchor from the tip at the start of a long pass. The chain moves on during the pass, so the anchor's age $t-h$, which is public, would grow with the time that the host had been offline. On one CPU core at the small scale, catching up on a day takes 8 to 9 block intervals, which shows on a grid of 8. After 5 to 7 days offline, the version would have expired by the time of its release ([computed](../../code/sets/static-nullifier-exclusion/costs.out) from the trial times of section 10).

So the host goes round again until it is level with the tip. If blocks arrive at the target rate, and scanning one takes a fraction $`\varrho<1`$ of an interval, a pass over $g$ blocks leaves a gap of mean $\varrho g$ plus a constant, and the repeats come to an end. A slower host cannot spend under W5. A server that withholds its tip can still age the anchor, and the release itself still comes later after a long absence.

**What the theorem leaves out.** The adversary starts the sessions, so (b) says nothing of when they start, and under W5 one ends just before each release (leak 5 of section 7). The delay of W5 must leave time to compute the upper part of each path from the block roots and to prove the largest transaction, or else a second session shows that the host was late. On a forged chain (b) holds and (a) does not. A block with valid work but invalid content can give a false credit or status, which shows only through the user's later acts. The theorem is also for reads of whole ranges. It does not cover fetching a memo after a hit, detection at a server, or private retrieval of rows, where a server can corrupt a row and watch who fails (Proposition 18 of [the lower bounds for stateless wallets](../wallets/memoryless-wallet-barriers.md)). Our public part grows by 27 MB per year. The cell design keeps a compact one instead, and may rebuild the note tree at an upgrade. Neither change involves a key, and part (a) does not cover them.

**Floods.** Anyone can pay an account a great many notes. Each costs the host one opening and one path of $64\delta_b$ bytes, so room for $M_0=10^6$ entries takes about 1 GB. Beyond that W3 drops entries, and the proof of (a) gives $f(K,C,b)$ less some entries, each kept one being exact. After any reorganization of at most 128 blocks, a dropped entry is still spent, or else was dropped in favor of $M_0$ entries that were each worth at least as much. Those were unspent at the time, or spent within 128 blocks, though they may since have been orphaned. A dropped entry returns with a larger $M_0$ and a refetch, which the server sees.

## 7. Privacy and what leaks

Paths and updates are computed from nullifiers, with no secret. So an observer who already sees every version as it is released should learn nothing from them: it could have played the holders and provers itself. Theorem 4 makes this precise. Weaker observers can gain something, and we list the leaks afterward.

**The games.** An efficient challenger with a hidden bit $\sigma$ runs honest wallets, which make real proofs. It hands every released version to the adversary, who plays all the other roles and may drop the version. The adversary feeds chains to the wallets. The challenger puts each chain to a public test of validity and drops an invalid one with no other effect, and beyond that test it reads nothing that is supplied outside the block hashes. The *advantage* is the difference, between the two values of $\sigma$, in the probability that the adversary outputs 1. We compare two meanings of "valid".

- $`\mathrm{Val}_P`$ is the pruned rule, of sections 2.2 and 2.4.
- $`\mathrm{Val}_N`$ is an unpruned rule, with the same circuits listed. It replaces N1 to N3 by "$`nf`$ was never filed", and lets the data of pruning through without checking it. A cell may be active under $d$, or under $`H_{cl}(d\Vert nf_0\Vert r_0\Vert nf_1\Vert r_1)`$ for any values $r_j$ supplied with the chain. Update leaves count as cuts, with their digests supplied likewise, outside the block hash. Update items and raw paths are opaque bytes.

Two rules of the cell design that are not part of C3 touch the same data. One requires every stamp to have an active leaf, and $`\mathrm{Val}_N`$ waives it for stamps with update leaves. The other caps the maps by the number of cells and items, and $`\mathrm{Val}_N`$ still counts the items.

**Theorem 4 (pruning and privacy).** For every such challenger and every adversary $A$ under $`\mathrm{Val}_P`$, there is an adversary $A'$ under $`\mathrm{Val}_N`$ whose advantage is at least that of $A$ less $`2(\varepsilon_{ext}+\mathrm{Adv}^{cr})`$. Its added cost is that of validating the chains fed. The two error terms count the work of $A$, the wallets and the extractor up to the last chain fed, and one rebuild of the trees.

*Proof.* $A'$ runs $A$. Testing $`\mathrm{Val}_P`$ takes no key, so $A'$ tests each chain itself and refuses it if it is invalid, as the challenger would. Otherwise it forwards the chain, with $r_j=e_jrt_j$ and the $H_U$ digests. A chain that is valid under $`\mathrm{Val}_P`$ and repeats no nullifier is valid under $`\mathrm{Val}_N`$, and the challenger then reads the same data in both games. So for each $\sigma$ the view of $A$ is the same, unless it feeds a chain that is valid under $`\mathrm{Val}_P`$ and has a repeat. The challenger and $A$ together are an algorithm that outputs chains, and we stop it at the first such chain. Theorem 1(a) bounds that event. ∎

So it is enough to prove privacy under $`\mathrm{Val}_N`$. There the roots, paths and items are bytes of the adversary's choice, and by W5 no wallet reads them or asks for them. [The cell design's privacy theorem](../zero-knowledge/cell-privacy-theorem.md) applies to this rule as it does to the plain unpruned set. It uses validity only as a public test, and in its Lemma U2, which bounds the chance that a valid chain files an honest account's nullifier without approval. Under $`\mathrm{Val}_N`$ an active digest of a cell still has a Cell witness for $d$, since a Cleared witness contains one, and no nullifier repeats. So the proof of Theorem 2(f) bounds that chance as before. The privacy theorem is stated for the wallet of the specification, with the hashes as oracles. It rests on witness indistinguishability, PRFs and the KEM, and assumes that a symbolic model captures the real wallet. Here is the nullifier's own share of it.

**Lemma 6 (nullifiers look random).** Let $`H_{ow}`$ and $`H_{nf}`$ be random oracles, and let $nk_1,\ldots,nk_u$ be uniform. The adversary gets the $ow_i$ for policies that it picks. It also gets an oracle on $(i,rcm,\lambda,bl)$, which returns either $`H_{nf}(nk_i\Vert rcm\Vert\lambda\Vert bl)`$ or a random function of the tuple. With $q$ queries, its advantage in telling which is at most $qu/2^{256}+u^2/2^{257}$.

*Proof.* Consider a third game, in which the $ow_i$ and all the answers are fresh uniform values. Both games equal it until two keys coincide or a query contains some $nk_i$. In the third game the view is independent of the keys, so this event has at most the stated probability, and it has the same probability in all three games. ∎

Against $q$ quantum queries to the two hashes, the advantage is at most $`8q^2/\lfloor 2^{256}/u\rfloor+u^2/2^{256}`$. Indeed, apply Lemma K5 of [our oracle lemmas](../quantum-proofs/quantum-oracle-kit.md) with the $nk_i$ as its keys, to their rows of both hashes in the first game and of $`H_{ow}`$ alone in the second. It puts each game within half of that bound from the third. At $u=2^{30}$ the classical bound [reaches 1](../../code/sets/static-nullifier-exclusion/bounds.out) at $2^{226}$ queries, and the quantum one at $2^{111.5}$. In both forms the $u$ keys stay hidden to the end.

A payer knows $rcm$ and $\lambda$, and whoever can view the account's incoming payments also knows $bl$ and $ow$. By the lemma, that is not enough to recognize the note's nullifier, provided that $nk$ is derived independently of the incoming key, which costs one PRF term. Circuits evaluate these hashes, so this conclusion uses the random-oracle heuristic. The hash $`H_{nf}`$ takes two compressions. If we idealize the compression instead, the chaining value between them is one more hidden key for each note, and $u$ grows by the number of notes.

**What leaks.**

1. *Retries.* All the versions that spend a note show the same $nf$ (Theorem 3(c)). Whoever saw a dropped version, or that of a clone that lost a race, can link it to the mined one, and can tell its real inputs from fresh dummies.
2. *Exposed nullifiers.* A miner can refuse a nullifier that it has seen, forever. A wallet that is fed a stale chain can show its entry node a nullifier that is already filed.
3. *Path requests.* The holder sees $nf$, the time and the node that asks, seconds before the rest of the network. The stem makes that node a relay instead of the wallet's own, but only a node that holds all the shards need never ask. The unpruned set has no such leak.
4. *Dropped versions on chain.* An observer who sees only the chain is weaker than the adversary of Theorem 4, and may gain from pruning. Merge proofs are not hiding, so a Cleared leaf that was cut may yield the nullifiers and roots of a version that was never mined. A first-level merge proof of two cells is small enough (74 kB) to enter a block as it is. Whether it yields them, and whether anything survives further levels, is open. The roots are fixed by the anchor and date nothing more, and the bits $e_j$ are the aggregator's choice. While aggregators are working, a raw path on chain marks a nullifier whose path was deepened.
5. *Sessions.* Servers see the time, range and setting of each session (Theorem 3(b)). So they learn $a_0$ at each restore, and see a session end just before each release. Someone with the full viewing key sees all the account's spends, and a delegated prover sees those of its inputs.
6. *Reorganizations.* Output 0 has $amt=\varphi$. If a reorganization deeper than 10 blocks moves its transaction to an anchor with another price, its $\lambda$ and $nf$ change. A rebuilt spend of it then shows one new nullifier beside old ones. The same holds for a mint that is mined again at another height or rank. Other outputs keep their nullifiers, since positions enter no hash.

**Losing the wallet's files.** Suppose that Detect opens every note paid to $K$, that no entry is dropped, that an archive serves the stream from $a_0$, and that valid versions get included. Then by Theorems 2 and 3, losses, rollbacks, restores and clones neither strand nor burn a note, and in a sync they change only the public range that is read. Exclusion relies on nothing that a wallet remembers: leaves are made unique by filed nullifiers and heights, and the wallet chooses neither its anchor nor its root (W5 and N2). A forgotten version may still leave a trace on chain through leak 4, which is absent while pruning is off and nobody makes Cleared leaves.

A wallet can still *pay twice*, since two approvals of one payment on disjoint notes can both be mined. Preventing that is a job for the rules on choosing inputs and retrying, in Appendix B.7 of [the cell design](../systems/cell-design.md).

## 8. Three barriers

Our wallets read everything, our nullifiers never heal, and our holders keep all history at hand. Could a cleverer scheme of the same kind avoid these prices? Each theorem below ties one price to one convenience, for the schemes in its model. The letters defined in each subsection are local to it.

### 8.1 Background lookups link a stateless wallet

Scanning is expensive, and it is tempting to look things up instead. Take a toy scheme in which a note has one pseudorandom tag per epoch, and a version shows the current tag of each input. When an epoch closes, a stateless wallet sends a server that epoch's tag for each unspent note, in the clear, and gets evidence that the tag is absent. This looks harmless, since those tags never appear on chain.

Now let two clones of the wallet race. One releases $V_1$, which spends the notes $n_1$ and $n_2$. The other releases $V_2$, which spends $n_1$ alone, and $V_2$ is mined. Anyone watching the mempool knows that the two belong together, since both show the tag of $n_1$, and has also seen the tag of $n_2$. But $n_2$ is still unspent. When the epoch closes, a host that knows nothing of $V_1$ duly looks up that very tag, and so ties its session to the mined $V_2$.

Theorem 5 shows that, in the model below, rescheduling the tags and lookups does not remove this link, as long as the wallet looks up something that a version can show.

**The model.** Heights count steps of the anchors' grid. A *point* is a note together with a public input, such as an epoch number. Its *value*, the tag of our example, is uniform and independent of all other values, as if from an ideal PRF.

Fix a note. A version anchored at $h$ may be mined at any $t\in(h,h+\ell]$. It *shows* the set $\mathrm{Sh}(h)$ of points whose values can be derived from it, and consensus files a finite subset $\mathrm{Fl}(h,t)\subseteq\mathrm{Sh}(h)$. Evidence for the anchor $h$ is any set $R$ from a family of *admissible* sets of points, read since the note's birth. A checkpoint, a child proof or a server's proof counts as the reads under it. All these sets depend only on heights, and a version that spends several notes shows these points for each of them. We assume four things.

- *Soundness.* A second spend runs into something that the first one filed. If $t_1\in(h_1,h_1+\ell]$ and $t_1\le h_2+\ell$, then $\mathrm{Fl}(h_1,t_1)$ meets $R\cup\mathrm{Sh}(h_2)$ for every $R$ admissible at $h_2$.
- *Clear reads.* To read a point, the wallet sends the input and a public function of the value, called its *key*, perhaps among decoys. Apart from the versions that it releases, the wallet's messages depend on a value only from the moment that it reads that point.
- *Stateless hosts that read in the background.* A host reads for every note that is unspent on the chain fed to it. The adversary picks its schedule of sessions, restores and rollbacks, and its messages depend on another clone's acts only through that chain. Which points of an unspent note it reads depends only on heights, the schedule and its own fresh randomness. Whether it releases a version depends only on these and the request. Neither depends on values, account secrets or other notes.
- *No pause.* The wallet can spend at every anchor, within a delay $`\theta<\ell`$. That is, for every $h$, under some schedule and with positive probability, the points read by tip $h+\theta$ contain an admissible set for $h$, and a host then releases a version anchored at $h$ on request.

The ban on account secrets matters: a secret bit that chose between reading a point and spending at the anchors that show it would defeat part (a) below. If the pattern is drawn from secrets that are independent of the values, and "no pause" holds for each choice of them, a part of the theorem that applies to a set of secrets of positive probability still gives a positive advantage. One of the countably many choices of point, anchors and schedules then serves such a set. The probability $p$ below is averaged over the secrets given the releases, and $\epsilon$ given the read as well.

Let $\phi$ be the depth to which the adversary can show a host a valid fork of its own, which is 0 for a miner and a server alone. Then $\Lambda=\ell-\theta+\phi$ measures how long a released version can be kept out of a host's sight and still be mined. We assume that $\Lambda\ge 2$. On our ledger a released version has at least 47 blocks to live, so $\Lambda$ is at least 5 steps.

For a shown point $x$, let $o(x)$ be the last anchor that shows it, which may be $\infty$. A *read of $x$ by $g$* is a schedule under which a host reads $x$ by tip $g+\theta$ with a probability $p>0$. Its rate of false matches $\epsilon$, on the chain fed, is the probability, given that the host does read $x$ by then, that the key of an independent uniform value is among the keys sent for the same input. Let $r(x)$ be the least $g$ for which there is a read of $x$ by $g$, or $\infty$ if there is none.

**The link game.** Two accounts hold notes of equal births and get the same requests. The adversary serves all the reads of one host $\mathcal{W}$ of account 0, and sets its schedule. This host starts from the seed with an empty disk, shares no randomness with other hosts and gets no request. Other hosts build the versions, at the anchors and under the schedules that the adversary chooses, and advantages are conditioned on their releasing. The two accounts' versions are handed over as "first" and "second", in an order set by a hidden bit, and one version of each account is mined. The adversary must decide whether the first is account 0's. A *delaying* adversary also chooses the legal height at which these versions are mined, and forks to depth $\phi$.

**Theorem 5 (background lookups link).**

- (a) *An early read links.* Take a shown $x$, and a read of $x$ by some $`g<o(x)+\Lambda`$. Then a delaying adversary wins with advantage $p(1-\epsilon)$. It needs one version per account, no drop and no retry.
- (b) If there is no such read, every $\mathrm{Fl}(h_1,t_1)$ holds either a point that is never read and is shown at unboundedly late anchors, or two points $`x^{*}\ne x'`$ with $`r(x^{*})`$ finite, $`r(x^{*})-1\ge o(x^{*})+\Lambda-1`$ and $`x'\in\mathrm{Sh}(r(x^{*})-1)`$.
- (c) *After a race, any read links.* Let $x\in\mathrm{Sh}(h)$ be a point of a note $n_2$, and take a read of $x$ by any $g$. Let each account release $V_1$ on the notes $`\{n_1,n_2\}`$, and $V_2$ on $n_1$ but not $n_2$, both at anchor $h$. Let $V_2$ be mined, and $n_2$ stay unspent up to tip $g+\theta$. Let the chain be independent of the hidden bit and of the values of $n_2$ and its counterpart. Then a server and a mempool observer win with advantage $p(1-\epsilon)$, with no help from miners, however many confirmations the wallet waits for.
- (d) If no shown point has finite $r$, then every mined version is in the first case of (b).
- (e) *After a drop, a read links too.* Let each account release $V_1$ at anchor $h_1$, which is dropped, and $V_2$ on the same note at an anchor $h_2$ with $\mathrm{Sh}(h_1)\cap\mathrm{Sh}(h_2)\ne\emptyset$, which is mined. Take $x\in\mathrm{Sh}(h_1)$ and a read of $x$ by some $`g<h_2+\Lambda`$. Then a delaying adversary wins with advantage $p(1-\epsilon)$. Under the hypothesis of (b), such $h_2$, $x$ and $g$ exist for every $h_1$ that shows a point with finite $r$.

So a scheme that reads all its filed points can avoid (a) only by reading late, and filing a second point that covers the wait. Part (e) catches it anyway, and so does (c), without a miner, if a version can spend two notes. A scheme escapes all three only if it never reads a shown point, and then by (d) it has a static nullifier in a weak sense: some filed point recurs at unboundedly late anchors.

*Proof.* Parts (a), (c) and (e) use one test. Run $\mathcal{W}$ under the given schedule. Take the value that the first account shows for $x$, or for the counterpart of $x$ in account 1. Output 1 if its key is among the keys that $\mathcal{W}$ has sent for that input by tip $g+\theta$.

Suppose that the chain fed to $\mathcal{W}$ has the note unspent, and is independent of the hidden bit and of the values of $x$ and its counterpart. Let $E$ be the event that $\mathcal{W}$ reads $x$. It has probability $p$ and is independent of these values. Releases depend only on other hosts' randomness, so conditioning on them changes neither fact. Let $\epsilon'$ be the probability that an independent value matches when $E$ fails. If the first account is 0, the output is 1 with probability $p+(1-p)\epsilon'$. Otherwise that probability is $p\epsilon+(1-p)\epsilon'$. The difference is $p(1-\epsilon)$.

(a) Take an anchor $h$ that shows $x$ and has $`g<h+\Lambda`$. This is $h=o(x)$ if that is finite, and otherwise any late one. The adversary has both versions mined at $h+\ell$, which is legal. The chain fed to $\mathcal{W}$ at tip $g+\theta$ need agree with the final one only up to $`g+\theta-\phi<h+\ell`$, so it can omit both versions. Apply the test.

(b) Now every shown $x$ has $r(x)=\infty$ or $r(x)\ge o(x)+\Lambda$. Write $\mathrm{Fl}=\mathrm{Fl}(h_1,t_1)$, which is nonempty by soundness at $h_2=h_1$ and "no pause". We claim that if $h_2\ge h_1$ and all $x\in\mathrm{Fl}$ have $r(x)>h_2$, then $\mathrm{Fl}$ meets $\mathrm{Sh}(h_2)$. Indeed, each point of the finite set $\mathrm{Fl}$ is read by tip $h_2+\theta$ with probability 0, so by "no pause" some $R$ admissible at $h_2$ misses $\mathrm{Fl}$. Soundness applies because $t_1\le h_1+\ell\le h_2+\ell$.

Take $`x^{*}\in\mathrm{Fl}`$ with the least $r$. If $`r(x^{*})=\infty`$, the claim applies to all $h_2\ge h_1$, and so one point of the finite set lies in infinitely many $\mathrm{Sh}(h_2)$. Otherwise put $`h_2=r(x^{*})-1\ge o(x^{*})+\Lambda-1>o(x^{*})\ge h_1`$. The claim gives an $x'\in\mathrm{Fl}\cap\mathrm{Sh}(h_2)$, and $`x'\ne x^{*}`$ because $`h_2>o(x^{*})`$.

(c) $V_1$ shows the value of $x$ and is never mined. The chain has $n_2$ unspent at every depth. The host $\mathcal{W}$ never held $V_1$, so nothing tells it that $n_2$ is pending. Apply the test.

(d) The hypothesis of (b) holds, and $`r(x^{*})=\infty`$.

(e) The adversary has both accounts' $V_2$ mined at $h_2+\ell$. As in (a), the chain fed to $\mathcal{W}$ omits them, and it never holds a $V_1$. Apply the test to the value that $V_1$ shows. For the last claim, apply (b) to $\mathrm{Fl}(h_1,h_1+1)\subseteq\mathrm{Sh}(h_1)$. In the first case, let $x$ be a point of $\mathrm{Sh}(h_1)$ with finite $r$, put $g=r(x)$, and let $h_2\ge g$ be an anchor that shows the recurring point, as $h_1$ does. In the second case, take $`x=x^{*}`$, $`g=r(x^{*})`$ and $h_2=g-1$, so that both anchors show $x'$. Either way $`g<h_2+\Lambda`$, because $\Lambda\ge 2$. ∎

In (c) and (e) the game tells the adversary which $V_1$ goes with which $V_2$. A real observer learns this from the values that both show, up to the scheme's rate of false matches. Part (c) uses only the clear reads, the stateless hosts and the release of the two versions, so it also covers schemes whose versions have no fixed life or that pause, such as our toy scheme. A rule that every retry spends all the old inputs avoids (c), but only while the wallet remembers what is pending. A clone, a restore or a co-payer who aborts brings the race about.

**Ways out.** The theorem matters only to designs whose hosts are stateless and whose reads must not link to spends. These are two of our goals: that reads be [independent of a wallet's secrets](../../goals.md#z24), and that they stay [safe after a restore or a clone](../../goals.md#r44). Such a design can download the data whole, or use private retrieval whose failures do not depend on the index. Reads made only on a request to spend are also outside the model, as is the one in section 2.4, which is made when the whole transaction is handed out.

Inside the model, the bound is small if reads are rare or keys are short. But an adversary can restore the host many times and test several points, and as $\epsilon$ nears 1 the wallet is reading nearly everything. Pausing for $\Lambda$ anchors escapes (a) and the second case of (b). It does not escape (c), nor (d) if spending resumes at unboundedly late anchors.

A wallet can also keep state. Our [routed nullifiers](routed-nullifiers.md) and [flat evolving tags](flat-evolving-tags.md) read shown points in the clear, and rely on the wallet's files. Run in the background without those files, both would come under Theorem 5(c).

### 8.2 Keyless clearing never heals

We let anyone decide whether a spend conflicts with history. If what a spend reveals does not depend on that history, anyone can also decide whether it conflicts with an imagined one, in which a dropped transaction was mined. If it does, the two spend the same note.

**The model.** A spend is one message with an *entry*, which is made from the note's key, the height and fresh randomness alone. That height is public. It fixes the *legal* heights at which the entry may be mined, and the least of them does not fall as the height grows. Clearing is a public algorithm that takes a list of (entry, height) pairs, a new entry and a height. Fix a note $n$, and any list of entries of notes whose keys are independent of its key. If any entry of $n$ is inserted in the list at a legal height, then any entry of $n$ that is cleared at that height or later is accepted with probability at most $\eta$. If none is inserted, an entry of $n$ that is cleared at a legal height is refused with probability at most $\varepsilon$.

**Theorem 6 (no healing).** Whoever has a dropped entry of $n$ can tell any entry of $n$ for the same or a later height from an entry of a note $n'$ with an independent key, with advantage at least $1-\eta-\varepsilon$.

*Proof.* Take the list that holds only the dropped entry, at its least legal height. Clear the new entry at its own least legal height, which is no lower, and output 1 on refusal. An entry does not depend on the list, so the first property applies if the new entry is from $n$, and the second if it is from $n'$. ∎

An entry that is salted with a digest of the chain's contents is outside this model. Theorem 10(a) of [the barriers on healing](healing-exposed-nullifiers.md) is a more general form, with a further term for the chance that the dropped spend itself is refused.

### 8.3 Hiding age keeps history warm

It would be pleasant to move old nullifiers to cold storage, and consult them only when an old note is spent. But if a version hides its note's age, whoever clears it cannot tell when that is. If cold reads are to be rare, the data at hand must wave through nearly every fresh nullifier and stop nearly every filed one. So it is an approximate membership filter for all of history, and the bound of [Carter, Floyd, Gill, Markowsky and Wegman](https://doi.org/10.1145/800133.804332) ("Exact and approximate membership testers", STOC 1978) makes such a filter pay for every key.

**The model.** The validator's state $V$ and all third parties' data $S$, block bodies included, are functions of the chain. Clearing is keyless, reads $V$ and $S$, and gets only the released version from the wallet. Cold storage is a fixed region $O$ of $S$. The *warm state* $M=(V,S\setminus O)$ is the rest, padded to its worst-case length of $\lvert M\rvert$ bits. The test $T(M,\text{version})$ runs clearing, and says "maybe" if clearing refuses or tries to read $O$.

After $N$ filings, a second spend is accepted with probability at most $\eta$. A first spend of a young note is refused with probability at most $\varepsilon$, and touches $O$ with probability at most $p$.

Age is hidden in the following sense. A simulator makes a valid chain with $N$ filings from randomness $z$, which includes any oracle and public parameters, and independent uniform $k_1,\ldots,k_N$. It makes a version from $(k,V,z)$ and fresh randomness, without being given an age. The probability of "maybe" differs by at most $\gamma$ between a second spend of filing $i$ and the simulation with $k=k_i$, and likewise between a young first spend and the simulation with an independent uniform $k$.

**Theorem 7 (warm state).** Put $\alpha=\eta+\gamma$ and $\beta=p+\varepsilon+\gamma$, and let $H_2$ be the binary entropy. If $\beta>0$ and $\alpha+\beta\le 1$, then

```math
\lvert M\rvert\ge N\Big((1-\alpha)\log_2\frac{1}{\beta}-H_2(\alpha)\Big).
```

*Proof.* In the simulated game, the test's answer is a randomized function of $(M,z,k)$. If $T$ does not say "maybe", clearing accepts. So "maybe" has probability $P_i\ge 1-\alpha$ at $k=k_i$, and probability $Q\le\beta$ at an independent $k$. The $k_i$ are independent of each other and of $z$, so

```math
\lvert M\rvert\ge I(M;k_1,\ldots,k_N\mid z)\ge\sum_iI(M;k_i\mid z)=\sum_iI(M,z;k_i).
```

Each term of the last sum is the divergence of the distribution of $(M,z,k_i)$ from that of $(M,z,k)$. By data processing, it is at least the binary divergence $d(P_i\Vert Q)$. Where $P\ge Q$, the function $d(P\Vert Q)$ rises in $P$ and falls in $Q$, so each term is at least $d(1-\alpha\Vert\beta)=(1-\alpha)\log_2\frac{1}{\beta}+\alpha\log_2\frac{1}{1-\beta}-H_2(\alpha)$. ∎

The bound is a trade-off. To touch cold storage on only a fraction $p=2^{-10}$ of young spends takes at least about 10 warm bits per key, if $\eta,\varepsilon,\gamma\ll p$. Our holders keep 210 to 225, with $p=0$. Schemes whose wallets download the filed data and prove exclusion themselves are outside the model.

## 9. A variant: exclusion fused with insertion

Nobody is paid for updates. Yet the path that clears a nullifier also gives the root with that nullifier inserted, so a spend could do its own insertion. The trouble is that two spends in one shard may have paths under the same root, and only the first can move it. This variant makes that rare by taking many more shards, with $c=8$ at the small scale and $c=10$ at the large. The spend that comes second is still cleared by its path, and its key waits in a queue for someone to insert it.

We keep the trie and replace N1 to N3. Letters defined here are local. A *fact* $(u,k,u')$ is a step $u\to u'$ on $k$. It *passes* if $u=Z$ and $`u'=h_{lf}(k,0,0)`$, or if a raw path verifies, or if $`h_{fx}(u,u',k)`$ is active under a fourth relation, which checks one step of bounded depth with $c$ as a constant of its circuit. Here $fx$ is a new tweak, and C3 admits raw paths where the rules below need them. For each shard the validator keeps a root $rt$, a queue $Q$ and a *journal*, which has one entry (height, key, old root) for each change of $rt$ in the last 64 blocks.

- **Y1.** The durable section gives $(i,u')$ for each $nf$. If $i=0$, let $u=rt$. Otherwise let $u$ be the old root of the $i$-th newest journal entry, which must have been made above the anchor $h$. Let $P$ consist of the keys of those $i$ entries and of $Q$. The fact $(u,nf,u')$ must pass, and $nf\notin P$.
- **Y2.** File $nf$. If $P$ is empty, set $rt:=u'$. Otherwise append $nf$ to $Q$.
- **Y3.** A *flush* $(s,u')$ applies after the transactions. The fact $(rt,k,u')$ must pass for the head $k$ of $Q$. Then $k$ leaves the queue and $rt:=u'$.

While pruning is off, Y1 asks only that $nf\notin Q$, Y2 always queues, and Y3 is disabled. Undo data covers changes of root and appends to the queue.

**Theorem 8 (the fused variant).** Theorem 1 holds with the same bound, with $`\varepsilon_{ext}`$ taken for Cell and the step relation, and with the current and journaled roots in place of the pairs. An unfiled nonzero value $nf$ has a fact under $rt$. Take a fact under a root that was current after block $h$ or later, with its path either raw or, if it is shallow enough, under the step relation. It passes Y1, with $i$ recomputed, in every block that C2 allows, on every chain that contains block $h$ and, before the version, the change that made this root, and on which $nf$ is unfiled. Finally, once $c$ is fixed, the fact that flushes a queued key is determined when the key is filed.

*Proof.* Let $F$ count the changes of $rt$, and put $`r_j=R_c(\mathrm{Log}_s[0,j))`$. The invariant is that the log is good, that $`Q=\mathrm{Log}_s[F,\cdot)`$ and $rt=r_F$, and that the $i$-th newest journal entry has the key $`\mathrm{Log}_s[F-i]`$ and the old root $`r_{F-i}`$. While pruning is off it holds with $F=0$.

In Y1 we have $u=r_j$ and $`P=\mathrm{Log}_s[j,\cdot)`$ for $j=F-i$. Lemma 5(a, b) gives $`nf\notin\mathrm{Log}_s[0,j)`$, so $nf$ is new. If $P$ is empty, then $`j=F=\lvert\mathrm{Log}_s\rvert`$, and $`u'=r_{F+1}`$ by Lemma 5(a, c). In Y3 the head is $`\mathrm{Log}_s[F]`$, and the same lemma gives $`u'=r_{F+1}`$. Parts (b) to (d) of Theorem 1 use only its part (a).

A fact exists by Lemma 5(d). A root that was current after block $h$ or later, and before the version, is either still current, or was replaced in a block above $h\ge t-64$ and so is in the journal. And $nf\notin P$, since $nf$ is unfiled. The flush of index $j$ is $`(r_j,\mathrm{Log}_s[j],r_{j+1})`$. Nothing can overtake it, because $P$ is nonempty while $Q$ is, and so only Y3 moves $rt$. ∎

Theorem 8 needs whole keys in the trie. If they were truncated, an attacker could grind two nullifiers of its own with the same truncation. Once one was inserted the other would have no step, and if queued it could never be flushed. The theorem also covers only nodes that replay the chain, not those that import their roots, queues, journals or undo data from peers.

The variant is a design on paper, with [a toy model](../../code/sets/static-nullifier-exclusion/trie_model.py) of its rules, and [we compute](../../code/sets/static-nullifier-exclusion/costs.out) its costs for the chain's tenth year. Its shards are shallow. A circuit of depth 6 takes 34 hash calls, which are the 33 of one step and $`h_{fx}`$, against the 82 of section 2, and it serves all but a fraction $5\cdot10^{-7}$ of random keys at the small scale and $2\cdot10^{-4}$ at the large. At the large scale the rest are 1,600 keys per block, far more than the raw-path space holds, so they need a second circuit, of depth 17 and 78 calls. An attacker finds a key of its own that needs this circuit in $2^{21}$ trials at the small scale and $2^{12}$ at the large, and four keys that force a raw path in $2^{57.4}$ and $2^{61.9}$.

A validator keeps a root per shard and a 72-byte journal entry per key for 192 blocks, the last 128 as undo data. That comes to 0.74 GB and 138 GB, once the queues left from before pruning have drained and as long as flushes are prompt. If a fact waits 2.5 blocks to be mined, 0.2% and 1.7% of keys are then queued.

The price is 72 durable bytes per cell, against 0.5, and they show when each path was fetched. A reorganization of a single block kills the facts under orphaned roots. A queued key costs a second fact, which is unpaid, and flushes need a cap per block, as update items do. And a waiting key *locks* its shard, since every later key queues behind it, even with a fresh fact. If nobody flushes, a shard locks after about 1.2 years on average at the small scale and after a week at the large, and from then on the validator keeps every new key of that shard. So the variant shrinks the unpaid work, but still needs someone to do it.

## 10. Parameters and costs

These figures are for the construction of section 2. Times and proof sizes are [measured](../../code/systems/cell-design/bench/keyed) on [the cell prototype](../../code/shared/cell-prototype) in the keyed-data mode, on one core of a Xeon 8375C. [A script](../../code/sets/static-nullifier-exclusion/costs.py) takes its unit times from those runs and [computes](../../code/sets/static-nullifier-exclusion/costs.out) most of the rest. [A second one](../../code/sets/static-nullifier-exclusion/bounds.py) adds [the holders' digests and the searches with many targets](../../code/sets/static-nullifier-exclusion/bounds.out).

A block files 15,000 nullifiers at the small scale and 7.5 million at the large, which makes $6.3\cdot 10^9$ and $3.2\cdot 10^{12}$ per year. With our choices of $c$, a single shard looks much the same at both scales. It gets about 0.46 keys per block, and fills a batch of 256 in about half a day.

### Validators

At the small scale, a key waits 278.5 blocks on average for its batch to fill, 128 more for the batch to age, and 59.5 for the last root without it to expire. That is 466 blocks in the window, or 594 with undo data. At the large scale these are 473 and 601. All this supposes prompt update items and no backlog.

| What a validator keeps | Small scale | Large scale |
| --- | --: | --: |
| Without pruning: growth per year | 0.2 TB | 101 TB |
| Keys in windows and undo data: mean | 0.29 GB | 144 GB |
| The same: bound of Proposition 1, with $\kappa=0$ | 0.45 GB | 229 GB |
| The same bound, with every block at the cap $B_c$ | 0.64 GB | 321 GB |
| Pairs | 0.002 GB | 0.9 GB |
| Log lengths, at one byte each | 0.006 GB | 3.2 GB |
| The bodies of the last 128 blocks | 2.2–2.3 GB | 1.1 TB |

So the nullifiers end up taking less room than the recent block bodies. The table counts no indexes. A validator [spends](../../code/systems/cell-design/bench/keyed/bench_native.out) about 1.5 µs per nullifier, on filing it and pruning it.

On chain, an update item takes 36 bytes for 256 keys, and the map takes one bit per key. Together that is 0.27 byte per nullifier, or 0.64 in the prototype, whose map spends a byte per cell.

Turning pruning on late leaves a backlog. After three years without it, draining the backlog takes at least 53 days at the small scale and a year at the large, with every block at the cap on items. The proving comes to 1,700 and 870,000 core-hours, and meanwhile validators keep the keys that remain.

### Provers

Each nullifier is proved twice, once to clear it and once to insert it. Only the first has to happen before its block is mined. An insertion by the circuit of depth $D$ takes about $4D+9.5$ [hash calls](../../code/sets/static-nullifier-exclusion/keyed-data/run.out), since it climbs both the old path and the new one at two calls per level.

| Per nullifier | Hash calls | Approximate time | Total with Cleared |
| --- | --: | --: | --: |
| Cleared, depth 17 | 36.5 | 0.13 ms | |
| Update, depth 9 | 45.5 | 0.33 ms | 82 calls, 0.46 ms |
| Update, depth 17 | 77.5 | 0.59 ms | 114 calls, 0.72 ms |
| Update, depth 80 ($n=16$) | 329.6 | 2.9 ms | 366 calls, 3.0 ms |

The time for Cleared is what its checks add to the first-level merge proof, the times for Update include merging, and the totals are sums of these parts. For comparison, aggregating a cell, which has two nullifiers, takes about 7 ms. Each independent set of aggregators or update provers repeats the work. In the standard mode the first two totals are 126 and 174 calls, and updates take 1.2 to 1.4 times as long.

Pruning adds no level of recursion, since both relations sit in first-level proofs. The block proof has 53.0 kB and takes about 4.1 ms to check, against 3.5 ms with pruning off. An update proof has 338 kB, above the cell design's cap of 131,072 bytes on stamps, so it must pass through the usual levels of merging before its items can enter a block. If nobody proves Cleared, the raw-path space carries 45 cells per block in year 1 and 35 in year 30. If nobody aggregates at all, a block holds two cells and no item.

### Holders and paths

With $N$ random keys in all, a path has mean depth $\sum_i\Pr[\mathrm{Poisson}(N/8^{c+i})\ge 4]$. This is 5.8 in year 1 and only 7.3 in year 30, at either scale. With empty siblings left out, [paths take](../../code/sets/static-nullifier-exclusion/keyed-data/run.out) 714 bytes on average in year 1 and 914 in year 30, against 10,336 at worst. Checking one outside the circuit takes about 1.4 µs.

Packed, a key takes about $258-\log_2N$ bits, or 26 to 28 bytes. At 28 bytes the holders together gain 0.18 TB per year at the small scale and 88 TB at the large, while one shard reaches about 5 MB in year 1 and 160 MB in year 30. The order of the keys within a leaf, on which the root depends, adds under 0.9 bit per key.

To serve paths quickly a holder also keeps digests. With $`\lambda_i=N/8^{c+i}`$, the tries have $`\sum_i\Pr[\mathrm{Poisson}(\lambda_i)\ge 4]/\lambda_i`$ inner nodes per key, which swings between 0.14 and 0.18 as $N$ grows. One digest for each adds 4 to 6 bytes per key, up to about a fifth, and a path then takes at most nine compressions per level. With no digests a path costs [a rebuild](../../code/systems/cell-design/bench/keyed/bench_native.out) of its shard, about 0.09 s in year 1 and 2.6 s in year 30. Keeping only some digests lies between the two, a trade-off that [Dahlberg, Pulls and Peeters](https://eprint.iacr.org/2016/683) study for sparse Merkle trees.

A node whose request for a path is refused can fetch the whole shard instead. An attacker can make one shard large, though, by grinding its dummies into it. At the small scale that takes $2^{15}$ trials each, and 1% of the load grows the shard 330-fold.

If every holder is lost, all spends stall until someone rebuilds the tries from an archive. In year 10 that takes 8 core-hours over 2 TB of keys at the small scale, and 3,900 core-hours over 1,010 TB at the large.

### Wallets

Spending is cheap, and takes one message. An input costs 8 hash calls for its note and $\delta$ for its path, whatever its age. A whole cell, with two signature checks, has $574+2\delta$ calls, which is 636 at the small scale and 646 at the large (A.12 and Appendix E of [the cell design](../systems/cell-design.md)). Its proof has about 59 kB, and takes 77 ms and about 70 MB of memory to make, and 0.7 ms to check. A version released at tip $b$ has $b-h\in[10,17]$, so it has 47 to 54 blocks to live. An upgrade ends that life early, and pauses all cells for 11 blocks.

Reading is where the wallet pays, and most of the cost lies in finding incoming payments. We give it for two KEMs: ML-KEM-1024, as [the scanning wallet](../wallets/scan-stateless-wallet.md) wraps it, and [our diversified KEM](../delivery/lwe-diversified-addresses.md), at its Gaussian set L34, with 1,488-byte ciphertexts.

| | Small scale | Large scale |
| --- | --: | --: |
| Nullifiers per day | 0.55 GB | 276 GB |
| The whole stream per day: ML-KEM-1024, 1,784 bytes per cell | 15.4 GB | 7.7 TB |
| The same: diversified KEM, 1,656 bytes per cell | 14.3 GB | 7.2 TB |
| Trial decryption per day and account, in core-hours | 0.16–0.19 | 82–93 |
| An archive of the stream: growth per year | 5.2–5.6 TB | 2.6–2.8 PB |

A cell's trials [take](../../code/systems/cell-design/scan.out) 69 µs with the diversified KEM on AVX2. They [take](../../code/wallets/scan-stateless-wallet/scan/time.out) 78 µs on AVX-512 with wrapped ML-KEM-1024, which makes eight decapsulations and eight encapsulations per account. Our figures for scanning work rest on these two times. Plainer code takes 128 µs and 0.6 ms.

To stay ahead of blocks at the cap $B_c$, an account at the large scale needs 7 to 8 cores for its trials and 180 MB per second. At the small scale it needs about 1.5% of a core and 0.4 MB per second. Rule W3 adds to these figures a margin for the worst case, in which every leaf is detected. Recovery needs the archive, which nobody is paid to keep, and none of [the cell design's lighter ways to read](cell-light-clients.md) keeps reads independent of the key at the large scale.

### Deepening the trie

An attacker can grind the nullifiers of its own dummies to deepen our trie. That cannot make it unsafe, but it forces the costlier circuits and raw paths. We price a generic search, treating the digits as random. A trial can take as few as two compressions, since the words $w_2$ and $w_3$ of a dummy are free.

A value's path is deeper than $D$ levels only if four inserted keys share their first $c+D$ digits with it. To deepen a named nullifier, the attacker must match it four times, in $4\cdot 2^{3(c+D)}$ trials. The four keys must be inserted by the anchor block, which comes before the release. So the attacker must know the nullifier in advance, as from a dropped version or the full viewing key. To deepen some one of $n$ known nullifiers, for large $n$, takes about $(24/n)^{1/4}2^{3(c+D)}$ trials, which at $n=2^{20}$ and depth 17 is $2^{62.1}$ at the small scale and $2^{71.1}$ at the large. Whoever holds the full viewing key can also vary the notes that it pays to the account, which Section 3 of [the cell design's bounds](../systems/cell-transfer-bounds.md) prices.

It is much cheaper to find four keys that merely match one another. That takes $24^{1/4}2^{9(c+D)/4}$ trials, ignoring memory, and $j$ such sets cost only $j^{1/4}$ times as much as one.

| The attacker pushes | Which forces | Trials, small scale | Trials, large scale |
| --- | --- | --: | --: |
| Four of its own keys past depth 9 | The depth-17 circuit for one batch | $2^{32.6}$ | $2^{39.4}$ |
| Four of its own keys past depth 17 | Up to sixteen items with $n=16$ for one batch | $2^{50.6}$ | $2^{57.4}$ |
| Such a set for every batch of a year | The same for every batch | $2^{56.8}$ | $2^{65.8}$ |
| Sets of five keys past depth 17, for a day | A raw-path space that is full of deep paths | $2^{57.5}$ | $2^{64.7}$ |
| A named nullifier past depth 17 | A raw path, of 2,400 bytes if no sibling is empty | $2^{68}$ | $2^{77}$ |

The first row gets cheaper as the trie fills, since one new key beside three filed ones will do. That takes $2^{31}$ trials in year 1, $2^{21}$ in year 10 and $2^{16}$ in year 30, which is why we price 114 calls as well as 82.

The third row also takes 1.6% of all filings. At the large scale the small items then exceed the cap on items, so the windows grow. A.11 of [the cell design](../systems/cell-design.md) estimates the second and third rows for quantum queries. In the fourth row, the attacker has four keys of each set inserted, so that the fifth needs a raw path. Four keys alone leave nearly all the siblings on the new levels empty, and the encoding omits those. So this path takes only 0.8 kB in year 1 and 1 kB in year 30. The row is for year 1, when about 80 sets per block fill the space.

In the last row, Grover's algorithm finds each of the four keys in $2^{33}$ steps at the small scale and $2^{37.5}$ at the large, so all four take about $2^{35}$ and $2^{39.5}$. To make the path long as well as deep, the attacker must also file a few of its search's near misses at each level. A transaction with about 28 such inputs would then overflow the raw-path space and have to be split. Each trial can be tested against all 28 at once, so at the small scale deepening them all takes only about $2^{69}$ classical trials.

### Two alternatives

**Eager insertion.** A block prover could insert every nullifier in that nullifier's own block, as rollups do. Validators would keep only the current root of each shard. If one proof takes keys of many shards, the cost would be about that of the update alone, 45.5 to 77.5 calls per key, and a single root over all shards would add up to $4c$ more. But all of this work comes after the choice of transactions. That is 5 to 9 core-seconds per block at the small scale and 2,500 to 4,400 at the large, to be done by a miner with a holder at hand, and redone whenever a transaction is cut. Our window lets insertion happen later, and lets blocks go on without it. Its price is the state that it takes, and 36.5 more calls per key.

**Filters that every wallet reads.** A stateless wallet can heal if it gives up keyless clearing. A note then has one tag per epoch, and a version shows the tags of its anchor's epoch and the next, so a retry heals if its anchor is two or more epochs later than that of every earlier attempt. Each closed epoch publishes a list of short fingerprints of its tags, under a salt from a random oracle at which miners are assumed to get few tries, and every wallet downloads the lists whole and proves for itself that its tags are absent. There are no lookups, so Theorem 5 does not apply, and a spend needs no holder. But the wallet's work grows with the note's age, old notes need a hidden recursive proof, and no public check like Corollary 1 finds a double spend at anchors two or more epochs apart. Part I of [the page on syncing stateless wallets](memoryless-sync-barriers.md) develops these *forward tags* in its sections 3 and 4, as a design on paper. It proves their integrity given witnesses, and sketches the privacy of their payments.

## 11. Related work, Lean and code

**Related work.** [Bowe and Miers](https://eprint.iacr.org/2025/2031) prune by evolving the nullifier. [Cachin and Wicht](https://eprint.iacr.org/2025/1124) instead partition outputs into bins, and prune a bin once it has been referenced as often as its size.

Taken together, rules N1 to N3 are close to the nullifier queues of [Light Protocol](https://github.com/Lightprotocol/light-protocol). Rules N1 and N2 are the mechanism of [Leung et al.'s Aardvark](https://eprint.iacr.org/2020/975), which keeps a commitment per bucket and checks stale proofs against a cache of recent changes. Rule N3 is a queue that a third party inserts with a batch proof. [Li et al.](https://eprint.iacr.org/2022/1672) use one for note commitments, and [Wang et al.](https://eprint.iacr.org/2023/1222) study queues and off-chain update proofs for mixers. [Todd's delayed TXO commitments](https://petertodd.org/2016/delayed-txo-commitments) likewise let a commitment lag behind a recent set that validators keep in full.

[Reyzin, Meshkov, Chepurnoy and Ivanov](https://eprint.iacr.org/2016/994) develop dictionaries in which one proof shows absence and yields the new root, and [O'Grady, Meier and Policharla](https://eprint.iacr.org/2026/1987) use such a path for nullifiers in Bonsai. Our holders are like the bridge nodes of [Dryja's Utreexo](https://eprint.iacr.org/2019/611) and the proof-serving nodes of [Chepurnoy, Papamanthou, Srinivasan and Zhang's Edrax](https://eprint.iacr.org/2018/968). In Vault, [Leung, Suhl, Gilad and Zeldovich](https://eprint.iacr.org/2018/269) shard the state under cached upper levels, and let transactions expire. [Petkus](https://eprint.iacr.org/2024/1259) studies how shallow a nullifier tree can be made in the face of grinding. There a leaf is a bucket of several keys, so that only a multicollision overflows it. Our leaves split where those buckets would overflow. The paper takes the price of a multicollision from Suzuki, Tonien, Kurosawa and Toyota ("Birthday Paradox for Multi-collisions", ICISC 2006), and section 10 uses the same formula.

For eager insertion, see [Daix-Moreux and Zhang's PlasmaBlind](https://eprint.iacr.org/2026/634), whose aggregator proves the transitions of a global nullifier tree, and Aztec's nullifier tree, which [Kanehiro, Watanabe and Iwamoto](https://eprint.iacr.org/2026/874) describe. It is an indexed Merkle tree in the sense of [Tzialla, Kothapalli, Parno and Setty](https://eprint.iacr.org/2021/1263). [Szepieniec and Værge's mutator sets](https://eprint.iacr.org/2023/1208) pair a short commitment with a sliding window, and [Soóki-Tóth, Glasz, Kavousi and Seres](https://eprint.iacr.org/2026/832) delegate the updating of witnesses privately. [Christ and Bonneau](https://eprint.iacr.org/2022/1478) show that a short state forces a near-linear number of witness updates. Our wallets escape that cost because they hold no exclusion witness: it is made after broadcast, by someone who keeps the history.

Among these notes, Theorem S of [the page on syncing stateless wallets](memoryless-sync-barriers.md) restates Theorem 5. Part (a) matches a property of [routed nullifiers](routed-nullifiers.md), that a queried point is never shown later (Lemma 10(a) there), and part (b) is a relative of Theorem 10(b) of [the barriers on healing](healing-exposed-nullifiers.md).

**Lean.** [This page's Lean](../../lean/sets/static-nullifier-exclusion) covers the standard mode on real BLAKE3 digests, in which the note tree is binary, of depth 48 at the small scale and 57 at the large. It proves that the pruned validator accepts only what the unpruned one would (`qrefine_upgrades`), and so files nothing twice (`no_double_filing_upgrades`), lets no two actions open one leaf (`spent_once_upgrades`), and keeps the leaves distinct and the pool exact (`exact_upgrades`), unless a collision or a preimage of zero occurs among inputs that the theorems name. With the same exception, it proves that an unfiled nonzero value has a path under every held root (`paths_upgrades`), and that an item with $n=16$ has a witness as in Theorem 2(c) (`item_upgrades`). These theorems take witnesses as given, and assume sound cell circuits and $c\le 68$. They concern a single chain, whose upgrades may change the circuits, the signature algorithms that they list and their verifiers, the prices and the depth of the note tree, but keep the hashes, $c$, the entire cell relation and the numbers in the rules on anchors and items.

On the concrete chains that follow, a proof is a bare witness and no signature is checked. The kernel evaluates a chain with $c=5$ that fills a batch, inserts 16 keys, cuts the window and then clears two nullifiers (`pruned_chain`), and once more with an upgrade from depth 48 to 57 before the last step (`pruned_upgrade_chain`). Its notes have value zero and the price is zero. A shorter chain with no items, for $c=5$ and $c=8$ at price 8, spends a note of nonzero value across such an upgrade (`value_upgrade_chain`), and again in a cell whose second action uses an algorithm that the upgrade adds (`two_algorithms_chain`). A transaction of the first chain is accepted again if the window is dropped, if it is cut at the current pointer in place of $`F_{min}`$, or if an older root may be used under the anchor (`window_needed`, `cut_needed`, `held_root_needed`).

[The scanning wallet's Lean](../../lean/wallets/scan-stateless-wallet) has two more models, with ideal hashes. `ShieldedLedgerModel` covers the core of Theorems 1 and 2 for the keyed-data mode, given witnesses: `no_double_filing`, `leaf_nf_distinct`, `file_complete`, `path_lives` and, with unforgeability as a hypothesis, `no_burn`. It states the rules in a form of its own, in which paths in the note tree hold by definition, and most of its theorems are for one consensus branch. It leaves out stamps, caps, the circuits' depths and reorganizations. A symbolic wallet gives separate analogues of the parts of Theorem 3 (`Glue.wallet_refine_shape`, `Glue.server_blind` and `spent_exact`). It leaves out our record's format, paths, timing, forged caches and repeated passes, and its server sees no release. Proposition 1, Lemma 6 and Theorems 4 to 8 are argued on paper.

**Code.** [This page's code](../../code/sets/static-nullifier-exclusion) has the trie and the Cleared and Update circuits in the keyed-data mode. [A model check](../../code/sets/static-nullifier-exclusion/keyed-data/model_check.out) of the validator finds no double filing in 4.28 million states and 2,200 random chains with reorganizations. [The tests](../../code/sets/static-nullifier-exclusion/keyed-data/run.out) catch each of 21 mutations of the rules. Likewise 30 kinds of attack on our circuits fail, and succeed once the checks against them are deleted. Toy models exercise Theorem 5 and the fused variant.

[The cell prototype](../../code/shared/cell-prototype) has the validator's state with rewinding, a holder and the circuits, and runs a chain with real proofs on a single shard ($c=0$). It keeps its state in memory and has no network layer. The code departs a little from this page. It sets the cap on items from a cap of 9,833 cells per block, and can add a shard digit at an upgrade, which our theorems do not cover. In the keyed-data mode it allows one map leaf per cell.
