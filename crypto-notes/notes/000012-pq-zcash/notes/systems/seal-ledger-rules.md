# Ledger rules for a block proof without recursion

A block proof without recursion is easier to analyze and harder to live with. The one that we use cannot be assembled from smaller ones, and making it takes every wallet's original proof. This page asks what ledger rules it needs.

The idea is that each block brings its own evidence, so that the chain never waits for a prover, and that further compression is optional and comes later. Once a run of blocks is buried deep enough, anyone who holds their wallet proofs may replace their evidence by a single proof. We prove that every transaction is still backed by an accepted proof, and bound the probability that a minority miner fakes the depth, assuming a limit on the growth of the mining difficulty. Keeping nodes in agreement after they have pruned differently takes further rules. We prove that these suffice for agreement on validity among nodes that neither skip old evidence nor rejoin the chain, if the ledger tests no recursive proof beside this one and withdraws no format of proof. We conjecture that they also bound what a joining node must read.

## 0. Overview

We start from the [sealed-cell design](sealed-cell-design.md), one of our takes on [Tachyon](../../01-tachyon.md) without curves. Its appendices are meant wherever no page is named. It builds a transaction from *cells*, each of which spends two notes and makes two. A wallet makes a *value proof* P for each cell and one *authority proof* Au for the transaction, 114 kB in all for a one-cell payment. A block may carry a few of these wallet proofs *bare*. The rest are merged by a *tower*, a fixed stack of recursive proofs.

Here we replace the tower by the *one-layer seal* of the [standard-parts design](standard-parts-design.md), Appendix F, or *seal* for short. It proves directly that the verifier accepts each wallet proof on a list. In that design's prototype it [takes](../../code/systems/standard-parts-design/one-layer-seal/bench.out) 137 to 226 kB for 1 to 1,536 payments, against 71 kB for its tower. From 128 payments up it takes 34 to 35 ms per payment. With P and Au, a seal of 512 payments [takes](../../code/signing/flat-authority-proof/prototype/seal.out) 199 kB and 29 ms per payment. In return, the argument for *supply integrity*, that no value is created, uses the random-oracle heuristic twice, against the tower's 19. Its main step is the *seal theorem*, Theorem 1 of [the analysis of the seal](seal-oracle-steps.md), which reduces an attack on a sealed ledger to one on a ledger of bare proofs.

Two difficulties follow. Suppose that a miner has sealed a thousand payments when a rival's block confirms one of them. The seal is now void, and the other 999 must be sealed again. We accept this cost, and Section 2 shows what goes wrong with the shortcuts.

The second difficulty is that a seal for a few payments is nearly as large as one for thousands. At one payment per second a block holds 75 payments, and its seal about doubles its size. One proof for 32 such blocks would be little larger than each of their 32 seals. So we let anyone make that proof afterward, call it a *cover*, and let nodes keep it in place of the evidence that the blocks committed to.

A cover is as convincing as a seal, but it must not count too early. If it did, a miner could commit to bare proofs that it never shows, and hand out only a cover. Nodes would adopt the block without its wallet proofs. A miner can withhold the proofs behind a seal too, but that strands only the seal, which has paid for its bytes in block space. A cover takes all the bare transactions of its blocks or none, so one hidden bare proof would stop others from covering the rest. So a cover counts only once its blocks are *ripe*, which means buried under 128 blocks' worth of work.

## 1. Rules

Wallets, signing devices and the transaction format are as in Appendix A, and so are its consensus rules C0, C2, C4 and C5 and its relay rules R1 to R6. Blocks come every 75 s on average. No reorganization replaces a block that lies $\mathrm{fin}=128$ deep under the greatest tip that a node has adopted, and we call the chain up to there its *final prefix*. A transaction of $c\le 32$ cells has *weight* $w=2c+3$, plus a term for transparent inputs and outputs. A *branch* is the stretch of chain between two upgrades, which starts at a multiple of 64 (A.4), and its *registry* is its table of circuits.

The statement of a wallet proof is a digest, called its *fact*, that a node computes from the transaction's body. Facts go in two *lanes*, each with its *class* of proof (a circuit and a rank in the registry). Lane 0 holds the cells' facts $d_i$, of class $(\mathrm{P},0)$. Lane 1 holds each transaction's fact $b$, hashed to $\mathrm{sn}(b,Z)$ as in A.4, of class $(\mathrm{Au},21)$. A branch fixes:

- its *flat lanes*, those that seals handle;
- the caps $W\ge 80$ on a block's bare weight, $K$ on its seals and $B'$ on its total weight;
- a list of seal *formats*. A format's public constants are the network, branch and registry, the proof parameters, the number of *slots* (one per wallet proof), and a length of at most $2^{18}$ bytes. One format has $N_c\ge 32W$ slots per lane.

A seal is a proof in one of these formats for a set of transactions, its *members*. The seal's verifier builds the list of facts from the members' bodies, in order of transaction id and cell, and takes each class from the lane. Every member's slot must be *live*: the seal proves that the wallet-proof verifier accepts there. A bare proof must pass *Check*, that same program run outside the circuit.

### Consensus

**C1 (caps).** The weights of a block's transactions, plus one unit for each 1,024 bytes of seal or part of them, sum to at most $B'$. Its bare weight is at most $W$, where a transaction counts $w$, or $2c$ if only its value proofs are bare. It has at most $K$ seals, each in a format of its branch. The rest of C1 is as in A.4.

**C3 (evidence).** As in A.4, a *stamp byte* marks each transaction as bare or names its seal, and a block commits to all its seals and bare proofs. A *unit* is a bare transaction or the members of one seal. Its *own evidence* is its committed wallet proofs in the flat lanes, or that seal, provided that they pass.

The *work* of a block is the expected number of hashes needed to meet its target. Let $u(y)$ be the greatest work among block $y$ and its $2^{16}$ nearest ancestors. Then $y$ is *ripe* in a chain $C$ if it is in $C$ and

```math
\sum_{y'\text{ above }y}\min\big(\mathrm{work}(y'),\,u(y)\big)\ \ge\ 128\,u(y).
```

A *range* consists of the $2^e$ heights that end at $y$, where $e\le 10$ and $2^e$ divides $y+1$, less any that precede $y$'s branch. A *cover* consists of a format, the hash of block $y$, the exponent $e$, a bit for the range's bare units, a bit for each of its seals, and a proof. Its list holds all the bare units or none, and the members of the seals that it names, in order of height and transaction id. It passes if its proof passes as a seal for that list would. Its format must be listed on $C$ for the range's registry. No block or identifier commits to a cover.

Call a consensus rule *ordinary* if it does not check evidence and reads neither the clock nor finality (C0). A chain $C$ is valid with evidence $E$, written $V(C,E)$, if it passes the ordinary rules and each unit either has its own evidence in $E$, or lies whole in a passing cover in $E$ whose last block $y$ is ripe in $C$.

### Nodes

**Verdict.** Skip apart, a node adopts a chain only if $V$ holds for the evidence that it holds. It finds a block invalid (C0 of A.4) if the block breaks an ordinary rule, or if its committed evidence does not pass and $V$ is false. Once covers make $V$ true on a chain through the block that the node has received, a verdict of the second kind is revoked, together with the verdicts that later blocks inherit from it. Nothing else revokes a verdict until the software release changes (C0).

**Keep.** A node drops an item of evidence, a cover included, only under covers that are ripe in its final prefix. For bare units the range must also be a *tile*: it has at most $N_c$ bare slots per lane, and every longer range over it, ended or not, has more. A node fetches a cover if that saves at least 64 kB.

**Sync.** A node asks the peers that it chose how many bytes they hold for a named range. It takes the smallest offer first, and drops a peer that lies.

**Skip.** The sealed-cell design lets a node skip the evidence of blocks that lie 1,152 deep (A.5, A.6). Here that depth means work of at least $`1152\,U`$, where $U$ is the greatest work of any block of the chain in question, from 1,024 below the software's checkpoint onward. The 1,280 blocks for which nodes keep recent data become that depth plus 128. A spike in hash rate stretches both, which then calls for a new release or an *archive*, a node that keeps the whole chain. Further validity tests, such as the tower's, may be added.

### Miners

**R7′ (templates).** A miner first fixes its list from the transactions that it has announced. If all fit bare, it carries them bare. Otherwise it batches them by arrival and seals each batch in the smallest format, filling spare slots with copies. It uses a seal of fewer than 512 members only if it has checked every wallet proof behind it, from its mempool or fetched under R5.

**R8 (serving).** The miner serves those wallet proofs. A node with a mempool that adopts the block fetches those that it had not announced, on a separate budget. It serves the proofs behind the seals of its own chain, to its chosen peers first, for up to 256 blocks or 16 GB. Losing or cloning this state costs only bytes.

A branch may set $K=0$, or withdraw a format over a checkpoint.

### Profiles

- **I** keeps the sealed-cell design's whole validity test, tower included, and adds a flat lane 0 with its own stamp bytes, under the same registry. The tower's *range seals*, which replace old bare proofs (A.4), wait for ripeness too, and Keep needs both a range seal and a cover.
- **II** makes both lanes flat and has no tower.
- **III** is II with the non-recursive [authority proof for sixteen signatures](../signing/flat-authority-proof.md) in place of Au.

Our reference setting is profile II with $K=2$ and $W=80$, which is room for 16 bare payments.

## 2. Theorems

### Validity

We want five properties of these rules.

- **1(a)** $V$ reads only $C$ and $E$, and more evidence never makes it false. So nodes differ only through what has been delivered to them, or through the clock and finality.
- **1(b)** $V$ stays true when $C$ gains a block that passes the ordinary rules and comes with committed evidence that passes. So no prover, cover or hidden wallet proof is ever due.
- **1(c)** While nothing from block $t$ up is ripe, a block $t$ that extends a valid chain is valid exactly when it passes the ordinary rules and its committed evidence passes. So verdicts on $t$ are then correct, and a node that adopts it holds all its bare proofs. A node fetches the seals and at most $23W$ kB of bare proofs ($27W$ in profile III) once, plus one item for each peer that it drops.
- **1(d)** Keep loses no chain that the node may adopt.
- **1(e)** If $V(C,E)$ holds, every fact in a flat lane has an accepted wallet proof, or a live slot in an accepted seal or cover, of its class and under its branch's registry. With requirement 5 of Section 3, the slot's format is also one of that branch. This is what the seal theorem asks of a ledger's evidence: in lane 0 for supply integrity, and in both lanes to exclude theft.

**Theorem 1 (validity).** If no format is withdrawn, then 1(b), 1(c) and 1(e) hold.

*Proof.* (b) Later blocks do not change $u(y)$, while the sum above $y$ and the list of formats only grow. So a cover that counts goes on counting. (c) A cover of $t$ names a block at or above $t$, so none counts yet. The header commits to lists of the items' hashes (A.11), which the node fetches first, so a wrong item exposes the peer that sent it. Bare proofs have fixed lengths, and take [at most 23 kB](../../code/systems/seal-ledger-rules/figures.py) per unit of weight, or 27 kB in profile III. (e) The verifier supplies the list, class and registry itself, and C1 and requirement 5 tie the format to the branch. In profile I, delete the tower's test, which can only help an attacker (Theorem E of [the analysis of the seal](seal-oracle-steps.md)). That leaves lane 0, which is all that supply integrity needs (Variant F′ of B.1). ∎

Properties 1(a) and 1(d) do not both hold for the rules so far. Section 3 shows how nodes can split, and proves all five under further requirements, in profiles II and III, with no format withdrawn, and for nodes that neither skip nor rejoin.

### Depth

Why does ripeness cap the work of each block? Suppose that an attacker with a quarter of the hash rate could pick its own target. It would aim at a single block worth 128 honest ones, and find it before the honest miners found their 128 with probability 0.28. Demanding more depth would hardly help. This is the idea of [Bahack's](https://eprint.iacr.org/2013/868) difficulty-raising attack, and [Garay, Kiayias and Leonardos](https://eprint.iacr.org/2016/1048) analyze Bitcoin's own rule for adjusting targets. With each block capped at one honest block's work, the probability that the attacker ever leads with that much work is at most $(3/4)^{128}\approx 2^{-53}$, however its targets are set.

Our miners are classical, messages arrive without delay, and honest miners check a block before extending it. The attacker has a share $`q<1/2`$ of the hash rate. [The unmerged ledger](unmerged-ledger.md) bounds the same race at fixed difficulty.

**Theorem D (a race in capped work).** Fix an honest block $F$, and a number $U$ that bounds the work of every honest target after $F$. Let $W_H$ be the work of the honest blocks found since $F$, and $W_A$ that of the attacker's, with each block capped at $U$. For any way of setting targets and any real $D>0$,

```math
\Pr\big[\text{at some time }W_A\ge\max(DU,\,W_H)\big]\ \le\ \big(4q(1-q)\big)^D.
```

*Proof.* Put $xU=\ln\frac1{2q}$, $zU=\ln(2(1-q))$ and $M=\exp(xW_A-zW_H)$, so that $x\ge z>0$. At total hash rate $r$, the attacker meets a target of work $v$ at rate $qr/v$, and the honest miners at rate $(1-q)r/v$. Both $(e^{x\min(v,U)}-1)/v$ and, for $v\le U$, $(e^{-zv}-1)/v$ are greatest at $v=U$. So even with adaptive targets, the drift of $M$ is at most $M$ times

```math
\frac rU\Big(q\,(e^{xU}-1)+(1-q)(e^{-zU}-1)\Big)=\frac rU\Big(\big(\tfrac12-q\big)-\big(\tfrac12-q\big)\Big)=0.
```

Thus $M$ is a nonnegative supermartingale that starts at 1. On the event, $M\ge e^{(x-z)DU}=(4q(1-q))^{-D}$, and Ville's inequality gives the bound. ∎

The theorem needs a cap above all later honest targets, and our rules must read theirs off the chain. To bridge the two we need a model and an assumption.

In the model, the honest nodes that are online hold one chain $H$, from an honest genesis block. Each honest block extends $H$. When $H$ moves, it goes to a chain of no less work and drops at most 128 blocks. A block above an honest block $F$ is found after $F$. The run ends at the $N_F$-th honest block, for a fixed $N_F$; 50 years of blocks at 75 s make $2^{24.3}$. Let $U_F$ be the greatest work among $F$ and its $2^{15}$ nearest ancestors.

**Assumption (target growth).** For parameters $g\ge 1$ and $e_g$, the clauses in use hold over the whole run except with probability $e_g$.

- **G1.** Every target that an honest miner works on has at most $g$ times the work of each of the last 1,152 honest blocks found. All targets and blocks have work in $`(w_0,\,1.01^{2^{12}}w_0]`$ for a fixed $w_0$.
- **G2.** Whenever $H$ moves to a chain $C'$ whose last honest block is $F$, all honest targets since $F$ have work at most $gU_F$, as do all blocks that entered $H$ after $F$ and before this move. And $C'$ has at most $2^{15}$ blocks above $F$.
- **G3.** The blocks of $C'$ above $F$ also have work at most $gU_F$.

The rules fix neither $g$ nor $e_g$, and the attacker's blocks and timestamps act on all three clauses.

**Lemma (races).** (a) Consider the event that for some honest $F$, at some time, some blocks that the attacker found after $F$ have total work $`W'\ge\max(W_H,1152\,U')`$, where $U'$ is the greatest work among them and $F$. Given G1, its probability is at most

```math
e_g+2^{12}N_F\big(4q(1-q)\big)^{1140/g}.
```

(b) Consider the event that $H$ moves to a chain $C'$ in which a block $t$, never in $H$ before, lies at or below a ripe block $y$. Given G2, its probability is at most $`e_g+N_F\big((2q)^{1/g}\,2(1-q)\big)^{128}`$. Given G2 and G3, it is at most

```math
e_g+N_F\big(4q(1-q)\big)^{128/g}.
```

*Proof.* The proof of Theorem D works with $U$ replaced by any cap $L$ fixed when $F$ is found, if $M$ is stopped at the first honest target above $L$. Both parts take a union over $F$.

(a) Let $D=1152$, and let $R$ be the greatest of $U'$ and the honest targets since $F$. We claim that $W'\ge DR/g$, which is clear if $R=U'$. Otherwise honest miners worked on $R$ at some time. If fewer than $D$ honest blocks fell between $F$ and that time, then $R\le gU'$. If not, $D$ of them have work at least $R/g$, so $W'\ge W_H\ge DR/g$. Now take the cap $L=1.01^kw_0$ with $`R\le L<1.01R`$. None of these blocks exceeds $L$ and $M$ has not stopped, so $`W_A\ge\max(W_H,\,DL/(1.01g))`$, and $D/1.01>1140$. Take a union over $k$.

(b) An honest extension has nothing ripe from its new block up. At any other move, all honest blocks and their ancestors have been in $H$. So the last honest block $F$ of $C'$ lies below $t$, and everything above $F$ is the attacker's. Put $U=U_F$ and $L=gU$. As $y$ is at most $2^{15}$ above $F$, we have $u(y)\ge U$. Since $\min(v,u)/u$ does not grow with $u$, the blocks above $y$ have work at least $128U$ when capped at $U$, and so also when capped at $L$.

The work of $H$ above that of $F$'s chain is at least $W_H$. Let $J$ be the last block common to $H$ and $C'$, which lies below $t$, and let $a$ be the work above $F$ up to $J$, or 0 if $J$ is not above $F$. The blocks counted in $a$, and the at most 128 blocks of $H$ above $J$, entered $H$ after $F$. So $W_H\le a+128L$ and $W_A\ge a+128U$. As $x\ge z>0$,

```math
\ln M\ \ge\ 128\,(xU-zL)=128\Big(\frac1g\ln\frac1{2q}-\ln\big(2(1-q)\big)\Big),
```

which gives the first bound. Given G3, no block of $C'$ above $F$ exceeds $L$. Their work is at least $`\max(W_H,\,(128/g)L)`$, and Theorem D gives the second. ∎

Here are the lemma's two displayed bounds at $N_F=2^{24.3}$, without $e_g$ ([script](../../code/systems/seal-ledger-rules/README.md)). The column $g=1$ is an idealization, in which G1 allows no rise in difficulty at all.

| Event | $q$ | $g=1$ | $g=1.25$ | $g=1.5$ | $g=2$ |
|-|-|-|-|-|-|
| (a), the depth of Skip is faked | 1/3 | $2^{-157}$ | $2^{-118}$ | $2^{-92}$ | $2^{-60}$ |
| | 0.4 | $2^{-30}$ | $2^{-17}$ | $2^{-8}$ | vacuous |
| (b), a block arrives already ripe | 0.2 | $2^{-58}$ | $2^{-41}$ | $2^{-30}$ | $2^{-16}$ |
| | 0.25 | $2^{-28}$ | $2^{-18}$ | $2^{-11}$ | $2^{-2}$ |
| | 0.3 | $2^{-7}$ | $2^{-1}$ | vacuous | vacuous |

The bound of (b) is vacuous at $q=1/3$, and under G2 alone it is vacuous from $g=1.3$ at $q=1/4$. The table's rows for (b) would hold without the cap in ripeness, since G3 limits the attacker's own targets and so leaves the difficulty-raising attack to $e_g$. What the cap gives is the bound under G2 alone, which at $q=0.2$ is $2^{-58}$, $2^{-24}$ and $2^{-1}$ for $g=1$, 1.25 and 1.5. Bound (b) is much weaker than (a), but less rests on it. A block that arrives ripe escapes 1(c), so honest nodes may never get its bare proofs, but the seal theorem still applies to it. Funds are at stake in (a).

The rule for targets decides which $g$ clause G1 can have. An attacker that stays idle for a while and then mines openly on $H$ raises the work of honest targets by a factor $1/(1-q)$. So under a rule that brings blocks back to 75 s within 1,152 honest blocks, G1 needs $g\ge 1/(1-q)$. That is 1.5 at $q=1/3$ and 1.67 at $q=0.4$, where (a) gives $2^{-92}$ and $2^{-3}$. A smaller $g$ needs a rule that adjusts more slowly.

A rule with a short window adds noise of its own. We [simulated](../../code/systems/seal-ledger-rules/retarget.py) runs of 600,000 blocks under one that averages the last 17 targets and damps its correction by 4. There G1 needs $g$ of 2.5 to 2.7 at a constant hash rate with no attacker, beyond every column of the table, and a longer run needs more. It needs 3.8 when a third of the hash rate comes and goes every 600 blocks, and (a) then gives $2^{-14}$. Even at a constant hash rate, the greatest work among $2^{16}$ blocks is 1.5 to 1.7 times the mean, so ripeness takes about 200 blocks, and the depth of Skip stretches in the same way. The table's rows for (a) call for a smoother rule.

Delay, which the model leaves out, would waste honest blocks and so in effect raise $q$. A block of our reference setting may bring 1.8 MB of bare proofs to fetch and check. Heuristically, the bound of (a) at $q=1/3$ and $g=1.5$ is vacuous once 28% of honest blocks are wasted.

**Claim Sk (skipping).** Assume G1, the hypotheses of the seal theorem and the random-oracle heuristic for the seal's hash (Section 3), and let nodes skip, each with one honest peer, a checkpoint in the final prefix of $H$, and an honest block among that checkpoint and the 1,024 blocks below it. A classical attacker wins if, on a chain that such a node adopts, it creates value or, in profiles II and III, passes an unapproved spend. It wins with probability at most the seal theorem's bound, plus that of a collision as in Lemma 0 of [the analysis of the seal](seal-oracle-steps.md), plus that of Lemma (races) (a).

*Proof sketch.* Consider the first time that an honest node adopts a block that no honest node has fully checked. Everything above its last honest ancestor $F$ is the attacker's and has the depth that Skip demands. The node may also choose $H$, which holds its checkpoint and which its honest peer serves. The work of $H$ exceeds that of $F$'s chain by at least $W_H$, as in the proof of (b), so the attacker's blocks have at least that much. $F$ lies in the stretch over which $U$ is taken, so neither it nor a block above it has work above $U$. That is the event of (a). If this never happens, the seal theorem's reduction can list the evidence that honest nodes did check, and further tests only shrink the attacker's event. ∎

### Storage

A seal whose wallet proofs are withheld can never be covered by others, so archives must keep it forever. Charging seals by weight makes this no worse than spam.

**Theorem B (forced storage).** Let a body take at most $\beta$ bytes per cell, and put $`s=\max(1024,\,32\beta/67)`$. The shielded bodies and seals of any block take at most $sB'$ bytes, where $s$ is 1.09 to 1.52 kB under the four KEMs of D.3. If the block's miner follows R7′ and R8, each of its seals either has its wallet proofs served or takes at most 512 bytes per member.

*Proof.* The ratio $c/(2c+3)$ rises to $32/67$, and a seal takes $1024\le s$ bytes per unit of weight. The wallet proofs behind a seal of fewer than 512 members are served, and a larger seal takes at most $2^{18}/512$ bytes per member. ∎

A miner can come near $sB'$ for free by filling its block with its own cells, unless the cap on cells binds first. A sender who goes through honest miners can force at most 512 bytes per member of seal that others cannot cover. But a cover saves space only if there is enough traffic to share it. Suppose that 17 payments, one more than fit bare, arrive together and are alone in their range of 1,024 blocks. In a format of F.4 of the [standard-parts design](standard-parts-design.md), their seal [takes](../../code/systems/standard-parts-design/one-layer-seal/bench.out) 166 kB. That is nearly 10 kB per member, and a cover would be no smaller.

No rule pays for covers, since a payment would reward hiding wallet proofs from other provers. An archive has its own reason to make them. At one payment per second, a block's seal takes 186 kB and a cover of 32 blocks 233 kB, in the formats of F.4. So [we estimate](../../code/systems/seal-ledger-rules/archive.py) that 0.04 of a core, with 35 GB of memory, saves it about 75 GB per year. It must also take in every payment's wallet proofs while R8 serves them, 3.6 TB per year at 114 kB per payment, as a node with a mempool does anyway.

### Privacy

The tower has a layer that hides the wallet proofs under it, and the seal has none. So privacy rests on the wallet proofs themselves.

**Theorem Pv (privacy).** Corollary (c) of C.7, on what a classical observer learns from the chain alone, holds under these rules and its own hypotheses, if the wallet proofs of all mined transactions count as released to it. In profile III this rests on Theorem P′(a, b) of [the flat authority proof](../signing/flat-authority-proof.md).

*Proof.* Seals and covers are functions of the format, the members' bodies and wallet proofs, and the prover's randomness. Step 4 of C.6 simulates those proofs, which the limits LIM of C.3 now count. No unmined attempt or older seal enters, and slots go by transaction id, so arrival affects only the choice of members. ∎

The observer learns more than with a tower. Which transactions share a seal (leak L8 of C.5) now shows roughly when each arrived. With $k$ seals in a block, that is at most $\log_2k$ bits for a payment: nothing while one seal holds the block, and 1 or 2 bits at 100 payments per second, where a block's 7,500 payments fill two seals of 4,096 or four of 2,048. The observer may also notice that a batch was left out of a block. Leak L7, that a proof's bytes repeat when its seed does, now reaches sealed proofs. And R8 gives observers hours more in which to collect wallet proofs.

### The cost of sealing again

A void seal could be rescued by a *cut*, which drops a member and leaves its digest, or by a *live bit* that switches its slot off. But a seal is also voided when a conflicting spend of a member's note is mined. Either rescue then puts the facts of an unmined transaction on chain, and in the privacy model (Rule X of C.3) these give away its *nullifiers*, which mark notes as spent. A failed payment is thus linked to its retry. That is allowance AL1 for [stateless wallets](../sets/memoryless-sync-barriers.md), but now open to every reader of the chain. Dropping only members that are already mined would still show when the prover held the proofs, and would not stop an attacker who plants a member and then spends its note elsewhere. So we allow no cuts or live bits. At worst, a batch then counts only if it is begun and finished between two blocks.

**Proposition K (the price of no cuts).** Let payments arrive at rate $\lambda$ per second and blocks at gaps $\tau$ of mean 75 s, both as Poisson processes, and leave aside bare proofs and expiry. Let every block void all unmined seals, and let a share $q$ of blocks, malicious or without a prover, seal nothing. Sealing $\mu$ payments per second in batches of $n$, with room for $\mathrm{cap}$ in a block, keeps the backlog stable exactly when

```math
(1-q)\,\mathbb{E}\big[\min(\mathrm{cap},\ n\lfloor\mu\tau/n\rfloor)\big]>75\lambda.
```

*Proof.* Under a backlog, the two sides are the mean numbers of payments mined and arriving per block. ∎

The cap binds however fast the prover is. Take one-cell payments and $K=2$. In the largest format of F.4 of the [standard-parts design](standard-parts-design.md), with 2,560 slots per lane, $\mathrm{cap}=5{,}120$, and the backlog grows once $\lambda$ passes $68.3(1-q)$. Two seals of 4,096, larger than any format of F.4, carry $\lambda=100$ only if $`q<0.085`$. At $q=0$ they need $\mu\ge 924$. With P and Au, a seal of 512 payments spends [23 ms on each](../../code/signing/flat-authority-proof/prototype/seal.out) after its list closes, so [we estimate](../../code/systems/seal-ledger-rules/archive.py) that rate at 22 cores that share each batch without loss.

**Remark N (variants that do not work).** Five other ways to avoid sealing again each fail.

1. *Reserve first, prove later.* A block could reserve nullifiers, so that no rival can void the seal that follows. If reservations bind before any proof is checked, a miner can block any pending nullifier with junk, against the goal that [nobody else can block a note](../../goals.md#z14). Failed reservations also stay on chain.
2. *Seal after ordering.* If nodes adopt a block without its wallet proofs, then one hidden proof halts them if the seal is due, and a miner can mint if it is not. If they demand the proofs, the whole block is bare: 8.6 MB, 0.86 GB and 430 GB per block at 1, 100 and 50,000 payments per second.
3. *Shard seals by nullifier prefix.* An attacker spends one note in $m$ transactions, each beside a dummy input whose nullifier it grinds to reach a different shard. All $m$ seals then conflict, for one fee. Fixing the list first, as R7′ does, ends conflicts, but multiplies the work by the number of parties that make lists.
4. *Reuse a void seal's commitments.* They depend on the dropped member's proof, so reusing them is a cut.
5. *Keep the tower, and cap young notes.* To limit the damage from a forged tower proof, let a note worth more than some cap be unspendable until its cell is covered. Forged cells are never covered, but true cells can move their small notes into covered ones. So the forged value grows without end, by up to $32B'/67$ cells per malicious block, and the cap bounds only a rate. And a miner to whom a wallet hands a payment can block a large note with no forgery, by hiding P, unless wallets keep P as state.

### Changing profile

**Proposition M (moves between profiles).** (a) If the tower is admitted as alternative evidence in lane 0, the seal theorem no longer applies. If it is added as a further test, it still does.

(b) Let these rules replace the sealed-cell design's at height $h_1$. Given witnesses from $h_1$ on, and barring a collision, if unspent notes are later opened to more than the pool holds (in the event S′ of B.2), then the same is so just before block $h_1$. So earlier units rest on the tower's heuristic unless every one is covered. That takes a format listed for their registry and all the wallet proofs behind the tower's seals, and one that is hidden or lost prevents it. A chain that starts under these rules has no such unit.

(c) After a move from profile I to II, or from II to III, the authority of a spend rests on the new profile's proofs, however old the note.

*Proof.* (a) is 1(e), which alternative evidence breaks and a further test keeps. For (b), take the sum in Theorem S of B.2 from $h_1$, where a note spent later is opened by its spender's witness. For (c), Theorem A of B.3 needs only the facts of the spending transaction (the table of items in B.4). In profile III it holds by Lemma I′ of [the flat authority proof](../signing/flat-authority-proof.md) and the corollary after it, where the spend's witnesses are those of its value proofs and of the flat authority proof. ∎

## 3. Limits and further requirements

The seal theorem is stated for a simpler ledger, without headers, work or block caps, and 1(e) is our link to it. So the safety of funds rests on that theorem's hypotheses, on the random-oracle heuristic for the seal's hash, and on the security of the ledger of bare proofs (the heuristic Lift and the game FLAT in [the analysis of the seal](seal-oracle-steps.md)). For nodes that skip, it also rests on work.

Rule C1 keeps the cap on cells of A.4, which allows 218 payments per second at the note tree's starting depth. With the formats of F.4 of the standard-parts design, the two seals of our reference setting bind first, near 68 per second (after Proposition K). Our figures for rates above 218 only price the variants of Remark N. The proofs are on paper, and the figures come from formulas, the sizes of bodies and wallet proofs, benchmarks of the seal and a simulation of targets, not from a ledger that runs these rules.

### Two gaps in the rules of Section 1

The first is a split. C1 reads the format and length of each seal, and Keep drops the seal. A node that holds only a cover cannot test C1. If it passes over the test, it may later meet the seal and find a breach of an ordinary rule, which no cover revokes. It then rejects a chain that other nodes keep, which 1(a) and 1(d) are meant to exclude.

The second concerns two unmet aims for storage:

- **(i)** A tile's bare units are all held, or all under one cover of at most $2^{12}$ bytes per block. Any node that holds them can make that cover, with no deadline.
- **(ii)** A joining node reads no more than its honest peer holds, plus one range for each peer that lies, and no orphaned block.

A truthful peer can serve a joining node valid covers of parts of a tile, each smaller than the tile's cover and larger in sum. Nothing in Sync rules this out, and it defeats both aims.

### Further requirements

Section 1 needs twelve additions, the last three with choices that we leave open. Number 2 is aimed at the split, and 7 and 8 at the partial covers.

1. A verdict on committed evidence is given only while nothing from that block up is ripe. A cover that revokes a verdict is fetched whatever it saves, with the blocks that make it ripe.
2. A block commits to its stamp bytes, to the format, length and hash of each seal, and to the hash of each bare proof, apart from the seals and bare proofs themselves. The stamp bytes and bodies fix the lengths of these lists, and the hashes take 32 bytes per item. These fields are part of $C$, and no ordinary rule reads a seal or a bare proof. An item whose hash differs from its field is not committed evidence: the node discards it, drops the peer that sent it and gives no verdict, as in C0 of A.4. An item that has the committed hash, but not the committed format or length, is committed evidence that does not pass.
3. The verifier refuses a list with a zero fact, as the seal theorem assumes.
4. Check accepts exactly the wallet proofs that can satisfy the seal's constraints for the registry. This is the seal theorem's assumption H1(b), with Check as its verifier. A proof that passed Check and could not be sealed would make its whole tile impossible to cover, which forces up to 0.47 GB of storage for one fee at $N_c=4096$.
5. A cover's format is one listed for the branch of its range. Keep tests this in the final prefix.
6. A node keeps one cover for a range and list, and drops an item only under other covers that it keeps.
7. $V$ takes a cover of bare units only if its range is a tile in $C$. Keep tests this in the final prefix, for every cover under which it drops an item.
8. Keep and Sync compare total bytes over aligned ranges of 1,024 heights.
9. A seal has the smallest format that fits its members, and the verifier fills the spare slots.
10. Fetches under R8 have a quota per block.
11. The depth of Skip has a cap, up to which nodes keep evidence. Claim Sk does not cover a node that reaches the cap and skips under less work than $`1152\,U`$.
12. The stamp bytes either admit or bar more than 255 seals.

An item of evidence is named by its block, or for a cover by its last block. To drop it *under* a set of other covers means that each unit which it backs lies whole in one of them, and that each of them passes.

**Theorem 2 (agreement).** Take profile II or III with requirements 1 to 7, and withdraw no format. Consider nodes that run the same ordinary rules and neither skip nor rejoin (A.5), and exclude collisions in the hashes that blocks commit with. Then 1(a) to 1(e) all hold. Moreover, if $V(C,E)$ holds, a node that receives $C$ and $E$ is left with no verdict against a block of $C$.

*Proof.* Say that a cover *counts* in $C$ if it passes, its last block $y$ is ripe in $C$, its format is listed and, when it takes bare units, its range is a tile in $C$. A cover that counts in $C$ counts in every extension of $C$. Its list and registry are read from the blocks up to $y$. Ripeness and formats persist as in Theorem 1. The bare slots of its range are fixed, and those of a longer range over it can only grow. A branch that starts later removes some longer ranges and adds none.

(a) By requirement 2, the ordinary rules, the units, ripeness and tiles read only $C$. For each unit, $V$ asks only for a cover, a seal or the unit's bare proofs in $E$, and each item passes a test that reads $C$ and that item: the hash in $C$ shows whether it is committed. (b) Old units keep their own evidence or their cover, and the new block's units have their own. (c), (e) Requirements 2, 5 and 7 only add tests for an item to pass or to count, so the proofs in Theorem 1 stand.

(d) Let the node hold $E$ and drop an item $x$, and let $C'$ be a chain that it may adopt then or later, with $V(C',E)$. Without a rejoin, $C'$ contains the present final prefix $P$. By Keep and requirements 5 to 7, each unit that $x$ backs lies whole in another kept cover that counts in $P$, and hence in $C'$. So $V(C',E\setminus\{x\})$ holds. The same goes for any larger set in place of $E$, and induction over the drops gives the claim.

For the last claim, whether a block breaks an ordinary rule depends only on the chain up to it, so no block of $C$ has a verdict of the first kind. By requirement 2, a verdict of the second kind rests on an item that has its committed hash and does not pass. Barring a collision no other item has that hash, and the test reads only the item and the chain up to its block. So the item's unit has no own evidence in $E$, which would have to pass, and $V(C,E)$ puts it in a cover in $E$ that counts in $C$. These covers make $V$ true on $C$, and so revoke the verdict and those inherited from it. With (a), nodes that hold the same chains and evidence may adopt the same chains, the clock and finality apart. ∎

In profile I the same argument covers lane 0, and the tower's test follows the sealed-cell design's own rules. The two aims for storage remain.

**Conjecture (storage).** Add requirements 1 to 8, withdraw no format, and exclude the event of Lemma (races) (b). Then aim (ii) holds, with ranges as in requirement 8. Aim (i) holds in a weaker form: only archives have no deadline, and other nodes can cover until they prune.

The evidence is a sketch. For (i), 64 blocks have at most $32W\le N_c$ bare slots per lane and branches start at multiples of 64, so a tile has at least 64 heights and its cover takes at most $2^{18}/64$ bytes per block. By requirement 7 a cover takes all of a tile's bare units or none, 1(c) supplies their proofs, and requirement 4 lets them be sealed. For (ii), only offers below the honest one are tried before it, and a cover's last block is in $C$.

No result of Section 2 uses the conjecture. The model for the races takes as given that honest nodes hold one chain.
