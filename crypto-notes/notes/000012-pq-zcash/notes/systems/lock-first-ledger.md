# Gap covers: a ledger that locks collateral and checks a sample of proofs

[Tachyon](../../01-tachyon.md), a proposed protocol for Zcash, keeps its blocks small by merging the proofs of many transactions into one. Merging hash-based proofs in the same way means computing the Fiat–Shamir hash inside a circuit, which [takes us out of the random-oracle model](../../07-recursion.md). Putting every proof on chain avoids that, at about 100 kB per transaction. Can a chain merge no proofs, leave most of them out, and still be provably solvent?

It can, if somebody puts up collateral. The ledger on this page accepts transactions unverified, against locked funds, and later checks a random sample of their proofs. We prove that it stays solvent against classical and quantum attackers, with the random oracle outside every circuit. The price is capital, several percent of all coins at our sizes, and we prove lower bounds that show where this price comes from.

## The idea

Every output declares a public *cap*, and an output of an unverified transaction cannot be spent for more than its cap. A transaction with no valid proof, which we call *junk*, can then create only a known amount of money: the caps of its outputs, plus whatever it openly takes out of the shielded pool. Whoever includes an unverified transaction, its *underwriter*, first *locks* that amount in transparent (public) coins. So every coin that junk creates is matched by a locked one.

Locking the whole volume of payments would soon use up all the coins, and *audits* free most of it. An *auditor* collects the proofs off chain, commits to them in a Merkle tree, and hashes the root to get a list of *draws*. Each draw picks a transaction with probability proportional to its cap, and the auditor must publish that transaction's proof.

For example, take a million transactions of cap 1, and make 10,000 draws. If 10,000 of the transactions are junk, the draws miss them all with probability $`0.99^{10000}<e^{-100}`$. So an auditor who answers every draw need lock only 10,000 coins, and the underwriters get their million back. The chain has carried a hundredth of the proofs, and keeps a hundredth of the collateral.

In general, $s$ draws from a total cap $C$ bound the junk by $R=kC/s$, except with probability $e^{-k}$ per attempt. We call such a proof a *gap cover*. It shows that the statements on a list are all true, apart from some whose total weight is at most $R$. If a draw opens only part of a proof, and exposes a false one with probability $f$, the bound becomes $kC/(fs)$.

The remaining lock cannot simply expire, because an audit does not keep junk out. In the example, 100 junk transactions escape the draws about one time in three, and an auditor who reruns the hash with $2^{30}$ nonces can usually hide 2,000. Each audit therefore leaves a lock behind. A later audit over several old lists replaces their locks by one, at the cost of drawing from old transactions again. If we merge audits like the carries of a binary counter, then over $X$ blocks the average number of standing locks grows like $\ln X$, and so does the average number of audits that a transaction goes through.

## What we prove, and what it costs

Theorem 1 says that the pool's balance and the locks together cover every spendable note (shielded coin). The notes stay covered even after we set aside every lock whose transactions are subject to audit and can all be proved. The theorem holds also for a node that joins late and skips all superseded audits, and it needs no clock, honest majority or watcher. It assumes a random oracle outside the circuits, a second hash inside them that resists collisions and preimages, and proofs with round-by-round knowledge soundness, which Section A defines.

The two logarithms of the binary counter turn out to be necessary. Suppose that blocks hold many small transactions, and that audits make independent draws on a schedule fixed in advance. Measure the average lock $\bar{L}$ in *blocks of caps*, so that one block's transactions count as 1. To stay solvent against an auditor who can rerun each audit about $e^k$ times, $\bar{L}$ times the number of draws per block must be at least of order $k\ln^2(X/\bar{L})$, for $1\le\bar{L}\ll X$ (Theorem 2).

Theorem 3 treats a single audit under any rule that cannot tell junk from an honest transaction before reading its proof. If it reads $s$ proofs, many more than $k$ but a small fraction of them all, then it too needs a lock of order $kC/s$. If it also hides values, it must sample every transaction at the rate that the largest value needs.

For concreteness, consider ten years of blocks of 7,500 transactions each, that is, 100 per second. We choose $k=132\ln 2$ and give audits an average of 1 MB per block. A draw reveals a transaction's two proofs, of 62 and 34 kB as produced by [our prover](../../code/systems/lock-first-ledger/wallet/), together with a Merkle path. The total is 97 kB, which allows 10.3 draws per block within the budget. Proofs of this size reach back 14 epochs, or 50 days, and an older note needs checkpoint transactions before its spend (Remark 4).

| Approach | Added to the chain per transaction | Average lock, in blocks of caps |
| --- | --- | --- |
| Every proof on chain | 96 kB | none |
| This ledger | 167 bytes | 668 |
| One recursive proof per block, under the random-oracle heuristic | 7 bytes | none |

The 167 bytes consist of a transaction's portion of that budget and another 34 bytes for its caps and tags. The lock figure is taken from [a simulation](../../code/systems/lock-first-ledger/schedule.py) in which audits may burst to 4 MB in a block, and there the lock peaks at 1,542 blocks. If each transaction is capped at 0.2 coins and the supply is 21 million, the lock amounts to 4.8% of all coins on average and 11% at its peak. In the last row, [a 52 kB block proof](../short-proofs/blake3-leaf-proof.md) is shared among 7,500 transactions. Its size is that of the last wrap, whose shape does not depend on the number of proofs below it. Recursion is much cheaper; the benefit of the locks is independence from its heuristic.

At these sizes, with at most one audit per block and $2^{130}$ attempts in all, Theorem 2 requires an average of at least 86 blocks, or 174 if each audit draws uniformly from the blocks that it covers, as ours do. Besides the lock, an auditor must archive 0.3 PB of proofs per year, and a node's state grows by about 1 TB per year. Section H has the details.

These sizes assume [our profile P1](../../conventions.md#security-bounds), which uses 256-bit digests. Under P1, the oracle term of Theorem 1 climbs to $1/2$ after $2^{126.4}$ classical queries, or after $2^{62.7}$ quantum queries made in addition to the classical queries of all honest provers. The reduction to collisions is tight only with quantum-addressable memory. Without it, the collision term says nothing beyond $2^{44}$ quantum queries at this rate of transactions (Section H).

The lock is so large because an auditor can fail and try again at no cost. If the draws come only after a batch is settled, from a source that cannot be rerun, such as a beacon, and a failed audit forfeits its lock, then 11 blocks plus the wait for the draws do the work of the 668 (Proposition 2). That result is for ideal proofs and a single reserve, and solvency of a whole ledger under such a rule is open.

Solvency is one property of a payment system, and we prove it for a model ledger. Spend authority (only approved spends pass), freedom from burning other people's notes, privacy and incentives remain open. Privacy has an evident cost, since public caps give up the goal that [all transactions have one shape](../../goals.md#r45).

## A. Gap covers

Sampling by weight from a Merkle tree, with Fiat–Shamir challenges, is the compact certificate of [Micali et al.](https://eprint.iacr.org/2020/1568) Here the sampled objects are themselves proofs under the same oracle, a draw may open only part of one, and the attacker may be quantum. Throughout, all sets are finite, and $\sigma$ is the length of a digest: 256 bits at profile P1, and 384 at the larger P2.

### Two hashes

The random oracle $G$ makes the proofs' Merkle trees and all challenges, and no relation calls it. Relations call a concrete hash $h$ with $\sigma$-bit outputs, which is fixed before $G$ is drawn. An implementation must therefore take two different functions for $G$ and $h$, or else model only part of one function as $G$, on inputs that no relation uses. The second course is a further assumption about that function (Section H).

We write $`h_{dom}(\cdot)`$ for the hash of the chain's name, the domain name $dom$ and an injective encoding of the arguments. A *collision* is two different inputs, domain included, with one output, and $\mathrm{Adv}^{cr}$ bounds the probability of finding one.

There is also a public string $\tau_0$, and $\mathrm{Adv}^{td}$ bounds the probability of finding $td$ with $`h_{td}(td)=\tau_0`$. Our relations accept such a $td$ in place of a witness. This is a [simulation trapdoor](../../08-zero-knowledge.md), the technique of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010) that lets a simulator prove anything. Nobody generates a secret, since $\tau_0$ is a public constant, but whoever found a preimage could forge proofs.

Since $h$ and $\tau_0$ are fixed, some short program has a collision built in, and another a preimage if there is one. So, following [Rogaway](https://eprint.iacr.org/2006/281), both terms stand for the success of the explicit algorithms that our reductions build from the attacker.

The extractor will read trees and transcripts backward from the list of queries to $G$, so each query says which of its parts are digests, and of what. An input $\xi$ has a *class* $\mathrm{cls}(\xi)$, a header and three $\sigma$-bit fields. Classes have integer ranks. The class and header fix, for each field, whether it is *data* or a *pointer* to a named class of lower rank. The value $G(\xi)$ is uniform in $`\{0,1\}^n`$, where $n\ge\sigma$ depends on the class, and its *digest* is the first $\sigma$ bits. A *hash chain* is a sequence of queries of increasing rank, each pointing to the one before.

Two *sampling classes* supply challenges, one for audits and one for the thinning defined below. No pointer names them. Their values are long, and are read in chunks, at one query per chunk.

A *parameter set*, named $pid$, fixes the chain's name, $\sigma$, the list of proof shapes and the numbers $`n_L,n_R,a,l,f,k,k_{\theta},\alpha,g,s_{max}`$ below. Every class name contains $pid$, and pointers name classes of the same set, so different sets use disjoint inputs of $G$ and their errors do not add. The hash $h$ and its output length are common to all sets. All results hold for several sets at once, with the largest error $\varepsilon$ and the smallest $\sigma$.

### Wallet proofs and their lanes

A hash-based proof consists of a short transcript and many Merkle openings, and the openings take most of the space. An audit need not reject a false proof with certainty, so a draw could save space by showing only a few of them. To allow for this, we divide the verifier's checks into *lanes*.

Fix two relations that do not call $G$. One is for the signing *device*, which holds the keys, and the other for the *host*, the untrusted computer that proves the rest of a transaction. Fix also a finite list of *shapes*, each a public-coin interactive oracle proof for one of the two. In round $i$ the prover sends clear messages and arrays of symbols, and gets a uniform bit string as its challenge. Nothing follows the last challenge. A *prefix* is the statement, all messages and arrays up to round $i$, and the earlier challenges.

The verifier consists of a *spine check* and $n_L$ *lane checks*. The spine check reads the statement, the clear messages and the challenges, and defers none of its work to a later proof. Each lane check also reads some symbols, at positions fixed by those data.

Fix $n_R\le n_L$ and $`0\le a<1`$, the same for all shapes. The first $n_R$ lanes make up an ordinary proof, and $a$ is the fraction of all lanes that a false proof may pass. So we call a transcript *strong* if the spine check accepts and either lanes $1,\ldots,n_R$ all accept or more than $an_L$ lanes accept. Round-by-round knowledge soundness says that a prover without a witness needs a lucky challenge in some round, and we ask for it in this form:

- **(H) Round-by-round knowledge in lane form.** Every prefix has a set of bad challenges of density at most $\varepsilon_0$. A deterministic map $`\mathrm{Ext}_0`$, running in time $t_E$, returns a valid witness on every strong transcript that has no bad challenge.

Every proof with round-by-round knowledge error $\varepsilon_0$ meets (H) with $n_L=n_R=1$ and $a=0$, where the one lane holds all the openings. This is the case of *whole proofs*, and it is the one to keep in mind. Such a proof also meets (H) for any other $n_L,n_R,a$, if each lane holds all the openings. Theorem 1 of [our BLAKE3 wallet proof](../short-proofs/blake3-leaf-proof.md) gives an oracle proof of this kind, and Section H uses it for both parts. That prover takes the second course of the two above, with one function for $G$ and $h$.

We compile these proofs in the usual way. Each array is committed by a tree of queries, with one class per shape and position. The transcript is a hash chain that absorbs the statement, the clear messages and pointers to the roots, and the value of the last query of round $i$ is that round's challenge. The *spine* is the data of this hash chain. The *thread* of a lane is its symbols, with their paths to the roots.

### Items, and what a cover promises

An audit sees a transaction as an *item*, a pair $(d,c)$ of a statement digest and an integer weight $c\ge 0$. An item always has two *parts*: the statement $(1,d,aux)$ of the host relation and the statement $(2,aux)$ of the device relation, tied together by a string $aux$ of bounded length. A witness for $d$ is $aux$ with a witness for both statements. An *item chain* is a hash chain that names a host shape and a device shape in its header, and absorbs $aux$ and, for each part, a pointer to the last query of a proof.

To *open an item on a set $\Lambda$ of lanes* is to show the item chain and all spines, with the right statements and accepting spine checks, and to show accepting threads for each part. The threads may be those of all lanes in $\Lambda$, or those of lanes $1,\ldots,n_R$ of that same transcript. To open the item *raw* is to use lanes $1,\ldots,n_R$ in every part.

A *gap cover system* is a verifier $\mathrm{Vf}^G(P,R,\pi)$ with an extractor. The verifier takes a *triple*: a list $P$ of items, a bound $R$ and *evidence* $\pi$. The system may accept some triples with $R=0$ as *exact*, a mark that promises a witness even for items of weight 0.

**Game GAP.** An attacker with classical or quantum access to $G$ outputs any number of triples, and $\mathrm{Vf}$ runs on each. The extractor runs the game once, without changing the distribution of the outputs and verdicts, and returns a candidate witness for each item of each accepted triple. The *junk* of a triple is the set of its items whose candidate is not valid, and $J$ is their total weight. The attacker wins if some accepted triple has $J>R$, or is exact and has any junk. We write $`\varepsilon_{gap}`$ for the probability of winning.

### Three kinds of evidence

Audits will be merged again and again, so we arrange for the trees of old audits to be subtrees of new ones. Items sit at the indices of a fixed binary *index tree*. A *population* is a list of disjoint aligned intervals $I_1,\ldots,I_r$ of indices, with an explicit set of excluded indices. Its list $P$ holds the items at the indices that are not excluded, and $`C<2^{112}`$ is their total weight. Each interval has two complete binary trees under $G$, of the same height:

- The tree of statements has root $S_j$. Its leaves hash (index, $d$, $c$), with a fixed leaf of weight 0 at empty indices. The verifier makes every query of this tree itself.
- The tree of proofs has root $D_j$, which the prover chooses. Its bottom nodes point to the last queries of item chains.

The classes of these trees name only the kind of tree and the height, which is what lets them be reused.

To draw, we turn a 192-bit word $u$ into the integer $\lfloor uN/2^{192}\rfloor$ in $[0,N)$. For $`N<2^{112}`$, each outcome has probability within a factor $1\pm 2^{-80}$ of $1/N$. A draw opens $l\ge 1$ lanes, so it exposes a false proof with probability about $1-a^l$. Allowing for the bias, we fix a number

```math
0<f\le(1-2^{-80})\left(1-(a+2^{-80})^l\right),
```

which for whole proofs can be taken within $2^{-79}$ of 1. We also fix $`k,k_{\theta},\alpha>0`$ and an integer $g\ge 0$, and put $b=1-e^{-\alpha}$.

**Raw evidence** is an ordinary proof. The list $P$ is one item, opened raw. The bound is $R=0$, marked exact. No other kind of evidence is accepted as exact, even with $R=0$.

**Sampled evidence** is an audit of a population. A hash chain absorbs the intervals, pointers to all $S_j$ and $D_j$, the excluded set and a nonce, and ends in an input $\xi$ of the audit class. The challenge $G(\xi)$ must start with $g$ zero bits, an optional proof of work. Disjoint later words give draws $`(i_{\nu},\Lambda_{\nu})`$ for $`\nu=1,\ldots,s_{max}`$: a point of $[0,C)$ picks the item $`i_{\nu}`$ through the prefix sums of the weights, and $l$ words pick the lanes.

The evidence answers draws $1,\ldots,s$ for some $s\ge 1$, each by the path of $`i_{\nu}`$ in its tree $D_j$ and an opening, on $`\Lambda_{\nu}`$, of the item found there. Any $R\ge kC/(fs)$ is accepted, so answering more draws of the same challenge lowers the bound. If $C=0$, any $R\ge 0$ is accepted with no draw. We write $\tau=C/(fs)$, which makes the least bound $R=k\tau$.

**Thinned evidence** lets most proofs of small items be thrown away before the audit. With a threshold $\theta$, an item of weight $`c<\theta`$ is kept with probability $c/\theta$, and if kept it counts for $\theta$, standing in for those that were dropped. This is the threshold sampling of [Duffield, Lund and Thorup](https://doi.org/10.1109/tit.2005.846400). A prover can rerun the thinning too, so it adds its own term to the bound.

Here $P$ is a disjoint union of populations $P^{(1)},\ldots,P^{(m)}$, with integer thresholds $\theta_r\ge 0$. If $\theta_r=0$, every item of $P^{(r)}$ is *kept*. Otherwise a hash chain absorbs $\theta_r$ and the data of $P^{(r)}$ as above, and ends in an input $\xi_r$ of the thinning class. Item $i$ is then kept if its own word $u_i$ of $G(\xi_r)$ is below $2^{192}c_i/\theta_r$. Its new weight is $`\hat{c}_i=\max(c_i,\theta_r)`$.

The evidence names a set $Z$ of kept items that it leaves out of the audit, of total new weight $\hat{c}(Z)$. It holds sampled evidence, with a bound $R'$, for the list of pairs $`(d_i,\hat{c}_i)`$ over the kept $i\notin Z$, whose total must again be below $2^{112}$. That audit uses the same intervals and the same roots $D_j$, with new trees $`\hat{S}_j`$ that the verifier builds. The verifier accepts any

```math
R\ge\frac{k_{\theta}\sum_r\theta_r+\alpha R'+\alpha\hat{c}(Z)}{b}.
```

Whoever holds full proofs for all the items can answer every draw, after trying $2^g$ nonces on average. For thinned evidence, the kept items outside $Z$ are enough. The auditor needs no witness and makes no new proof.

**Theorem A (covers).** Assume (H). Let $`\varepsilon=\max(\varepsilon_0,2^{-g}e^{-k},e^{-k_{\theta}})`$, let $v$ be the number of queries that $\mathrm{Vf}$ makes, and let $Q$ count all queries to $G$, including those of honest provers and of $\mathrm{Vf}$. Then $`\varepsilon_{gap}\le\kappa`$, for all triples, kinds of evidence and numbers $s$ of answered draws at once, where

```math
\kappa=Q\varepsilon+\frac{3Q^2}{2^{\sigma+1}}\ \text{ (classical)},\qquad\kappa=8Q^2\left(\varepsilon+\frac{3Q}{2^{\sigma}}\right)+\frac{2v}{2^{\sigma}}\ \text{ (quantum)}.
```

If $Q_q$ of the queries are quantum and the other $Q_c=Q-Q_q$, which include those of $\mathrm{Vf}$, are classical, we may also take

```math
\kappa=\left(u_1+2\sqrt{u_1u_2}+4.24u_2+u_3\right)^2\ \text{ (mixed)},
```

where $\varpi=3Q/2^{\sigma}$, $u_1=Q_q\sqrt{3(\varepsilon+\varpi)}$, $u_2=\sqrt{Q_c\varepsilon}$ and $u_3^2=Q_c\varpi+2\sqrt{\varpi Q_cQ_q}$. The extractor is straight-line: it reads the oracle's database of queries once, at the end, and programs nothing. Without thinned evidence, the term $`e^{-k_{\theta}}`$ is absent.

The errors of proofs and audits enter as a maximum, because a query can try its luck at only one of them. The mixed bound matters because honest provers make many queries, all of them classical. Section H evaluates $\kappa$ at both profiles.

### Opening only a few lanes

Smaller draws require a proof that satisfies (H) with small lanes. Consider a proof in which the last challenge selects every position to be opened, as in FRI (for a round-by-round analysis, see [Block et al.](https://eprint.iacr.org/2023/1071)). When no witness exists and none of the earlier challenges was bad, every opening passes with some probability $p$ well below 1. If the last challenge selects many more lanes than an ordinary proof would reveal, the probability that much more than a fraction $p$ of them pass is then very small.

**Lemma 1 (last round in lane form).** Fix a prefix of the last round. Suppose that the challenge must have $g_0$ zero bits, that its other bits give the lanes independent positions, and that each lane's verdict depends on this challenge only through its own positions. Let lane $j$ accept with probability $p_j$, and let the $p_j$ have mean at most $`p<a`$, both over all lanes and over lanes $1,\ldots,n_R$. Then the challenges that make the transcript strong have density at most

```math
2^{-g_0}\left(e^{-n_L\mathrm{KL}(a\Vert p)}+p^{n_R}\right),
```

where $\mathrm{KL}(a\Vert p)=a\ln(a/p)+(1-a)\ln((1-a)/(1-p))$.

*Proof.* The lanes accept independently of each other and of the zero bits. By the arithmetic–geometric mean inequality, $`\prod_{j\le n_R}p_j\le p^{n_R}`$, and $\prod_j(1+p_j(e^x-1))\le(1+p(e^x-1))^{n_L}$ for $x>0$. So by Markov's inequality, more than $an_L$ lanes accept with probability at most $(e^{-xa}(1+p(e^x-1)))^{n_L}$. Taking $e^x=a(1-p)/(p(1-a))$ gives $e^{-n_L\mathrm{KL}(a\Vert p)}$. ∎

Hence a proof satisfies (H) provided its earlier rounds have their bad sets and, with a single bound $p$, the hypotheses of the lemma hold at every prefix of the last round that contains no bad challenge and yields no witness to the extractor. As an instance, set $p=1/8$, $g_0=18$, $n_R=37$, $n_L=296$ and $a=0.42$. The lemma [yields](../../code/systems/lock-first-ledger/bounds.out) $2^{-128.9}$ for the last round, and a draw of two lanes has $f=0.82$. It reveals the spine and two threads instead of 37, while the auditor archives all 296. The resulting saving depends on how the proof's bytes are split between spine and threads. The host's proof in Section H draws positions in two rounds, and we do not show that any concrete proof meets these hypotheses with small lanes. So every figure we give is for whole proofs.

## B. Database lemmas

An attacker can get lucky in two ways: by finding a collision in $G$, or by getting a challenge that is bad for whatever the query had committed to. This section bounds both at once, for any notion of "bad" that is rare. We follow [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834), who show that a quantum bound follows from a classical quantity, the *instability*: the probability that one new answer changes whether the attacker has been lucky. [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2022/270) likewise extract from Merkle commitments under quantum queries, without rewinding.

A *database* $\Delta$ is a finite partial function from inputs to values, in which a long value of a sampling class counts as one value. Let $\mathrm{Col}$ be the set of databases with two entries of equal class and digest.

Without a collision, a pointer names at most one entry, so we can unfold everything that an input commits to. For $\Delta\notin\mathrm{Col}$, the *reading* of an input $\xi$ is $\xi$ together with, for each pointer, the entry of the named class with that digest and the reading of that entry's input. If there is no such entry, the pointer is marked "unresolved". Ranks decrease, so this is well defined.

Give each reading any set $\mathrm{Bad}(\text{reading})$ of values, of density at most $\varepsilon$. Let $\mathcal{P}$ be the lucky databases: those in $\mathrm{Col}$, and those with an entry whose value is bad for the reading of its input.

**Lemma 2 (instability).** If $`\xi\notin\mathrm{dom}\,\Delta`$, then the fraction of values $y$ for which exactly one of $\Delta$ and $`\Delta'=\Delta\cup\{(\xi,y)\}`$ is in $\mathcal{P}$ is at most $\varepsilon+3|\Delta|/2^{\sigma}$.

*Proof.* If $\Delta\in\mathrm{Col}$, both are in $\mathcal{P}$. Otherwise let $Z_0$ hold the digests of the entries of class $\mathrm{cls}(\xi)$, and all pointers in entries of $\Delta$ that name this class. An entry of that class has no pointer to it, so each entry gives at most three strings.

If the digest of $y$ is outside $Z_0$, then $\Delta'\notin\mathrm{Col}$ and no pointer of an old entry resolves differently. So, by induction on rank, no old reading changes. The reading of $\xi$ uses lower ranks only, and does not depend on $y$. Membership therefore changes only if $y$ is in that one bad set. ∎

### Quantum queries

Quantum queries cannot be written in a log, but [Zhandry's](https://eprint.iacr.org/2018/276) compressed oracle keeps a superposition of databases, which can be measured at the end. We use it in the following form.

Defer all measurements and purify all randomness. Give each input $\xi$ a *cell*, which starts in the uniform superposition $|+\rangle$ of its values. A query is a unitary $U$ on the other registers, controlled on an input register $\xi$ and on the value of that cell. Cells are only ever controls, so tracing them out gives the run with a uniform $G$. Classical outputs and classical queries are copied to *records* that never change.

Now add a basis vector $|\bot\rangle$ to each cell, on which $U$ acts trivially, and put $z=|+\rangle-|\bot\rangle$ and $`\Sigma=1-zz^{*}`$. Since $\Vert z\Vert^2=2$, the operator $\Sigma$ is the reflection that swaps $|+\rangle$ and $|\bot\rangle$. Conjugate by $\Sigma$ on every cell. Cells then start in $|\bot\rangle$, and a query is $\Sigma U\Sigma$ on the queried cell. Basis states are databases, with $\bot$ for "undefined", and after $q$ queries the state lies on databases with $|\Delta|\le q$. Measuring $\Delta$ is a product of one measurement per cell.

**Lemma 3 (database bound).** After $Q$ classical queries, the log is in $\mathcal{P}$ with probability at most $Q\varepsilon+3Q^2/2^{\sigma+1}$. After $Q$ quantum queries, the measured database is in $\mathcal{P}$ with probability at most $8Q^2I$, where $I=\varepsilon+3Q/2^{\sigma}$. If $v$ of them are classical queries that record the whole value, the measured database holds all their pairs except with probability $2v/2^{\sigma}$. Now let only $Q_q$ of the queries be quantum, each of the usual form that xors the value or one chunk of it into a register, and let the others be classical and record the whole value. Then there is a measured database that holds all the recorded pairs and is in $\mathcal{P}$ with probability at most the mixed $\kappa$ of Theorem A.

*Proof.* Classically, sample $G$ lazily and sum Lemma 2 over $|\Delta|=0,\ldots,Q-1$.

In the quantum case, we show that each query adds at most $\sqrt{8I}$ to the amplitude on $\mathcal{P}$. Let $`\Pi_{\mathcal{P}}`$ be the projector on $\mathcal{P}$, which commutes with all operations off the cells. A query $O=\Sigma U\Sigma$ is a direct sum over the pairs $(\xi,\Delta\text{ off }\xi)$, and only summands with fewer than $Q$ entries occur. In one summand, let $\Pi$ project the cell of $\xi$ on the values that flip membership. Then $\Pi|\bot\rangle=0$, and $`\Pi_{\mathcal{P}}`$ is $\Pi$ or $1-\Pi$. Lemma 2 gives $\Vert\Pi z\Vert^2\le I$, so $`\Vert\Pi zz^{*}\Vert\le\sqrt{2I}`$. As $U$ commutes with $\Pi$,

```math
\Pi\Sigma U\Sigma(1-\Pi)=-U\Pi zz^{*}(1-\Pi)-\Pi zz^{*}U\Sigma(1-\Pi),
```

which has norm at most $\sqrt{8I}$. The operator $(1-\Pi)O\Pi$ is the adjoint of the same expression for $`U^{*}`$. So $`\Vert\Pi_{\mathcal{P}}O\phi\Vert\le\Vert\Pi_{\mathcal{P}}\phi\Vert+\sqrt{8I}`$ for a unit vector $\phi$. The empty database is not in $\mathcal{P}$, and the bound follows.

For the third claim, condition on the records. Before conjugation, each such cell is in a basis state $|y\rangle$, in product with the rest. It is then measured as $y$ with probability $\langle y|\Sigma|y\rangle^2=(1-2^{-n})^2\ge 1-2/2^{\sigma}$.

For two kinds of query, conjugate only the cells that no classical query has read, as in Section A of [our quantum bounds for layered ledgers](../quantum-proofs/quantum-layer-ledger-bounds.md). A recorded cell then holds its value exactly. Apply Lemma 5 there, with $\mathrm{Col}$ as its monotone predicate, and with the predicate "$`\Delta\notin\mathrm{Col}`$, and $\xi'$ is an entry whose value is bad for its reading" for each input $\xi'$. The proof of Lemma 2 gives the two sets that it asks for: the values with a digest in $Z_0$, of density at most $3|\Delta|/2^{\sigma}$, and the bad set of $\xi$. ∎

The passage from an instability bound $I$ to $8Q^2I$ appears as well, as Lemma 4, in [our page on ledger-registered claims](../recursion/ledger-registered-claims.md). In Lean, `HashProofs.CompressedOracleModel.instability_bound` [proves the step](../../lean/recursion/ledger-registered-claims/) for an oracle all of whose inputs have a common value set, and `Alg.recorded` proves the third claim for such an oracle. The other proofs on this page are on paper.

An audit's challenge may hold millions of draws. The analysis wants to treat it as one value, while a reduction that simulates $G$ wants short cells. The next lemma lets us do both.

**Lemma 4 (long challenges).** The joint distribution of the records and of the database off the sampling classes is the same in two experiments with the same number of queries: (i) each chunk of a long value has its own cell; (ii) each long value has one cell, and the verifier's first query on it records the whole value.

*Proof.* Before conjugation, the tensor product of the chunks' cells for $\xi$ is the cell of $\xi$, in the state $|+\rangle$. A query to one chunk is a unitary controlled on $\xi$ and the whole value. So both experiments pass through the same states, up to the extra copies in (ii).

Such a copy is controlled on a record and a cell's value, and writes a register that nothing reads. It therefore commutes with all later steps, and moves to the end. There the copy and the measurement of the sampling classes' cells act only on those cells and on new registers, so they do not change the distribution of the rest. Classically, sample a whole value at its first query. ∎

The same reasoning handles recorded classical queries: in (ii), a classical query to any chunk then records the whole value. It is in experiment (ii) that we prove bounds, and in experiment (i) that we run reductions. In the count $Q$, each chunk accounts for one query.

## C. Proof of Theorem A

The reading of an audit's input determines which items are junk, and it does not depend on the audit's challenge. So we can call a challenge bad if its draws miss a large weight of junk, check that this is rare, and apply Lemma 3.

### What the extractor reads

Let $\Delta\notin\mathrm{Col}$. Take the last query of a round of a proof, whose hash chain resolves fully. Its reading gives a prefix, with a fixed default symbol wherever a path is unresolved, and we give it the bad set of (H).

For each item, the extractor starts from a pointer to the last query of an item chain. With raw evidence, this is the digest of that query as the verifier computed it. In a population, it is found by following the path of index $i$ down from $D_j$.

The pointer is *complete* for a digest $d$ if it resolves, as do the item chain and both proofs' hash chains, with statements $(1,d,aux)$ and $(2,aux)$. Several items may point to one device proof. Each part then has a full transcript, and the candidate witness is $aux$ with the outputs of $`\mathrm{Ext}_0`$.

The item is junk if its pointer is missing or not complete, or if the candidate is invalid. In a population, whether item $i$ is junk thus depends only on $\Delta$, the height and value of $D_j$, the place of $i$ in $I_j$, and $d_i$. The extractor computes all candidates from the verifier's records and from $\Delta$ off the sampling classes.

We need two more terms. An item is *loose* if it is complete and some part has a strong transcript with an invalid output, which by (H) takes a bad challenge. A draw $(i,\Lambda)$ is *passable* if item $i$ is complete, all its spine checks accept, and in each part the lanes of $\Lambda$ or the lanes $1,\ldots,n_R$ accept on the transcript that the extractor reads.

### Bad audits and bad thinnings

An input of a sampling class has an empty bad set unless its hash chain and all its trees $S_j$ resolve fully. If they do, its reading fixes the list, the total $C$, the junk and its weight $J$, and we define the bad set as follows.

- **Audit.** The set is empty if $J=0$ or some item is loose. Otherwise let $`s^{*}`$ be the least integer with $`kC/(fs^{*})<J`$, which is how many draws a cheater must answer. The set is empty if $`s^{*}>s_{max}`$, and otherwise holds the values with $g$ zero bits whose first $`s^{*}`$ draws are passable.
- **Thinning.** Let $\hat{J}$ be the sum of $`\hat{c}_i`$ over the kept junk items. The set holds the values with $`\alpha\hat{J}\le bJ-k_{\theta}\theta`$, which are those that keep too little of the junk.

All other inputs have empty bad sets.

**Lemma 5 (sampling).** An audit's bad set has density at most $2^{-g}e^{-k}$.

*Proof.* A draw picks a junk item with probability at least $(1-2^{-80})J/C$. If that item is not complete, the draw is not passable. Otherwise some part has an invalid output, and since the item is not loose, that part's transcript is not strong. Either its spine check rejects, or lanes $1,\ldots,n_R$ do not all accept and at most $an_L$ lanes do. In the second case, all $l$ drawn lanes accept with probability at most $(a+2^{-80})^l$.

Each draw thus fails with probability at least $fJ/C$, independently. The density is at most $`2^{-g}\exp(-fJs^{*}/C)<2^{-g}e^{-k}`$. ∎

**Lemma 6 (thinning).** A thinning's bad set has density at most $`e^{-k_{\theta}}`$.

*Proof.* For a junk item $i$, let $`X_i=\hat{c}_i/\theta`$ if it is kept and $X_i=0$ otherwise. These variables are independent. If $`c_i<\theta`$, then $X_i=1$ with probability $p_i\ge c_i/\theta$, so $`\mathrm{E}\,e^{-\alpha X_i}=1-p_ib\le e^{-bc_i/\theta}`$. Otherwise $X_i=c_i/\theta$, and the same bound holds because $\alpha\ge b$. The bad event is $`e^{-\alpha\sum X_i}\ge e^{k_{\theta}-bJ/\theta}`$, and Markov's inequality gives $`e^{-k_{\theta}}`$. ∎

*Proof of Theorem A.* Whether the attacker wins depends only on the records and on $\Delta$ off the sampling classes, so by Lemma 4 we may work in experiment (ii). By Lemma 3, except with probability $\kappa$, the final $\Delta$ is not in $\mathcal{P}$ and holds every query of the verifier. We call this the *good case*, and assume it.

No item is loose. Indeed, the hash chain of a complete part is in $\Delta$, its readings are the prefixes of the part's transcript, and none has a bad value. So (H) applies if the transcript is strong.

Since there is no collision, every pointer along a hash chain, path or tree that the verifier computed resolves to the verifier's own query. So the extractor reads the verifier's list. Each item that the verifier opened is complete, and the extractor reads the spines and symbols that the verifier saw. An item opened raw therefore has strong transcripts in all parts, and is not junk. For the same reason, an answered draw is passable.

Now take sampled evidence. If $C=0$, then $J=0$. Otherwise $J>R\ge kC/(fs)$ would give $`s^{*}\le s\le s_{max}`$ and make $\Delta(\xi)$ bad, a contradiction.

Finally, take thinned evidence. For $\theta_r>0$ the value $\Delta(\xi_r)$ is not bad, so $`bJ_r<k_{\theta}\theta_r+\alpha\hat{J}_r`$. For $\theta_r=0$ we have $`bJ_r\le\alpha J_r=\alpha\hat{J}_r`$. The audit that follows uses the same $D_j$, intervals and $d_i$, so it agrees on which of its items are junk, and their new weight is at most $R'$. Hence $`\sum_r\hat{J}_r\le R'+\hat{c}(Z)`$, and $J\le R$. ∎

**Corollary 1 (one thinned population).** Let $P^{(r)}$ be a population of an accepted thinned triple. Let every kept item of $P^{(r)}$ outside $Z$ also be opened raw through its path in $D_j$, and count the queries that check these openings among the verifier's. Then in the good case $`J_r\le(k_{\theta}\theta_r+\alpha\hat{c}(Z\cap P^{(r)}))/b`$.

*Proof.* Those items are not junk, so $`\hat{J}_r\le\hat{c}(Z\cap P^{(r)})`$. ∎

Four details of the construction are easy to get wrong.

- The excluded set is absorbed before the challenge. Otherwise the prover would exclude whatever junk is drawn.
- An item of $Z$ is charged $\alpha\hat{c}/b$, and not its own weight $c$, since it also stands for dropped items.
- The audit after a thinning uses the same roots $D_j$. Otherwise the prover would make proofs only for the kept items.
- A raw answer opens the committed transcript. If any fresh proof would do, there would be nothing to extract for the items that were not drawn.

## D. The ledger

A gap cover bounds the total cap of the junk. The ledger has to make sure that junk can take no more than its cap, and that the locks really cover it. Our model has one asset, starts from an empty state, and issues coins through the coinbase, the transaction that pays a block's miner. As in [Zerocash](https://eprint.iacr.org/2014/349) and Sapling, a spend proves that its note lies under an *anchor*, a root of the commitment tree, and publishes a *nullifier* that marks the note as spent. Any further validity check, such as signatures, minimum fees or size limits, only removes chains, so Theorem 1 survives it.

### An outline

**Spending.** Time is divided into *epochs*, and a note has a different nullifier in each, as in the evolving nullifiers of [Bowe and Miers](https://eprint.iacr.org/2025/2031). A spend is *filed* at an epoch $y$, and publishes an *entry*: the note's nullifiers for $y$ and $y+1$. Two spends of one note, filed at the same or neighboring epochs, then share a value, and validators catch this in a *window* of recent entries.

For older epochs, the spender proves that its nullifier falls in a gap of the epoch's sorted list. A proof has room for only a few such lookups, so an old note gets there in steps. Each step outputs a *checkpoint*, a hidden statement that the note was still unspent when some epoch began.

**Junk outputs.** Junk can output any string, such as a commitment to a huge value or a false checkpoint. So an unverified output enters the commitment tree as a *capped leaf*, and whoever uses it must prove a value no greater than its cap. A verified transaction's outputs get *exact leaves*, which have no such limit.

**Junk entries.** Junk can also publish somebody else's nullifier. This creates no money, but it blocks the victim's note, so there must be a way to evict the entry. A transaction chooses one of three *modes*, which deal with this differently.

- In *exact mode*, its proof is checked at inclusion, as on an ordinary ledger.
- In *deadline mode*, it stays fully locked until its proof arrives, and is voided if that takes more than $w$ blocks. A victim waits in a queue.
- In *audit mode*, the mode that we have described so far, its proof may never appear. Each entry then carries a *tag*, which for a real spend is computed under a key that the owner's device holds. A victim publishes a *denial*, a proof that the nullifier is theirs and the tag is wrong. This shows the transaction to be junk, so its cap is seized from the lock. A small *bounty* in the cap pays the miner for including the denial.

Anyone who learns a nullifier can thus block a note until its owner publishes a denial, which takes a whole proof on chain and shows that the nullifier was real. Instant eviction on the owner's word would be simpler. But if nothing like the tag sets approved transactions apart, a payer could evict their own valid payment too (Proposition 1).

### Notes and the commitment tree

**Time.** Blocks have heights $t$, and block $t$ is in epoch $\mathrm{ep}(t)=\lfloor t/\ell\rfloor$. Fix a grace period $\Gamma$ and a deadline $w$ with $`\Gamma+w<\ell`$. Epoch $y$ closes to new entries at height $\mathrm{cl}(y)=(y+1)\ell+\Gamma$, and is final at $\mathrm{fin}(y)=\mathrm{cl}(y)+w$.

**Keys and leaves.** An account has a spending key $sk$, a tag key $tk$ and a nullifier key $nk$. A note of value $`0\le v<2^{64}`$, with randomness $rcm$, has the commitment $cm$ given by

```math
ak=h_{ak}(sk,tk),\qquad pk=h_{pk}(nk,ak),\qquad cm=h_{cm}(rcm,pk,v).
```

Each output has a string $x$, a public cap $c\ge 0$ and a position $pos$ (inclusion height, index), which never repeats on a chain. Its capped leaf is $`\lambda=h_{lf}(x,c,pos)`$, its exact leaf is $`h_{lx}(\lambda)`$, and its *birth* $y_0(\lambda)$ is the epoch of $pos$. A *note opening* $(nk,ak,rcm,v,c,pos)$ gives the leaf $\lambda$ with $x=cm$, and the note's key $`mk=h_{mk}(nk,rcm,\lambda)`$. A dummy key is $`h_{dum}(\rho)`$.

**Nullifiers, checkpoints and tags.** The nullifier of a key $mk$ in epoch $y$ is $`\mathrm{nf}(mk,y)=h_{nf}(mk,y)`$, and its entry is $\mathrm{Pub}(mk,y)=(\mathrm{nf}(mk,y),\mathrm{nf}(mk,y+1))$. A checkpoint at epoch $\mathrm{st}$ is the string $`h_{ck}(mk,\mathrm{st},slt)`$, where honest wallets draw the salt $slt$ afresh each time. The tag $\mathrm{tg}(tk,sd,j,\lambda)$ is 128 bits of $`h_{tag}`$. It ties the note $\lambda$ to input $j$ of a transaction whose effects have digest $sd$.

**The commitment tree.** One append-only Merkle tree of fixed depth holds capped leaves, exact leaves and *gap leaves*. Each node has its level in its domain, and unused places hold $`h_{empty}()`$. The anchor at height $t_a$ is the root after block $t_a$.

An entry *stands* from its inclusion until a rule removes it. After block $\mathrm{fin}(y)$, consensus takes the standing entries filed at $y$, and sorts their distinct first values as $`k_1<\ldots<k_n`$. With $k_0=-1$ and $`k_{n+1}=2^{\sigma}`$, it appends the gap leaves $`h_{gap}(y,k_i,k_{i+1})`$ for $0\le i\le n$. These entries are then *recorded*.

### Transactions

The *body* of a transaction $T$, which is everything but its evidence, holds:

- its mode, an anchor height $t_a$, a filing epoch $y$ and an expiry height $t_x$;
- one entry for each input *slot*, and in audit mode one tag for each;
- output strings with their caps;
- an integer outflow $\varphi$ from the pool, and transparent inputs and outputs with totals $`X_{in}`$ and $`X_{out}`$;
- optionally, *denial data* $`(y^{*},en^{*},sd^{*},j^{*},tg^{*},\iota,late)`$, which name an entry to deny and one of its two values, $`\iota\in\{1,2\}`$.

Its fee is $`\mathrm{fee}=X_{in}-X_{out}+\varphi\ge 0`$. Its *effects* are $pid$, the mode, the number of slots, the output strings with their caps, $\varphi$, the transparent inputs and outputs, and $t_x$. Their digest is $`sd=h_{sd}(\text{effects})`$. The statement $\chi$ is the body with the anchor and $sd$, and $`d=h_{st}(\chi)`$. Consensus computes $sd$ and $d$ outside the circuit.

The *first debit* $\delta_0$ is what the pool pays when $T$ is included: $\mathrm{fee}$ in deadline mode, and $\varphi$ otherwise. Fix a *share* $\beta_0\ge 0$. The bounty $\beta$ is one share for each entry value in audit mode, and 0 otherwise. The cap of $T$ adds up what $T$ could take, and the bounty:

```math
\mathrm{cap}(T)=\max\left(0,\sum c+\delta_0\right)+\beta.
```

The item of $T$ is $(d,\mathrm{cap}(T))$. Evidence for it uses the parameter set named in its effects.

### What a transaction proves

We first give the relation as if one party proved it. A *joined witness* for $d$ is either the trapdoor, a $td$ with $`h_{td}(td)=\tau_0`$, or a statement $\chi'$ with $`h_{st}(\chi')=d`$ and data that meet R1–R6 for $\chi'$. Each slot is secretly a spend, a checkpoint or a dummy, and the first two are called *real*.

- **R1 (opening).** A real slot has a note opening with leaf $\lambda$, key $mk$ and value $v$. It has two epochs $\mathrm{st}\le\mathrm{rc}$, the *start* and *reach* of its lookups.
- **R2 (source).** A real slot has one of three sources, which justifies its start.
  - A *note* is the leaf $\varsigma=\lambda$, with $\mathrm{st}=y_0(\lambda)$.
  - A *checkpoint leaf* is $`\varsigma=h_{lf}(h_{ck}(mk,\mathrm{st},slt),c',pos')`$.
  - The source *previous* means that the slot before is a checkpoint slot with key $mk$ that emits $\mathrm{st}$.

  In the first two cases, one of two branches holds. In the *exact branch*, $`h_{lx}(\varsigma)`$ has a path to the anchor. In the *capped branch*, $\varsigma$ has one, $v$ is at most the cap inside $\varsigma$, and $\mathrm{st}\le y_0(\varsigma)$, so that a junk checkpoint cannot vouch for the future.
- **R3 (absence).** For each epoch $x\in[\mathrm{st},\mathrm{rc})$ of a real slot, a leaf $`h_{gap}(x,k,k')`$ with $`k<\mathrm{nf}(mk,x)<k'`$ has a path to the anchor. A slot has a fixed number of such lookups.
- **R4 (entries).** A spend in slot $j$ has $\mathrm{rc}\ge y-1$ and the entry $\mathrm{Pub}(mk,y)$, and $`ak=h_{ak}(sk,tk)`$. In audit mode its tag is $\mathrm{tg}(tk,sd,j,\lambda)$. Other slots have the entry $\mathrm{Pub}(\text{dummy key},y)$. A checkpoint slot *emits* an epoch $\mathrm{st}'\le\mathrm{rc}$ and the string $`h_{ck}(mk,\mathrm{st}',slt)`$.
- **R5 (balance).** Each output string is a commitment with its opening, or a string emitted in this transaction. The values of the spends sum, over the integers, to the values of the commitments plus $\varphi$.
- **R6 (denial).** With denial data, there is a note opening with leaf $\lambda^{\circ}$, key $mk^{\circ}$ and $`ak^{\circ}=h_{ak}(sk^{\circ},tk^{\circ})`$, such that some $\mathrm{nf}(mk^{\circ},y^{\circ})$ is value number $\iota$ of $`en^{*}`$, and $`\mathrm{tg}(tk^{\circ},sd^{*},j^{*},\lambda^{\circ})\ne tg^{*}`$. If $late$ is set, a checkpoint slot with $`\mathrm{rc}\ge y^{*}`$ whose $`\mathrm{nf}(mk,y^{*})`$ is the first value of $`en^{*}`$ may emit $`\mathrm{st}'=y^{*}+1`$. We call this a *jump*.

The jump serves a victim who notices too late. Once the forged entry is recorded, its first value lies in no gap of epoch $`y^{*}`$, so the note with that nullifier has to skip the epoch.

**Host and device.** So that only the device need hold $sk$ and $tk$, the relation is proved in the two parts of Section A. They are linked by commitments $rk_j$, one for each slot and one for R6. The string $aux$ holds these, the mode, $sd$, the tags and $`(sd^{*},j^{*},tg^{*})`$.

The host relation checks that $`h_{st}(\chi')=d`$, that $aux$ and $\chi'$ agree on the fields that they share, and everything in R1–R6 that does not use $sk$ or $tk$. It also checks that $`rk_j=h_{rk}(ak,r,\lambda)`$ for spends, and for R6 when there are denial data, and that $`rk_j=h_{rk0}(r)`$ otherwise. The device relation reads only $aux$. For each $j$, it asks for an opening under $`h_{rk0}`$, or an opening under $`h_{rk}`$ that meets the conditions of R4 or R6 on $ak$ and the tag. Each part also accepts the trapdoor. Without a collision the two openings of each $rk_j$ agree, so the two witnesses give a joined witness.

The host proves after the device has made the tags. The device's part does not depend on the anchor, the filing epoch or the entries. So until $t_x$ the host can move to a newer anchor without the device, as far as the lookups of its slots reach. We do not model a change of fee after the user's approval.

### Bonds and the ledger's state

Locks are kept in *bonds*. A bond $\mathsf{e}$ has an owner, the list $`P_{\mathsf{e}}^c`$ that it committed to, and the set $`P_{\mathsf{e}}\subseteq P_{\mathsf{e}}^c`$ that it currently backs. It also has a bound $`R_{\mathsf{e}}\le\infty`$ on the junk in its list, of which seizures have used up $`U_{\mathsf{e}}`$. It need cover only the rest of that bound, and never more than all its current caps, so it always holds

```math
\mathrm{Lock}_{\mathsf{e}}=\max\left(0,\min\left(R_{\mathsf{e}}-U_{\mathsf{e}},\mathrm{cap}(P_{\mathsf{e}})\right)\right).
```

Any excess is paid to its owner at once, as a transparent output. A bond is *full* if $`\mathrm{Lock}_{\mathsf{e}}=\mathrm{cap}(P_{\mathsf{e}})`$, as an underwriter's is.

The state consists of the pool's balance $\mathrm{Pool}$ (an integer, which may be negative), the bonds, the transparent outputs, one *escrow* for the bounty of each seized transaction, the commitment tree and the window. Let $\mathrm{Tr}$ be the total of the unspent transparent outputs and escrows. What backs the shielded notes is

```math
\mathrm{Bal}=\mathrm{Pool}+\sum_{\mathsf{e}}\mathrm{Lock}_{\mathsf{e}}.
```

An included transaction has one of six statuses, and in the first four it is *effective*.

| Status | Meaning |
| --- | --- |
| open | Unverified, and backed by a bond |
| exact | Verified and applied |
| seized | Denied or past its deadline, with its cap taken from its bond |
| dead | Due to be seized, but its bond was too small |
| queued | Verified, but waiting on a conflict |
| dropped | Was queued, and lost the conflict |

A transaction *holds* its transparent inputs while it is queued, or open in deadline mode, and an output is *frozen* while any transaction holds it. The window of block $t$ contains all frozen outputs, and the values of the standing entries filed at epochs at least $\mathrm{ep}(t)-2$, except entries that L9 has *cleared*.

### The rules

An audit-mode payment enters by L3, and moves from bond to bond by L5. The other rules handle verified transactions (L2 and L4), eviction (L6 to L9) and checks common to all. They apply in the order of the block.

- **L1 (inclusion).** We require $`t_a<t<\mathrm{cl}(y)`$, $t\le t_x$ and $\mathrm{ep}(t_a)\le y\le\mathrm{ep}(t)$. The entries of $T$ share no value with each other, and its transparent inputs are distinct and unspent. Except under L8, no entry value or transparent input is in the window.
- **L2 (exact at once).** $T$ comes with exact evidence for its item. $\mathrm{Pool}$ falls by $\varphi$, the transparent inputs and outputs apply, the fee goes to the coinbase, and the exact leaves are appended. A transaction with denial data must use this rule, and any other in exact mode must use this rule or L8.
- **L3 (open).** A *deposit* moves $\mathrm{cap}(T)$, from transparent outputs other than the inputs of $T$, to a new bond with $`P^c=P=\{T\}`$, $R=\infty$ and $U=0$. $\mathrm{Pool}$ falls by $\delta_0$, the fee goes to the coinbase, and the capped leaves with $c>0$ are appended. In audit mode, the transparent inputs and outputs apply now, and the item takes the block's next index in the index tree. In deadline mode, $T$ holds its transparent inputs, and the item has no index.
- **L4 (exact later).** Exact evidence for an open $T$ makes it exact. It leaves its bond, and the exact leaves are appended. In deadline mode, the transparent inputs and outputs apply, and $\mathrm{Pool}$ falls by $\varphi-\mathrm{fee}$.
- **L5 (takeover).** An accepted triple $(P,R,\pi)$ over distinct indexed items creates a bond with $P^c=P$ and bound $R$. Its current set is the open items of $P$, which leave their old bonds, and $U$ is the total cap of the items of $P$ seized so far. Its lock comes from transparent outputs. A later accepted triple $(P,R',\pi')$ with $`R'<R`$ lowers the bound of a bond that is not full. The block's body records $P$, the owner and each bound, while $\pi$ is evidence and may be spread over blocks, ending no later than the one that records its bound.
- **L6 (seize).** Take an open $`T\in P_{\mathsf{e}}`$. If $`\mathrm{Lock}_{\mathsf{e}}\ge\mathrm{cap}(T)`$, then $T$ leaves $`P_{\mathsf{e}}`$ and $`U_{\mathsf{e}}`$ grows by $\mathrm{cap}(T)$. Of this amount, $\beta$ goes to the escrow of $T$ and the rest to $\mathrm{Pool}$. Otherwise $T$ is marked dead, and stays in $`P_{\mathsf{e}}`$ forever. Either way, its capped leaves and fee stand. Only L7 and L9 call this rule.
- **L7 (void).** A deadline-mode $T$ that is still open at the end of the $w$-th block after its inclusion is seized. Its entries are removed, and its own hold ends.
- **L8 (queue).** A $T'$ with exact evidence and no denial data is queued if its conflicts in the window are all with open deadline-mode transactions, its *rivals*. Its entries stand and it holds its transparent inputs, but nothing else happens. If a rival becomes exact, then $T'$ is dropped, its entries are removed and its own hold ends. When all its rivals are void, the effects of L2 apply and $T'$ is exact.
- **L9 (deny).** Denial data must match slot $`j^{*}`$ of an audit-mode $`T^{*}`$ that is open, dead or seized, with digest $`sd^{*}`$, tag $`tg^{*}`$ and a standing entry $`en^{*}`$ filed at $`y^{*}`$. The flag $late$ is set exactly if $`t>\mathrm{fin}(y^{*})`$. Before the window test of L1, $`T^{*}`$ is seized if it is open, and $`en^{*}`$ is removed, or, if the denial is late, only cleared from the window. $`T^{*}`$ is now *denied*. If $`T^{*}`$ has an escrow, the escrow pays the coinbase both shares of $`en^{*}`$, or, if the denial is late, the share of value $\iota$ if that is still unpaid. A late denial may be repeated.
- **L10 (conservation).** The coinbase claims at most the subsidy, the fees and the shares of L9. Other transparent transfers, deposits and locks conserve value, and spend no frozen output.

A node that follows the chain checks all rules and all evidence, and we call its validity predicate $V$. A *joining node* can skip the audits that later ones have superseded. Its predicate $V_J$ replays all rules on the bodies, and checks only two kinds of evidence: one exact triple for every transaction that was ever exact or queued, and the triple for the last bound of every bond that is not full at the final height. $V$ implies $V_J$, so we prove solvency for $V_J$.

### Solvency

The attacker wins if it can lay claim to more than $\mathrm{Bal}$. It may claim unspent notes, and also bonds all of whose transactions it can prove, because the owners of such bonds have a right to their coins back. Consequently, a bond whose audit-mode transactions are all provable never has to cover junk elsewhere. An underwriter further needs its deposit to back only the transactions it selected. Ensuring that requires signatures, and the model omits them (see Remark 3).

Call a note opening *claimable* if it meets two conditions. Its exact leaf is in the commitment tree, or its capped leaf is and $v\le c$. And no entry of an open or exact transaction equals $\mathrm{Pub}(mk,y)$, where $y$ is that transaction's filing epoch.

**Game SOLV.** The attacker holds all secrets and mines for free. It outputs a $V_J$-valid chain, a list of claimable note openings with distinct leaves, a set $\mathcal{H}$ of bonds whose current items are in audit mode, and further accepted exact triples that include every current item of $\mathcal{H}$. It wins if

- (a) $`\sum v+\sum_{\mathsf{e}\in\mathcal{H}}\mathrm{Lock}_{\mathsf{e}}>\mathrm{Bal}`$, or
- (b) some transaction is dead, or
- (c) one of the further exact triples holds the item of a denied transaction.

Ruling out case (c) means that a transaction with a valid proof cannot be denied. The win is decided without extracting any witness. The set $\mathcal{H}$ cannot hold deadline-mode bonds, or thinned bonds whose dropped proofs are gone.

**Theorem 1 (solvency).** For any gap cover system, the probability of winning SOLV is

```math
\mathrm{Adv}_{SOLV}\le\varepsilon_{gap}+\mathrm{Adv}^{cr}+\mathrm{Adv}^{td}.
```

With raw, sampled and thinned evidence, and under (H), $`\varepsilon_{gap}`$ is at most the $\kappa$ of Theorem A. On every valid chain, $\mathrm{Tr}+\mathrm{Bal}$ is at most the sum of the subsidies. Except with the same probability as above, we also have the stronger inequality

```math
\mathrm{Bal}\ge N+\sum_{\mathsf{e}}(\mathrm{Lock}_{\mathsf{e}}-J_{\mathsf{e}}),
```

with every term at least 0. Here $N$ is the worth of the unspent shielded outputs of effective transactions, with those of junk counted at their caps, and $`J_{\mathsf{e}}`$ is the total cap counted as junk in $\mathsf{e}$. Section E defines both exactly.

Each of the two reductions (to collisions and to the preimage) runs the attacker and the extractor a single time. For the three kinds of evidence considered here, their running time is $T_A+\tilde{O}(Q)+n_xt_E$, with $T_A$ the attacker's running time and $n_x$ the number of parts in the checked triples. Against a quantum attacker, the $\tilde{O}(Q)$ term presumes quantum-addressable memory. Lemma 17 of [the page on encrypted witnesses](../recursion/registered-escrow-leaves.md) keeps the database there exactly, given exact controlled rotations. A hash table does without them, but its error then joins the bound once for each reduction (Lemma 6 of [the quantum tower theorem](../quantum-proofs/tower-quantum-theorem.md)). At P1, [35 million gates](../../code/systems/lock-first-ledger/bounds.out) per query keep that error below $2^{-128}$ for $2^{63}$ queries.

With circuits alone, the $\tilde{O}(Q)$ term grows to $\tilde{O}(Q^2)$. When just $Q_q$ of the queries are quantum, circuits alone need $\tilde{O}(Q+Q_qQ)$. The pairs that classical queries record go into a classical table, which only the quantum queries have to scan. The other entries number at most $Q_q$, and every query scans them.

## E. Proof of Theorem 1

The proof follows the money. We split the effective transactions into those for which we hold a witness and the rest, which we charge at their caps. We trace each spend of the first group back through its checkpoints to the output that it draws on, and show that no two spends reach the same output. The pool then falls short of the unspent notes by at most the caps of the second group, and the gap covers show that the locks make up the difference.

### Bookkeeping

We begin with some facts that need no cryptography.

**Lemma 7 (bookkeeping).** On every $V_J$-valid chain:

- (a) $\mathrm{Tr}+\mathrm{Bal}$ grows by at most the subsidy in each block.
- (b) After L6, the bond holds exactly what the formula for its lock requires. Locks never grow after their creation, and a full bond stays full.
- (c) The sets $`P_{\mathsf{e}}`$ partition the open and dead transactions. Those in deadline mode lie in full bonds, so a void transaction is always seized, and never dead.
- (d) An entry filed at $y$ is included before $\mathrm{cl}(y)$ and removed, if ever, by block $\mathrm{fin}(y)$. Its transaction is not queued after that block.

*Proof.* (a) Count frozen outputs in $\mathrm{Tr}$. In L2 and in audit-mode L3, $\mathrm{Tr}$ grows by at most $`X_{out}-X_{in}+\mathrm{fee}=\varphi`$, and $\mathrm{Pool}$ falls by $\varphi$. In deadline mode the same amount moves in two steps, $\mathrm{fee}$ in L3 and $`X_{out}-X_{in}=\varphi-\mathrm{fee}`$ in L4. Locks, payouts and seizures are transfers. An escrow receives one share per value and pays each at most once, since a removed entry is never denied again and no late denial precedes a removal.

It remains to check that a frozen output is consumed at most once. It is in the window, so only L8 admits a second holder, and only when every present holder is open in deadline mode. It therefore has at most one open and one queued holder at a time, the first a rival of the second, and L1 and L10 bar all other uses. If the open holder consumes it, the queued one is dropped. The queued one consumes it only after the open one is void.

(b) If L6 finds $\mathrm{Lock}\ge\mathrm{cap}(T)>0$, both arguments of the minimum are at least $\mathrm{cap}(T)$ and fall by that amount. Otherwise L6 leaves the lock unchanged. Neither argument ever grows. A bond is full when $R-U\ge\mathrm{cap}(P)$ or $\mathrm{cap}(P)=0$. Its bound $R$ is then fixed, and departures and seizures preserve this condition.

(c) L3 puts a new open transaction in one bond, L5 moves it from one bond to another, L4 and L6 take it out when it becomes exact or seized, and a dead one stays. Deadline-mode items have no index, so they stay in their first bond, where $R=\infty$. That bond is full, so L6 finds a lock of at least the cap.

(d) A transaction is voided $w$ blocks after its inclusion. The rivals of a queued transaction were included no later than it was, so it leaves the queue within $w$ blocks. L9 removes an entry only when the denial is not late. ∎

### Transactions with a witness

Run the game GAP on the triples that $V_J$ checks and on the attacker's further triples, and call all of these *checked*. We exclude three events, one for each term of the theorem:

- a win in GAP;
- a collision among the evaluations of $h$ made by consensus, by the valid candidates and by the listed note openings;
- a valid candidate that uses the trapdoor.

Every valid candidate then gives a joined witness, which has $\chi'=\chi$ and meets R1–R6. From here on, equal hashes have equal inputs.

Call a transaction *witnessed* if some checked triple gives it a valid candidate. Let $W$ hold the exact transactions, the open items of $\mathcal{H}$, and those open items of bonds that are not full which are not junk for their bond's triple. These are all witnessed, and we fix one witness for each. Let $\mathrm{Jk}$ hold the other effective transactions. We treat them all as junk, although some may be honest ones that are still fully locked.

The next three lemmas say that the commitment tree, the denials and the window each do their job.

**Lemma 8 (paths).** Suppose that a value has a path to the anchor at $t_a$, and is presented as the hash of an input in domain $lf$, $lx$ or $gap$. Then consensus appended it, from the same input, by the end of block $t_a$. So a lookup of R3 at epoch $x$ implies that $t_a\ge\mathrm{fin}(x)$, and that no recorded entry of $x$ has first value $\mathrm{nf}(mk,x)$.

*Proof.* Descend from the root. At each level the path's input equals that of the tree's node, so the next value is a child of that node. At the bottom, the value has an input known to consensus, which must be the presented one. A gap leaf holds neighbors in the sorted list, so no listed value lies strictly between them. ∎

**Lemma 9 (denial).** A denied transaction is not witnessed. Entries of $W$ are never removed or cleared.

*Proof.* The denying transaction is exact, so it meets R6. Suppose that $`T^{*}`$ has a valid witness too. Then $`en^{*}=\mathrm{Pub}(mk',y^{*})`$ for the key $mk'$ of R4, and the value that both witnesses explain gives $mk'=mk^{\circ}$. A dummy key would collide across domains, so slot $`j^{*}`$ is a spend with key $mk^{\circ}$. Equal keys give equal $\lambda$, and then equal $cm$, $pk$, $ak$ and $tk$. So $`\mathrm{tg}(tk^{\circ},sd^{*},j^{*},\lambda^{\circ})`$ equals $`tg^{*}`$ by R4 and differs from it by R6, a contradiction.

For the second claim, L7 touches only the entries of seized transactions, L8 those of dropped ones, and L9 those of denied ones. ∎

**Lemma 10 (no conflict).** Let $en_1$ and $en_2$ be entries in different slots, filed at epochs $y_1$ and $y_2$ at most 1 apart, that are never removed. Let each belong to $W$ or to a denied transaction, and let $y_1=y_2$ if either belongs to a denied one. Then they share no value.

*Proof.* Suppose that they share one. By L1 they are in different transactions. Let $en_2$ be included second, in block $`t<\mathrm{cl}(y_2)`$. Then $y_2\ge\mathrm{ep}(t)-1$, so $y_1\ge\mathrm{ep}(t)-2$. The entry $en_1$ is uncleared at $t$: by Lemma 9 if it is in $W$, and because $`t<\mathrm{fin}(y_1)`$ otherwise.

So $en_1$ is in the window, and only L8 admits $en_2$, with the transaction of $en_1$ as a rival. The transaction of $en_2$ is effective at the end, so that rival was voided and $en_1$ was removed, a contradiction. ∎

### Tracing each spend to its origin

An *origin* is an output from which a spend can get its value. An origin of the *first kind* is a commitment output by a transaction of $W$, and is worth its value. An origin of the *second kind* is any output of a transaction of $\mathrm{Jk}$, and is worth its cap. We name origins by their capped leaves, which are distinct because their positions are.

We count origins rather than notes because one note can be spent twice. Suppose that its owner spends it, and much later includes junk that outputs a false checkpoint for it. If that output's cap is large enough, the owner can spend the note again. But the false checkpoint is a new origin, and its cap pays for the second spend.

This is where R2's condition $\mathrm{st}\le y_0(\varsigma)$ matters. Without it, one junk checkpoint with a start far in the future could be spent again each time the window moved on.

**Lemma 11 (origins).** There is an injective map from the spend slots of $W$ to origins. A slot's value equals the worth of its origin if that is of the first kind, and is at most that worth otherwise. If the origin has a note opening among the evaluations considered, then the slot has that opening's key.

*Proof.* *The map.* Order the slots by inclusion. We give each real slot of $W$ either an origin or an earlier slot, its *predecessor*, whose origin it inherits. If its source is *previous*, the predecessor is the slot before. Otherwise, by Lemma 8, $\varsigma$ is the leaf of an output of a transaction $T_0$ that was effective by $t_a$, and so is earlier and still effective. There are three cases.

- If $T_0\in\mathrm{Jk}$, it was never exact, so it has no exact leaf and the capped branch holds. The origin is $\varsigma$, with $v$ at most its cap and $\mathrm{st}\le y_0(\varsigma)$.
- If $T_0\in W$ and the source is a note, then R5 and domain separation make the output a commitment with the same opening. The origin is $\varsigma$, with equal value and $\mathrm{st}=y_0(\varsigma)$.
- If $T_0\in W$ and the source is a checkpoint leaf, then its string was emitted by a checkpoint slot of $T_0$ with the same key and $\mathrm{st}'=\mathrm{st}$. That slot is the predecessor.

A slot has its predecessor's key, and equal keys give equal $\lambda$ and $v$, so the claim about values passes along. The string of an origin that is used is a commitment or a checkpoint string, never both, and either fixes one key. So all slots with one origin $\rho$ have one key $mk$, which gives the last claim.

*Filing.* A slot's anchor is no lower than its predecessor's, and the first slot's anchor is at or above the height of $\rho$. So by L1, a spend with origin $\rho$ is filed at an epoch at least $y_0(\rho)$.

*Absence.* Take a real slot with origin $\rho$. We claim that no spend of $W$ with key $mk$ is filed in $[y_0(\rho),\mathrm{rc})$, nor, for a checkpoint slot, in $[y_0(\rho),\mathrm{st}')$. Use induction on the order of slots, and suppose that such a spend is filed at $x$.

- If $`x<\mathrm{st}`$, then $\mathrm{st}>y_0(\rho)$. So the slot has a predecessor, which emitted $\mathrm{st}$, and the induction hypothesis applies.
- If $`\mathrm{st}\le x<\mathrm{rc}`$, the slot has a lookup at $x$. But the spend's entry was included before $\mathrm{cl}(x)$ and never removed, so it is recorded, against Lemma 8.
- If $`\mathrm{rc}\le x<\mathrm{st}'`$, the slot makes a jump, and $`x=y^{*}`$. The entry $`en^{*}`$ stood after $`\mathrm{fin}(y^{*})`$, so by Lemma 7(d) it is never removed. It belongs to a denied transaction, which is outside $W$ by Lemma 9, and it has the same first value as the spend's entry. Lemma 10 forbids this.

*Injectivity.* Let two spends with origin $\rho$ be filed at $y_1$ and $y_2$. Filing and absence give $`y_1\ge\mathrm{rc}_2\ge y_2-1`$, and likewise $y_2\ge y_1-1$. Then $\mathrm{Pub}(mk,y_1)$ and $\mathrm{Pub}(mk,y_2)$ share a value, against Lemma 10. ∎

### Adding up

*Proof of Theorem 1.* The bound on $\mathrm{Tr}+\mathrm{Bal}$ is Lemma 7(a). The three excluded events give the three terms. For the collision and the trapdoor, the reduction runs the extractor, which simulates $G$ as in Lemma 4(i), and then searches the classical data that result. Assume now that none of the events occurs. Exact triples have no junk, so Lemma 9 rules out case (c) of SOLV.

*Each lock covers its junk.* Let $`J_{\mathsf{e}}=\mathrm{cap}(P_{\mathsf{e}}\cap\mathrm{Jk})`$. We claim that $`J_{\mathsf{e}}\le\mathrm{Lock}_{\mathsf{e}}`$. This is clear for a full bond. For any other, the last triple was checked, and two disjoint sets of items are junk for it:

- The items counted in $`U_{\mathsf{e}}`$ are distinct members of $`P_{\mathsf{e}}^c\setminus P_{\mathsf{e}}`$. They are in audit mode and seized, hence denied, and so are junk by Lemma 9.
- The items of $`P_{\mathsf{e}}\cap\mathrm{Jk}`$ are junk by the choice of $W$ if they are open, and by Lemma 9 if they are dead.

So $`J_{\mathsf{e}}+U_{\mathsf{e}}\le R_{\mathsf{e}}`$, and with $`J_{\mathsf{e}}\le\mathrm{cap}(P_{\mathsf{e}})`$ the claim follows. Since locks never grow, a dead $`T\in P_{\mathsf{e}}`$ would give $`J_{\mathsf{e}}\ge\mathrm{cap}(T)>\mathrm{Lock}_{\mathsf{e}}`$. This rules out case (b). All current items are therefore open, and $`J_{\mathsf{e}}=0`$ for $\mathsf{e}\in\mathcal{H}$.

*The pool covers the rest.* Let $N_1$ and $N_2$ be the total worth of the origins of each kind to which no spend maps, and let $N=N_1+N_2$. Sum the balance equation of R5 over $W$. The spends on origins of the first kind cancel against their commitments, leaving $N_1$. Those on origins of the second kind total at most $`\sum_{\mathrm{Jk}}\sum c-N_2`$. So $`-\sum_W\varphi\ge N-\sum_{\mathrm{Jk}}\sum c`$.

Members of $W$ are exact or in audit mode, so the pool has paid $\varphi$ for each. It has paid $\delta_0$ for each member of $\mathrm{Jk}$, where $\sum c+\delta_0\le\mathrm{cap}-\beta$, and it has received $\mathrm{cap}-\beta$ for each seized one. By Lemma 7(c), the other members of $\mathrm{Jk}$ are in bonds. Hence

```math
\mathrm{Pool}\ge N-\sum_{\mathrm{Jk}}(\mathrm{cap}-\beta)+\sum_{\text{seized}}(\mathrm{cap}-\beta)\ge N-\sum_{\mathsf{e}}J_{\mathsf{e}},
```

and adding the locks gives

```math
\mathrm{Bal}\ge N+\sum_{\mathsf{e}}(\mathrm{Lock}_{\mathsf{e}}-J_{\mathsf{e}}),
```

with every term at least 0.

*Claimable notes are counted in $N$.* A claimable opening names an output of an effective transaction. As in Lemma 11, that output is an origin worth at least $v$. If a spend of $W$ mapped to it, that spend would show $\mathrm{Pub}(mk,y)$ in an open or exact transaction, and the opening would not be claimable. So the listed openings name distinct origins that are counted in $N$, which rules out case (a). ∎

The inequality is about the final height, and uses no superseded audit. So it does not matter whether the attacker underwrites its own junk, chooses the populations or reorganizes the chain. It may even mint its collateral from junk: the coins leave the pool as $\varphi$ and return as a lock, and $\mathrm{Bal}$ is unchanged. Junk hidden in several audits keeps all their locks standing, until a single audit passes on their union.

The proof also shows what the dead status is for. A joining node could be shown a false bound whose evidence it skips, and a seizure that comes up short under that bound. The dead transaction keeps its bond from ever being full, so the node checks that bond's evidence after all.

### Tags and the pool's balance

Solvency is silent on which owner's notes get spent. The tags close part of that gap.

**Corollary 2 (what tags and shares bind).** Exclude the three events, counting also the evaluations of $h$ named here. Fix a note opening with key $mk$, leaf $\lambda$ and $`ak=h_{ak}(sk,tk)`$. Let slot $`j^{*}`$ of an effective audit-mode $`T^{*}`$ show a value $\mathrm{nf}(mk,y)$, with digest $`sd^{*}`$ and tag $`tg^{*}`$.

- (a) If $`tg^{*}\ne\mathrm{tg}(tk,sd^{*},j^{*},\lambda)`$, then this opening meets R6.
- (b) If $`sd^{*}`$ is the digest of given effects, then $`T^{*}`$ has those effects and was included by their expiry. Each of its commitments with $`0<v\le c`$ has its capped or its exact leaf in the commitment tree, and Theorem 1 covers it.
- (c) The witness of any denial that names this value holds $(sk,tk)$.

*Proof.* Part (a) is R6. For (b), consensus computed $`sd^{*}`$ from the effects of $`T^{*}`$, so they are the given ones. L1 checks the expiry, and L2, L3 or L8 appended a leaf. For (c), the denying transaction is exact and meets R6. The equal values give $mk^{\circ}=mk$, and then equal $\lambda$, $cm$, $pk$, $ak$ and $(sk,tk)$. ∎

So the owner can deny an entry with a wrong tag. An altered copy of an approved body that keeps its digest $sd$ still pays the approved outputs, provided that no output's value exceeds its cap. Spend authority would also need that a right tag on an unapproved $(sd,j,\lambda)$ is hard to find, and that $(sk,tk)$ stay hidden. Both are open.

Part (c) protects the victim's share. A forger may pair the victim's nullifier with one of its own in a single entry, and deny that entry itself. If the denial is on time, it removes the victim's value too. If it is late, the victim's share stays in escrow.

**Corollary 3 (balance check).** On a $V$-valid chain, $\mathrm{Bal}\ge 0$ after every block, except with the probability of Theorem 1, with the verifier's queries $v$ and the parts $n_x$ counted for $V$.

*Proof.* Run GAP on all triples that $V$ checks, and exclude the three events once. For each prefix of the chain, the triples that $V_J$ would check are among these. So the proof of the stronger inequality of Theorem 1 applies to it. ∎

Zcash's turnstiles require each shielded pool's balance to stay at least 0. Here we can require $\mathrm{Bal}\ge 0$ at no loss, which limits outflows to the pool and all the locks together, honest ones included. We cannot require $\mathrm{Pool}\ge 0$. The trouble arises only because this ledger admits unverified transactions, whereas Zcash verifies each proof.

To see it, let an attacker on our ledger lock $c$ coins, include junk with $\varphi=c-\beta$, take that outflow and repeat with it. In all, $\mathrm{Pool}$ falls by about $c^2/(2\beta)$, or without bound if $\beta=0$, as for a body with no slot. The locks grow to match, but nothing seizes junk that is never denied. So a check on $\mathrm{Pool}$ would stop honest outflows once it reached 0.

For the same reason, the supply bounds neither $\mathrm{Pool}$ nor the total of the locks. Signed 128-bit integers hold both if each cap is limited to $2^{51}$ base units, which is above the supply, and the chain has fewer than $2^{75}$ transactions.

### Remarks on the rules

**Remark 1 (first debit).** In deadline mode the transparent inputs and outputs wait, but the coinbase may claim the fee at inclusion. This is why L3 debits the fee from the pool at once. Otherwise bodies with no proof could mint without bound in a single block, unseen by $\mathrm{Bal}$.

**Remark 2 (assets).** We sketch an extension to several assets, with all locks in asset 0. Let $cm$ also name an asset, and let R5 hold per asset. Let the capped branch require asset 0, and let open transactions have outflow 0 in the other assets. A key fixes the asset, and origins of the second kind are charged in asset 0 only. So the proof stands for asset 0, and each other asset's pool equals the worth of its unspent origins of the first kind.

If someone alters the entries of an approved body, it keeps its right tags but never becomes exact, and so leaves only capped leaves. Even with a single asset, a device must therefore refuse audit mode unless every output has $c\ge v$. With several, it must also require every slot and output to have asset 0.

**Remark 3 (underwriters).** By case (c) of SOLV, an item is never denied if its underwriter holds its raw proof. For a bond to hold only items that its owner chose, the deposit must sign the digests $d$ and a range of heights. That adds a term for forged signatures, which is not in Theorem 1. In deadline mode the underwriter must also get exact evidence on chain within $w$ blocks, which is a liveness assumption.

After a thinning, an auditor can check only the kept items, so junk may remain among the rest. To protect the auditor, split the lock. Whoever supplied the population $P^{(r)}$ puts up the portions $`k_{\theta}\theta_r/b`$ and $\alpha\hat{c}(Z\cap P^{(r)})/b$, and the auditor puts up $\alpha R'/b$. Charge seizures in $P^{(r)}$ in this order. If the auditor has checked the kept items as in Corollary 1, then by that corollary and Lemma 9 the first two portions cover all seizures in $P^{(r)}$. Without the second, denials could reach an honest auditor.

**Remark 4 (old notes).** R3 costs one path for each epoch of a note's age. The proof of Section H has 14 lookups in each slot. With epochs of 4,096 blocks these cover 50 days, so a year-old note needs eight slots, or three checkpoint transactions before its spend. Those transactions give both slots to the one note and spend nothing, so any fee comes from transparent inputs. While one of them is unverified, its checkpoint is usable only under a cap of at least the note's value (R2), which is published and locked like any other.

With epochs of $2^{15}$ blocks the 14 lookups cover 398 days, and the window grows from 12 to 94 GB. [Routed nullifiers](../sets/routed-nullifiers.md) need up to seven paths for a year-old note. Lemma 11 uses only Lemmas 7(d), 8, 9 and 10, and we leave open whether it carries over to that scheme, with its lookup tables built by consensus on untruncated keys.

**Remark 5 (items keep their parameter set).** An item may stay open forever. The roots $D_j$ are chosen afresh at each takeover, and auditors hold no witness from which to make a new proof. So an open item rests on the parameter set of its inclusion for as long as evidence for it is accepted. We could retire a set by making L4 and L5 refuse its audit-mode items. That only removes chains, so it keeps solvency, but the locks on those items would never end, and they can be as large as the peak in Section H.

**Remark 6 (wallet state).** A checkpoint's salt $slt$, the randomness $r$ in each $rk_j$, the seed $\rho$ of a dummy key and the provers' randomness must all be fresh. A counter would repeat a checkpoint string in a restored or cloned wallet, and link two transactions. A wallet that loses a checkpoint has to repeat its lookups, and one that loses a jump has to make another denial, which earns no share. We do not model the delivery of notes. Its data would have to join the effects, or a copy with right tags could drop it.

## F. Lower bounds

Could a cleverer schedule of audits, or a cleverer audit, get by with a much smaller lock? Theorem 2 answers for schedules of independent draws, and Theorem 3 for a single audit under a wide class of rules. In both, the attacker hides as much junk as passes with probability about $e^{-k'}$, and tries until it does pass.

### Why there are two logarithms

Picture the triangle of all pairs $(i,t)$ with $i\le t\le X$. At time $t$, something must limit the junk in block $i$. Either the block is still fully locked, or an audit between $i$ and $t$ has sampled it, and that audit's lock still stands.

An audit that samples $B$ blocks, and whose lock stands for $A$ blocks, thus covers an $A\times B$ rectangle in the triangle. At $1/\tau$ draws for each sampled block, it costs $B/\tau$ draws, and holds a lock of $k\tau$ for $A$ blocks. The product of these two costs is $kAB$, whatever $\tau$ is.

Now give the pair $(i,t)$ the weight $1/(t-i+1)$. The whole triangle weighs about $X\ln X$, while a rectangle inside it weighs at most $2\ln 2\sqrt{AB}$. So if rectangles cover the triangle, their numbers $\sqrt{AB}$ sum to at least about $X\ln X/(2\ln 2)$. By the Cauchy–Schwarz inequality, the draws per block times the average lock is then at least about $k\ln^2X/(2\ln 2)^2$.

Full locks can cover a strip of width $\bar{L}$ along the diagonal, which turns $\ln X$ into $\ln(X/\bar{L})$. The proof extends this picture to audits that sample unevenly and share the work on a block, and gets its cover from linear-programming duality.

### Product schedules

Blocks $1,\ldots,X$ each hold $n$ items of cap $1/n$, so that one block has *volume* 1. A junk item is a body with no proof, whose output the attacker can open at value $1/n$. A *product schedule* is a fixed list of *stages* $j=1,\ldots,M$, which stand for audits, with times $t_j\le X$ and numbers $L_t\ge 0$.

- A *run* of stage $j$ takes a fresh nonce, and makes draws that are independent of each other and of the past. Each draw picks a block $i\le t_j$, or none, from a distribution fixed in advance, and then a uniform item of that block.
- A run *passes* if none of its draws hits junk, and may pass otherwise. Validity inspects proofs of open items only through the draws.
- When all stages with $t_j\le t$ have passed, the total lock after block $t$ is $L_t$.

Let $p_j(i)$ be the expected number of draws of stage $j$ on block $i$, counting all draws revealed by time $X$. The schedule is *uniform* if each $p_j$ takes only one nonzero value. Its draws per block and its average lock are

```math
\bar{s}=\frac{1}{X}\sum_{j,i}p_j(i),\qquad\bar{L}=\frac{1}{X}\sum_tL_t.
```

An attacker *succeeds at $t$* if it places junk of volume above $L_t$ in blocks $1,\ldots,t$, and passes all stages with $t_j\le t$. The schedule is *solvent against $N_r$ runs* if, for every $t$, an attacker who makes $N_r$ runs succeeds at $t$ with probability at most $1/2$. On our ledger, such an attacker takes every role, and its success wins case (a) of SOLV.

Sampled evidence over whole blocks of equal caps gives a uniform schedule, up to the bias of $2^{-80}$. Thinning is outside the class, as are schedules that depend on earlier challenges, and challenges that cannot be rerun.

In the theorem, $\eta$ is the largest fraction of a block that the attacker fills with junk. The numbers $\gamma$, $\delta_n$ and $\rho$ pay for rounding that junk to whole items.

**Theorem 2 (draws times lock).** Let a product schedule with $\bar{s}>0$ be solvent against $4Me^{k'}$ runs, where $k'>0$. Take $`0<\eta<1`$ with $\eta n$ an integer, take $`0<\gamma<1`$, and put

```math
k''=\frac{(1-\eta)k'}{1+\gamma},\qquad\omega=\frac{\gamma^2k''}{3\ln(8M)},\qquad\delta_n=\frac{2\ln 8}{\gamma^2n},\qquad\bar{V}=\frac{\bar{L}+\delta_n}{1-\gamma}.
```

Call block $i$ *heavy* if $p_j(i)>\omega n$ for some $j$, and *light* otherwise. The fraction $\rho$ of heavy blocks is at most $\bar{s}/(\omega n)$. Let $K=2\ln 2$ for uniform schedules and $K=2\ln 2\cosh 1$ in general. With $`H_X=\sum_{i\le X}1/i`$, let $\Lambda(Y)=\max(0,\ln X-1-\ln(1+Y)-\rho H_X)$. Then:

- (a) $`\bar{V}\ge\min_{Y\ge 0}\left(\eta Y+k''\Lambda(Y)^2/(K^2\bar{s})\right)`$.
- (b) $\bar{V}\bar{s}\ge k''\Lambda(\bar{V}/\eta)^2/K^2$.
- (c) If a node that joins at time $t$ checks only stages of at most $S_t$ expected draws each, and solvency holds for its predicate, then $L_t+\delta_n\ge(1-\gamma)(t-\rho X)\min(\eta,k''/S_t)$.
- (d) Conversely, let $d_0$ be a power of 2, $X=2^rd_0$ and $k\tau\le X/2$, with $d_0/(f\tau)$ an integer and $`s_{max}\ge X/(f\tau)`$. Our ledger has a uniform schedule with $\bar{s}=(r/2+1)/(f\tau)$ and $\bar{L}\le d_0/2+k\tau r/2$, which stores at most $t/(f\tau)$ draws at time $t$.

The bound is easiest to read for *small items*, that is, for one schedule, with fixed $p_j$, $M$ and $L_t$, that is solvent at all large $n$. Take $\eta$ rational, let $n\to\infty$ through multiples of its denominator, and then let $\gamma\to 0$. Part (a) then holds with $\bar{V}=\bar{L}$, $k''=(1-\eta)k'$ and $\rho=0$. Whenever the logarithm is positive, part (b) reads

```math
\bar{L}\bar{s}\ge\frac{(1-\eta)k'}{K^2}\ln^2\frac{\eta X}{e(\bar{L}+\eta)},
```

where $1/K^2$ is 0.5203 for uniform schedules and 0.2185 in general. In the same limit, part (c) says that if a joining node checks only audits of bounded size, the lock grows linearly with time.

### Proof of Theorem 2

The attacker's choice is a linear program. It puts a fraction $z_i$ of junk in block $i$, and needs each stage to expect at most about $k'$ hits. It can rerun the stages one at a time, so their costs add rather than multiply.

**Lemma 12 (grinding).** Fix $t$ and a set of stages with $t_j\le t$, and in the definition of success at $t$, ask the attacker to pass only the stages of this set. Let $0\le z_i\le\eta$ for $i\le t$, with $z_i=0$ on heavy blocks and $\sum_ip_j(i)z_i\le k''$ for each of these stages. Solvency against $4Me^{k'}$ runs gives $L_t\ge(1-\gamma)\sum z_i-\delta_n$.

*Proof.* Put $V_0=\sum z_i$, and assume that $V_0>\delta_n$, since otherwise there is nothing to prove. Round each $nz_i$ up or down to an integer $nZ_i$, independently and with mean $nz_i$, and put that many junk items in block $i$. Then $Z_i\le\eta$, and $nZ_i$ is a sum of constants 1 and one Bernoulli variable.

We use two Chernoff bounds. The sum $\sum_ip_j(i)Z_i/\omega$ splits into independent terms of size at most $p_j(i)/(\omega n)\le 1$, and has mean at most $k''/\omega$. So it reaches $(1+\gamma)k''/\omega$ with probability at most $e^{-\gamma^2k''/(3\omega)}=1/(8M)$. The sum $n\sum Z_i$ falls to $(1-\gamma)nV_0$ with probability at most $e^{-\gamma^2nV_0/2}\le 1/8$. So with probability at least $3/4$, the junk has volume above $(1-\gamma)V_0$, and $\sum_ip_j(i)Z_i\le(1-\eta)k'$ for all the stages.

A draw hits junk with some probability $x\le\eta$, and so misses it with probability $1-x\ge e^{-x/(1-\eta)}$. These $x$ sum to $\sum_ip_j(i)Z_i$, so a run passes with probability at least $e^{-k'}$. Rerun each stage, in order, until it passes. This takes at most $Me^{k'}$ runs on average, so $4Me^{k'}$ suffice with probability at least $3/4$. As $9/16>1/2$, solvency forbids $L_t\le(1-\gamma)V_0$. ∎

The next lemma bounds the weight of a rectangle, and of its fractional versions.

**Lemma 13 (kernel).** Let $w_a,p_b\ge 0$, for $a,b=0,1,\ldots$, have finite supports and sums $|w|$ and $|p|$. Then

```math
\sum_{a,b}\frac{\min(1,w_ap_b)}{a+b+1}\le K\sqrt{|w||p|},
```

with $K=2\ln 2$ if $p$ takes only one nonzero value, and $K=2\ln 2\cosh 1$ always.

*Proof.* *Sets.* For sets of sizes $A$ and $B$, the sum of $1/(a+b+1)$ over their product is largest when both are initial segments. By Jensen's inequality, $1/(a+b+1)$ is at most the integral of $1/(x+y)$ over $[a,a+1]\times[b,b+1]$. The integral over $[0,A]\times[0,B]$ is $(A+B)\mathcal{E}(q)$, where $q=A/(A+B)$ and $\mathcal{E}(q)=-q\ln q-(1-q)\ln(1-q)$. The standard entropy inequality $\mathcal{E}(q)\le 2\ln 2\sqrt{q(1-q)}$, found in the work of [Kearns and Mansour](https://doi.org/10.1145/237814.237994) and of Topsøe, bounds the sum by $2\ln 2\sqrt{AB}$.

*One value.* Let $p$ equal $\pi_0$ on a set of size $B$. Write $`u_a=\min(1,w_a\pi_0)=\int_0^1[u_a>x]\,dx`$, where brackets denote an indicator, and let $A(x)$ count the $a$ with $u_a>x$. By the bound for sets, the sum is at most

```math
2\ln 2\sqrt{B}\int_0^1\sqrt{A(x)}\,dx\le 2\ln 2\sqrt{B\sum u_a}\le 2\ln 2\sqrt{B\pi_0|w|}.
```

*The general case.* We bound $\min(1,wp)$ by a mixture of indicators of rectangles. Let $m_0=(1-e^{-2})/2$, and let $\psi(u)=1-m_0u$ for $u\le 2$ and $\psi(u)=e^{-u}$ for $u\ge 2$. Then $\psi(u)\ge\min(1,e^{-u})$, since on $[0,2]$ it is the chord of a convex function. Let $\nu$ be the measure with mass $m_0-e^{-2}>0$ at 2 and density $e^{-L}$ on $L>2$. Direct integration gives

```math
\psi(u)=\int\max(0,L-u)\,\nu(dL),\qquad\int e^{L/2}\nu(dL)=(m_0-e^{-2})e+2e^{-1}=\cosh 1.
```

For $u=-\ln(wp)$, we have $`\max(0,L-u)=\int_0^{\infty}[w>x][p>e^{-L}/x]\,dx/x`$. Let $A(x)$ and $B(x)$ count the entries of $w$ and $p$ above $x$, so that their integrals are $|w|$ and $|p|$. For fixed $L$, the bound for sets, the Cauchy–Schwarz inequality and the substitution $x'=e^{-L}/x$ bound the weighted sum by

```math
2\ln 2\int_0^{\infty}\sqrt{A(x)}\,\frac{\sqrt{B(e^{-L}/x)}}{x}\,dx\le 2\ln 2\sqrt{|w|\,e^L|p|}.
```

Now integrate over $\nu$. ∎

*Proof of Theorem 2.* Each heavy block takes more than $\omega n$ of the $X\bar{s}$ expected draws, which bounds $\rho$.

(a) Let $V_t$ be the maximum of $\sum z_i$ in Lemma 12, taken with all the stages that have $t_j\le t$. Then $\frac{1}{X}\sum V_t\le\bar{V}$. By linear-programming duality, there are $`w_{tj}\ge 0`$ and $`y_{ti}\ge 0`$ with

```math
V_t=k''\sum_jw_{tj}+\eta\sum_iy_{ti},\qquad\sum_jw_{tj}p_j(i)+y_{ti}\ge 1\ \text{ for light }i\le t.
```

In our picture, $`k''w_{tj}`$ plays the part of the lock of stage $j$ at time $t$, and $`y_{ti}`$ that of a full lock on block $i$. Optimality gives $`y_{ti}\le 1`$, and the constraint gives $`\sum_j\min(1,w_{tj}p_j(i))\ge 1-y_{ti}`$. Weight this inequality by $1/(t-i+1)$, and sum it over $t\le X$ and light $i\le t$. Let $\bar{W}$ and $\bar{Y}$ be the averages over $t$ of $`\sum_jw_{tj}`$ and of $`Y_t=\sum_iy_{ti}`$.

On the left, fix $j$ and put $a=t-t_j\ge 0$ and $b=t_j-i\ge 0$, so that $t-i+1=a+b+1$. Lemma 13, and then Cauchy–Schwarz over $j$, bound the left side by $KX\sqrt{\bar{W}\bar{s}}$.

On the right, the whole triangle weighs $\sum_tH_t=(X+1)H_X-X\ge X(\ln X+\gamma_E-1)$, where $\gamma_E$ is Euler's constant. Heavy blocks remove at most $\rho XH_X$. Since $`y_{ti}\le 1`$, the sum $`\sum_iy_{ti}/(t-i+1)`$ is at most the linear interpolation of $m\mapsto H_m$ at $Y_t$. This is at most $\gamma_E+\ln(1+Y_t)$, because $H_m-\ln(m+1)$ increases to $\gamma_E$ and the logarithm is concave.

Jensen's inequality now gives $K\sqrt{\bar{W}\bar{s}}\ge\Lambda(\bar{Y})$. Together with $\bar{V}\ge k''\bar{W}+\eta\bar{Y}$, this is (a).

(b) Use $\bar{W}\le\bar{V}/k''$ and $\bar{Y}\le\bar{V}/\eta$ in the same inequality, and that $\Lambda$ does not increase.

(c) In Lemma 12, take $z_i=\min(\eta,k''/S_t)$ on the light blocks.

(d) This is the binary counter. Cut time into *segments* of $d_0$ blocks. At $t=md_0$, let $2^o$ be the largest power of 2 that divides $m$. Audit the last $2^o$ segments with $2^od_0/(f\tau)$ draws, and take them over at once with $R=k\tau$. Among $m\le 2^r$, the length $2^o$ occurs $2^{r-o-1}$ times for $`o<r`$ and once for $o=r$. So the lengths sum to $2^r(r/2+1)$, which gives $\bar{s}$.

After segment $m$, the nonempty audited bonds match the ones in the binary expansion of $m$ and tile the past, which gives the number of stored draws. So $L_t\le k\tau\cdot\mathrm{ones}(\lfloor t/d_0\rfloor)+(t\bmod d_0)$, whose average is $k\tau(r/2+1/X)+(d_0-1)/2$. ∎

The constant for uniform schedules of small items is tight when $\ln k=o(\ln X)$ and $\ln X=o(k)$. In that range no such schedule with $\ln M=o(k)$ and $\ln\bar{L}=o(\ln X)$ that is solvent against $e^k/2$ runs has a smaller product than the binary counter, up to a factor $1+o(1)$. Take $f=1$ in (d), and let $d_0=\tau\le r$ be a power of 2. Then $r=(1-o(1))\log_2X$, $k\tau\le X/2$ for large $X$, and

```math
\bar{L}\bar{s}\le\frac{(r/2+1)(1+kr)}{2}=(1+o(1))\frac{k\ln^2X}{(2\ln 2)^2}.
```

By the proof of Lemma 5, with $g=0$ and unbiased draws, this schedule is solvent against $e^k/2$ runs, so $k'=k-\ln(8M)=(1-o(1))k$. It has $\bar{L}\le kr^2$, so it lies in the class. For any schedule of the class that is solvent against as many runs, the logarithm in (b) is $(1-o(1))\ln X$ for each fixed $\eta$. So its product is at least $1-\eta-o(1)$ times the right side above, for every $\eta$. A lock as large as a power of $X$ shrinks the logarithm, and longer segments in (d) shrink the product with it.

### One stage under other rules

For a single stage we need not assume independent draws. Suppose that the verifier looks at $s$ of $n$ proofs, and that the rule cannot tell a forged item from an honest one without looking. The attacker forges each item with probability about $k'/s$, and otherwise follows the protocol. With probability about $e^{-k'}$ the verifier looks at no forgery, and a fraction $k'/s$ of junk has passed. To make this precise, we use the method of [Hall-Andersen and Nielsen](https://eprint.iacr.org/2022/542).

Consider $n$ items, each creating value $C/n$. An *unlocking procedure* $\Pi^G$, executed by every party other than the verifier, takes the items with their proofs, and no other secret of the wallets. It outputs a chain containing all $n$ items. The verifier $\mathcal{V}^G$, which queries $G$ classically, accepts the chain with total lock $L$, a fixed quantity. Attached to item $i$ is a set $Y_i$ of inputs to $G$, for instance the inputs from which its proof's challenges are derived. An item $i$ is *touched* when $\mathcal{V}$ queries some point of $Y_i$, and the touched items make up the set $\mathrm{Tch}$.

A *forger* produces a junk body, a proof, a set $Y_i$ and replacement values of $G$ on that set, in the way a zero-knowledge simulator would. The experiment $`\mathrm{Ex}_{\zeta}`$ places each index in a set $F$ independently with probability $\zeta$. The forger supplies the items indexed by $F$, and honest wallets supply the rest. These all run independently, with common inputs and with oracle $G$. Next, $\Pi$ and $\mathcal{V}$ are run with oracle $G'$, obtained from $G$ by modifying it on $Y_i$ for each $i\in F$. Where two of these sets overlap, the lower index takes precedence. Define $`\mathrm{Miss}_m`$ as the event that $\mathcal{V}$ accepts, $\mathrm{Tch}$ misses $F$ and $|F|\ge m$. The *product experiment* runs $`\mathrm{Ex}_0`$ and, independently of it, draws $F$ with the same $\zeta$. We impose two hypotheses, for some $`0<\eta<1`$.

- **(Live)** In $`\mathrm{Ex}_0`$, the verifier accepts with probability $p_0>0$, and $\mathrm{E}[|\mathrm{Tch}|\mid\text{accept}]\le s$.
- **(Blind)** For $\zeta\le\eta$ and all $m$, the probability of $`\mathrm{Miss}_m`$ in $`\mathrm{Ex}_{\zeta}`$ is at least its probability in the product experiment, less $\delta$.

Hypothesis (Blind) can be derived from a game on a single item. In the *one-item game* for index $j$, a distinguisher gets the common inputs and the secrets of the other wallets, and begins by querying $G$. It is then handed either an honest item with its set $Y_j$ and further access to $G$, or a forged item and access to $G$ modified on $Y_j$. Let $\delta_1$ be an upper bound on its advantage, for distinguishers running for as long as one run of $`\mathrm{Ex}_{\zeta}`$. The bound $\delta_1$ is small when bodies are hiding and the proof admits a simulator that programs $G$ only on $Y_j$: substitute a simulated proof for the honest one, and then junk for the honest body.

**Lemma 14 (oracle-only rules are blind).** If $\Pi$ and $\mathcal{V}$ use $G$ only as an oracle, then (Blind) holds with $\delta=\eta n\delta_1$.

*Proof.* Let $`\mathrm{Hy}_j`$ be the experiment that draws $F$ and forges only the items of $F$ with index at most $j$. Then $`\mathrm{Hy}_0`$ is the product experiment and $`\mathrm{Hy}_n`$ is $`\mathrm{Ex}_{\zeta}`$, and $`\mathrm{Hy}_{j-1}`$ equals $`\mathrm{Hy}_j`$ unless $j\in F$. A distinguisher draws $F$ given $j\in F$, and makes all items but the $j$-th under $G$. It then receives item $j$ and an oracle, changes that oracle on $Y_i$ for the $`i<j`$ in $F$, runs $\Pi$ and $\mathcal{V}$, and reports whether $`\mathrm{Miss}_m`$ holds. Since lower indices prevail, this is $`\mathrm{Hy}_{j-1}`$ or $`\mathrm{Hy}_j`$ given $j\in F$. So each step costs at most $\zeta\delta_1$. ∎

A merged proof that evaluates the hash inside a circuit does not access $G$ solely as an oracle, and this is how recursion evades the bound.

**Theorem 3(a) (one stage).** Assume (Live) and (Blind). Let $k'/\eta\le s\le\eta n/2$ and $k'\eta(1-\eta)^2\ge\ln 2$, and put $k_3=(1-\eta)^3k'$. With one run of all the wallets and $\Pi$, an attacker gets a chain that $\mathcal{V}^G$ accepts, and that holds junk of value at least $k_3C/s$, with probability at least $p_0e^{-k'}/4-\delta$.

Call the rule *$`k'`$-solvent* if this run gets junk above $L$ accepted only with smaller probability. A $k'$-solvent rule thus has $L\ge k_3C/s$. The statement is vacuous unless $`\delta<p_0e^{-k'}/4`$.

*Proof.* Take $\zeta=(1-\eta)k'/s\le\eta$ and $m=\lceil(1-\eta)^2\zeta n\rceil$. Run $`\mathrm{Ex}_{\zeta}`$ up to the verifier, simulating $G'$ from $G$. If $`\mathrm{Miss}_m`$ holds, then $\mathcal{V}^G$ runs as $\mathcal{V}^{G'}$ does, and the junk has value at least $(1-\eta)^2\zeta C=k_3C/s$. At a cost of $\delta$, we may bound $`\mathrm{Miss}_m`$ in the product experiment.

Let $\mathcal{A}$ be the event that the verifier accepts and $|\mathrm{Tch}|\le\eta n$. By Markov's inequality it has probability at least $p_0/2$, and $\mathrm{E}[|\mathrm{Tch}|\mid\mathcal{A}]\le s$. Given $\mathcal{A}$, Jensen's inequality shows that $F$ misses $\mathrm{Tch}$ with probability at least $(1-\zeta)^s\ge e^{-k'}$.

Given also $\mathrm{Tch}$ and that miss, $|F|$ is binomial with mean $\mu\ge\zeta(1-\eta)n\ge 2(1-\eta)^2k'/\eta$. It is below $(1-\eta)\mu$ with probability at most $e^{-\eta^2\mu/2}\le 1/2$, and otherwise it is at least $m$. ∎

Each run remakes all $n$ proofs, so it is expensive. Take $2^{23}$ queries per transaction, as in Section H, and compare probabilities of success per query. With the theorem's factor of 4, $k'$ lies 38 bits below the security level for a stage over one block of Section H, and 60 bits below for a stage over all ten years.

## G. Privacy, eviction and late challenges

Our ledger publishes caps, asks for a tag before it evicts, and lets an auditor rerun its challenge. This section asks what would happen without each.

### Hiding the values

Drawing by cap spends the draws where the value is. If values are hidden, then how often a transaction is read must not give its value away. A small payment then has to be read as often as a large one.

We keep the setting of Theorem 3(a), with $p_0=1$, and allow the caps to be hidden. Let $p(V)=\mathrm{E}|\mathrm{Tch}|/n$ be the rate at which items are touched in $`\mathrm{Ex}_0`$, when all $n$ of them create value $V$.

**Theorem 3(b–d) (hidden values).** Let $n\ge 2k'/\eta^2$ and $k'\eta(1-\eta)^2\ge\ln 2$, and let $`0<L<(1-\eta)^3\eta nV`$. For the population of value $V$, assume (Blind), and $k'$-solvency for every $s$ that Theorem 3(a) admits.

- (b) $p(V)\ge\min(\eta/2,k_3V/L)$.
- (c) Let $i$ be a uniform index, and take another honest population, in which item $i$, or every item, creates $v$ in place of $V$. Suppose that the views ($i$, $Y_i$ and the queries of $\mathcal{V}$) in the two experiments are within $e_0$. Then in the second, item $i$ is touched with probability at least $\min(\eta/2,k_3V/L)-e_0$.
- (d) Suppose that a coalition can rerun the stage without the wallet, and that each rerun touches item $i$ independently with probability $p(V)$, where $V$ is the item's own value. Here $V$ may be any value for whose population (Blind) and $k'$-solvency hold, with no bound on $L$. Let $\hat{p}$ be the fraction of $r$ reruns that touch the item, and let $x>0$. Except with probability $e^{-2rx^2}$, either $\hat{p}+x\ge\eta/2$ or $V\le\max\left((\hat{p}+x)L/k_3,\ L/((1-\eta)^3\eta n)\right)$.

*Proof.* (b) Suppose that $p(V)$ is below both numbers, and put $s=\max(np(V),k'/\eta)\le\eta n/2$. Part (a) gives $L\ge k_3nV/s$, which is the smaller of $k_3V/p(V)$ and $(1-\eta)^3\eta nV$. But both exceed $L$.

(c) Whether $i$ is touched is an event of the view, and has probability $p(V)$ in the first experiment.

(d) Hoeffding's inequality gives $p(V)\le\hat{p}+x$, except with the stated probability. If $V$ exceeds the second term of the maximum, apply (b). ∎

So a stage that meets these hypotheses either reads every transaction at the rate of the largest value that it may hide, or leaks something about values. In (d), the leak is that an item which is rarely read must be small. These are statements about one stage, and not about a whole schedule.

### Why eviction needs a wait or a tag

It would be simplest if an owner could evict junk at once, just by showing that the note is theirs. The difficulty is that a payer owns the notes that they spend, too. If the chain cannot tell a forged body from an approved one, it must let the payer evict both.

Let a host hold the state $hs$, and let a device hold only a seed. A transaction is *unread* if its proof is not on the chain. An *eviction procedure* $\mathrm{Ev}$ maps (chain, $hs$, seed) to a message. From the chain and the message, the validity rule decides whether the transaction is evicted in the block that holds the message. We compare two worlds.

- In world 0, a malicious holder of $hs$ makes a body $`T^{*}`$ on the owner's note, without the device, and includes it unread.
- In world 1, the device approves $T$, an underwriter checks its proof, and $T$ is included unread.

**Proposition 1 (instant eviction).** Suppose that the distributions of (chain, $hs$, seed) in the two worlds are within $\delta$, and that $\mathrm{Ev}$ evicts in world 0 with probability $1-\epsilon$. Then in world 1 the payer evicts their own approved $T$ with probability at least $1-\epsilon-\delta$.

*Proof.* Eviction is an event determined by (chain, $hs$, seed) and the randomness of $\mathrm{Ev}$. ∎

Suppose that such an eviction returns the spent notes while the capped outputs stand. Payers can then pay themselves and keep both. Repeated across an audited bond, this creates up to $\mathrm{cap}(P)$ against a lock of only $R$, although every proof was valid.

So a ledger that protects victims on partly locked items, and lets their outputs stand, must escape a hypothesis of Proposition 1. One way is to make eviction wait, so that the proof can appear in the meantime. L7 and L8 do this, on fully locked items. The other is to give approved bodies a field that the host cannot compute, which is the purpose of the tag. Instant eviction does stay solvent if the item is fully locked, at the expense of whoever locked it. So does an eviction that undoes the whole transaction, taking back the outputs and the outflow, fee included, before any of them is used.

The second way needs an unpredictable field, but not necessarily a proof from the device. We expect that a signature would serve, under a key fixed by the note and checked outside the circuit. So should a verifiable random function, from lattices ([Esgin, Steinfeld, Liu and Ruj](https://eprint.iacr.org/2022/141)) or hashes ([Buser et al.](https://eprint.iacr.org/2021/302)). These cost kilobytes per transaction, against 16 bytes for a tag.

### Late challenges

Now let the challenge arrive only after the auditor has committed, from a source that nobody can rerun, and let a failed audit forfeit its lock. Cheating becomes a bad bet. A little junk gains little, and a lot of junk is almost surely drawn. An attacker may win a few bets, but its running total drifts downward, so a single reserve can cover the highest point that the total is ever likely to reach.

In this model, batches of volume at most $d_0$ are fully locked, and their junk is fixed, before their challenge is drawn. A batch's challenge is independent of everything before it, and gives $s\ge 2$ independent draws, weighted by cap. Proofs are ideal, so a draw on junk cannot be answered. If all draws are answered the lock is freed, and otherwise it goes to the pool for good. Order the batches by their challenges, and let $\Phi_m$ be the volume of junk minus the forfeited locks, over the first $m$.

**Proposition 2 (one reserve).** For every strategy, the probability that $\Phi_m\ge kd_0/(s-1)$ for some $m$ is at most $e^{-k}$.

*Proof.* Scale to $d_0=1$, and put $x=s-1$. Take a batch of volume $V\le 1$, of which a fraction $1-u$ is junk. It adds at most $\Xi$ to the total, where $\Xi=V(1-u)$ if no draw hits junk, which has probability $u^s$, and $\Xi=-Vu$ otherwise. With $x'=xV$,

```math
\mathrm{E}\,e^{x\Xi}=e^{-x'u}\left(1+u^s(e^{x'}-1)\right).
```

This is at most 1 exactly if $u^s(e^{x'}-1)\le e^{x'u}-1$, which is clear for $u=0$ or $V=0$. Otherwise let $\phi(u)=\ln(e^{x'u}-1)-s\ln u$ on $(0,1]$. With $z=x'u$, we have $u\phi'(u)=z/(1-e^{-z})-s\le z+1-s\le 0$, since $(z+1)e^{-z}\le 1$. So $\phi(u)\ge\phi(1)$, which is the inequality that we need.

Hence $e^{x\sum\Xi}$ is a nonnegative supermartingale that starts at 1. Stopped when it first reaches $e^k$, or at step $m$, it has mean at most 1. Markov's inequality gives $e^{-k}$ for every $m$. ∎

So one standing reserve of $kd_0/(s-1)$, which does not grow with the chain's age, replaces the squared logarithm, the repeated audits and the archive of proofs. The price is a source of challenges that nobody can rerun, a deadline for answers, and joining nodes that must check all past draws. Theorem 1 does not cover this rule.

A block's hash is not such a source, since a miner can discard its block. Nor is a beacon enough alone. The chain must also settle on each batch before its challenge, as under an honest majority, since a fork or a backdated batch is a rerun. One sure rerun per batch voids the bound. If a fraction $\zeta$ of a batch is junk, both challenges hit it with probability at most $(s\zeta)^2$. So the batch gains at least $V(\zeta-s^2\zeta^2)$ on average, which is $V/(4s^2)$ at $\zeta=1/(2s^2)$. At the largest budget of Section H, the best batch has $d_0=2$ and $s=20$, and the expected total then passes the reserve of 9.6 blocks in about two weeks.

## H. Parameters

The block time of 75 s and the supply of 21 million coins are taken from Zcash. The chain lasts $X=2^{22}$ blocks, which is ten years, and each block carries $n=7{,}500$ transactions, a rate of 100 per second. Caps are assumed to be 0.2 coins per transaction, excluding the bounty. On these assumptions, one hundred blocks' worth of caps make up 0.71% of the supply, and 14,000 blocks' worth exhaust it. The figures in this section can be found in the outputs of [two scripts](../../code/systems/lock-first-ledger/) and of the prover.

### The size of a draw

The host and device relations of Section D are implemented as [circuits](../../code/systems/lock-first-ledger/wallet/) for [our BLAKE3 wallet proof](../short-proofs/blake3-leaf-proof.md). Each transaction carries two slots and two outputs, with 14 lookups per slot. The commitment tree is a ternary tree of depth 24, enough for ten years at six leaves per transaction. The circuits shorten the statements in two ways. The digest $d$ hashes the fields that R1–R6 read, the anchor height and $sd$, which binds the other effects. The public words of each proof are a hash under $h$ that the verifier computes, of $aux$ for the device and of $d$ and $aux$ for the host. We assume that the circuits enforce the two relations as written, which we test but do not prove. Then a witness of these circuits is a witness in the sense of Section D unless $h$ collides. So Theorem 1 holds for them, once its reduction adds these hashes, for every item of a checked triple, to the evaluations that it compares. The string $\tau_0$ is zero. Tests confirm that honest spends, checkpoints, denials and jumps are accepted, and that an attack on each clause of R2–R6 is rejected at that clause.

| Part | Hash calls | Bytes | Bits per round | Proving, ms | Verifying, ms |
| --- | --: | --: | --: | --: | --: |
| Host | 825 | 62,224 | 128.53 | 219 | 2.7 |
| Device | 16 | 33,872 | 130.75 | 35 | 1.5 |

The bits-per-round figures follow Theorem 1 of the wallet-proof page, hence $\varepsilon_0\le 2^{-128}$. [Timings](../../code/systems/lock-first-ledger/wallet/sizes_times.out) are medians on a single server core. Including the 224-byte $aux$, an item occupies 96,320 bytes. Since a block holds $2^{13}$ indices, a path in a tree $D_j$ has no more than 35 nodes, and a draw needs at most 97,440 bytes.

Both $G$ and $h$ are instantiated with BLAKE3 in the prover, kept apart by disjoint tweaks. So our theorems reach it only if BLAKE3's compression function acts as a random oracle on the tweaks of $G$ while the circuits compute it on the others, as [the wallet proof's page](../short-proofs/blake3-leaf-proof.md) assumes. The calls of $h$ put data in the key as well as the block. So $\mathrm{Adv}^{cr}$ and $\mathrm{Adv}^{td}$ here count [free-start](../../conventions.md#hashes) collisions and preimages of the compression function, which asks more than collision and preimage resistance of BLAKE3. A different 256-bit $G$ would leave the sizes unchanged, though the timings might differ. The prover is meant for a server. By comparison, [a proof of four hash calls](../signing/seed-device-proofs.md) designed for a small device is 27 kB.

### The oracle's term

At P1 ($\varepsilon=2^{-128}$, $\sigma=256$), $\kappa$ reaches $1/2$ at $2^{126.4}$ classical queries or $2^{62.0}$ quantum ones. At P2 ($\varepsilon=2^{-256}$, $\sigma=384$), the figures are $2^{191.2}$ and $2^{125.7}$.

$Q$ includes the queries of honest provers. The two proofs together make 4.6 million, and we set aside $2^{23}$ for each transaction. Over ten years the allowance totals roughly $2^{58}$. If these were treated as quantum queries, they would by themselves push $\kappa$ to $2^{-9}$ for P1, and make it vacuous at 50,000 transactions per second. The mixed bound instead treats them as classical, adopting the approach of [Hamoudi, Liu and Sinha](https://eprint.iacr.org/2024/360). With that accounting it hits $1/2$ at $2^{62.7}$ quantum queries for P1 and $2^{126.2}$ for P2, whichever of the two rates applies.

Theorem 1's reductions are tight only when quantum-addressable memory is available. In circuits without such memory they run in time about $Q_qQ$, whereas the generic collision search by [Chailloux, Naya-Plasencia and Schrottenloher](https://eprint.iacr.org/2017/847) needs around $2^{102}$ for a 256-bit hash. Consequently, for P1, the term $\mathrm{Adv}^{cr}$ becomes uninformative beyond $2^{44}$ quantum queries at 100 transactions per second, or beyond $2^{35}$ at 50,000. For P2 that search needs $2^{153.6}$, and the same count gives $2^{76.8}$ at either rate.

Even with quantum-addressable memory, the hash table of Section D takes 21 million gates to record a query at P2, for just over $2^{121}$ queries and an error below $2^{-10}$. That is over a hundred calls of BLAKE2b, the hash of our P2 proofs, at [our count of its gates](../quantum-proofs/tower-quantum-theorem.md), which is an upper bound. So a reduction that uses this table passes the $2^{128}$ calls of a generic collision search with such memory at $2^{121.3}$ queries or fewer, before $\kappa$ reaches $1/2$.

### Locks

At P1, we set $k=132\ln 2$ and $g=0$. The table compares three budgets for evidence. All locks are in blocks of caps.

| Average budget per block | 8 kB | 60 kB | 1,000 kB |
| --- | --- | --- | --- |
| Draws per block | 0.082 | 0.62 | 10.3 |
| Segment $d_0$; $\tau$ | 16,384; 60.9 | 2,048; 10.6 | 256; 0.78 |
| Average lock by Theorem 2(d) | 30,480 | 6,336 | 627 |
| Simulated with bursts of 4 MB: average; peak | 30,539; 60,963 | 6,370; 12,674 | 668; 1,542 |
| Simulated with no block over budget: average; peak | 41,705; 72,107 | 8,698; 16,537 | 845; 1,898 |
| Lower bound, uniform schedules | 10,183 | 2,105 | 174 |
| Lower bound, all product schedules | 5,451 | 1,084 | 86 |
| Late challenges, before their delay | 1,287 | 172 | 11 |

If challenges can be rerun, the last column is the only plausible one. On an 8 kB budget the binary counter would lock twice the supply, and on 60 kB nearly half of it. On 1,000 kB it locks 4.8% on average and 11% at the peak.

Theorem 2(d) publishes each audit at once, but no block could hold the large ones. In the last column, the final audit over all ten years has 524 GB of evidence. [The simulation](../../code/systems/lock-first-ledger/schedule.py) spreads each audit over blocks, lowering its bound as the draws are answered. It stops one segment into the final audit, so it uses only about 53 kB and 880 to 890 kB of the two larger budgets.

The lower bounds are Theorem 2(a) at the tabled number of draws, with $\eta$ and $\gamma$ optimized. They take $k'=106\ln 2$ and $M\le 2^{22}$, which is $2^{130}$ runs. With bursts, our average is 3.0 to 3.8 times the uniform bound. Some of that gap comes from rounding junk to whole items. For small items the ratios are 2.4 to 2.7, and the two bounds in the last column rise to 276 and 136. The row for late challenges is $(d_0+1)/2+kd_0/(s-1)$, the waiting batch plus the reserve, at its own best $d_0$ and with $s$ rounded down.

The lower bounds count draws rather than bytes, and runs rather than hashing. A run of $s$ draws is one query in Lemma 4(ii), but reads about $s/k'$ chunks before its first hit. Counting those lowers $k'$ by about 16 bits for the largest audit in the table, which has $2^{22.4}$ draws. A proof of work likewise makes runs more expensive: with $g=40$, at $2^{40}$ queries per audit, the lock of Theorem 2(d) falls from 627 blocks to 460.

With $g=0$, P2 needs $k\ge 256\ln 2$, which at the same number of draws raises the 627 blocks to at least 1,096. [The wallet proof](../short-proofs/blake3-leaf-proof.md) grows from 89 to 288 kB in a P2 variant that its theorems do not cover. If draws grow in the same ratio, we estimate 2,900 blocks, or a fifth of the supply.

### Other costs

**On-chain bytes.** Two tags and two one-byte caps add 34 bytes to a transaction, not counting its expiry height. In the last column, evidence brings this to 167 bytes on average, and to 567 during bursts, which fill 22% of the blocks. Superseded audits can be deleted, which leaves 51 bytes stored.

None of this counts the deposits of L3, which must be signed (Remark 3). If one underwriter funds a whole block under one signature, an [ML-DSA-65](../../conventions.md#standard-sets) key and signature of 5.3 kB add less than a byte per transaction. A transaction that underwrites itself carries all 5.3 kB, with an input and change.

The byte counts above describe honest traffic in audit mode. The full proof of an exact transaction or a denial remains on the chain permanently, so if such items are 0.1% of traffic, they account for 96 bytes per transaction. In addition, a junk item, or one whose proof is withheld, uses up an index in the excluded set of every audit that follows, about eight audits on average.

**Blocking a note.** Anyone who holds a nullifier, such as a reader of the mempool or a *sync service* that watches for it on a wallet's behalf, can block the note on our ledger with an entry of 64 bytes. The owner answers with a session on the device and a denial of 96 kB. The share stands in for the denial's fee. A transaction with two slots has four entry values, so a share of 0.004 coins would add 8% to its cap. But a forger collects the share if it mines the denial itself, so the share does not fix what the attack costs a miner.

Deadline mode locks no bounty. There, for the price of their fees, rival entries can delay a full block of payments by $w$ blocks, which is 10.7 hours at $w=512$.

**Nodes.** A node needs around 4 ms to check both proofs of a draw. Its state weighs more, since it cannot be pruned. L4, L5 and a late L9 may refer to the status, bond, cap, entries, tags, digest $sd$ and outputs of any audit-mode transaction in the chain's history. That is 300 bytes a transaction, or about 1 TB a year. Showing bodies again, with a path, whenever they are needed would let a node keep only status bits, a little over 1 GB a year. Drawing depends on the trees $S_j$ as well, and their inner nodes add 100 GB a year. If those nodes held subtree sums, a draw could instead include its own path in $S_j$, making it 1.6 kB larger.

**Auditors.** Because merging draws on old transactions, an auditor must archive their proofs, amounting to 0.3 PB a year. Sharing the work is expensive: $m$ auditors who divide the transactions and the draws evenly among them, on separate schedules, lock $m$ times as much in their audits.

Thinning buys a smaller archive with a larger lock, and the trade worsens as the populations multiply. With $m$ populations at one threshold $\theta$, with $Z$ empty and with $`k_{\theta}=k`$, it multiplies an audit's lock by $`\min_{\alpha}(m\theta/\tau+\alpha)/b`$. This is 1.52, 1.21 and 1.10 at $m\theta/\tau=1/10$, $1/50$ and $1/200$. At the last of these and $\tau=0.78$ blocks, $\theta$ is $5.85/m$ coins, which drops nothing at our caps once $m\ge 30$.

At a fixed budget, both the archive and the locked coins grow in proportion to traffic. At 50,000 transactions per second and the same caps, the 668 blocks would be 24 times the supply.

## I. Open questions and related work

### Open questions

- **Can a whole ledger be proved solvent under late challenges?** In the last column of the table they take the lock from 668 blocks to 11 plus their delay.
- **How small can a draw be?** Theorem 2 counts draws, and we have no lower bound on the bytes that a draw needs. In the other direction, Lemma 1 gives a condition under which a proof in lane form meets (H).
- **Can adaptive schedules or thinning beat the squared logarithm?** Theorem 2 covers neither.
- **Does the constant 0.520 hold for all product schedules?** We conjecture that it does. [A local numerical search](../../code/systems/lock-first-ledger/kernel.py) finds no input to Lemma 13 that needs $K>2\ln 2$.
- **What about the rest of a payment system?** Spend authority, freedom from burning, privacy, incentives and the liveness of underwriters are open. So is a ledger with hidden caps. At present the caps, the mode and any denial are all visible.

Deadline mode needs exact evidence for every transaction, so it saves no bytes unless one proof covers many. Since Theorem 1 holds for any gap cover system, such a proof can be used, and its extraction error then becomes $`\varepsilon_{gap}`$.

### Related work

Sampled evidence at $f=1$ is a compact certificate of [Micali et al.](https://eprint.iacr.org/2020/1568), whose classical knowledge error has the form of our $\kappa$. Theorem A adds witnesses that are proofs under the same oracle, lanes, thinning and quantum queries. [Chaidos, Kiayias, Reyzin and Zinovyev](https://eprint.iacr.org/2023/1655) develop approximate lower bound arguments, which also gain their efficiency from a gap. Their Section 3.4 gives a matching bound on how many elements a verifier must read from a black-box predicate, in the shape of Theorem 3(a). Checking a sample is also the basis of FlyClient, by [Bünz, Kiffer, Luu and Zamani](https://eprint.iacr.org/2019/226), and [Chen, Jin and Wichs](https://eprint.iacr.org/2026/184) study noninteractive arguments whose verifier reads only part of the statement.

Several barriers explain why it is hard to merge proofs with a random oracle alone. [Hall-Andersen and Nielsen](https://eprint.iacr.org/2022/542) prove one for incremental proofs with zero knowledge. [Chiesa and Liu](https://eprint.iacr.org/2019/1430) prove one for probabilistic proofs about computations that query the oracle, and [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) for succinct arguments about them.

Within these notes, [the flat design](flat-design.md) and [the logged design](logged-design.md) also keep the oracle out of every circuit. They leave each proof's digests on chain and check the rest in a block proof, so they need no lock, public cap or archive of proofs. Their validators query the oracle for every payment, which puts them outside Theorem 3(a). The logged design's first stage adds 0.6 kB of digests to a payment, and 0.1 kB of block proof in a block of 910. Its extractor rewinds, so its classical bound of 120 bits on supply needs collisions to cost $2^{240}$, and its quantum bound needs a collapsing hash. Our extractor is straight-line, and Theorem 1 asks of $h$ only collision and preimage resistance.

The picture behind Theorem 2 is a classical one. Covering an $n\times n$ triangular matrix by rectangles takes sides of total length about $n\log_2n$, by work of Krichevskii, Hansel and Tarján, and [Chistikov et al.](https://doi.org/10.4230/lipics.stacs.2017.23) give a fractional form. When heights and widths have equal totals, this gives our constant 0.520. [Henzinger and Upadhyay](https://eprint.iacr.org/2022/225) bound a factorization norm of the same matrix, for differentially private counting. They note that the binary tree mechanism of [Chan, Shi and Song](https://eprint.iacr.org/2010/076) and of Dwork et al. is a factorization of that matrix. That mechanism tiles each prefix by the same intervals as the binary counter of Theorem 2(d).

[Bhatt, Shirazi and Stewart](https://eprint.iacr.org/2025/057) combine late challenges with forfeits, in a bridge that samples validators' signatures. Collateral has been used to make payments final quickly, with their proofs still checked, by [Khalil et al.](https://eprint.iacr.org/2018/642), by [Kostiainen, Gnap and Karame](https://eprint.iacr.org/2022/1520), by [Madhusudan, Sedaghat, Jovanovic and Preneel](https://eprint.iacr.org/2022/872) and by [Madhusudan et al.](https://eprint.iacr.org/2023/583) Ordering transactions first and checking them later appears in the succinct blockchain of [Bonneau, Meckler, Rao and Shapiro](https://eprint.iacr.org/2020/352), in the lazy blockchains studied by [Tas, Tse, Yang and Zindros](https://eprint.iacr.org/2022/384), and in Shielded CSV, by [Nick, Eagen and Linus](https://eprint.iacr.org/2025/068).

### Code

[The code](../../code/systems/lock-first-ledger/) holds the circuits of the two relations, computes the locks and bounds of Section H, and spot-checks Lemma 13 and Proposition 2 numerically. It also runs random and directed attacks on a toy version of rules L1–L10, in deadline mode and audit mode. The toy's proofs are ideal and its audits 16-bit; it omits fees, checkpoints made by witnessed transactions, bounties, gap leaves, jumps, thinning and dead transactions.
