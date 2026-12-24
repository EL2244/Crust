# Generational nullifiers: forgetting spends without a proving service

A spend in [Zerocash](https://eprint.iacr.org/2014/349) publishes a *nullifier*, a value that marks a hidden coin, or *note*, as spent. Validators keep every nullifier forever. Tachyon, the proposed next protocol for Zcash, lets them forget. It follows [Bowe and Miers](https://eprint.iacr.org/2025/2031) in giving a note a new nullifier in each *epoch*, a fixed run of blocks. Validators keep only recent epochs. For each note and each older epoch, a *sync service* proves on the owner's behalf that the note was not spent then ([Chapter 5](../../05-sets.md)).

Could the wallet prove this itself, once per spend, with hashes alone? Validators can sort an epoch's nullifiers into a Merkle tree, which we call a *table*, and keep just its root. A wallet shows that its nullifier is absent by opening the two neighbors between which it would lie. But it has to do so in every table since its note was made, and there are about a hundred tables per year. ([O'Grady, Meier and Policharla](https://eprint.iacr.org/2026/1987) describe this approach, and credit design notes for [Miden](https://polygon.technology/blog/polygon-miden-state-model) and [Aztec](https://forum.aztec.network/t/global-state-epochs/2704).)

Here the number of tables that a proof opens grows only with the logarithm of the age. The price is that a spend reveals something about that age. We bound the leak, show in a simple model that it trades against validators' memory, and end with a variant that aims to avoid it.

## The idea

We limit where an earlier spend could be, so that there are few places to look. Each spend is filed in a public *class*, and each class divides time into *periods*, 16 times as long as those of the class below. Validators keep a class's nullifiers for the current period and the previous one, and they build a table for every period that ends. There is one main rule: **funds may be spent in a class only during the period of their birth or the next one.**

Suppose that periods last one day in class 0, 16 days in class 1 and 256 days in class 2, all starting on day 0. Funds born on day 3 can be spent in class 0 on days 3 and 4, and never again. On day 25 their owner spends them in class 1. Where could an earlier spend be? If it was in class 0, it is in the table for day 3 or day 4, so the wallet opens those two and ignores every later table. If it was in class 1 or higher, validators still hold its nullifier and will see the repeat.

| Day of the spend | Lowest class allowed | Tables that a spend in that class opens, at most |
|-|-|-|
| 3 or 4 | 0 | none |
| 5 to 31 | 1 | day 3; day 4 |
| 32 to 511 | 2 | day 3; day 4; days 0 to 15; days 16 to 31 |

Each factor of 16 in age costs two more tables. The highest class has a single unending period, so funds never expire. Our working parameters have periods of 3.6 days, 57 days and 2.5 years in classes 0 to 2, and class 3 is the highest.

**Accounts keep funds young.** Validators save the most when spends stay in class 0. So we keep a wallet's funds in one hidden *account*, as [Nick, Eagen and Linus](https://eprint.iacr.org/2025/068) do in Shielded CSV. (The Lean and code call it a *lane*.) A payment consumes the account's state, publishes the state's one nullifier, and creates a new state and a note for the payee. We call such a step a *segment*. Notes need no nullifiers, because the payee's account *claims* a note by marking its ledger position in a private bitmap. The age that matters is then the time since the account last moved, however old its money is.

**A lottery blurs the age.** A high class would still announce an idle account. So a lottery, checked inside the proof, sends some young states to high classes too: about one in 17 to class 1, one in 273 to class 2 and one in 4,096 to class 3.

**Caps bound the memory.** A block may hold only so many segments of each class. A state whose age forces it into a high class also pays for the longer storage, by burning a hidden amount. Winning the lottery adds nothing to that burn.

## What we prove

No state is spent twice, no note is claimed twice and no value is created, on any fork (Theorems 1 and 2). This needs a collision-resistant hash with no findable preimage of zero, and proofs from which witnesses can be extracted. Idealized forms of both theorems, on one chain, are proved in Lean (Section 12).

A wallet can be split into a *device*, which holds only a seed and signs, and an untrusted *host*, which proves. A host that has seen every witness still cannot spend outside a signed message, or freeze an account that was set up correctly (Theorem 3). The user has to check that setup, since a host that dates a new account's birth in the future locks its funds until then. Theorem 3 and our privacy results need the further assumptions of Section 1.

With no assumption at all, the caps bound what validators hold of each class (Theorem 4). The highest class is never dropped, so its cap bounds only how fast it grows. At our parameters, the theorem reserves no room under the caps for idle accounts against an attacker.

If notes and Merkle paths reach wallets privately, then spends can be simulated from an explicit leakage, which includes the class (Theorem 5). This needs a uniform public constant, which the simulator replaces (Section 4), and honest wallets whose hosts and keys are never corrupted. Every class but the highest proves an upper bound on the age. In the other direction, seeing class 1, 2 or 3 multiplies the odds that the account was idle by at most about 17, 273 or 4,096. These factors hold if every floor (Section 3) is 0, a wallet releases only one version of its spend, the lottery's outcome does not affect whether or when it spends, and no young state evades the lottery (Theorem 6).

Some such trade between memory and privacy is forced, if each spend is filed in one store, is checked against few stores, and is never read again once validators drop it (Theorem 7). At our parameters that lower bound is weak. It says nothing about class 1, and the factors with which our lottery meets its hypothesis, 256 and 4,096 for classes 2 and 3, lie about 80 and, after 40 years, 210 times above it.

The *ladder* of Section 10 leaves this model. It files every spend at every time scale, and has servers stream sorted history back to validators. It too excludes double spends (Theorem 8), with less memory, and we conjecture that it leaks no age. But the whole chain stalls unless some server delivers that history on time.

Our reductions never rewind, so they cover quantum attackers who talk to honest parties classically, whenever the assumptions do. Our random-oracle proofs cover classical attackers. We assume extraction against quantum attackers, and extraction from merged proofs. Section 11 evaluates the bounds.

## What it costs

We [compute](../../code/sets/generational-nullifiers/params.py) validators' memory for 75-second blocks and 256-bit digests, at a low and a high load. The second row is our estimate for a window like Tachyon's.

| Validators hold | 100 transactions per second | 50,000 transactions per second |
|-|-|-|
| One nullifier per payment, forever | 0.1 TB more per year | 50 TB more per year |
| Two epochs of nullifiers and commitments, at 0.3 kB per payment | about 18 GB | about 9 TB |
| Our classes, filled to their caps | 12.7 GB, and 0.07 GB more per year | 6.3 TB, and 32 GB more per year |
| Our ladder | 3.1 GB | 1.57 TB |

We gain on the second row because a payment leaves just one 41-byte entry. An account shows a single static nullifier, and commitments go into a tree that our validators must build, which Tachyon avoids. The classes spend most of that gain on their long periods.

The window serves any workload, while the classes serve only those that fit the caps. Once the lottery has taken its share, these leave 5.9%, 0.37% and 0.024% of traffic for spends that are forced into classes 1, 2 and 3. If accounts spend at random times, once per week on average, then the cap of class 1 must rise, and at the high load their entries occupy about 12 TB.

With ternary Merkle trees, a segment that claims up to three notes and pays one payee takes 195 bytes, without its proof or memo. Apart from the signature, [its circuit](../../code/sets/generational-nullifiers/circuit/) makes 336 *hash calls* (compressions computed inside the proof) in class 0, and 73 more for each class above. With [a hash-based signature that is good for $2^{64}$ messages](../signing/ladder-hypertree-signatures.md), class 0 has 976 calls, and its proof of 76 kB takes about 0.14 s to make on one core.

Servers prove nothing. But idle funds cannot be spent without old tables, so servers keep them all, at the cost in the first row above. And although proofs are logarithmic in age, downloads are linear in the span of the class. To hide its birth from the server, a wallet makes a 3.0 kB lookup in every table that a state of its class could need. That comes to nothing in class 0, and to 7 MB in class 3 when the chain is 20 years old. The average over all spends is 3 to 8 lookups. A wallet must also retrieve its Merkle paths privately, and these figures leave that service out. Section 11 has the details.

## Where it stops

Tachyon aims to [hide the age of a note](../../goals.md#r17), and the classes meet only a weaker goal, since class 0 proves that the spent state is young. The odds above are also best cases. A wallet can evade the lottery and gains by doing so, and we have no bound on how many would (Section 8). An attacker can cheaply fill a high class to its cap, and so delay everyone who needs that class (Section 7).

Accounts have their own costs. An account makes one step per confirmed block. The signature is part of the witness, which rules out [signing and proving in either order](../../goals.md#r6), and no third party can bring a stale proof up to date. As in Zerocash, a nullifier never changes, so a retry is linked to the first attempt. So are any two payments that copies of a wallet make from the same state. The device keeps no state, but privacy needs the host to remember what it has released and looked up. A host that lies about which payment was mined can get it approved twice.

## 1. Notation and assumptions

**Hashes.** Digests have $n$ bits, with $n=256$ in [profile](../../conventions.md#security-bounds) P1 and $n=384$ in profile P2. We use one hash function, and write $H_X$ for it under the domain tag $X$. Each tag fixes an injective encoding of its arguments, and the tag of a tree node includes the tree's name and the level. Outputs have $n$ bits, except that $`H_{\mathrm{nf}}`$ and $`H_{\mathrm{rho}}`$ have $2n$ and $`H_{\mathrm{rec}}`$ has as many as needed. We write $`[y]_a`$ for the first $a$ bits of $y$. The largest value is $`V_{\mathrm{max}}\le 2^{51}-1`$, and a segment has at most $`m_{\mathrm{max}}`$ outputs.

**The adversary** controls the network, the contents of blocks (subject to the consensus rules), all table servers, and all *aggregators*, who merge proofs. It may grow a tree of blocks. A *chain* is a path from the root of that tree on which every block passes the consensus rules. The adversary makes at most $Q$ hash or oracle queries. One number $N$ bounds each of five counts: accepted segments on all forks, honest states, honest addresses, and the drafts and releases of Section 8. Table lookups and class queries do not count toward $N$. Each error below is taken against the adversary run together with the whole experiment, and the hash calls of wallets, validators and reductions count toward $Q$.

**Assumptions for supply integrity.** Theorems 1 and 2 use only these three.

- **(CR)** The probability of finding two different tagged inputs with equal $n$-bit outputs, under the same tag or different ones, is at most $`\varepsilon_{cr}`$. Each half of $`H_{\mathrm{nf}}`$ counts as a member of the family.
- **(PRE)** The probability of finding a tagged input with output $0^n$ is at most $`\varepsilon_{pre}`$. Empty leaves hold $0^n$, so this keeps anyone from opening one.
- **(KS)** The argument system $\Pi$ is transparent and has a straight-line extractor, that is, one that never rewinds. When the adversary stops, the extractor outputs a valid witness for every accepted proof, except with probability $`\varepsilon_{ks}`$. This also holds when the adversary has oracles that sign and prove honestly. [Fiore and Nitulescu](https://eprint.iacr.org/2016/112) show that succinct arguments in the standard model cannot have this for every signing oracle.

**Assumptions for spend authority and privacy.** These are first used in Section 6, and are easier to read after Sections 3 and 4 have introduced the keys.

- **(SIG)** Honest signatures under the scheme $\Sigma$ always verify, and $\Sigma$ has multi-key unforgeability error $`\varepsilon_{sig}`$, at the number of messages that the experiment signs under each key. A host can make that number as large as the device allows. So a device that holds only a seed needs a scheme that stays secure at $2^{64}$ signatures.
- **(WI)** $\Pi$ is witness indistinguishable, for every value of the constant $`y^{*}`$ of Section 4. Over $N$ proofs, the advantage in telling apart two adaptively chosen sequences of valid witnesses is at most $`\varepsilon_{wi}`$, which is at most $N$ times the error of one proof.
- **(PRG)** $`\Gamma:\{0,1\}^n\to\{0,1\}^{2n}`$ is a pseudorandom generator with error $`\varepsilon_{prg}`$.
- **(PRF)** Each column of the table below is a pseudorandom function family, with multi-user advantage at most $`\varepsilon_{prf}`$ for up to $`(m_{\mathrm{max}}+2)N`$ uniform $n$-bit keys. Two functions in one column are taken jointly.

| Key | $vk$ | $mk$ | $lk$ | $\rho$ | $bk$ | $bl$ | $r$ | $rcm$ | $o$ |
|-|-|-|-|-|-|-|-|-|-|
| Family | $F$ | $`H_{\mathrm{nxt}}`$, $`H_{\mathrm{nf}}`$ | $`H_{\mathrm{lab}}`$, $`H_{\mathrm{lot}}`$ | $`H_{\mathrm{rho}}`$, $`H_{\mathrm{rec}}`$ | $`H_{\mathrm{bl}}`$ | $`H_{\mathrm{st}}`$ | $`H_{\mathrm{addr}}`$ | $`H_{\mathrm{own}}`$ | $`H_{\mathrm{note}}`$ |

The last assumption keeps an attacker from freezing someone else's account. A state's nullifier is the first half of $`H_{\mathrm{nf}}(mk,id,ctr)`$, for a key $mk$, the account's identifier $id$ and a counter $ctr$. Tables drop up to $\ell=40$ bits from its end, to make room for a label. Whoever could match the remaining prefix with a state of their own might make an honest state look spent. So we need multi-target second-preimage resistance of that prefix, against an attacker who knows the keys.

- **(SPR)** Let $\mathrm{pf}(mk,id,ctr)$ be the first $n-\ell$ bits of $`H_{\mathrm{nf}}(mk,id,ctr)`$. An oracle, called at most $N$ times, samples a uniform $mk$, returns it and records a target $(mk,id,ctr)$. The caller names either $(id,ctr)$ or $(pk,\beta,fl_0)$. In the second case $ctr=0$, and $id$ is derived from $mk$ as in Section 3. The adversary wins if two targets share $\mathrm{pf}$, if a target has $`\mathrm{pf}\in\{0^{n-\ell},1^{n-\ell}\}`$, or if it outputs a tuple that differs from a target and has the same $\mathrm{pf}$. It wins with probability at most $`\varepsilon_{spr}`$.

### Second preimages for a random oracle

Against classical queries to a random oracle,

```math
\varepsilon_{spr}\le N(Q+N+2)2^{-(n-\ell)}+N(Q+N)2^{-n}.
```

*Proof.* A fresh $mk$ occurs in an earlier query or target with probability at most $(Q+N)2^{-n}$. Otherwise each target is a fresh point when it is recorded. Pair a target with another queried point, another target or one of the two constants, counting the adversary's output among its queries. The later of the two values is uniform, so the prefixes agree with probability $2^{-(n-\ell)}$. There are at most $N(Q+N+2)$ pairs. ∎

### Extraction for a random oracle

KS can be proved against classical attackers when validators check each proof directly, and the relation does not depend on the proof system's random oracle $O$. The point of the bound is that it does not grow with the number of proofs, except through the queries that they take.

Take an interactive oracle proof with messages $M_1,\ldots,M_r$ and challenges $\chi_1,\ldots,\chi_r$. We assume that it is *knowledge sound round by round*: each prefix $(x;M_1,\chi_1,\ldots,M_i)$ has an exceptional set of challenges, of density at most $`\varepsilon_{rbr}`$, and a deterministic algorithm returns a witness from every accepted full transcript with no exceptional challenge.

Compile it as [Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116) do. Each $M_i$ has a binary Merkle tree under $O$, with root $rt_i$, $n$-bit nodes, and the node's address in each query. Challenges come from the chain $u_0=O(0,x)$ and $`(u_i,\chi_i)=O(i,u_{i-1},rt_i)`$, where $u_i$ has $n$ bits. Let $Q'$ count all queries, including those of honest provers and of all verifications. Then, for any number of proofs,

```math
\varepsilon_{ks}\le Q'\varepsilon_{rbr}+2Q^{\prime 2}/2^n.
```

*Proof.* The extractor reads the prover's messages out of the log of queries. The *links* of a node query are its two children, and those of a challenge query are $`u_{i-1}`$ and $rt_i$. Let Hit be the event that a fresh $n$-bit answer equals an earlier answer, or a link of the same or an earlier query. Query $j$ has at most $3j-1$ such values to hit, so $\Pr[\mathrm{Hit}]\le 2Q^{\prime 2}/2^n$.

Parse each fresh query into a transcript prefix, using only the log before it. A query $(0,x)$ is parsed as $(x;)$. A query $(i,u,rt)$ is parsed if $u$ is the answer of an earlier parsed query of round $i-1$. Take the first such query and append its challenge if $i>1$. Then append the string that is read by descending from $rt$ through logged queries, with symbol 0 at positions not reached. This prefix is fixed before the answer, so the answer is exceptional with probability at most $`\varepsilon_{rbr}`$. Summing over queries gives the first term.

Assume neither event, and take an accepted proof. Its verification puts all its queries in the log. Without Hit, each of them is the only query with its answer, and precedes the query that has this answer as a link. So the proof's challenge queries are parsed, the parsed strings agree with every opened symbol, and the parsed transcript is accepted with no exceptional challenge. ∎

In two other settings KS is an assumption. Against quantum queries, we assume that one proof in this format has extraction error $`O(Q^2\varepsilon_{rbr}+Q^3/2^n)`$, which is the form of the soundness bound of [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834). A union bound over many proofs then costs a factor $N$.

The other setting is aggregation. A block may drop its segments' proofs and carry one *block proof* that covers them all. KS must then give a witness for every covered statement, which is the usual heuristic for recursion of bounded depth ([Chapter 7](../../07-recursion.md)). The covered statement must be the whole public input $x$ of Section 4, recomputed by validators.

## 2. Time, classes and public structures

The example above ignored two delays. A proof is made against the ledger at some recent height, its *anchor*, and may be mined up to $G\ge 1$ blocks later. So a period's last spends can arrive after it has ended. Validators then get another $\Delta\ge 0$ blocks to sort them. We call $G$ the *anchor life* and $\Delta$ the *build lag*.

**Heights and positions.** Blocks have heights $0,1,\ldots$, all below $2^{26}$. An epoch has 4,096 blocks, and $\mathrm{ep}(x)$ is the first height of the epoch that contains height $x$. A *position* $p$ is a 26-bit height $\mathrm{ht}(p)$ followed by a 24-bit index. Consensus allows a block at most $N_b\le 2^{24}$ leaves and $\nu$ segments. Block 0 holds no leaf, so position 0 is never filled.

**The commitment tree** holds the commitments to states and notes. $CT_h$ is the Merkle tree of depth 50 over all positions, after block $h$. A leaf is $0^n$ while it is empty, and the leaf at $p$ is written by block $\mathrm{ht}(p)$ or never. The *block root* of $p$ is the node at level 24 on its path, which covers exactly the leaves of its block.

### Classes and periods

There is room for eight classes, $j=0,\ldots,7$. Class $j$ has a set $B_j$ of positive heights, its *boundaries*, at which new periods start. In the regular schedule, a class that has boundaries has one every $H_j=16^jH_0$ blocks, with $H_0=4096$. The proofs need only four properties.

- **(T1)** Every boundary is the first height of an epoch.
- **(T2)** The classes nest: $B_0\supseteq B_1\supseteq\ldots\supseteq B_7=\emptyset$.
- **(T3)** Any two elements of $`\{0\}\cup B_0`$ differ by at least $G+\Delta$.
- **(T4)** Whether $x\in B_j$ is determined by the blocks below $x$.

Height $x$ lies in the period of class $j$ with index $P_j(x)=\lvert B_j\cap(0,x]\rvert$. Period $P$ is the interval $`[\mathrm{st}_j(P),\mathrm{en}_j(P))`$. Here $`\mathrm{st}_j(0)=0`$, $`\mathrm{st}_j(P)`$ is the $P$-th smallest element of $B_j$, or $\infty$ if there is none, and $`\mathrm{en}_j(P)=\mathrm{st}_j(P+1)`$. The *horizon* of class $j$ is the start of the previous period:

```math
A_j(h)=\mathrm{st}_j(P_j(h)-1)\ \text{ if }P_j(h)\ge 1,\qquad A_j(h)=0\ \text{ otherwise.}
```

The horizon does two jobs. Validators remember class $j$ back to it, and a state may use class $j$ only if it was born at or after it. On day 25 of the example, $A_0$ is day 24 and $A_1$ is day 0.

The *top class* $`J(h)=\min\{j:P_j(h)=0\}`$ is the lowest class that is still in its first period. We also call it the *open* class, and those below it *closed*. $J(h)$ never decreases, and our figures take $J=3$. A schedule with no boundaries at all is Zerocash's static nullifier set. A chain can start that way and add a class whenever it needs one, by giving class $J$ a first boundary (for $J\ge 1$, at a future boundary of class $J-1$). T4 even allows boundaries set by a count of spends, though these also need a minimum time, or a flood would age honest accounts. By T4, the values $P_j(h)$, $A_j(h)$ and $J(h)$ are final once height $h$ is reached.

**Lemma 1 (periods).**

- (a) $x\ge A_j(h)$ if and only if $P_j(h)\le P_j(x)+1$.
- (b) If $k\le j$ and $x\le y$, then $P_k(y)-P_k(x)\ge P_j(y)-P_j(x)$.
- (c) $P_j(\mathrm{ep}(x))=P_j(x)$.
- (d) For $x\le h$ and $k\le j$, $x\ge A_k(h)$ implies $x\ge A_j(h)$.
- (e) $`\mathrm{en}_j(P)+G+\Delta\le\mathrm{en}_j(P+1)`$.

*Proof.* (a) If $P_j(h)=0$, both sides hold. Otherwise, $`x\ge\mathrm{st}_j(P)`$ is equivalent to $P_j(x)\ge P$, and we take $P=P_j(h)-1$. (b) The two differences count the sets $B_k\cap(x,y]\supseteq B_j\cap(x,y]$. (c) By T1, no boundary lies in $(\mathrm{ep}(x),x]$. (d) This follows from (a) and (b). (e) Either the right side is $\infty$, or both ends are in $B_0$ by T2, and T3 applies. ∎

Each class $j$ has three more parameters: a burn $`\mathrm{sur}_j\ge 0`$, with $`\mathrm{sur}_0=0`$; an integer cap $\nu_j$ on its segments per block, with $\nu_0=\nu$; and a lottery threshold $\phi_j$. The thresholds are multiples of $2^{-64}$ with $1=\phi_0\ge\phi_1\ge\ldots$, and we take $\phi_j=16^{-j}$ in our figures. The lottery picks class $j$ or higher with probability $\phi_j$, for $j\le J(h)$. So it picks exactly class $k$ with probability

```math
\psi_k=\phi_k-\phi_{k+1}\ \text{ for }k<J(h),\qquad \psi_k=\phi_k\ \text{ for }k=J(h).
```

### Labels, entries and tables

Tables are large, so a wallet fetches the part that it needs from a *table server*. It cannot ask for the neighbors of its nullifier, since the server would recognize that nullifier on chain a moment later. So a state has a pseudorandom *label* for each class and period, and tables are sorted by label first. A spend publishes its label for the current period. A lookup shows the label for a period that has ended, which looks unrelated.

Labels for the pair $(j,P)$ have $l(j,P)\le\ell$ bits. The lengths $l(j,P)$ and the thresholds $\phi_j$ are fixed before their first use, never change, and are the same on all forks.

**Entries.** An accepted segment with class $k$, anchor height $h$, label $lab$ and nullifier $nf$ leaves the *entry* $(k,h,lab,nf)$. The entry is *filed in* $(k,P_k(h))$, and its *key* is $`[lab\,\Vert\,nf]_n`$. It is *retained at height $t$* if $h\ge A_k(\max(t-G,0))$, that is, if $`t<\mathrm{en}_k(P_k(h)+1)+G`$. Validators keep dropped entries for as long as a reorganization might need them, so that they can evaluate the rules on any fork.

**Tables.** The table $`\mathrm{Tab}_j[P]`$ lists the keys of all entries filed in $(j,P)$ and mined below height $`\mathrm{en}_j(P)+G`$, sorted as integers, with repetition. The list is preceded by $0^n$ and followed by at least one $1^n$, to length $3\cdot 2^d+1$ with $d$ minimal, which gives $`u_0\le\ldots\le u_{3\cdot 2^d}`$. Leaf $i$ is $`H_{\mathrm{leaf}}(u_{3i},\ldots,u_{3i+3})`$, and $rt$ is the root of the binary tree of depth $d$ over the leaves. Consecutive leaves share a key, so every adjacent pair of keys lies in one leaf.

A *gap witness* for $u$ consists of an opened leaf, its path to $rt$, and an adjacent pair in that leaf with $`u_a<u<u_{a+1}`$. Circuits accept every depth up to the bound that Theorem 4(1) gives.

**Lemma 2 (gap).** Let $u_0\le\ldots\le u_M$, with $u_0=0^n$ and $u_M=1^n$. An adjacent pair with $`u_a<u<u_{a+1}`$ exists if and only if $u$ is not in the list.

*Proof.* If $u=u_b$, then $b\le a$ gives $u\le u_a$, and $b\ge a+1$ gives $`u\ge u_{a+1}`$. If $u$ is not in the list, then $`u_0<u<u_M`$, and we take the largest $a$ with $`u_a<u`$. ∎

### The registry and the anchor

A proof must not show which tables it opens, since that would give away the birth. So the tables' roots are collected in a tree of their own. The *registry* $RT_h$ is an append-only Merkle tree of depth 18, with empty leaf $0^n$. Block $`\mathrm{en}_j(P)+G+\Delta`$ appends the *registry record*

```math
H_{\mathrm{rcd}}(j,P,\mathrm{st}_j(P),\mathrm{en}_j(P),l(j,P),d,rt).
```

Every validator computes this record itself. It can, because by Lemma 1(e) and $G\ge 1$ the table's entries are still retained at that height. There are fewer than $`7\cdot 2^{14}<2^{18}`$ records in all.

The anchor at height $h$ binds both trees and the schedule:

```math
anc_h=H_{\mathrm{anc}}\big(\mathrm{root}\,CT_h,\ \mathrm{root}\,RT_h,\ h,\ J(h),\ (P_j(h),A_j(h),l(j,P_j(h)),\phi_j,\mathrm{sur}_j)_{j\le J(h)}\big).
```

The schedule has to be there. If our design left it as a free witness of a block proof, a prover could wait until its first spend was forgotten, declare $A_0=0$, and spend again in class 0 without opening a table.

All our trees rest on one standard fact.

**Lemma 3 (trees).** Let a set $\mathcal{C}$ of hash calls contain no collision, and let it contain all node calls of a tree $M$ of fixed depth.

- (a) A path for index $i$ whose calls are in $\mathcal{C}$, and that ends in $\mathrm{root}(M)$, has the leaf and the siblings of $M$ at $i$.
- (b) Replacing the leaf and rehashing with the same siblings gives the root of the updated tree.
- (c) Two such trees with equal roots have equal leaves.

*Proof.* (a) Descend from the root. At each level two calls in $\mathcal{C}$ have the same output, and hence the same two inputs. (b) The siblings are roots of subtrees that do not contain $i$, so they are unchanged. Induct upward. (c) Apply (a) to each path of the second tree. ∎

## 3. Accounts, notes and states

**Keys.** An account has a viewing key $vk$, and signature key pairs $`(sk_i,pk_i)_{i\ge 0}`$ that are generated independently of $vk$. The pairs may be all equal, or fresh for each state. State $i$ takes two secrets from the viewing key, $`(mk_i,\rho_i)=F_{vk}(0,i)`$. The first determines its nullifier and labels. The second blinds its commitment, and encrypts a record from which the wallet can recover it. The digest

```math
nxt_i=H_{\mathrm{nxt}}(pk_i,mk_i)
```

commits to the keys that will spend state $i$.

**Identifier and addresses.** An account also has a birth height $\beta$, which starts an epoch, and a first *floor* $fl_0$. A state's floor is the least class that it may use. Since a state can never be spent below its floor, it has no tables to open there, but it burns as if its age had forced it at least that high. The account's identifier and its addresses are

```math
id=H_{\mathrm{id}}(nxt_0,\beta,fl_0),\qquad addr=H_{\mathrm{addr}}(id,r),\qquad r=F_{vk}(1,\text{address index}).
```

An honest wallet at height $h$ takes $`\beta=\mathrm{st}_0(P_0(h))`$, so $\beta$ is at most the height at which any of its addresses is issued. It takes $fl_0\le J(h)$, and by default $fl_0=0$. Consensus enforces neither these choices nor the derivations from $vk$.

**Notes.** A note of value $v$ for $addr$, with randomness $rcm$, has $`o=H_{\mathrm{own}}(addr,rcm)`$ and commitment $`cm=H_{\mathrm{note}}(o,v)`$. It has no nullifier. Only one account can claim it, so it is enough for that account to remember having claimed it.

**The claim map** is that memory, with one bit for each position. It assigns to each index below $2^{42}$ a 256-bit bitmap and an $n$-bit salt, by default $(0,0)$. Position $p$ is bit $p\bmod 256$ of index $\lfloor p/256\rfloor$. The map's root is the Merkle root of depth 42 over the leaves $`H_{\mathrm{bm}}(\text{bitmap},\text{salt})`$, and $cr_0$ is the root of the default map.

**States.** A state is a tuple

```math
st=(id,nxt,cr,bal,ctr,fl,bl)
```

of the identifier, the digest of its keys, the root of its claim map, a balance, a counter, a floor and a blinding value. Its commitment is $`scm=H_{\mathrm{st}}(st)`$.

What a segment consumes is an *instance*, and every instance has a *birth* $c$. Usually the instance is a position $p$ that holds a state commitment, and $c=\mathrm{ep}(\mathrm{ht}(p))$. The other kind is the *genesis* of an identifier, its empty first state, with $c=\beta$. A genesis is never written to the tree, so an account can be paid before it has touched the chain. Its birth is inside $id$, so the owner cannot later pass it off as younger.

## 4. Segments, relation and consensus

A transaction has one or more segments, with pairwise different nullifiers, and each segment balances by itself. A segment's *effecting data* say what it does. They are its nullifier $nf$, its output commitments $cm_1,\ldots,cm_m$ with $`1\le m\le m_{\mathrm{max}}`$, its memos, and its public value balance $vb$, which is negative when issuance enters the pool. The digest $sh$ is $`H_{\mathrm{sh}}`$ of the effecting data of the whole transaction. A segment's public input is

```math
x=(ver,anc,h,k,lab,nf,(cm_i),vb,fee,scm',rec,sh).
```

Here $ver$ names the circuit, $anc$ is the anchor and $h$ its height, $k$ is the class and $lab$ the label. Primes mark the new state, so $scm'$ is its commitment. The *recovery record* $rec$ is a ciphertext from which the owner can rebuild that state. Its length fixes the number $`\kappa\in\{3,16,128,1024\}`$ of *claim slots*, each of which can claim one note.

### The relation

The relation $R$ holds if the witness satisfies the rules R0 to R9. The first three open the old state and authorize spending it.

- **(R0) Anchor.** $anc$ opens under $`H_{\mathrm{anc}}`$ with height $h$. All roots and schedule values below are read from this opening.
- **(R1) Old state.** Either $`H_{\mathrm{st}}(st)`$ is the leaf at position $p_0$ of the commitment tree, and $c=\mathrm{ep}(\mathrm{ht}(p_0))$. Or the state is a genesis, with $`id=H_{\mathrm{id}}(nxt,\beta,fl)`$, $cr=cr_0$, $bal=ctr=p_0=0$ and $c=\beta\le h$.
- **(R2) Nullifier and signature.** $`nxt=H_{\mathrm{nxt}}(pk,mk)`$ and $`(nf,lk)=H_{\mathrm{nf}}(mk,id,ctr)`$. The witness holds a valid signature under $pk$ on $`\mu=H_{\mathrm{msg}}(sh,nf,nxt',\rho',fl',fee_{\mathrm{max}},b_{\mathrm{max}},exp)`$.

So the device signs the payment, the new state's keys and floor, and limits on the fee, the burn and the anchor height. The second half $lk$ of the nullifier hash is never published, and is the key for the state's labels and its lottery.

The next two rules are the idea of this page. A segment's class is the highest of three: the state's floor, the class that its age forces, and the class that it draws.

- **(R3) Class, burn and label.**
  - The *age class* is $`a=\min\{j:c\ge A_j\}`$.
  - Let $W$ be the block root on the path of $p_0$, or for a genesis on the path of its first claimed position $p_1$. The *draw* is $`\theta=[H_{\mathrm{lot}}(lk,W)]_{64}/2^{64}`$, and the drawn class is $`\omega=\max\{j\le J:\theta<\phi_j\}`$. A genesis that claims nothing has $\omega=0$, and a genesis that claims must have $\mathrm{ht}(p_1)\ge\beta$.
  - The class is $k=\max(fl,a,\omega)\le J$, and $`burn=\mathrm{sur}_{\max(fl,a)}`$.
  - The state's labels are $`\mathrm{lab}(j,P)=[H_{\mathrm{lab}}(lk,j,P)]_{l(j,P)}`$, and the segment publishes $lab=\mathrm{lab}(k,P_k)$.
- **(R4) Absence from lower classes.** For each $j$ with $`fl\le j<k`$, put $cur=c$ and run two *table slots* in turn. A slot is active if and only if $`cur<A_j`$. An active slot opens a registry record $(j,P,\mathrm{st},\mathrm{en},l,d,rt)$ with $`\mathrm{st}\le cur<\mathrm{en}`$. It gives a gap witness under $(d,rt)$ for the key $`[[H_{\mathrm{lab}}(lk,j,P)]_l\,\Vert\,nf]_n`$, and sets $cur=\mathrm{en}$.

The two slots visit the period of the birth and the next one, and skip any that validators still remember. The draw of a state in the tree depends on the block that holds it, so it is settled when the state is mined, and choosing another anchor does not change it.

The last five rules move the value and write the new state.

- **(R5) Claims.** Active claim slots come first, with positions $p_1>p_2>\ldots$. For each such position $p$, the leaf of the commitment tree at $p$ is $`H_{\mathrm{note}}(H_{\mathrm{own}}(H_{\mathrm{addr}}(id,r),rcm),v)`$, and a path under the running root of the claim map shows that bit $p$ is clear. That leaf of the map is replaced by the bitmap with bit $p$ set and the salt $`H_{\mathrm{ls}}(salt',\lfloor p/256\rfloor)`$, with $salt'$ from R8. Inactive slots have $v=p=0$ and change nothing. The running root goes from $cr$ to $cr'$.
- **(R6) Outputs.** $`cm_i=H_{\mathrm{note}}(o_i,v_i)`$, with $`0\le v_i\le V_{\mathrm{max}}`$.
- **(R7) Balance.** Over the integers, $`bal'=bal+\sum v_{\text{claimed}}-\sum v_i-vb-fee-burn`$, with $`0\le bal'\le V_{\mathrm{max}}`$ and $`\lvert vb\rvert\le V_{\mathrm{max}}`$. The signed limits hold: $`0\le fee\le fee_{\mathrm{max}}\le V_{\mathrm{max}}`$, $`burn\le b_{\mathrm{max}}`$ and $h\le exp$.
- **(R8) New state.** $`scm'=H_{\mathrm{st}}(id,nxt',cr',bal',ctr+1,fl',bl')`$, with $fl'\le J$ and $`ctr+1<2^{32}`$. Here $`(bk',salt')=H_{\mathrm{rho}}(\rho')`$ and $`bl'=H_{\mathrm{bl}}(bk',ctx)`$, for the public context $ctx=(anc,sh,fee,k,lab,ver,\kappa)$.
- **(R9) Recovery record.** $`rec=(cr',bal',fl',p_0,p_1,\ldots,p_{\kappa})\oplus H_{\mathrm{rec}}(\rho',scm')`$.

R8 and R9 leave the host no randomness to choose. The blinding value, the salts and the record's pad all come from the signed $\rho'$, so a host cannot write a state that its owner is unable to open.

The statement that a wallet proves is "$`R`$ holds, or I know $s$ with $`y^{*}=\Gamma(s)`$". This is the *simulation trapdoor* of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010) (discussed by [Fischlin and Rohrbach](https://eprint.iacr.org/2020/1204)). Whoever found such an $s$ could forge proofs. But nobody generates one. The target $`y^{*}`$ is a uniform $2n$-bit public constant, and $\Gamma$ has at most $2^n$ outputs, so except with probability $2^{-n}$ no such $s$ exists. The simulator of Section 8 replaces $`y^{*}`$ by $\Gamma(s)$ for an $s$ of its own, a change that PRG hides, and can then prove without a witness for $R$.

So the theorems that involve $`y^{*}`$ are in the model of a uniform reference string. The string is drawn once, after $\Gamma$ is fixed, and the term $2^{-n}$ is over that draw. Our circuit uses a hash of a fixed string. That is a heuristic substitute, since the simulator could not choose this value without programming the hash.

### Consensus

Validators apply these rules, outside the circuit, to the segments of block $t$ in order.

- **(C1) Anchor and class.** $anc=anc_h$ on this chain, with $`t-G\le h<t`$. Also $k\le J(h)$, and $lab$ has length $l(k,P_k(h))$.
- **(C2) Proof.** The proof verifies for $x$, with $sh$ recomputed, or a block proof covers $x$.
- **(C3) Nullifier.** $nf$ differs from the nullifier of every earlier entry, of any class, that is retained at $t$ and anchored at or above $A_k(h)$. The segment's entry is then inserted.
- **(C4) Update.** $scm'$ and the $cm_i$ are appended to the commitment tree. The public total $pool$, which starts at 0, decreases by $vb+fee$.
- **(C5) Caps.** For every $k$, the block has at most $\nu_k$ segments of class $k$.

C3 looks back only to the segment's own horizon, since its state was not born before that. So entries anchored below $`A_{k-1}(h)`$ are read only for segments of class $k$ or higher, and the long stores can sit on disk.

## 5. No double spend, and balance

The adversary outputs a tree of blocks, and we run the extractor on all its accepted proofs. A segment *consumes* the instance that its extracted witness names in R1. The adversary wins the double-spend game if two segments of one chain consume the same instance. It wins the balance game if a statement of Theorem 2 fails for the extracted witnesses.

Both games also count as a win the event Bad, which gathers every way in which the cryptography can fail. Let $\mathcal{C}$ hold all hash calls in the extracted witnesses, in the validators' computation on every chain, in honest wallets, in accepted answers of table servers, and in the default claim map. Bad occurs if extraction fails, if $`y^{*}`$ is in the image of $\Gamma$, or if $\mathcal{C}$ has a collision in the sense of CR or an output $0^n$. So

```math
\Pr[\mathrm{Bad}]\le\varepsilon_0:=\varepsilon_{ks}+2^{-n}+\varepsilon_{cr}+\varepsilon_{pre}.
```

Outside Bad, every accepted segment has a witness for $R$. By C1, R0 and CR, the roots and schedule values in that witness are the true ones at $h$. What remains is combinatorial.

**Lemma 4 (instances).** Outside Bad, on one chain, all segments that consume the same instance have the same $(mk,id,ctr,fl,c)$, and hence the same $nf$ and $lk$. Each has $c\le h$, $c\ge A_k(h)$ and $k\ge fl$.

*Proof.* For a position $p_0$, Lemma 3(a) shows that $`H_{\mathrm{st}}(st)`$ is the true leaf of $CT_h$. It is not $0^n$, so $\mathrm{ht}(p_0)\le h$, and the leaf is the same under every later anchor. CR then gives equal $st$. For a genesis, $id$ opens to one $(nxt,\beta,fl)$, and R1 has $ctr=0$ and $\beta\le h$. In both cases $nxt$ opens to one $mk$. R3 gives $k\ge fl$ and $k\ge a$, and then Lemma 1(d) gives $c\ge A_k(h)$. ∎

**Theorem 1 (no double spend).** Outside Bad, no instance is consumed twice on one chain. So the adversary wins the double-spend game with probability at most $\varepsilon_0$.

The argument is that of the example. Either validators still remember the first spend, or the state has grown too old for that spend's class. In the second case it must use a higher class, and so open the very table that holds the first spend.

*Proof.* Let segment 1 precede segment 2, and let both consume the same instance. Segment 1 has class $j$ and anchor height $h_1$, and lies in block $t_1$. Segment 2 has class $k$ and anchor height $h_2$, and lies in block $t_2$. Put $P=P_j(h_1)$, the period in which entry 1 is filed. Lemmas 4 and 1(a) give $`P\in\{P_j(c),P_j(c)+1\}`$.

First suppose that $P_j(h_2)\le P+1$, which includes the case $`h_2<h_1`$. By C1, $\max(t_2-G,0)\le h_2$. So $P_j(\max(t_2-G,0))\le P+1$, and entry 1 is retained at $t_2$ by Lemma 1(a). It is anchored at $h_1\ge c\ge A_k(h_2)$ and has the same $nf$, so C3 rejects segment 2.

Now suppose that $P_j(h_2)\ge P+2$, so that $P_j(h_2)-P_j(c)\ge 2$. If $j\ge k$, Lemma 1(b) would give $P_k(h_2)\ge P_k(c)+2$, which contradicts $c\ge A_k(h_2)$. So $`fl\le j<k`$, and segment 2 runs R4 for class $j$.

Its first slot is active, because $`c<A_j(h_2)`$ by Lemma 1(a). By Lemma 3(a), PRE and CR, the slot opens a true registry record, and $`\mathrm{st}\le c<\mathrm{en}`$ makes this the record of $(j,P_j(c))$. If $P=P_j(c)+1$, the slot leaves $`cur=\mathrm{st}_j(P)`$, whose period has index $P\le P_j(h_2)-2$. So the second slot is active, and opens the record of $(j,P)$.

Either way, a slot has a gap witness in $`\mathrm{Tab}_j[P]`$ for $`[\mathrm{lab}(j,P)\,\Vert\,nf]_n`$, which by R3 is the key of entry 1. That entry was mined at $`t_1\le h_1+G<\mathrm{en}_j(P)+G`$, so its key is in the table. The witness opens a true leaf, by Lemma 3(a) and CR. This contradicts Lemma 2. ∎

The proof asks nothing of $`H_{\mathrm{nf}}`$, $`H_{\mathrm{lab}}`$ or the lottery, except that they be deterministic.

Since no state is spent twice, an account's history cannot branch. It therefore has a single claim map, and that is why notes can do without nullifiers.

**Theorem 2 (balance).** Outside Bad, the following hold after every segment of a chain.

1. The segments whose witness has a given $id$ form a sequence $g_0,g_1,\ldots$, in which $g_i$ has $ctr=i$. Segment $g_0$ consumes the genesis. Each later $g_i$ consumes the position of the $scm'$ of $`g_{i-1}`$, and opens it to the tuple that R8 gives in $`g_{i-1}`$. So exactly one instance of $id$ is unconsumed, which we call the *live* one, and a pair $(id,ctr)$ names at most one instance and at most one segment.
2. The $cr$ of the live instance is the root of a claim map whose node calls are in $\mathcal{C}$, and whose set bits are exactly the positions claimed by $g_0,g_1,\ldots$.
3. Each claimed position holds an output commitment. It is claimed once, at the value $v_i$ with which it was created, and by the one $id$ to which its $o_i$ opens.
4. $`pool=\sum_{id}bal_{\text{live}}+\sum_{\text{unclaimed outputs}}v+\sum burn\ge 0`$.

*Proof.* We induct on the segments, starting from the empty chain. Let $g$ be the next segment, with identifier $id$.

(1) If $g$ opens a position, the leaf there is not empty. So an earlier segment wrote it, as an $`H_{\mathrm{st}}`$ value (R8) or an $`H_{\mathrm{note}}`$ value (R6). CR across tags excludes the second, and gives the same opening, so the writer has the same $id$. Thus $g$ consumes an instance of $id$. By Theorem 1 that instance was unconsumed, so by induction it is the live one. R8 and C4 create one new instance, with counter $ctr+1$.

(2) The consumed root is $cr_0$, or the root of the map in the induction hypothesis. For each active claim slot, Lemma 3(a) and CR on $`H_{\mathrm{bm}}`$ show that the bitmap read is the true one. Lemma 3(b) shows that the new root is the root of the map with bit $p$ set. The new nodes are calls of the witness, so they lie in $\mathcal{C}$.

(3) A claimed leaf is a true, non-empty leaf and an $`H_{\mathrm{note}}`$ value. So it is an output of an earlier segment, with the same $(o,v)$. Any two claims of $p$ share $o$, hence $addr$, hence $id$. An earlier claim of $p$, in an earlier segment or slot, would have set bit $p$ by (2), which contradicts R5.

(4) By R7 and (3), the right side changes by $`bal'-bal+\sum v_i-\sum v_{\text{claimed}}+burn=-vb-fee`$, where a genesis has balance 0. By C4 the left side changes by the same amount. All terms on the right are non-negative. ∎

Equal commitments at two positions are two notes, and each can be claimed once, so a sender cannot cancel a note by repeating it. Burns stay in $pool$ unseen, so the public total exceeds the spendable value by everything that has been burned.

Theorems 1 and 2, like Theorem 4 below, use only the constraints that their proofs name. They hold unchanged for a relation that adds further fields or constraints.

## 6. Spend authority, recovery and no blocking

A host sees the whole witness, including the keys that determine the nullifier. We now show that this does not let it steal from an account, or freeze one whose birth and first floor were chosen honestly. The experiment hands the adversary those keys, and lets it ask the device to sign any payment at any counter.

**Experiment A.** The adversary of Section 1 gets three oracles. We write $`(nf_i,lk_i)=H_{\mathrm{nf}}(mk_i,id,i)`$ for state $i$ of an honest account.

- $\mathrm{New}(\beta,fl_0)$ creates an honest account. Its state 0 now *exists*.
- $`\mathrm{Sign}(\text{account},i,sh,fl',fee_{\mathrm{max}},b_{\mathrm{max}},exp)`$, for any counter $i$, makes states $i$ and $i+1$ exist. It returns the signature under $sk_i$ on the message $\mu$ formed with $nf_i$, $`nxt_{i+1}`$ and $`\rho_{i+1}`$.
- $\mathrm{Reveal}$ returns the $(pk_i,mk_i,\rho_i)$ of existing states, and the $r$ of up to $N$ addresses.

Two more events can now go wrong. Forge is the event that an extracted signature under an honest key is on a message that was never signed under that key. Spr is the event that the SPR game is won, with the tuples $(mk_i,id,i)$ of existing states as targets and the extracted tuples as the adversary's outputs.

**Lemma 5 (failure events).** $`\Pr[\mathrm{Bad}\vee\mathrm{Forge}\vee\mathrm{Spr}]\le\varepsilon_1:=\varepsilon_0+\varepsilon_{sig}+\varepsilon_{spr}+\varepsilon_{prf}`$.

*Proof.* For Forge, a reduction embeds the challenge keys, answers Sign with its own oracle, runs the extractor and outputs the signature. For Spr, replace the outputs of $`F_{vk}`$ by uniform strings. The event can be tested efficiently after extraction, so this costs $`\varepsilon_{prf}`$. Now $mk_i$ is first used when state $i$ starts to exist, and the reduction takes it from the target oracle at that moment. At the end it tests the extracted tuples, and outputs one that wins. ∎

**Theorem 3 (spend authority, recovery and no blocking).** Outside Bad, Forge and Spr, the following hold on every chain, for every honest account.

1. Segment $g_i$ consumes a state with $nxt=nxt_i$, and its $`(sh,fl',fee_{\mathrm{max}},b_{\mathrm{max}},exp)`$ was an argument of Sign for state $i$. It has $`nxt'=nxt_{i+1}`$ and $`\rho'=\rho_{i+1}`$.
2. The opening of the live state can be computed from $(vk,\beta,fl_0,(pk_i))$ and the public input of the last $g_i$, if there is one. Its claim map can be computed with the public inputs of all the $g_i$.
3. Let the chain consist of the blocks below $t$ and a first part, perhaps empty, of block $t$, and let $`t-G\le h<t`$. Let the live instance be in $CT_h$, or else be a genesis with $\beta\le h$ and $fl_0\le J(h)$ that claims nothing or has $\mathrm{ht}(p_1)\ge\beta$. Then a segment for this instance, anchored at $h$, can satisfy R3 and R4 with at most two registered tables per class, and it passes C1 and C3 in block $t$. It passes C5 if the block has room in its class.

*Proof.* (1) We induct on $i$, adding the claim that state $i$ exists. For $i=0$, the identifier opens to $nxt_0$. For $i>0$, Theorem 2(1) and the induction hypothesis give $nxt=nxt_i$. Then CR gives $(pk,mk)=(pk_i,mk_i)$, so $nf=nf_i$. The extracted $\mu$ was signed in some call of Sign, and CR makes the extracted arguments equal to those of that call. So the call's nullifier is $nf_i$, which outside Spr no other existing state has. The call was therefore for state $i$, and state $i+1$ exists.

(2) With no segment, the live state is the genesis. Otherwise the counter of the last segment is the least $i$ with $nf_i=nf$: states $0,\ldots,i$ exist by (1), so outside Spr no smaller counter matches. (An account moves at most once per block, so $`i<2^{26}`$.) By (1) and R9, $`rec\oplus H_{\mathrm{rec}}(\rho_{i+1},scm')`$ gives $cr'$, $bal'$, $fl'$ and the claimed positions. R8 gives $bl'$ and $salt'$ from $`\rho_{i+1}`$ and the public $ctx$. Replaying R5 gives the map.

(3) Let the live counter be $i$. The class is in range: $\omega\le J(h)$ by definition, $a\le J(h)$ since $`A_{J(h)}(h)=0`$, and $fl\le J(h)$ by R8 at an earlier anchor or by hypothesis. The tables are registered: an active slot has $P=P_j(cur)\le P_j(h)-2$, so $`\mathrm{en}_j(P+1)\le h`$, and by Lemma 1(e) the record is in $RT_h$.

It remains to show that nobody else's entry is in the way. By Lemma 2 a gap exists unless the key is $0^n$, $1^n$ or the key of an entry. The key ends with at least $n-\ell$ leading bits of $nf_i$, so outside Spr it is neither constant. An entry with the same key, or with the same nullifier in C3, has an extracted tuple with the same prefix. Outside Spr that tuple is $(mk_i,id,i)$. The entry's segment is then $g_i$, which consumed the instance, and so the instance was not live. ∎

A signed message still leaves the host some choices. It picks the fee up to $`fee_{\mathrm{max}}`$, and the anchor up to $exp$, and with the anchor the burn up to $`b_{\mathrm{max}}`$. It picks the claims, $\kappa$ and the draw of a genesis. If several messages were signed for one state, it picks which is mined. Item 3 says that a valid spend is available, and censorship or a full class can still delay it. An account whose balance and claims do not cover the fee and burn cannot move until someone funds it.

The experiment does not reveal $vk$, whose holder knows the tuples of all future counters. If $F$ is a random oracle, the same proof covers such a holder, with the number of targets raised to the number of (account, counter) pairs that it evaluates.

Nor does the experiment open a device, so an account is honest throughout or the adversary's from the start. Let the adversary instead open any of $U$ accounts at any time, learning $vk$ and all $sk_i$, and ask Theorem 3 only of those that it never opens. For each account, run the reductions of Lemma 5 with that account alone honest, draw the keys of the others, and give up if it is opened. The proof of Theorem 3 needs Spr only for the account's own states, and Forge only for messages that were never signed for this account. So the bound becomes $`\varepsilon_0+U(\varepsilon_{sig}+\varepsilon_{spr}+\varepsilon_{prf})`$, with the last three terms taken for a single account. Accounts that share a seed are opened together, and count as one.

**The device keeps no state.** Sign depends only on the keys and its arguments, and accepts any counter any number of times. So cloning, restoring or rolling back a device only adds calls of Sign. A device that holds only a seed derives $vk$ from the seed and (account index, $\beta$, $fl_0$), so a host that names other values names another account. Deriving the keys from one seed adds one PRF term to the bound.

Having no state costs three things. A fresh signing key per counter does not reduce the number of signatures per key, because the host names the counter. The device cannot know what has been paid, so a host that lies about which payment was mined can get it signed again at the next counter. Nor does the device know the height, so it cannot check that a new account has $\beta\le h$ and $fl_0\le J(h)$, as Theorem 3(3) requires. A host that names a future birth locks everything paid to that account until then, and too high a floor locks it until the chain adds that class. So the device must show both values to the user before it issues an address.

**Recovery** by item 2 needs an archive of the account's past segments, which are found privately by their nullifiers. It also needs a search over $(\beta,fl_0)$, which the seed does not give. At the parameters of Section 11 there are 103 values of $\beta$ per year. Recovering notes that were never claimed is the job of whatever delivers them to the payee.

## 7. Validator memory

The caps alone bound the memory. A block adds at most $\nu_k$ entries of class $k$, and a closed class keeps only about two periods' worth. The harder question is who gets that room, since an idle account can move only while its class has some left.

There are three ways into a class $k\ge 1$, and by R3 each entry takes exactly one. It is *age-forced* if $a=k$, *floor-forced* if $fl=k>a$, and *drawn* if $\omega=k>\max(fl,a)$. The first two pay the class's burn. The third does not, so an attacker might hope to try keys until it wins the lottery. But a draw depends on the root of the block that holds the segment's *draw leaf*, which is the leaf at $p_0$, or at $p_1$ for a genesis. That leaf fixes the key. So changing one key redraws the whole block, and even an attacker who builds blocks can only pick the luckiest of the blocks that it tries.

Fix a height $t\ge G$ and numbers $H_j$ in advance, and let the adversary choose the chain. Let $H_j$ satisfy $`h-A_j(h)<2H_j`$ at all heights considered, as it does if no period of class $j$ has more than $H_j$ blocks. Class $k$ retains entries back to the anchor height $lo=A_k(t-G)$. Put $`\Lambda_k=2H_k+2H_{k-1}+G`$, which will bound the age of a drawn entry's draw leaf.

**Theorem 4 (memory).** Consider the entries of class $k$ that are retained at $t$. Item 1 holds for every $k$, with no assumption. Items 2 to 5 hold outside Bad, for $`1\le k<J(lo)`$.

1. There are at most $\nu_k\min(2H_k+G,t)$ entries. A table $`\mathrm{Tab}_k[P]`$ has at most $`\nu_k(\mathrm{en}_k(P)-\mathrm{st}_k(P)+G)`$ keys.
2. At most $L(\lfloor b/2\rfloor+1)$ entries are age-forced, whatever the throughput. Here $L$ is the number of identifiers that own such an entry, and $`b=\lvert B_{k-1}\cap(lo,t-1]\rvert`$.
3. Every age-forced or floor-forced entry burned $`\mathrm{sur}_k`$.
4. Let $`H_{\mathrm{lot}}`$ be a classical random oracle. Call a draw *honest* if it is first evaluated by a wallet that has opened its draw leaf in a block of the tree. Suppose that, outside Bad, at most $D$ honest draws are first evaluated with a draw leaf whose height is in the window $(t-\Lambda_k-G,t+G)$. Then the expected number of drawn entries whose draw is honest, counted as 0 if Bad occurs or $k\ge J(lo)$, is at most $\psi_kD$. For $D$ one may take $N_b$ times a bound on the number of blocks, on all forks, with heights in the window. Without forks the window $(t-\Lambda_k,t)$ suffices, and $D=N_b\Lambda_k$.
5. Let all $H_X$ be classical random oracles, and let a proof be accepted only if it comes with a witness for $R$. Let $\psi_k>0$, and let $Q\ge 3$ count all queries, including those of witnesses and validators. Put $\lambda=N_b\psi_k$, and take an integer $s\ge\lambda$. Then for any adversary at most $(s-1)\Lambda_k$ entries are drawn, except with probability $Qe^{-\lambda}(e\lambda/s)^s+5Q^2/2^n$. This probability includes that of Bad.

A class $k\ge\max(1,J(lo))$ has dropped nothing yet, and has $lo=0$. This is the open class, or a class until $G$ blocks after its second boundary. For such a class, items 2 to 5 hold with $t$ in place of $\Lambda_k$ and $\phi_k$ in place of $\psi_k$, and item 4 then counts 0 if Bad occurs or $lo>0$. A host that knows $lk$ and builds blocks can try draws on blocks that it never publishes. Those draws are not honest, and fall under item 5.

*Proof.* Retained entries have anchors in $[lo,t-1]$, and $`t-lo<2H_k+G`$.

(1) By C1 they were mined in blocks $lo+1,\ldots,t$, and the keys of a table in blocks $`\mathrm{st}_k(P)+1,\ldots,\mathrm{en}_k(P)+G-1`$. Apply C5.

(2) An account that moves is young again, and must wait out two boundaries of class $j=k-1$ before its age can force it back into class $k$. In detail, list one identifier's retained age-forced segments in order, with births $c_i$, anchors $h_i$ and blocks $t_i$, for $`0\le i<z`$. From $a=k$ we get $`c_i<A_j(h_i)`$, so $P_j(h_i)\ge P_j(c_i)+2$. By Theorem 2(1), segment $i+1$ consumes an instance that was written in a block $t'\ge t_i>h_i$, so $`P_j(c_{i+1})=P_j(t')\ge P_j(h_i)`$ by Lemma 1(c). Hence $P_j(h_i)\ge P_j(lo)+2i$, and $2(z-1)\le P_j(t-1)-P_j(lo)=b$.

(3) In both cases $\max(fl,a)=k$.

For the last two items, take a drawn entry. It has $a\le k-1$, so $`c\ge A_{k-1}(h)>h-2H_{k-1}`$ by Lemma 1(d). Its draw leaf has height at least $c$. (A drawn genesis claims a note, so R3 gives $\mathrm{ht}(p_1)\ge\beta$.) That height therefore lies in $(t-\Lambda_k,t)$. Also $`k<J(h)`$, so $\theta$ lies in the interval $`I=[\phi_{k+1},\phi_k)`$, which has length $\psi_k$. (For a class with $lo=0$, take the heights $(0,t)$ and the interval $[0,\phi_k)$.)

(4) A draw belongs to a pair of a state and a block root, and a block root can recur on another fork. But a block with any leaf has an $scm'$ leaf, which fixes an anchor height by R8 and CR. So two such blocks with the same root differ in height by less than $G$, by Lemma 3(c) and C1, and by Theorem 2(1) they are not on one chain. Hence the draw of a retained drawn entry was first evaluated in the window.

Order the draws by first evaluation, and sample the oracle lazily. Whether draw $i$ is among the first $D$ honest draws in the window is settled before $\theta_i$ is sampled. So the expected number of these with $\theta_i\in I$ is at most $\psi_kD$, and outside Bad there are no others. Different entries belong to different states, and so to different draws. For the value of $D$, a leaf opens by CR to one state or to a note of one $id$, so each leaf of a block is the draw leaf of at most one draw.

(5) We show that a block's keys are fixed before its root is known, and then apply a Chernoff bound to each root. The *links* of a query are the two children in a node query, $nxt$ in $`H_{\mathrm{st}}`$ and $`H_{\mathrm{id}}`$, $o$ in $`H_{\mathrm{note}}`$, $addr$ in $`H_{\mathrm{own}}`$, $id$ in $`H_{\mathrm{addr}}`$ and $W$ in $`H_{\mathrm{lot}}`$. Let Guess be the event that an $n$-bit answer equals a link of the same or an earlier query. Its probability is at most $2Q^2/2^n$. Collisions and zero outputs, among at most $2Q$ answers and halves of answers, add $(2Q^2+2Q)/2^n$. Extraction cannot fail here, and $`y^{*}`$ lies in the image of $\Gamma$ with probability at most $2^{-n}$. For $Q\ge 3$ these terms sum to at most $5Q^2/2^n$.

Let query $i$ be a node query of level 24, with answer $W_i$. Parse the tree below it, using only queries up to $i$ and always the earliest preimage. If the parse is complete and has at most $N_b$ non-zero leaves, follow the links from each leaf to a tuple $(mk,id,ctr)$. A state leads through $`H_{\mathrm{st}}`$ and $`H_{\mathrm{nxt}}`$. A note leads through $`H_{\mathrm{note}}`$, $`H_{\mathrm{own}}`$, $`H_{\mathrm{addr}}`$, $`H_{\mathrm{id}}`$ and $`H_{\mathrm{nxt}}`$, with $ctr=0$. Skip a leaf whose links do not parse. Let $S_i$ be the set of these tuples' keys $lk$, so that $\lvert S_i\rvert\le N_b$.

Let $E_i$ be the event that no query $`H_{\mathrm{lot}}(\cdot,W_i)`$ precedes query $i$, and that at least $s$ keys of $S_i$ have $\theta\in I$ under $W_i$. Fix the adversary's randomness and all oracles but $`H_{\mathrm{lot}}`$, which we sample lazily. If no such query precedes, the draws at $(lk,W_i)$ are independent and uniform given the first $i$ queries. The number $X$ of them in $I$ has $\mathbb{E}[e^{\zeta X}]\le\exp(\lambda(e^{\zeta}-1))$, and Markov's inequality at $\zeta=\ln(s/\lambda)$ gives $\Pr[E_i]\le e^{-\lambda}(e\lambda/s)^s$.

Now assume that there is no Guess, collision, zero output or $E_i$. Take a block of the chain, and the query $i$ that produced its root. The node calls below that root, and the calls along the links of a witness, are all queries. Without Guess each precedes the query that uses its answer, so all precede $i$. Thus every drawn entry whose draw leaf is in this block has $lk\in S_i$ and uses $W_i$. Different entries have different $(id,ctr)$ by Theorem 2(1), and hence different $lk$. So the block supports at most $s-1$ drawn entries, and fewer than $\Lambda_k$ blocks have heights in $(t-\Lambda_k,t)$. ∎

### Filling a class

At the parameters of Section 11, item 2 lets one account own at most 17 age-forced entries in a closed class. But nothing limits the number of accounts, or the floor-forced entries, so without the caps one class could take all traffic.

Our caps turn that pressure into delay. An attacker can fill class $k$ in a block, and idle accounts and lottery winners must then wait or outbid it. This [takes](../../code/sets/generational-nullifiers/lottery.py) $\nu_k$ fees, which for classes 1, 2 and 3 is only 11.7%, 0.73% and 0.05% of a full block's fees. The attacker must also get into the class. It can pay $\nu_k$ burns, or create about $\nu_k/\psi_k$ fresh leaves and use those that win. No theorem depends on the size of the burn, and we do not fix it. To charge equally for each byte and unit of time, classes 1 and 2 would burn about 13 and 205 times the part of a class-0 fee that pays for storage.

An attacker who builds blocks needs far fewer leaves, since it can grind: each reordering of a block redraws all its leaves. At 100 transactions per second, 64 leaves in one block and about $2^{35}$ draws give the four winners that fill class 3, against 16,384 leaves without grinding. What the proof of item 5 limits is the number of winners in one block. At the same load, an attacker who writes every leaf of a block wins on average 879, 55 and 3.7 draws in the three classes, which is about one block's cap. With $2^{60}$ queries it still wins fewer than 1,251, 164 and 45, each except with probability about $2^{-40}$.

As a count of retained entries, item 5 adds nothing to item 1 at these parameters. Since $N_b=2\nu$, the mean $\lambda=N_b\psi_k$ is already the cap before rounding. In classes 1 and 2, $\Lambda_k$ is 6% above $2H_k+G$. In class 3, only $s=\nu_3$ would improve on item 1, and its error term exceeds 1. Item 4 with $D=N_b\Lambda_k$ gives 106% of item 1 in classes 1 and 2. It gives 53% if the only honest draws are those of new states, one for each segment, so that $D=\nu\Lambda_k$. So the theorem reserves no room for forced spends against an attacker.

## 8. Privacy

A spend can be observed twice: by table servers when the wallet looks up its labels, and by everyone when the segment is published. We give four rules for the wallet, under which both views can be simulated from a short list of leaked values (Theorem 5). One of those values is the class, and Theorem 6 bounds what it tells.

### Rules for the wallet

A label hides whose lookup it is, but the server still sees which table is wanted. In the opening example, a wallet that asked only for days 3 and 4 would announce its birth. So for a class-1 spend on day 25 it asks for all of days 0 to 23, although it needs at most two of them. In general, a spend in class $k$ with anchor height $h$ looks up its label in every table of the *cover*

```math
\mathrm{Cov}(k,h)=\{(j,P):j<k,\ \mathrm{st}_j(P)\ge A_k(h),\ P\le P_j(h)-2\}.
```

The cover holds every table that R4 can open. An active slot has $`A_k(h)\le c\le cur<A_j(h)`$, so its period $P=P_j(cur)$ is at most $P_j(h)-2$ by Lemma 1(a). And $`A_k(h)\in B_j\cup\{0\}`$ by T2, so $`\mathrm{st}_j(P)\ge A_k(h)`$.

A wallet may try more than once to spend a state, perhaps with a newer anchor or a higher fee. Each public input $x$ that it *releases*, that is, hands to others with a proof, is a *version* of that state. A version is *on* a chain if an accepted segment there has this $x$, with any proof. The first rule below governs lookups, and the other three are conditions for a release.

- **(W0) Check the whole range.** A server answers a label with consecutive leaves of the table and their paths. The wallet accepts if all paths verify under the registry record, and the leaves span the whole range of keys that start with the label. That is, the first key lies below this range or the first leaf is leaf 0, and likewise at the upper end. So acceptance does not depend on the nullifier.
- **(W1) Never repeat a context.** No earlier version of this state has the same $(anc,sh,fee,k,ver,\kappa)$. So R8 gives each version its own blinding value.
- **(W2) Never publish a label that was looked up.** This state has not queried the pair $(k,P_k(h))$.
- **(W3) Wait for the whole cover.** For every pair in $\mathrm{Cov}(k,h)$, this state has an accepted answer under the registry record that $RT_h$ holds. Otherwise a server could withhold answers, and learn from the wallet's reaction which ones it needed.

On one chain, W2 never refuses a version that could be mined. The record of $(k,P)$ appears no earlier than height $`\mathrm{en}_k(P)+G`$, and from there on C1 rejects every anchor in period $P$.

### The experiment

We idealize the delivery of notes. Memos are uniform strings of public length, $rcm$ is uniform and fresh for each output, and the payee alone learns $(v,rcm)$. Wallets obtain the registry, and their paths in the commitment tree, without visible queries. A real delivery layer has its own assumptions. It adds to the bound below the advantage in telling the real experiment with that layer from the real experiment as we state it.

An honest wallet stores, with each version, the opening and the claim map of the state that this version creates. To find its state at a block $b$, it starts at counter 0 and follows, for each counter, the first version that is on the chain of $b$. The first counter $i$ with no such version is the one that it takes as *live*. The opening and claim map of state $i$ are those of the genesis, or those stored with the followed version of state $i-1$, at the position where that version wrote $scm'$. State $i+1$ exists from the first release of a version of state $i$.

In the **real experiment**, an environment $\mathcal{Z}$ receives $`y^{*}`$, issues these commands adaptively, within the counts $N$, and outputs a bit.

- New$`(\beta,fl_0)`$ creates an account, whose state 0 now exists, and outputs nothing.
- Addr(account) outputs the address at a fresh index.
- Block extends the tree of blocks. Its segments are processed one at a time.
- Deliver$`(addr,p,v,rcm)`$ records a candidate note $`H_{\mathrm{note}}(H_{\mathrm{own}}(addr,rcm),v)`$ at position $p$, and outputs nothing.
- Draft(account, existing state $i$, payees, values, $vb$, memo lengths, $fl'$, signed limits) outputs the effecting data of a payment. ($\mathcal{Z}$ can tell from the outputs of Release which states exist, and names no other.) A payee may be an honest address, whose wallet can then claim the output wherever a version of this draft wrote it. Or it may be an arbitrary string, and then $rcm$ is output too.
- Class(account, $b$, claims) outputs the class $k$ that R3 gives the live state at $b$. It refuses if one of Release's checks on the claims or the birth fails.
- Query(account, $b$, $j$, $P$), for a record in the registry at $b$, outputs $\mathrm{lab}(j,P)$ of the live state, whether or not the state needs that table.
- Answer names a query and gives leaves and paths for it. The wallet applies W0, and says whether it accepts.
- Release(draft, rest of the transaction, $b$, $fee$, $ver$, $\kappa$, claims) signs, proves and outputs $(x,\pi)$, anchored at the height $h$ of $b$. It refuses unless the draft's state is live at $b$, the inequalities of R1, R3 and R5 to R8 hold, W1 to W3 hold, and $ver$ names a circuit for $(k,\kappa,m)$. There must also be at most $\kappa$ claims, each recorded for an address that this account issued, matching its leaf of $CT_h$ and clear in the live state's claim map.

In the **ideal experiment**, a leakage function $\mathcal{L}$ sees the commands and the *public transcript*, which consists of $`y^{*}`$, the commands Block and Answer, and all outputs. It keeps the same books as the wallets (the balance, floor and claimed positions of each version), and samples $\theta$ uniformly, once for each pair of a state and a block root. A simulator first chooses $`y^{*}`$, and must then produce the outputs from the public transcript and the following. It is told nothing of New and Deliver.

| Command | What the simulator learns |
|-|-|
| Addr | That an address was issued |
| Draft | A name $\eta$ that is equal exactly for drafts of the same state; $m$, $vb$ and the memo lengths; the address and value of each payee who is not honest |
| Class | The block $b$ and the output |
| Query | $(b,j,P)$, and the first earlier query or version of the same state with the same pair $(j,P)$, if any |
| Release | Which draft it is, the rest of the transaction, $b$, $fee$, $ver$ and $\kappa$; whether the wallet refuses; the class $k=\max(fl,a,\omega)$ |

The simulator is not told the account, counter, balance, claims, birth, floor or burn, nor the honest payees and their values. No command opens a wallet, so whether a payee is honest is settled at the Draft. The simulator's commitments to states and to honest payees are uniform strings, which it cannot open. So Theorem 5 does not cover a run in which the keys or files of an honest wallet, such as a payee's, are taken later.

**Theorem 5 (simulation).** There is a simulator such that, for $N\ge 3$, the advantage of $\mathcal{Z}$ in telling the two experiments apart is at most

```math
\varepsilon_0+\varepsilon_{sig}+\varepsilon_{spr}+14\varepsilon_{prf}+2\varepsilon_{prg}+2\varepsilon_{wi}+2N^22^{-(n-\ell)}.
```

Most of the proof is routine: we switch to proving with the trapdoor, and then make each keyed hash random in turn. The delicate case is an altered copy of an honest segment, which would spend the state without the wallet noticing. One usually excludes this by assuming that extraction still works after simulated proofs, and we do not need to. We extract only while all proofs are real, and find that such a copy must carry a correctly blinded $scm'$ that the wallet never released. That event can be recognized without extraction, so we can follow it into a game where it is a blind guess.

*Proof.* Let Stop be the first moment at which one of these happens.

- **(S1)** An accepted segment shares the first $n-\ell$ bits of its nullifier with an existing state, and its $x$ is not a version of this state.
- **(S2)** That prefix is all zeros or all ones for an existing state.
- **(S3)** An accepted answer differs from the true leaves of a table that has the same registry record on some chain.

Game 0 is the real experiment, aborted at Stop, so the two differ by at most $\Pr_0[\mathrm{Stop}]$. (The subscript names the game.) All later games also abort at Stop, which each reduction can test.

*Before Stop, honest witnesses are valid.* We need this in Games 0 and 1, to apply WI. By W1 a public input names one version of a state. The leaf at $p_0$ is the $scm'$ of the followed version, and the stored opening opens it. The stored claim map has root $cr$, and Release checks the claims against this map and against $CT_h$. The account issued each claim's address, so the wallet holds its $r$. All paths are true paths, and the signature verifies by SIG.

By W3 each active table slot has an accepted answer, and without S3 this consists of true leaves of the table on the chain of $b$. A gap can be missing only if the key is constant, which is S2, or is the key of an entry on that chain. Such an entry shares the prefix. So without S1 it is a version of this state, and the state is not live. By W0 the accepted leaves contain the pair that Lemma 2 gives. This argument uses no soundness, and does not need the followed versions to be built on one another. It never looks at a proof, so it holds inside the reduction to WI too.

*The games.* Game 1 sets $`y^{*}=\Gamma(s)`$, at a cost of $`\varepsilon_{prg}`$. Game 2 proves with $s$, at a cost of $`\varepsilon_{wi}`$, and no longer computes $\mu$ or signatures. Each later game but Game 7 replaces one family of PRF by random functions, at a cost of $`\varepsilon_{prf}`$. When its turn comes, each key is uniform, independent and used only as a key of its family.

| Game | Key | Effect |
|-|-|-|
| 3 | $vk$ | All $mk_i$, $\rho_i$ and $r$ are uniform. |
| 4 | $\rho$ | $bk'$ and $salt'$ are uniform, and $`H_{\mathrm{rec}}(\rho,\cdot)`$ is a random function. |
| 5 | $bk$ | Each pair of a state and a context $ctx$ has an independent uniform $bl$. |
| 6 | $bl$ | Each such pair has a random function $f$ in place of $`H_{\mathrm{st}}`$. By W1 each version uses a new pair, so $scm'$ is uniform. |
| 7 | none | $rec$ is uniform. The pads are fresh unless two versions have equal $scm'$, so this costs $N^2/2^{n+1}$. Claim maps are now unused. |
| 8 | $r$ | Addresses are uniform. |
| 9 | $mk$ | All $(nf,lk)$ are uniform, since each key is used once under $`H_{\mathrm{nf}}`$. The value $nxt_0$ determines $id$, which is only an input of later calls. |
| 10 | $lk$ | Labels and draws come from one random function per state. |
| 11, 12 | $rcm$, then $o$ | Commitments to honest payees are uniform. |

*The simulator* sets $`y^{*}=\Gamma(s)`$ and proves with $s$. It outputs uniform strings for addresses, memos, $scm'$, $rec$ and commitments to honest payees, and computes other commitments from a fresh $rcm$. It samples one $nf$ for each $\eta$, and one published label for each $(\eta,j,P)$. For a query, it repeats the label of the earlier event that the leakage names, or else outputs a fresh uniform string. It copies the output of Class, and checks answers by W0. It aborts on S3, and on S1 or S2 for a state that has a draft.

Compare this with Game 12. There labels are independent and uniform for each state and pair $(j,P)$. By W2, a label that is first shown by Query is shown again only by Query, and the leakage names each repetition. Classes and refusals depend only on the books, the transcript and $\theta$. So the two differ only if Stop involves a state with no draft. The nullifier of such a state is independent of the view, so this has probability at most $N(N+2)2^{-(n-\ell)}$.

*Bounding Stop.* Suppose that an accepted segment triggers Stop, and take the first existing state $i$, of any account, with $nf_i=nf$. Let $E$ be the event that state $i+1$ exists, that the segment's $scm'$ is not that of any version of state $i$, and that

```math
scm'=H_{\mathrm{st}}(id,nxt_{i+1},cr',bal',i+1,fl',bl'),
```

where $(cr',bal',fl')$ are read from $`rec\oplus H_{\mathrm{rec}}(\rho_{i+1},scm')`$ and $`bl'=H_{\mathrm{bl}}(bk',ctx)`$. The reductions for Games 1 to 6 can test $E$ with their oracles. In Game 6, the function $f$ for this state and $ctx$ has been evaluated at most once, and its value was a released $scm'$. So $E$ needs a fresh value of $f$ to equal $scm'$, and $\Pr_6[E]\le 2^{-n}$. Hence $`\Pr_0[E]\le\varepsilon_{prg}+\varepsilon_{wi}+4\varepsilon_{prf}+2^{-n}`$.

Game 0 is an instance of Experiment A, and we show that there Stop implies $E$, outside Bad, Forge and Spr. S3 gives a collision in $\mathcal{C}$ by Lemma 3(a), and S2 is part of Spr. In S1 the extracted tuple is $(mk_i,id,i)$ for exactly one state, so the segment is $g_i$ on its chain. By Theorem 3(1), Sign was called for state $i$. So this state did not just start to exist, and the trigger is the segment itself. Theorem 3(1), R8 and R9 give the equation of $E$.

Suppose that $scm'$ were that of a version $V$ of state $i$. We show that all of $x$ then agrees with $V$, against S1. CR gives equal $cr'$, $bal'$, $fl'$ and $bl'$, and equal $ctx=(anc,sh,fee,k,lab,ver,\kappa)$. So the heights $h$ are equal, and by Lemma 3(c) so are the trees $CT_h$. Equal $sh$ gives equal effecting data, in which $nf$ names one segment, so the outputs and $vb$ agree.

Only $rec$ is left. If $i=0$, both have $p_0=0$ and $cr=cr_0$. Otherwise the leaf that $V$ opened is a leaf of this chain that opens to a state with $(id,i)$. By Theorem 2(1) there is one such position, with one opening, so again $p_0$ and $cr$ agree. By Lemma 3(c) and CR, the old bitmaps agree and the new bitmaps agree. So the sets of claimed positions agree, and R5 fixes their order. Then $rec$ agrees too.

So $E$ holds, and $\Pr_0[\mathrm{Stop}]\le\varepsilon_1+\Pr_0[E]$. In the sum, nine terms $`\varepsilon_{prf}`$ come from the games, four from $E$ and one from $\varepsilon_1$. The remaining terms are $N^2/2^{n+1}+2^{-n}+N(N+2)2^{-(n-\ell)}\le 2N^22^{-(n-\ell)}$. ∎

### What the class tells

An idle account hides among the lottery's winners. Suppose that one spend in a hundred is forced into class 1, and that the rest are young. About one young spend in 17 draws that class. So an observer who sees class 1 moves its odds that the spend was forced from 1:99 to 17:99.

In general, the *type* of a segment is $i=\max(fl,a)$, the class that it would have without the lottery, and type 0 is *young*. We allow for a share $\gamma$ of young segments that evade the lottery.

**Theorem 6 (what the class tells).** Fix $h$, and let $`\gamma<1`$ and all $\psi_j>0$. Let $\theta$ be the first draw for the payment, and let it be uniform and independent of the type and the decision to release, taken together. Let a young segment use $\theta$ with probability at least $1-\gamma$, whatever its value, and let any other segment use $\theta$ or no draw.

- (a) Outside Bad, class $k$ proves that $fl\le k$. A closed class also proves that $`h-c<2H_k`$, with $H_k$ as in Section 7.
- (b) For every type $i\ge 1$ and every set $S$ of classes, $\Pr[k\in S\mid i]\le\Pr[k\in S\mid 0]/((1-\gamma)\psi_i)$.
- (c) Seeing a class $k\ge 1$ multiplies the odds that the segment is not young by at most $1/((1-\gamma)\psi_k)$.
- (d) The lookups add nothing to this, in the following setting. In the ideal experiment, let the commands on the state be one Draft, one Class at $b$ with output $k$, one Query at $b$ for each pair of $\mathrm{Cov}(k,h)$ in a fixed order, answers to these, and one Release at $b$ with the same claims. The decision is now the decision to issue these commands, so attempts that end in a refusal count too. Let the hypotheses above hold given the transcript before the Draft, and let all checks other than W3 pass. Let the commands Block and Answer be chosen from the public transcript alone, and let all other leakage be independent of the type, given $k$ and the transcript so far. Then (b) and (c) extend from the class to the simulated transcript from the Draft on, given the transcript before it. This is the joint view of the chain and the table servers.

*Proof.* (a) Lemma 4 gives $fl\le k$ and $c\ge A_k(h)$, and $`h-A_k(h)<2H_k`$ by the choice of $H_k$.

(b) For $j\ge 1$, we have $\Pr[k=j\mid 0]\ge(1-\gamma)\psi_j$. For type $i$, the probability of class $j$ is 0 if $`j<i`$, at most 1 if $j=i$, and at most $\psi_j$ if $j>i$. So each ratio is at most $1/((1-\gamma)\psi_i)$, and we sum over $S$.

(c) Apply Bayes' rule, with the same denominator and a numerator of at most 1.

(d) The queried pairs depend only on $(k,h)$, no query repeats a pair, and a refusal depends only on the pairs and the public answers. So given $k$, each next item of the transcript has the same distribution for every type. Hence any event $E'$ of the transcript has $\Pr[E'\mid i]=\sum_j\Pr[k=j\mid i]\Pr[E'\mid k=j]$, and we apply the ratios term by term. ∎

Item (d) carries over to the real experiment with an additive term. Let $`\varepsilon_{sim}`$ be the bound of Theorem 5, and put $\alpha=1/((1-\gamma)\psi_i)$. Take two environments in the setting of (d), one for type $i$ and one for type 0, whose ideal public transcripts before the Draft have the same distribution. Let $E'$ be a test of the whole public transcript, with its queries counted in $Q$. Average (d) over the earlier transcript, and apply Theorem 5 to each environment, with the test as its bit. This gives $`\Pr[E'\mid i]\le\alpha\Pr[E'\mid 0]+(1+\alpha)\varepsilon_{sim}`$ in the real experiment. At $\gamma=0$ the factor $1+\alpha$ is about 18, 274 or 4,097 for types 1, 2 and 3.

### What still leaks

**Youth, and repeated observations.** The bound is one-sided, since class 0 proves a recent birth. It is also for one version of one spend. The odds multiply over segments that an observer can attribute to one account. Two versions with different classes under the same block root bound the state's age, and a reorganization can give the state a second draw.

**Evasion.** Our lottery can be evaded cheaply. A wallet pays its change as a note to a fresh account, and looks at that account's draw. If it has won, it draws again with a later note of negligible value, or starts with a genesis that claims nothing. This costs one output per payment, and about one extra transaction per win. And a wallet has reason to do it, because a winner gains nothing, looks idle, must download a cover and is easy to censor. (Censoring all classes above 0 stalls one young state in 16 at each step.) So we have no bound on $\gamma$. If nobody evades and honest traffic fills our caps, about half of a high class is forced. As $\gamma$ tends to 1, nearly all of it is. The same happens if young winners give up their payments, which is why Theorem 6 needs the decision to release to be independent of the draw.

**Lookups.** A server sees the time and the class of each burst of lookups, and a network address can tie the burst to a later segment. The server can also block a release by not answering. And a wallet has no private way to ask whether its state was spent in a period whose table is not yet registered.

**Retries and amounts.** An account has one live state, and all versions of that state share $nf$. So an adversary who censors one of our segments, and then asks a suspect to pay, sees a stall or the same nullifier if the suspicion is right. Spending a whole balance shows the burn to a payee who knew that balance. A sender of many tiny notes can push a wallet into a rare $\kappa$, unless the wallet ignores them.

**The host.** W1 and W2 rely on the host's memory, and cannot be enforced across several holders of $vk$. Whoever makes the proof sees the identifier, counter, balance, $p_0$, $lk$ and the claimed notes. It also sees which of the 42 sibling subtrees on each path of the claim map are empty, and so learns roughly when earlier notes arrived. Our theorems give no privacy against the host, or against a holder of $vk$.

## 9. A lower bound on memory against leakage

Could a cleverer filing rule hide the age for free? Call a set of entries that validators drop together a *store*, and suppose that a state of age $T$ is checked against only $K$ stores. Had it been spent at any earlier moment, that spend must have gone into one of those $K$. A few stores can cover so long a time only by staying open: for at least half of the earlier moments, the entry would have been held for $T/(2K)$ or longer. Everyone can see how long an entry is held. So either such spends stand out, or young entries are often held just as long, and that costs memory.

**The model.** Time is discrete, and the public history is fixed. Each store $\tau$ has a drop time $`cl(\tau)\in\mathbb{N}\cup\{\infty\}`$. A spend at time $x$ is filed in one store $\tau$, with $x\le cl(\tau)$. Validators hold its entry during $[x,cl(\tau))$ and never read it again. The entry's *residence* $cl(\tau)-x$ is public.

An old state is born at time 0, and $\sigma$ collects all its secrets and randomness. If it were spent at time $x$, it would be filed in the store $\mathrm{tab}(\sigma,x)$. Its spend at time $T$ is checked against a window of the last $w$ times, and against a set $S(\sigma)$ of at most $K$ stores, dropped or still held. We require *coverage*: $\mathrm{tab}(\sigma,x)\in S(\sigma)$ for all $`x<T-w`$. When these are the only checks, coverage is what it means to exclude double spends.

At each time, $\nu$ young entries are filed. Let $T-w=2Ky$ for an integer $y\ge 1$, and let $q(x)$ be the probability that a young entry filed at $x$ has residence at least $y$. The theorem's hypothesis has the form of differential privacy. It says that a long residence is not much more likely for the old state than for a young one.

**Theorem 7 (memory against leakage).** Let $\delta\le\frac{1}{2}$. If $`\Pr_{\sigma}[cl(\mathrm{tab}(\sigma,x))-x\ge y]\le e^{\epsilon}q(x)+\delta`$ for all $`x<T-w`$, then at some time the expected number of young entries held is at least

```math
e^{-\epsilon}\Big(\frac{1}{2}-\delta\Big)\frac{\nu(T-w)}{2K+1}\ \ge\ e^{-\epsilon}\Big(\frac{1}{2}-\delta\Big)\frac{\nu(T-w)}{3K}.
```

*Proof.* Put $z=T-w$, and fix $\sigma$. A store gives a residence below $y$ only at the times $x$ with $`cl-y<x\le cl`$, and there are at most $y$ of these. By coverage, at most $Ky=z/2$ of the times $`x<z`$ have a residence below $y$. Averaging over $\sigma$ and using the hypothesis gives $`z/2\le e^{\epsilon}\sum_{x<z}q(x)+\delta z`$.

Let $Y(t)$ be the sum of $q(x)$ over the $`x<z`$ with $`x\le t<x+y`$. In expectation, at least $\nu Y(t)$ young entries are held at time $t$. Each $x$ is counted for $y$ values of $t$ in $[0,z+y)$, so some $t$ has $Y(t)\ge\frac{y}{z+y}\sum q(x)=\frac{1}{2K+1}\sum q(x)$. ∎

For other values $T-w>2K$, the theorem holds with the largest multiple of $2K$ below $T-w$ in its place, since coverage and the hypothesis also hold for fewer times $x$.

The proof counts only young entries that were filed between the old state's birth and time $T-w$. Let $M$ bound the expected number of these that are held at any one time. At $\delta=0$, the theorem then forces a factor $e^{\epsilon}\ge\nu(T-w)/((4K+2)M)$.

Our classes fit the model with $w=0$, with anchor heights as times, and with one store for each class and period. Fix the top class $J$. Take a state in the tree with floor 0, so that its drawn class $\omega$ is settled. For a closed class $k$, let the state be born at a boundary of class $k$, and let $T=2H_k$. By Lemmas 4 and 1(a), a spend of it is filed in $(j,P_j(c))$ or $(j,P_j(c)+1)$, where $j=\omega$ if $\omega>k$, and $j\le k$ otherwise. So $K=2(k+1)$. For the open class, let the state be born at a boundary of class $J-1$. Then $K=2J+1$, and $T$ is free.

At the parameters of Section 11, [a script](../../code/sets/generational-nullifiers/params.py) compares the bound with the least factor for which our lottery meets the theorem's hypothesis. That factor is $1/\phi_k$ in each row. It is attained at a time $x$ when the old state is forced into class $k$, and only classes $k$ and above, which a young state draws with probability $\phi_k$, give a residence of $y$ or more. For the row at 40 years, such times lie late in a period of class 2.

| Class $k$ | Age $T$, in years | $K$ | $M$ | Least factor that Theorem 7 allows | Our factor, $1/\phi_k$ | Ratio |
|-|-|-|-|-|-|-|
| 1 | 0.3 | 4 | $`4.3\,\nu H_0`$ | below 1 | 16 | |
| 2 | 5 | 6 | $`6.2\,\nu H_0`$ | 3.2 | 256 | 81 |
| 3 | 40 | 7 | $`7.1\,\nu H_0`$ | 19 | 4,096 | 214 |
| 3 | 80 | 7 | $`8.1\,\nu H_0`$ | 34 | 4,096 | 122 |

Here $M$ counts the young entries of every class, assuming that nobody evades and that miners ignore the class when they choose segments. It grows with $T$ because it includes only winners filed since the birth: class 2 takes five years to fill, and the open class never stops growing. Charging all the memory that the caps allow raises the three ratios to 134, 362 and 211. The bound is vacuous for class 1 and weak for the others, so it leaves room for a better lottery.

It also says nothing about schemes that put a spend into further tables, which validators never hold. [Routed nullifiers](routed-nullifiers.md) do that, with a third party who proves the larger tables correct. The next section does it with no such prover.

## 10. The ladder: streaming history back to validators

In the classes, each spend goes into one table, and the choice of that table leaks the age. The ladder makes no choice. It files every spend at every time scale, with periods that double from each *level* to the next. All of history can then be tiled by a few tables, short for the recent past and long for the distant past, and every proof with a given anchor opens the same ones. Suppose again that the shortest period is one day. On day 25, validators hold days 24 and 25, and every proof opens six tables: days 0 to 7, days 8 to 15, days 16 to 19, days 20 and 21, day 22 and day 23.

So far this is the design of routed nullifiers, with a doubling schedule and one nullifier per state. What differs is how validators get the root of a long table, when they have long since dropped most of its entries. Each validator keeps a short private fingerprint of the keys as they arrive. After the period ends, any server streams the keys back in sorted order, and the validator checks the fingerprint while it hashes the stream into a root. This is an *offline memory check*, a technique of Blum et al. (FOCS 1991) that [Setty, Angel, Gupta and Lee](https://eprint.iacr.org/2018/907) adapt to verifiable storage.

### Construction

The levels are $`j=0,\ldots,J^{*}-1`$. The boundaries $B_j$ are the positive multiples of $H_j=2^jH_0$, and we need $`G<H_0`$. Put $`A_{J^{*}}=0`$. The tiling $\mathrm{Lad}(h)$ is the set of pairs $(j,P)$ whose period lies in $`[A_{j+1}(h),A_j(h))`$. There is no class, floor, birth, lottery, burn, registry or rule C5, and $`id=H_{\mathrm{id}}(nxt_0)`$.

- **Filing, in place of R3.** A segment publishes $\mathrm{lab}(j,P_j(h))$ for every level $j$, and is filed in every $(j,P_j(h))$. Tables are as in Section 2.
- **Absence, in place of R4.** The anchor lists $(j,P,l,d,rt)$ for each pair in $\mathrm{Lad}(h)$. In each of these tables, the proof gives a gap witness for $`[\mathrm{lab}(j,P)\,\Vert\,nf]_n`$.
- **Retention.** An entry holds the anchor height, the label of level 0 and the nullifier. Entries are retained as in class 0, and C3 compares a nullifier with every retained entry. Validators build the tables of level 0 from these entries.
- **Fingerprints.** Each validator draws a private uniform $\xi$ from a field $\mathbb{F}$ into which keys embed injectively. For each unfinished table of level $j\ge 1$, it keeps the number of filed keys, and the product of $\xi-u$ over the filed keys $u$. It keeps older values for as long as a reorganization might need them.
- **Streams.** Between heights $`\mathrm{en}_j(P)+G`$ and $`\mathrm{en}_j(P+1)`$, the validator reads the sorted keys of that table from any server. It checks their order, number and product, and computes the root in $O(d)$ memory.

**Lemma 6 (streams).** If tables have at most $M$ keys and a validator checks $z$ streams, then it accepts a false one with probability at most $zM/\lvert\mathbb{F}\rvert$.

*Proof.* A true stream always passes. Consider an ideal validator that rejects every false stream. Its behavior does not depend on $\xi$, so in its run each of the $z$ streams and the true table are independent of $\xi$. The real validator departs from this run only by accepting a false stream. A false stream that is sorted and has the right length is a different multiset. So the two products are different monic polynomials in $\xi$ of equal degree, and they agree at fewer than $M$ points. ∎

**Theorem 8 (the ladder).**

- (a) The periods in $\mathrm{Lad}(h)$ partition $[0,A_0(h))$, and each level below the top has at most two of them. Each has $`\mathrm{en}_j(P+1)\le h`$, so its table is due by height $h$.
- (b) For a validator that accepts no false stream, Theorems 1 and 2 hold outside Bad. So against one validator that checks at most $z$ streams, for tables of at most $M$ keys, the adversary wins either game with probability at most $\varepsilon_0+zM/\lvert\mathbb{F}\rvert$. For several validators the last terms add.
- (c) A validator retains at most $\nu(2H_0+G)$ entries.

*Proof.* (a) Write $P_j$ and $A_j$ for the values at $h$. Below the top level, $`P_j\in\{2P_{j+1},2P_{j+1}+1\}`$. If $`P_{j+1}=0`$, then $`A_j=A_{j+1}=0`$. Otherwise $`(A_j-A_{j+1})/H_j=P_j-1-2(P_{j+1}-1)`$, which is 1 or 2. At every level, both ends of $`[A_{j+1},A_j)`$ are multiples of $H_j$, so the periods tile it. And $`\mathrm{en}_j(P)\le A_j`$ gives $P\le P_j-2$.

(b) By the first part of the proof of Lemma 4, two segments that consume one instance have the same $nf$ and $lk$. We use the notation of Theorem 1. If $h_1\ge A_0(h_2)$, then $h_1\ge A_0(\max(t_2-G,0))$, so entry 1 is retained and C3 rejects segment 2. Otherwise (a) gives a pair $(j,P)$ in $\mathrm{Lad}(h_2)$ with $P=P_j(h_1)$. Entry 1 is filed there, and was mined at $`t_1\le h_1+G<\mathrm{en}_j(P)+G`$. So its key is in the table, and the gap witness of segment 2 contradicts Lemmas 2 and 3(a). The proof of Theorem 2 uses only Theorem 1, R1, R5 to R8 with no burn, and C4.

(c) This is the argument of Theorem 4(1). ∎

### A sketch of privacy

A segment publishes labels with $P=P_j(h)$, and looks up labels with $P\le P_j(h)-2$. The tables that it looks up, and its circuit, depend only on $h$. So we conjecture that Theorems 3 and 5 carry over with $k$ and $\theta$ removed, which would leave no leak of age. One link would remain. A version that is released and never mined has shown one label per level, and so can be tied to as many as $`J^{*}`$ later lookups.

### The ladder against the classes

The ladder is a design on paper. We [compute](../../code/sets/generational-nullifiers/params.py) its costs for 50,000 transactions per second over 40 years, with $`J^{*}=11`$ levels and the ternary trees and other parameters of Section 11. Its circuit is counted from that of class 0. The draw goes, ten more labels take a call each, and they lengthen the public input and the context by a call each, which makes 347 calls. A table then costs its depth plus three calls, for its entry in the anchor, the label and the leaf.

| | Classes | Ladder |
|-|-|-|
| Validators hold | 6.3 TB, and 32 GB more per year | 1.57 TB |
| Validators read from servers | nothing | 320 bytes per transaction, or 17 MB per second while all streams are due |
| Segment, without proof or memo | 195 bytes | 244 bytes |
| Hash calls, without the signature | 336 to 555, by class | up to 773 by year 5, and 953 by year 40 (22 tables) |
| Mean lookups per transaction, years 5 to 40 | 3 to 8 | 12 to 17 |
| Workload | must fit the caps | any |
| Leak of age | Theorem 6 | none, we conjecture |

The ladder really does escape the lower bound. Within the first 40 years, or $T=2^{12}H_0$, a spend is checked against at most 22 tables and the two retained periods, so $K=24$. With no leak ($\epsilon=\delta=0$), Theorem 7 would then demand about $`42\,\nu H_0`$ entries. The ladder holds $`2.5\,\nu H_0`$, and how long it holds an entry does not depend on the state.

The price is that consensus now depends on an archive. No anchor can be formed unless some server delivers sorted history on time. Servers must keep nullifiers and all their labels, 137 TB per year, for up to 20 years. The top level's tables, 50 TB per year, must be kept forever, since every spend opens them. Servers also sort each entry ten more times, into tables of up to 500 TB, and validators hash each key ten more times. A validator that joins late must reread the blocks of all unfinished tables, or trust a checkpoint. With the classes, validators never wait for a server.

## 11. Parameters and costs

We take blocks of 75 seconds, with one segment per transaction and $N_b=2\nu$ leaves per block. The periods are $H_j=16^jH_0$ with $H_0=4096$ (3.6 days, 57 days and 2.5 years), the top class is $J=3$, and $G=\Delta=2048$. The lottery has $\phi_j=16^{-j}$. Each high class is capped at twice the lottery's share, $\nu_k=\lceil 2\psi_k\nu\rceil$, with $\psi_k$ taken at $J=3$. Figures are for profile P1 unless we say otherwise, and [one script](../../code/sets/generational-nullifiers/params.py) computes the memory, sizes and lookups.

### Memory

An entry takes 41 bytes: 32 for the nullifier, 5 for the label and 4 for the anchor height, with one store for each class. In P2 it takes 57. Theorem 4(1) then gives these bounds. They count raw entries, without indexes, space for sorting or a margin for reorganizations.

| | 100 transactions per second | 50,000 transactions per second |
|-|-|-|
| Segments per block, $\nu$ | 7,500 | 3,750,000 |
| Caps $\nu_1$; $\nu_2$; $\nu_3$ | 879; 55; 4 | 439,454; 27,466; 1,832 |
| Class 0 | 3.1 GB | 1.57 TB |
| Class 1 | 4.8 GB | 2.40 TB |
| Class 2 | 4.7 GB | 2.36 TB |
| All closed classes | 12.7 GB (17.6 in P2) | 6.3 TB (8.8 in P2) |
| Growth of the open class, per year | 0.07 GB | 32 GB |
| A window of two epochs, for comparison | about 18 GB | about 9 TB |

The last row uses [our estimate](../../conventions.md#costs) that a Tachyon payment with two inputs and three new notes publishes about 0.3 kB of nullifiers and commitments.

The bound is hard, but it serves only workloads that fit the caps. At full load the lottery takes half of each cap, which is 2.4 of the 6.3 TB. That leaves 5.9%, 0.37% and 0.024% of traffic for forced spends. An account is forced into class 1 after 4 to 7 idle days, and into class 2 after 57 to 114. If just under a fifth of all spends were forced into class 1, or just over 1% into class 2, raising that cap would use up our whole advantage over the window.

The shares depend on the workload, and [a simple model](../../code/sets/generational-nullifiers/params.out) shows how active the accounts must be. If each spends at random times, as a Poisson process, the caps need about 200 spends per account-year. At the high load, that traffic occupies 5.0 of the 6.3 TB. At 100, 52 and 12 spends per year the caps must rise, and the traffic occupies 8.1, 12 and 40 TB.

A small chain can put all this off. At 100 transactions per second, a single class takes 7.7 years to reach 1 TB, and leaks no age until a second class is added. Its long first period is then held through the next one, and needs a deeper table.

### Segments and circuits

Sections 2 to 4 use binary trees. Lemma 3 holds for any arity, and [our circuit](../../code/sets/generational-nullifiers/circuit/) for R0 to R9 uses ternary trees, since one call can hash three children. A position has 32 ternary digits, coded in 64 bits: 9 for the epoch, 8 for the block within it and 15 for the index, which allows 14 million leaves in a block. Each digit of a path takes two bits, and the circuit refuses their fourth value, which would name a position that the tree does not have. The claim map has depth 27 and leaves of 243 bits, and the registry has depth 11. A table's leaf holds three keys, the last of which it shares with the next leaf, and depth 22 suffices for the largest table that the caps allow ($3.0\cdot 10^{10}$ keys). The anchor hashes the schedule as a chain, with one call per class, which a proof opens only as far as its class. The link of class $j$ holds the next threshold $`\phi_{j+1}`$ in place of $\phi_j$, or 0 if $j=J$. So a proof for class $k$ shows that $\theta$ is not below that value, and a state that draws a higher class cannot take a lower one. A label overwrites the leading bits of the nullifier to form a key, which is the rule of Section 2 for another order of the nullifier's bits. The figures are for three claim slots and one payee.

| | Binary trees ([model](../../code/sets/generational-nullifiers/model/counts.py)) | Ternary trees ([circuit](../../code/sets/generational-nullifiers/circuit/counts.out)) |
|-|-|-|
| Hash calls in class 0, without the signature | 495 | 336 |
| Calls for each class above | 110 | 73 |
| Calls for each claim slot | 140 | 92 |
| Segment, without proof or memo | 187 bytes | 195 bytes |
| A server's answer to one lookup (two leaves with their paths) | 2.4 kB | 3.0 kB |

Of a segment's bytes, $nf$, $cm$ and $scm'$ take 32 each, $vb$ and $fee$ 8 each, $h$ 4, $ver$ 1, and the class and label 6. The rest is the recovery record, of 64 or 72 bytes. Each further output adds 32 bytes, and with ternary trees each further claim slot adds 8. For $\kappa=16$, 128 and 1,024 a segment takes 299, 1,195 and 8,363 bytes, and we [count](../../code/sets/generational-nullifiers/scale.py) about 1,540, 11,900 and 94,700 calls in class 0 without the signature. The proofs below are for $\kappa=3$ only.

**The signature.** The theorems hold for any scheme $\Sigma$ that meets SIG, and a device that holds only a seed needs one that is good for $2^{64}$ messages. [The 640-call hypertree signature](../signing/ladder-hypertree-signatures.md) is sized for that. The standard choice, SLH-DSA-128s, takes about 4,000 SHA-256 compressions in a circuit, by the estimate of [Setty](https://eprint.iacr.org/2026/1656). Both have 128-bit tree nodes.

A device that counts its signatures under each key, across copies and restores, and stops at a limit can use a cheaper, *limited-use* scheme of 172 calls, made of 256 few-time keys that each have 22 trees of 512 leaves. A hash of the message, the public key and a randomizer picks the few-time key and its leaves. The signer derives the randomizer from its secret and the message, so a host cannot steer the choice. Every signature reveals some leaves. We [compute](../../code/sets/generational-nullifiers/signature_bits.py) that after 768 signatures under one public key, these suffice to forge on a random message with probability $2^{-131}$, and after $2^{14}$ with probability $2^{-64}$. A forger can try one message after another, so these figures are also its bits of security for one key against classical search, and quantum search halves them. A forger that can choose among many keys attacks the one whose signatures have revealed the most, and needs less work. Among $2^{30}$ public keys with 768 signatures each, some few-time key has signed 21 messages or more with probability 0.93. Its public key then has about 110 bits against classical search. By $2^{20}$ signatures under one key no security is left, so a device that holds only a seed cannot use the scheme.

**Proofs.** We prove the circuit in [our hiding proof system for BLAKE3 circuits](../zero-knowledge/hiding-binary-iop.md), at a round error of at most $2^{-128}$ and with seeded randomness. [The times](../../code/sets/generational-nullifiers/circuit/bench.out) are for one core of a Xeon Platinum 8488C.

| Signature | Class | Calls | Proving | Proof | Verifying |
|-|-|-|-|-|-|
| Hypertree | 0 | 976 | 0.14 s | 76 kB | 3.0 ms |
| Hypertree | 3 | 1,195 | 0.16 s | 79 kB | 3.2 ms |
| Limited-use | 0 | 508 | 0.11 s | 66 kB | 1.9 ms |
| Limited-use | 3 | 727 | 0.12 s | 71 kB | 2.0 ms |

The circuit's hash is one BLAKE3 compression with data in the key as well as the message, which makes room for the three children. So CR becomes [free-start collision resistance](../short-proofs/blake3-leaf-proof.md) of the compression function, where the attacker also chooses the key. That is more than collision resistance of BLAKE3. The prover also uses this function as its random oracle, whereas the extraction bound of Section 1 needs an oracle on which the relation does not depend.

**Aggregation.** At 50,000 transactions per second, unmerged proofs would send each validator 3.8 GB per second. The same prover [merges](../../code/sets/generational-nullifiers/circuit/merge.out) 16 proofs of class 0 in 1.3 s, and 8 such merges in 1.6 s, which comes to about 0.09 s of one core per transaction. Two more steps, of 3 s together, give a block proof of 52 kB that verifies in 15 ms. At this load, with further merges of eight up to a whole block, we [compute](../../code/sets/generational-nullifiers/params.out) about 4,700 cores for merging. Such a block takes seven levels of merging and the two last steps. So the recursion has depth nine, against four in our run, and one path through it [takes](../../code/sets/generational-nullifiers/scale.out) about 14 s. There is one circuit for each class, number of claim slots and number of outputs, so a block that mixes these needs a first merging step for each.

### Validators, servers and wallets

**Validators** build the tables and the commitment tree. Sorting and hashing a table of $5\cdot 10^7$ keys in memory [takes](../../code/sets/generational-nullifiers/table-build/) about 180 ns per key, which would be 1% of one core at 50,000 transactions per second. But at that load a class-0 table has about 490 GB of keys, and the largest table 950 GB, so the sort has to run on disk, and the 1% is only a floor. A validator that joins late needs the retained entries authenticated, perhaps by one hash chain for each retained pair $(j,P)$ under the block header.

**Servers** keep the tables and the segments forever. At the two loads, that is 0.1 and 50 TB of tables per year, and 0.6 and 308 TB of segments.

**Wallets** look up every table of their cover (Section 8). Class 0 needs no lookup. A cover has at most 30 tables in class 1 and 540 in class 2, or 0.1 and 1.6 MB of answers. In class 3 it has 110 tables for each year of the chain, or 7 MB at year 20. From year 5 to year 40, the lottery alone makes the mean 2.9 to 3.8 lookups per transaction, and full caps double that.

A wallet also needs paths in the commitment tree. It can download all block roots, which is 13 MB per year. But the position and the path within a block, for its state and for each note that it claims, must come by private information retrieval. So a spend that claims anything makes two or more retrievals, and recovery needs private retrieval by nullifier too. This service has its own assumptions and costs, which our figures leave out. Fetching all of a block's leaves instead takes 0.5 or 240 MB at the two loads, and reveals the block.

### Generic security bounds

Take $N=2^{45}$, which is 22 years at 50,000 transactions per second, and let all hashes be ideal. The table [gives](../../code/sets/generational-nullifiers/params.py) the number of queries at which each of four terms in our theorems reaches 1. The classical figures for SPR and KS come from Section 1, with proofs checked directly and $`\varepsilon_{rbr}=2^{-128}`$ in P1 or $2^{-256}$ in P2. The quantum figure for SPR is an estimate from the search bound $8(Q+1)^2N/2^{n-\ell}$. For KS it comes from the assumed bound of Section 1, before constants. The rest are the standard generic bounds.

| Term | P1, classical | P1, quantum | P2, classical | P2, quantum |
|-|-|-|-|-|
| CR | $2^{128}$ | $2^{85}$ | $2^{192}$ | $2^{128}$ |
| SPR | $2^{171}$ | $2^{84}$ | $2^{299}$ | $2^{148}$ |
| 14 PRF terms, with $2^{48}$ keys | $2^{204}$ | $2^{99}$ | $2^{332}$ | $2^{163}$ |
| KS, for all $N$ proofs | $2^{127}$ | $2^{41}$ | $2^{191}$ | $2^{105}$ |

In P1 the quantum bound on extraction is vacuous at this scale. The union bound over all proofs cuts $2^{64}$ queries to $2^{41}$, while merely making the proofs takes over $2^{66}$: each of the proofs timed above [takes](../../code/sets/generational-nullifiers/scale.py) 2.3 to 2.8 million, in its trees and grinding. Theorem 2 of [the BLAKE3 wallet proof](../short-proofs/blake3-leaf-proof.md) avoids the factor $N$ for its own format. But it reaches 1 at $2^{62.3}$ queries, so it too is vacuous once the provers' queries are counted.

The same queries set a floor under the classical bound of Section 1. In P1 they [make](../../code/sets/generational-nullifiers/scale.out) $`Q'\varepsilon_{rbr}`$ more than $2^{-62}$, so with this bound $\varepsilon_0$ stays above that at this $N$. Theorem 5 of the BLAKE3 wallet proof avoids the floor for its own format and provers with true randomness, since it does not charge the round error for honest provers' queries. It extracts only for statements that no honest prover was asked to prove, and for the others the request holds a witness.

At 50,000 transactions per second the proofs also have to be merged, which the row for KS does not cover. Theorem 7 of [the hiding proof system](../zero-knowledge/hiding-binary-iop.md) assumes an extraction error for each proof in a tree of merges, and adds them up. If each is the classical bound of Section 1, the wallets' queries alone put the sum over all blocks above $2^{-17}$, and it reaches 1 at about $2^{83}$ queries. That page also cites models of recursion that avoid this factor.

The signature's term $`\varepsilon_{sig}`$ depends on the scheme. The schemes above all aim at 128 classical bits, the limited-use one for one key and up to 768 signatures, so P2 would need a larger one. For $2^{30}$ keys and random oracles, Theorem 6 of [the hypertree signature](../signing/ladder-hypertree-signatures.md) gives at most $1.006(Q+3)2^{-128}+2^{-80.8}$, and a quantum bound that stays below 1 up to $Q=2^{62.9}$. That is well under the quantum figures of P1 for CR, SPR and PRF. The additive term grows as the square of the number of keys, and the sharper form that the theorem gives for classical queries holds up to $2^{40}$ keys. A fresh key for each of $2^{45}$ states would raise the term to $2^{-50.8}$, and the factor 1.006 to over 3. Since our circuit computes the real hash, the statement that applies is Theorem 7 there. For $2^{30}$ keys and random functions, its three scheme-specific terms come to $2.22\cdot 2^{-128}$ per classical query plus $2^{-79.2}$.

The statistical term of Theorem 5 is $2^{-125}$ in P1. If the prover's randomness is truly uniform and used once, Theorem 4 of [the hiding proof system](../zero-knowledge/hiding-binary-iop.md) bounds $`\varepsilon_{wi}`$. For our proofs it gives $2^{-118.8}$ for one attempt and $2^{-96}$ for $2^{45}$ attempts, at about 11 MB of randomness each. With seeded randomness, hiding rests on a pseudorandom function as well.

## 12. Related work, Lean and code

**Accounts.** Ours are those of Shielded CSV, by [Nick, Eagen and Linus](https://eprint.iacr.org/2025/068): a hidden state with a balance, one nullifier per state, and a private set of spent coins that is keyed by position on chain. We put the proofs on chain. Hidden account states with nullifiers also appear in Platypus, by [Wüst, Kostiainen, Delius and Capkun](https://eprint.iacr.org/2021/1443), and in DART, by [Sarencheh, Khoshakhlagh, Kavousi and Kiayias](https://eprint.iacr.org/2025/239). Accounts that pay by publishing a receipt, which the payee later collects, appear in BlockMaze, by [Guan et al.](https://eprint.iacr.org/2019/1354), and Veksel, by [Campanelli and Hall-Andersen](https://eprint.iacr.org/2021/327). In both, collecting reveals a serial number or tag. In Bonsai, [O'Grady, Meier and Policharla](https://eprint.iacr.org/2026/1987) use a payment's ledger position as a private nullifier, much as our claim map does. There an observer sees which account acts, and validators store one commitment per account and no nullifiers at all. [Daix-Moreux and Zhang](https://eprint.iacr.org/2026/634) derive nullifiers from positions, and have an aggregator keep them in a tree.

**Forgetting spends.** [Zerocash](https://eprint.iacr.org/2014/349), Sapling and Orchard keep every nullifier. The two ways of pruning closest to ours are those of the opening: the evolving nullifiers of [Bowe and Miers](https://eprint.iacr.org/2025/2031), and the wallet's proof of absence from every period, which the Bonsai paper describes. That paper also recalls, citing Schoenmakers, that ecash coins can expire so that their spent records can be dropped. A closed class expires in the same way, but here the funds move up a class, so their owner can stay offline. Other ways to shrink the set include the mutator sets of [Szepieniec and Værge](https://eprint.iacr.org/2023/1208), the anonymous tickets of [Dachman-Soled et al.](https://eprint.iacr.org/2024/1139), and the fixed bins of [Cachin and Wicht](https://eprint.iacr.org/2025/1124), which are pruned once they are used up. [Cachin, Lehnherr, Villacis and Wicht](https://eprint.iacr.org/2026/1503) study the synchronization that a ledger of constant size requires. [Christ and Bonneau](https://eprint.iacr.org/2022/1478) prove a different trade from that of Theorem 7, between validators' state and how often users must update their proofs.

**Extraction.** [Chiesa and Fenzi](https://eprint.iacr.org/2024/724) treat extraction from many hash-based proofs with a classical random oracle. [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834) and [Chiesa, Di, Hu and Zheng](https://eprint.iacr.org/2025/2166) treat extraction against quantum queries.

**Lean.** [The Lean files](../../lean/sets/generational-nullifiers/) prove Theorem 1 (`no_double_spend`) and Theorem 2 (`ledger_gn`, with `nf_unique` for the counters) on one chain, taking each segment's witness as given. The model has floors, both table slots, the restricted lookup of C3, and tables built from retained entries. Hashes are arbitrary functions with no collision on a set of calls, as in Section 5. Trees and tables are sets, a leaf holds a state or a note in place of its commitment, values are unbounded integers, and a segment reads the true schedule at its anchor. The files also prove Theorem 3(1) with unforgeability as a hypothesis (`auth`, `auth_effect`), the counting step of Theorem 4(2) on sequences of heights, and Theorem 7 for finitely many secrets. A chain at the parameters of Section 11, with a toy hash on 256-bit digests, meets the hypotheses. At the same parameters a double spend passes without the test $c\ge A_k$, the second table slot, the limit on an anchor's age or C3 (`rule_needed`).

**Code.** [The code](../../code/sets/generational-nullifiers/) has the circuit of Section 11, whose tests show for each of its checks an invalid segment that only this check refuses. It also has a model of the ledger and the wallet, with real BLAKE3, ideal proofs and a fixed top class. The model omits the caps (C5), the cover (W3) and the comparison $\mathrm{ht}(p_1)\ge\beta$ of R3, none of which Theorems 1 and 2 use. Searches on this model, and on small abstract schedules of [the classes](../../code/sets/generational-nullifiers/model/test_classes.py) and [the ladder](../../code/sets/generational-nullifiers/params.py), find no double spend. The abstract searches do find double spends when a table slot is removed or retention is shortened.
