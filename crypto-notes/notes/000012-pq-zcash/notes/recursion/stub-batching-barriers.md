# Lower bounds on the stub that each prover leaves in a batch

[Tachyon](../../01-tachyon.md), the proposed next protocol for Zcash, merges the proofs of many wallets into one short proof by recursion. A recursive circuit computes the Fiat–Shamir hash of the proofs that it checks, and so [leaves the random-oracle model](../../07-recursion.md). Suppose that we want to stay in that model, and keep the hash, a random oracle $G$, out of every circuit. How little can a batch keep from each prover?

Take a three-move proof of a statement $x$. The prover's first move is a digest $d$, and its challenge is $G(x,d)$. An *aggregator* collects such proofs from $n$ provers, one *message* from each, and shows in a single *batch proof* $\pi$ that all the responses fit their challenges. It cannot show that the challenges came from $G$. The verifier has to compute them itself, so it needs every $d$. We call what a batch keeps from each message its *stub*, and write $\sigma$ for the stub's length in bits.

Could a clever scheme name each oracle input with a stub of only 20 bits? Consider how such a proof is shown to be zero-knowledge. The simulator picks the challenge first, fakes the rest, and *programs* $G$ to give that challenge at $(x,d)$. A verifier that never queried this point would accept the fake under the true oracle as well, and anyone could forge. So the verifier must query it. But then an observer who knows $x$ can try all million stubs, querying the points that they name before the proof is made and again afterward. One answer changes, and the simulation is exposed. With this kind of simulator, the stub must be too long to search.

## What we find

Our first two bounds extend this argument to schemes that may use any other cryptography. They assume a *local* simulator, one that works with honest public parameters and programs an explicit list of points as it makes the message. They also assume that statements are hard to prove without a witness, and that an observer sees each statement before its message is made.

Theorem 1 allows any verifier. The bits that name a point could then sit in the batch proof, so the theorem bounds the stub together with its share of that proof, $\sigma+|\pi|/n$. Take 128-bit privacy, meaning that time $t$ tells real from simulated with advantage at most $t/2^{128}$. For a full block of 910 messages in a fixed order, with the parameters of Section H, we [compute](../../code/recursion/stub-batching-barriers/stub_floors.py) a lower bound of 83.7 bits per message. A batch proof of 10 kB meets this by itself. The theorem says something about the stub alone only in larger batches: from about 5,000 messages beside a 51 kB proof, or 13,200 beside a 133 kB one. If the proof stays that size, the bound on the stub reaches 75 bits at $2^{18.25}$ messages in the first case, and nearly 74 bits at $2^{19.5}$ in the second.

Theorem 2 treats *separated* schemes, in which the verifier derives each prover's points from that prover's statement and stub alone, as in our example. It bounds the stub itself. At 128-bit privacy the bound is 124 bits, if the derivation makes eight queries and privacy holds against attackers who are limited only in their queries.

Other simulators can escape both theorems, but a short stub still has a consequence, because it can be guessed. Theorem 3 takes a separated scheme of the Fiat–Shamir kind, with any simulator that does not rewind and works for every fixed witness. It turns the scheme into a non-interactive zero-knowledge argument (NIZK) that uses no oracle at all. The soundness bound loses a factor of $2^{\sigma}$, or more if the prover grinds for proofs of work. So whoever builds such a scheme with a short enough stub has also built a weak form of NIZK, good for one statement that is fixed in advance. In general that is no impossibility, since LWE gives NIZKs. Theorem 4 applies the same guess to the digests of single rounds.

Shielded payments may escape Theorems 1 and 2 in another way. Their statements hold fresh commitments that nobody sees before the message, so the statement itself can supply the unpredictable bits. That case is open, and Section D lists it with the others.

The bounds are small in bytes: 83.7 bits is about 10.5. Tachyon is recursive and so outside the model. We [count](../../code/shared/tachyon-sizes) 17.7 kB for its final proof, which is 20 bytes per payment in a full block, beside the payments' own data. Our [hash-based merging scheme that keeps the oracle out of its circuits](keeled-escrow-nodes.md) keeps much more than the bounds ask. In full batches of 8,192 it leaves 181 to 183 bytes per payment on chain, plus a few for bookkeeping, though 85 of them also carry the sender's own data. That is for a classical soundness bound of about 100 bits on the proofs alone, and an upload of about 2.6 MB.

The second half of the page has two lattice constructions that use fewer challenges. Neither shortens a stub.

The *block fork* (Sections E and F) is an extractor. When a lattice proof combines many committed vectors under random challenges, the vectors that an extractor recovers are fractions, and a later round normally keeps their denominators in check. Theorem 5 shows that one round of Gaussian challenges already forces a short common denominator, unless the extractor solves Module-SIS. We estimate that this adds 6 to 7 bits to the Module-SIS norm bound. The theorem covers one fold, without zero knowledge, so it saves no digest in a stub.

The *ticket* (Section G) moves the challenge out of the message. A wallet registers a commitment to random masks in advance, with a zero-knowledge argument of knowledge, and its later message uses no oracle. With that argument taken as a black box, Theorems 6 and 7 prove soundness from Module-SIS and collision resistance, and statistical hiding of the witness by a ticket's commitments and one message, given a uniform commitment key, true randomness, suitable Gaussian widths, and norm bounds that a fresh ticket almost never exceeds. With the registration in view, hiding holds only against the attackers that the argument resists. A second use can expose bits of the witness, such as a spending key (Section G4). A message for 74 BLAKE3 calls takes 1.8 to 2.5 MB, batching is open, and the registry keeps 32 bytes per message, which is more than the bounds ask of a stub.

Where a result on this page limits the attacker's resources, the attacker is classical, with three exceptions. Remark (iii) of Section B uses quantum queries, the results of Section C also cover quantum attackers, and Theorem 4 also covers quantum queries.

## A. The model

Logarithms written $\log$ are to base 2. As a base of powers and in $2\pi e$, $e$ is Euler's number. Time is counted in units of one oracle query, and answering a query from a privately sampled table costs the same as asking it. Attackers are non-uniform. Letters are local to Sections A–D, to E–F and to G, and Section H uses the letters of the result that it evaluates.

### Batch schemes

The oracle $G$ is a uniformly random function on a finite set of *points*. Public parameters $pp$ are drawn from a fixed distribution without $G$, and $\mathcal{R}$ is a relation that does not mention $G$. A *batch scheme* consists of three oracle algorithms.

- The prover outputs one message $m\gets P^G(pp,x,w)$.
- The aggregator outputs a batch proof and stubs, $`(\pi,s_1,\ldots,s_n)\gets\mathrm{Agg}^G(pp,(x_i,m_i)_{i\le n})`$. Each stub $s_i$ has $\sigma$ bits, and $\pi$ has $|\pi|$ bits. We call position $i$ a *slot*, and slots keep their input order.
- The verifier $`\mathrm{Ver}^G(pp,(x_i,s_i)_{i\le n},\pi)`$ may be randomized, and asks at most $q_V$ queries.

Nothing else is assumed, so the algorithms may use any structured hardness, in any way.

Instances come from a distribution $\mathcal{D}$, which samples $(x,w)\in\mathcal{R}$ without $G$ and independently of $pp$. The string $w$ may include a wallet's seed, and $P$ may be deterministic given $w$. The *completeness error* $c$ bounds the probability that Ver rejects an honest batch of $n$ independent samples of $\mathcal{D}$.

### Acceptance without a witness

The forger in our argument proves a true statement whose witness it lacks. So we let $\varepsilon_0(t)$ bound, for each slot $i$ and each time-$`t`$ algorithm $A^G(pp,x)$ with $(x,w)\gets\mathcal{D}$, the probability that $A$ outputs a batch with $x_i=x$ that $\mathrm{Ver}^G$ accepts. We call this the *witness-free game*. It is hard to win if the scheme is an argument of knowledge and witnesses are hard to find.

**Lemma (from extraction).** Suppose that for each such $A$ an extractor that also receives $x$ runs the experiment in time $t_E$, and that acceptance without a witness for slot $i$ has probability at most $\varepsilon$. Suppose that time $t_E$ finds a witness for $x\gets\mathcal{D}$ with probability at most $\varepsilon_w$. Then $\varepsilon_0\le\varepsilon+\varepsilon_w$. If the extractor changes $pp$ or $G$, and this moves the acceptance probability by at most $z_E$, then $\varepsilon_0\le\varepsilon+\varepsilon_w+z_E$.

*Proof.* Given $x$, sample $pp$ and $G$ privately and run the extractor. It finds a witness with probability at least the acceptance probability less $\varepsilon+z_E$. ∎

### Local zero knowledge

A *table* $\mathsf{T}$ is an explicit list of points with answers, and $G[\mathsf{T}]$ is $G$ overwritten by $\mathsf{T}$. A *local simulator* is an oracle algorithm $\mathrm{Sim}^G(pp,x)\to(m,\mathsf{T})$ of time $t_S$. We have it ask $G$ at each point of its table and delete the entries that agree, so that $\mathsf{T}(y)\ne G(y)$ at every point $y$ of $\mathsf{T}$.

A distinguisher is a pair $(D_1,D_2)$, which run before and after the message is made. Draw $pp$, $G$, $(x,w)\gets\mathcal{D}$ and a state $st\gets D_1^G(pp,x)$. The real game outputs $D_2^G(st,P^G(pp,x,w))$, and the simulated game outputs $D_2^{G[\mathsf{T}]}(st,m)$. The *zero-knowledge error* $\zeta(t)>0$ bounds the difference between the probabilities of output 1, for total time $t$.

The distinguisher does not see $w$. This is weaker than the usual notion, which makes Theorems 1 and 2 stronger, and lets them cover provers whose randomness is expanded from a seed.

The observer of our example gives the first lemma: a simulator can rarely program a point that someone has already asked.

**Lemma 1 (asking twice).** If $D_1$ asks a set $U$ of points and twice its time is at most $t$, then $\mathsf{T}$ contains a point of $U$ with probability at most $\zeta(t)$.

*Proof.* Let $D_2$ ask $U$ again and output 1 if an answer has changed. This never happens in the real game, and in the simulated game it happens exactly when $\mathsf{T}$ meets $U$. ∎

## B. Lower bounds for local simulators

Let $t_B$ bound twice the time of a whole batch: $n$ samples of $\mathcal{D}$, $n$ runs each of $P$ or Sim, one run of Agg and one of Ver. Write $\zeta_S=\zeta(2t_S)$, $\zeta_B=\zeta(t_B)$ and $\varepsilon_0=\varepsilon_0(t_B)$.

**Lemma 2 (the verifier asks a programmed point).** Simulate slot $i$, with table $`\mathsf{T}_i`$, make the other slots honestly under $G$, and run Agg and Ver under $`G[\mathsf{T}_i]`$. Then Ver asks a point of $`\mathsf{T}_i`$ with probability at least $\gamma_0=1-c-\zeta_B-\varepsilon_0$.

*Proof.* Let $D_1$ make the other slots and $D_2$ run Agg and Ver. The real game accepts with probability at least $1-c$, so the simulated game accepts with probability at least $1-c-\zeta_B$.

Now let a forger $A^G(pp,x)$ run Sim, the other provers and $`\mathrm{Agg}^{G[\mathsf{T}_i]}`$, and output the batch. If $`\mathrm{Ver}^{G[\mathsf{T}_i]}`$ accepts without asking a point of $`\mathsf{T}_i`$, then $\mathrm{Ver}^G$ accepts on the same randomness. That has probability at most $\varepsilon_0$. ∎

[Hall-Andersen and Nielsen](https://eprint.iacr.org/2022/542) use this step in their impossibility result for incrementally verifiable computation from random oracles. [Chalkias, Garillot, Kondi and Nikolaenko](https://eprint.iacr.org/2021/350) show in their Theorem 9 that the verifier of aggregated Schnorr signatures must query every signer's nonce, which is the stub in that setting. When [Aardal et al.](https://eprint.iacr.org/2024/311) aggregate Falcon signatures, they keep the hash out of the proof, and every signature's salt stays. [Doerner, Kondi and Rosenbloom](https://eprint.iacr.org/2023/1381) find a related barrier for parties who compute one straight-line extractable proof together.

### Any verifier

By Lemma 2 the verifier must find a programmed point for almost every slot, and by Lemma 1 such points are hard to predict. Its only help is the batch. Suppose that each point lies in a given slot's table with probability below $a_0$. On a fixed input, a verifier with $q_V$ queries should then find that table with probability at most $\alpha=q_Va_0$, and all $n$ tables with probability at most $\alpha^n$. A batch of $L$ bits offers only $2^L$ inputs. For one of them to work, $L$ must be about $n\log(1/\alpha)$ or more.

The next lemma makes this count precise. It needs care because the verifier is adaptive, and what it reads in one table steers its search for the next. We say that an algorithm *meets* a table if it asks one of the table's points.

**Lemma 3 (counting).** Fix an oracle $G$ and a deterministic algorithm $V$ with at most $q_V$ queries. Let $`\mathsf{T}_1,\ldots,\mathsf{T}_n`$ be independent random tables and $`a_i(y)=\Pr[y\in\mathsf{T}_i]`$. Call $`\mathsf{T}_i`$ *good* if $`a_i(y)<a_0`$ for all its points, and let $\alpha=q_Va_0$. Let $H$ be the number of good tables that $V$ meets under $`G[\mathsf{T}_1]\cdots[\mathsf{T}_n]`$ if the tables are pairwise disjoint, and $H=0$ otherwise. Then $`\mathbb{E}\,\alpha^{-H}\le 2^n`$.

*Proof.* For a nonempty set $S$ of slots, let $E_S$ be the event that the tables are disjoint and every $`\mathsf{T}_i`$ with $i\in S$ is good and met. Let $`E_{\emptyset}`$ be the sure event. It suffices to show that $\Pr[E_S]\le\alpha^{|S|}$. Indeed $\alpha^{-H}\le\sum_S\alpha^{-|S|}1[E_S]$, because the sum includes the set that $H$ counts, and each of the $2^n$ terms then has expectation at most 1.

Condition on the tables outside $S$. On $E_S$, let $t_i$ be the number of the first query that lies in $`\mathsf{T}_i`$. These times are distinct because the tables are disjoint, and there are at most $q_V^{|S|}$ ways to choose them. Fix one choice, and list $S$ as $i_1,\ldots,i_k$ by increasing time.

Now define a second run, in which each table of $S$ appears only at its time. Query number $t$ is answered from the tables outside $S$ and the tables $`\mathsf{T}_i`$ with $t_i\le t$, in a fixed priority, and otherwise from $G$. If $E_S$ holds with these times, the two runs agree, by induction on $t$. In the second run, the query $y_j$ at time $`t_{i_j}`$ depends only on $`\mathsf{T}_{i_1},\ldots,\mathsf{T}_{i_{j-1}}`$.

Let $F_j$ be the event that $`\mathsf{T}_{i_j}`$ is good and contains $y_j$. Given the earlier tables, $F_j$ is impossible if $`a_{i_j}(y_j)\ge a_0`$, and has probability below $a_0$ otherwise. The earlier tables determine $`F_1,\ldots,F_{j-1}`$, so $\Pr[F_1\cap\ldots\cap F_k]\le a_0^k$. Summing over the choices of times gives $\alpha^{|S|}$. ∎

**Theorem 1 (any verifier).** Under local zero knowledge, for every $\eta$ with $\eta>q_V\zeta_S$,

```math
\sigma+\frac{|\pi|}{n}\ \ge\ \gamma\log\frac{\eta}{q_V\zeta_S}-1,\qquad\gamma=1-c-\varepsilon_0-2n\zeta_B-\eta.
```

Stubs may depend on the whole batch. If Agg may also reorder the slots, let $\varepsilon_0$ allow $x$ in any slot, and add $\log(n!)/n$ to the left side.

When the errors and $\eta$ are small, $\gamma$ is near 1. For $\zeta(t)=t/2^{\lambda}$ the bound is then about $\lambda$, less the logarithms of $2t_S$, $q_V$ and $1/\eta$. For our block of 910, with $t_S=2^{22}$ and $q_V=4n+2^{12}$, these are about 23, 13 and 6 bits, which is most of the gap between 128 and 83.7.

*Proof.* We simulate every slot, check that the tables are usually disjoint and good, and apply Lemma 3. Throughout, provers and simulators run under $G$, while Agg and Ver run under $G$ overwritten by the tables.

(1) *Ver meets each table.* Fix $i$ and start from Lemma 2. Replace the other provers by Sim one at a time, giving each new table lower priority than the earlier ones. For the step at slot $j$, $D_1$ samples and runs all slots but $j$. Then $D_2$ overwrites its oracle by the tables that it knows, runs Agg and Ver, and outputs 1 if Ver asks a point of $`\mathsf{T}_i`$. Each step costs $\zeta_B$. With all slots simulated, Ver meets $`\mathsf{T}_i`$ with probability at least $1-c-\varepsilon_0-n\zeta_B$.

(2) *The tables are disjoint.* By Lemma 1, with $D_1$ running Sim for the slots before $j$, the table $`\mathsf{T}_j`$ overlaps an earlier one with probability at most $\zeta_B$. So the tables are disjoint except with probability $(n-1)\zeta_B$. When they are disjoint the priority is irrelevant, so step (1) describes the same experiment for every $i$.

(3) *The tables are good.* Put $a_0=\zeta_S/\eta$ and $`a_i(y)=\Pr[y\in\mathsf{T}_i\mid pp,G,x_i]`$. Let $D_1$ run Sim once for itself, getting a table $\mathsf{T}'$. In doing so it has asked every point of $\mathsf{T}'$. If $\mathsf{T}'$ is not good, an independent table overlaps it with probability at least $a_0$. Lemma 1 gives $a_0\Pr[\text{not good}]\le\zeta_S$, so a table is good except with probability $\eta$.

(4) *Counting.* Let $H$ be the number of good tables met, or 0 if tables overlap. By steps (1) to (3), its mean is at least $\gamma n$. Condition on $pp$, $G$, all $x_i$ and the randomness of Ver. The tables are then independent. For each string $u$ of $L=n\sigma+|\pi|$ bits, let $H_u$ be the count when Ver runs on input $u$. The true count is one of the $H_u$, so Lemma 3 gives

```math
\mathbb{E}\,\alpha^{-H}\le\sum_u\mathbb{E}\,\alpha^{-H_u}\le 2^{L+n},\qquad\alpha=q_V\zeta_S/\eta<1.
```

By Jensen's inequality $\alpha^{-\gamma n}\le 2^{L+n}$, and taking logarithms gives the bound. With reordering, $u$ also names a permutation. ∎

### Separated schemes

In our example the verifier finds a prover's point without looking at the batch proof, and the aggregator's own Fiat–Shamir challenges can come from another part of the oracle. We call a scheme *separated* if it has this shape:

- $G=(G_P,G_A)$ on disjoint sets of points, and $P$ asks only $G_P$.
- Ver asks $G_P$ only by running, for each slot, a deterministic algorithm $\mathrm{Derive}^{G_P}(pp,x_i,s_i)$ of time $t_D$. Derive asks exactly $r$ distinct points, for every input and every oracle.
- The stub that Agg outputs for a slot is a function of $(pp,x_i,m_i,G_P)$.
- Batches of one message are allowed.

Now the observer can simply try $\ell$ stubs at random.

**Theorem 2 (separated schemes).** Take $n=1$ in $c$, $t_B$ and $\gamma_0$. For a separated scheme with local zero knowledge and every integer $\ell\ge 1$ with $`\zeta(2\ell t_D)<\gamma_0`$,

```math
\sigma\ \ge\ \log\frac{\gamma_0\,\ell}{\zeta(2\ell t_D)}.
```

*Proof.* We first arrange that the simulator programs only $G_P$. Let $\mathrm{Sim}'$ run Sim with the true $G_P$ and a private table for $G_A$, and keep only the $G_P$ part of the table that Sim outputs. Then $\mathrm{Sim}'$ is a local simulator with the same $\zeta$. To see this, change any distinguisher so that it answers its own $G_A$ queries privately. Its real game is unchanged, since $P$ never asks $G_A$, and its simulated game against Sim is the original distinguisher's game against $\mathrm{Sim}'$.

By Lemma 2 for $\mathrm{Sim}'$, with probability at least $\gamma_0$ there is a stub $s$ such that $\mathrm{Derive}^{G_P[\mathsf{T}]}(pp,x,s)$ meets $\mathsf{T}$. Since Derive is deterministic, it also asks the first such point under the unprogrammed $G_P$. Let $s_0$ be the least such stub, which is a function of $(pp,G_P,x,\mathsf{T})$.

Let $D_1$ run Derive on $\min(\ell,2^{\sigma})$ distinct uniform stubs. They are independent of $s_0$, so they include it with probability $\min(1,\ell 2^{-\sigma})$. Lemma 1 gives $\zeta(2\ell t_D)\ge\gamma_0\min(1,\ell 2^{-\sigma})$, and by hypothesis the minimum is not 1. ∎

Both bounds follow the level of zero knowledge against queries made before the message. They apply once per message, however many rounds it has. Their proofs use only classical attackers, so they also bind a quantum-secure scheme whose simulator is local. For separated schemes, quantum queries raise the bound, as Remark (iii) shows.

*Remark (i).* The logarithms need less than full zero knowledge. Let $\zeta_r(t)\le\zeta(t)$ be positive and bound only the probability in Lemma 1. Step (3) of Theorem 1 and the last step of Theorem 2 use that lemma alone. In the latter, Derive never asks $G_A$, so Sim and $\mathrm{Sim}'$ give the same distribution. Hence $\zeta_r$ may replace $\zeta$ in $\zeta_S$ and in $\zeta(2\ell t_D)$, and $\zeta$ stays only in $\gamma$ and $\gamma_0$.

*Remark (ii).* Lengths may vary. If $(s_1,\ldots,s_n,\pi)$ has an injective encoding of at most $L$ bits, there are fewer than $2^{L+1}$ strings $u$, so Theorem 1 bounds $(L+1)/n$. Likewise, allowing stubs of at most $\sigma$ bits costs one bit in Theorem 2.

*Remark (iii).* Quantum queries about double the bound of Theorem 2 at $\ell=1$. Let $\zeta'$ bound the zero-knowledge error against quantum distinguishers that run Derive twice in superposition and compute one stub from a message. Then $\sigma\ge 2\log(\gamma_0/\zeta')-1$ for $\sigma\ge 1$.

The test is the one with which [Grilo, Hövelmanns, Hülsing and Majenz](https://eprint.iacr.org/2020/1361) show their bound on reprogramming to be tight, and we run it against $\mathrm{Sim}'$. $D_1$ runs Derive on the uniform superposition of all stubs and keeps the answers. $D_2$ undoes the queries in reverse order with its own oracle, which clears the answers exactly at the stubs whose run does not meet $\mathsf{T}$. It computes the stub $s$ of $m$, and projects onto $`(|s\rangle+|u\rangle)/\sqrt{2}`$ with cleared answers, where $`|u\rangle`$ is the uniform superposition of the other stubs.

The real game passes with probability $\frac12+2^{-\sigma/2}\sqrt{1-2^{-\sigma}}$. The simulated game never passes more often. It passes with probability at most $\frac12$ when the run at $s$ meets $\mathsf{T}$, which by Lemma 2 has probability at least $\gamma_0$. So $\zeta'\ge\gamma_0\,2^{-(\sigma+1)/2}$.

With eight queries, a stub that can be read off the message and $\zeta'=16/2^{128}$, the bound is 247 bits. The doubling comes from asking for a linear $\zeta$ at small $t$. For one uniform point of $\sigma$ bits, the bound on reprogramming is of order $\sqrt{t/2^{\sigma}}$, which becomes constant only near $t=2^{\sigma}$.

## C. A short stub removes the oracle

Return to the three-move proof, and suppose that we drop the oracle and publish the challenge $\rho$ in advance, as a common reference string. This looks fatal, since a cheater now sees the challenge before choosing its digest $d$. But any such cheater gives a cheater against the original. Guess $d$, ask the oracle for $G(x,d)$, hand over the answer as the reference string, and hope that the cheater picks that same $d$. The guess is right with probability $2^{-\sigma}$. So if $d$ is much shorter than the security level, the proof without an oracle is still sound. [Mittelbach and Venturi](https://eprint.iacr.org/2016/313) use this guess to instantiate Fiat–Shamir for highly sound three-move protocols. Here we apply it to batch schemes with any number of rounds.

### Definitions

The simulator may now choose the parameters and answer queries as it likes, as long as it does not rewind. A scheme has *general zero knowledge* if there is a stateful simulator $\mathcal{S}(x)$ that outputs $pp$ and $m$ and answers every oracle query, with the following guarantee. For every $(x,w)\in\mathcal{R}$, a time-$`t`$ algorithm distinguishes $(G;pp,P^G(pp,x,w))$ from $(\mathcal{S};pp,m)$ with advantage at most $\zeta(t)$.

To give an honest prover the published challenges, we must recognize which of its queries ask for them. A prover may also *grind*, trying points until the answer begins with some zero bits. So we call a separated scheme *labeled* if each point of $G_P$ shows an index in $`\{0,\ldots,r\}`$, and the $j$-th point of Derive has index $j$. An answer at index $j\ge 1$ is a pair of $g_j$ *work bits* and a string $\rho_j$, and we put $`g=\sum_{j\ge 1}g_j`$.

A run of $P$ is *well labeled* if, for each $j\ge 1$, it asks a point of index $j$ whose work bits are all zero, and the first such point is the $j$-th point of Derive at the stub of its message. Fiat–Shamir provers that grind but never abort fit this pattern, and Proposition 1 treats aborts. Cut-and-choose provers and those of [Fischlin](https://doi.org/10.1007/11535218_10)'s transform need not fit it, since they may learn only later which of their queries the verifier will repeat.

Stubs are *chained* if $s=(d_1,\ldots,d_r)$ holds one digest per round, where $d_j$ has $\sigma_j$ bits, and the $j$-th point is $(j,x,d_1,\ldots,d_j)$.

A *single-theorem non-adaptive NIZK argument* for $\mathcal{R}$ has a reference string $crs$, a prover $P'$ and a randomized verifier $V'$, none with an oracle. The statement is fixed before $crs$, and the simulator outputs $crs$ and one proof. Its completeness error, zero-knowledge error and soundness error at time $T$, for a false $x$, are defined as usual.

In this section $n=1$. We let $\varepsilon(T)$ bound the probability that time $T$ makes $\mathrm{Ver}^G$ accept a false statement, $p$ bound the number of points that $P$ asks, and $t_A$ be the time of Agg.

### The NIZK

The batch verifier never sees the prover's message, so the NIZK's verifier must play the aggregator too. The aggregator may read points that the prover asked, and then needs the answers that the prover got. So the NIZK's prover tries out the aggregator $M$ times and sends what it read.

*Construction.* The reference string is $crs=(pp,\rho_1,\ldots,\rho_r)$, with the $\rho_j$ uniform.

The prover $P'$ runs $P$ on a private table $\Gamma$ for $G_P$, which it fills on demand with uniform answers. There is one exception: the first time that the work bits at a new point of index $j\ge 1$ are drawn as zero, the rest of the answer is $\rho_j$. It then runs Agg $M$ times on $(x,m)$. The runs share $\Gamma$, and each has fresh randomness and a fresh private $G_A$. It outputs $m$, the stub $s$, and the table $\mathsf{T}$ of the $G_P$ points that these runs read.

The verifier $V'$ runs $\mathrm{Derive}(pp,x,s)$ and answers query $j$ by $(0^{g_j},\rho_j)$, which gives a table $\Delta$. It defines an oracle $`G'_P`$ that answers from $\Delta$ if it can, then from $\mathsf{T}$, and otherwise at random, and it samples $`G'_A`$ privately. It runs Agg and Ver under $G'$, and accepts if Agg's stub is $s$ and Ver accepts.

**Theorem 3 (a short stub gives a NIZK).** Take a separated, labeled scheme with general zero knowledge. Let $c$ bound, for every $(x,w)\in\mathcal{R}$, the probability that the run of $P$ is not well labeled or Ver rejects. For every $M\ge 1$, the construction is a single-theorem non-adaptive NIZK argument for $\mathcal{R}$, with proofs $(m,s,\mathsf{T})$. Its prover costs one run of $P$ and $M$ of Agg. Its verifier costs $t_V$, the time of one run each of Derive, Agg and Ver.

(a) The completeness error is at most $c+p/(M+1)$. It is at most $c$ already at $M=1$ if the $G_P$ points that Agg reads are a function of $(pp,x,m,G_P)$. The zero-knowledge error at time $t$ is at most $\zeta(t+Mt_A+t_D)+c$. The soundness error at time $T$ is at most $2^{\sigma+g}\varepsilon(T+t_V)$.

(b) For chained stubs with $L_j=\lceil 2^{g_j}\ln 2r\rceil\le 2^{\sigma_j}$, the soundness error is at most $2^{\sigma+1}\varepsilon(T+t_V+\sum_jL_j)$.

(c) With $\varepsilon_0$ in place of $\varepsilon$, the same bounds hold for provers that are given $x\gets\mathcal{D}$ without $w$.

*Proof.* Each $\rho_j$ is uniform and is used at most once. So $\Gamma$ is a lazily sampled uniform $G_P$, and $(pp,G_P,m)$ has its real distribution.

*Completeness.* Imagine one more run of Agg on $\Gamma$, number $M+1$, followed by Ver. Except with probability $c$, the prover's run is well labeled and Ver accepts. Then $\Delta$ and $\mathsf{T}$ are parts of $\Gamma$, and Ver reads $G_P$ only on $\Delta$. Couple the fresh randomness of $V'$ with the extension of $\Gamma$. The run of $V'$ is then run $M+1$, unless that run reads a point that $P$ asked and no earlier run read.

Given $G_P$ and the run of $P$, the $M+1$ runs are independent and identically distributed, and at most $p$ of them can read a point of $P$ that no other run reads. So the last run does so with probability at most $p/(M+1)$, and never if all runs read the same points.

*Zero knowledge.* Let $F^{G_P}(pp,x,m)$ make the $M$ runs, run Derive at the stub, read $\rho$ off the answers, and output $(crs,m,s,\mathsf{T})$. In a well-labeled real run, this is the output of the NIZK. Since $F$ needs no witness, the simulator is $F^{\mathcal{S}}$.

*Soundness.* Let $`P^{*}`$ convince $V'$ of the fixed $x$ with probability $\delta$. Our forger $A^G$ draws a uniform $`s^{*}`$ and runs $`\mathrm{Derive}^{G_P}(pp,x,s^{*})`$. The $r$ points are distinct, so their answers are uniform and independent of $`(pp,s^{*})`$. With probability $2^{-g}$ all work bits vanish, and given this, $\rho$ is still uniform and independent of $`(pp,s^{*})`$.

Next $A$ runs $`P^{*}(pp,\rho)\to(m,s,\mathsf{T})`$. The guess $`s^{*}`$ is independent of $(pp,\rho,m,s,\mathsf{T})$, so $`s=s^{*}`$ with probability $2^{-\sigma}$. In that case $A$ builds $`G'_P`$ as $V'$ does, runs Agg under $`(G'_P,G_A)`$ and outputs the batch. If Agg's stub is $s$, then $\mathrm{Ver}^G$ reads $G_P$ only on $\Delta$, where $`G_P=G'_P`$. Also $G_A$ is uniform and was untouched before Agg ran, just like $`G'_A`$. So $\mathrm{Ver}^G$ accepts with probability at least $2^{-\sigma-g}\delta$.

For (b), the forger grinds instead of hoping for zero work bits. For $j=1,\ldots,r$, it tries up to $L_j$ distinct uniform values of $d_j$ until the work bits vanish. Each stage fails with probability at most $(1-2^{-g_j})^{L_j}\le 1/(2r)$. The sequence of answers is independent of the random order of the values, so the $d_j$ that it keeps is uniform and independent of all answers. Thus with probability at least $1/2$, $A$ holds a uniform $`s^{*}`$ and an independent uniform $\rho$, and goes on as before.

For (c), the reduction never uses $w$, and $x$ is independent of $G$. ∎

The reductions run the attacker once and ask only classical queries. So the bounds, and those of Propositions 1 and 2 below, also hold for quantum attackers on the NIZK, if $\varepsilon$ and $\zeta$ hold against quantum algorithms whose queries are classical.

### What the theorem means

Suppose that $\varepsilon(T)\le\mathrm{poly}(T)2^{-\lambda}$, that $c$ and $\zeta$ are negligible, and that Agg's reads are determined as in (a). Then a scheme as in Theorem 3 with $\sigma+g\le\lambda-\omega(\log\lambda)$ contains a NIZK with negligible errors. So such a scheme is at least as hard to build as this kind of NIZK. In general that rules nothing out, since [Peikert and Shiehian](https://eprint.iacr.org/2019/158) build NIZKs from LWE.

One case is ruled out. If the simulator is efficient, and $\varepsilon$ and $\zeta$ hold against attackers limited only in their queries, no such scheme exists for an NP-complete language, unless the polynomial hierarchy collapses. The NIZK's attackers ask no queries, so its errors then hold against unbounded ones. Compare an honest $crs$ with the simulator's $crs$, erased when $V'$ rejects the simulated proof. The two are statistically close for a true $x$ and nearly disjoint for a false one. By [Sahai and Vadhan](https://eprint.iacr.org/2000/056) the language then has a statistical zero-knowledge proof, and the upper bounds of [Fortnow](https://doi.org/10.1145/28395.28418) and of [Aiello and Håstad](https://doi.org/10.1016/0022-0000%2891%2990006-q) give the collapse.

In the same spirit as Theorem 3, [Champion and Wu](https://eprint.iacr.org/2023/695), [Bitansky et al.](https://eprint.iacr.org/2023/754) and [Bradley, Waters and Wu](https://eprint.iacr.org/2023/1938) build NIZKs from batch arguments that use no oracle.

At concrete sizes the stub must be well below the security level. With $\varepsilon(T)=T/2^{128}$, a scheme with $\sigma+g=70$ gives soundness error $(T+t_V)/2^{58}$, and one with $\sigma+g=100$ gives nothing unless $t_V\ll 2^{28}$.

We expect a converse, which we only sketch. If each prover sends a simulation-extractable NIZK, one that stays extractable beside simulated proofs, then checking it takes no oracle. The aggregator can prove that check for the whole batch, with $\sigma=0$.

### Provers that restart, and provers without labels

Lattice provers often abort and start again, which needs new challenges. The reference string then holds one *block* $\rho=(\rho_1,\ldots,\rho_r)$ for each attempt. A block that led to an abort must reveal almost nothing about the witness, so we ask that the abort rate be nearly constant.

**Proposition 1 (restarts).** Let $P$ repeat an *attempt* with fresh randomness, at most $B$ times, until one outputs a message, and let labeling refer to the surviving attempt. Run an attempt alone as $P'$ does, and suppose that it survives with probability within $\delta'$ of a public constant $1/a$, for every $pp$, $\rho$ and $(x,w)$. Let $\delta_a$ bound the probability that a point asked by a failed attempt is asked again by a later attempt, by one of $M+1$ runs of Agg or by Derive. Then Theorem 3 holds with $B$ blocks $\rho$, with $c+\delta_a$ in place of $c$, with $2B\delta'$ added to the zero-knowledge error and the time to sample the blocks added to $t$ there, and with the soundness error multiplied by $B$.

*Proof.* Attempt $b$ uses block $b$ and its own table, and the proof names $b$. Separate tables and one shared table give identical runs except with probability $\delta_a$. With separate tables, the attempts are independent given $pp$.

The simulator runs $\mathcal{S}$ once. If $\mathcal{S}$ outputs no message, it gives no proof and fills all blocks uniformly. Otherwise it draws $b$ from the geometric distribution of rate $1/a$ conditioned on $b\le B$, puts the $\rho$ of $F^{\mathcal{S}}$ in block $b$, and fills the other blocks uniformly. Replacing $\mathcal{S}$ by the real $(G;pp,P^G)$ costs $\zeta$. At a further cost of $c+\delta_a$, the attempts have separate tables, each planted with its own uniform block as in $P'$, and $F$ reads the block of the surviving attempt. This experiment differs from the NIZK only in that it forgets the failed blocks and the index, and draws them afresh.

Given $pp$, an *ideal* attempt fails with probability $1-1/a$, leaving a uniform block, and is otherwise distributed as a real attempt given that it survives. A real attempt, with its block, is within $\delta'$ of an ideal one. With ideal attempts the two experiments are the same, and making the $B$ attempts ideal costs $B\delta'$ in each. For soundness, $A$ also guesses $b$. ∎

Short digests make $\delta_a$ large. With chained stubs and a uniform first digest, a later attempt repeats the first point of a failed one with probability $2^{-\sigma_1}$, and for large $B$ a run has about $a(a-1)$ such pairs of attempts on average. So $\delta_a$ is at least about $a(a-1)2^{-\sigma_1}$ when that is small. This is $2^{-8}$ for $a=2$ and $\sigma_1=9$, as when eight rounds share a 72-bit stub.

Without labels, the honest prover cannot tell which queries should get the published challenges, so it too must guess. It can guess either its own stub or the positions of those queries, and it retries with a new block whenever it is wrong.

**Proposition 2 (no labels).** Take a separated scheme with general zero knowledge in which all answers of $G_P$ have one length, and put $g=0$. Let $c$ bound the probability of rejection, and let $p$ also count the points of one run of Agg. Write $\zeta$ for $\zeta(t+Mt_A+t_D)$, where $t$ includes the sampling of blocks, and put $C=\min((p+1)^r,2^{\sigma})$. For integers $\lambda_0\ge 1$ and $A_0\ge 2$ there is a NIZK with $B=\lambda_0A_0C$ blocks and prover time multiplied by $B$. It has completeness error $c+p/(M+1)+e^{-\lambda_0}$, zero-knowledge error $\zeta+\sqrt{1/(2A_0)}$ and soundness error $`2^{\sigma}B\,\varepsilon(T+t_V)`$. If $\sigma=0$, one block suffices, and the errors are $c+p/(M+1)$, $\zeta$ and $\varepsilon(T+t_V)$.

*Proof.* An attempt runs $P$, then Agg once to learn $s$, then Derive. It uses a fresh table and a uniform guess, of whichever of the following kinds has fewer values.

- A *stub guess* $`s^{*}`$ first fills the table with the points of $`\mathrm{Derive}(pp,x,s^{*})`$, answered by the block. It is right if $`s=s^{*}`$.
- An *index guess* is $`\iota\in\{1,\ldots,p+1\}^r`$. If $\iota_j\le p$, the $\iota_j$-th new point of $P$ and Agg is answered by $\rho_j$, and the least $j$ wins a tie. If $\iota_j=p+1$, the $j$-th point of Derive is answered by $\rho_j$, provided that the point is new. The guess is right if it names the true positions of Derive's points.

For each guess the table is a uniform $G_P$, so the run is independent of the guess. The guess is therefore right with probability exactly $1/C$, and then the run is a real one and the block holds Derive's answers. Even so, the prover keeps a right guess only with probability $1/A_0$, so that a failure says little about its block. An attempt succeeds with probability $\theta=1/(A_0C)$, and all $B$ attempts fail with probability at most $e^{-\lambda_0}$.

For zero knowledge, fix $(pp,x,w)$. Let $U$ be the uniform distribution of a block, and $\mu$ the real distribution of Derive's answers. Then $\mu/C\le U$, and a failed block has distribution $\nu=(U-\theta\mu)/(1-\theta)$. Its Kullback–Leibler divergence from $U$, in nats, is at most

```math
\chi^2(\nu\Vert U)=\chi^2(\mu\Vert U)\,\frac{\theta^2}{(1-\theta)^2}\le\frac{C-1}{(A_0C-1)^2}.
```

The simulator draws the geometric index of the successful attempt, and uses uniform blocks for the failed ones. At most $A_0C-1$ blocks fail on average, so the total divergence is at most $(C-1)/(A_0C-1)\le 1/A_0$, and Pinsker's inequality gives the distance.

Completeness and soundness are as in Theorem 3, with the forger also guessing the block. For $\sigma=0$ the stub guess is always right. ∎

Proposition 2 is efficient only if $C$ is polynomial, that is, for constant $r$ or logarithmic $\sigma$. This leaves out cut-and-choose and Fischlin provers with many points and longer stubs. Its zero-knowledge error is also only inverse polynomial. [Bitansky and Geier](https://eprint.iacr.org/2024/224) and [Applebaum and Kachlon](https://eprint.iacr.org/2025/995) show how to reduce such errors, but they start from adaptive soundness, and ours is non-adaptive.

## D. Digests per round, and what is outside

### The digest of one round

A chained stub has one digest per round. Must every one of them be long? The guessing argument says that hashing a short digest adds little soundness, since a forger could have guessed it.

A *chained proof system* $\Pi$ has proofs made of digests $d=(d_1,\ldots,d_r)$ and a body $\mathsf{b}$. It accepts $(x,d,\mathsf{b})$ if an oracle-free predicate holds on $(x,d,\rho,\mathsf{b})$, where $\rho_j=G(j,x,d_1,\ldots,d_j)$. For $`I\subseteq\{1,\ldots,r\}`$, let $\Pi_I$ be the same system with the digests $d_k$, $k\in I$, left out of every point. Let $\varepsilon(T,Q)$ and $\varepsilon_I(T,Q)$ be the best success against $\Pi$ and against $\Pi_I$ with time $T$ and $Q$ queries. The queries may be classical or quantum, and the game may be soundness or the witness-free game.

**Theorem 4 (leaving digests unhashed).** Up to the time that it takes to rewrite $Q$ queries,

```math
\varepsilon_I(T,Q)\le 2^{\sum_{k\in I}\sigma_k}\,\varepsilon(T,Q).
```

*Proof.* Draw a uniform guess $`d_I^{*}`$. Let $\iota$ insert into a point of index $j$ the values $`d_k^{*}`$ for $k\in I$ with $k\le j$. For each $`d_I^{*}`$ the map $\iota$ is injective, so $G'=G\circ\iota$ is uniform, and hence independent of $`d_I^{*}`$. One query to $G'$ costs one query to $G$. This holds in superposition too, where we compute $\iota$, query and uncompute.

Run the attacker against $\Pi_I$ on $G'$. The pair of $G'$ and the attacker's output is independent of $`d_I^{*}`$, so the output has $`d_I=d_I^{*}`$ with probability $`2^{-\sum_{k\in I}\sigma_k}`$. In that case the challenges of $\Pi_I$ under $G'$ are those of $\Pi$ under $G$. ∎

So $`\sum_{k\in I}\sigma_k\ge\log(\varepsilon_I/\varepsilon)`$. With $\varepsilon=2^{-\lambda}$, this demands about $\lambda$ bits of round $k$ only when $`\varepsilon_{\{k\}}`$ is near 1, that is, when leaving its digest unhashed makes forgery easy. For a restricted class of provers and any aggregator, Theorem 3 of [our page on merging with the oracle outside circuits](keeled-escrow-nodes.md) shows that a whole batch averages at least $\lambda$ bits per round, less logarithmic terms. It assumes that the rounds are *critical*, which in essence means that knowing a round's challenge in advance lets a prover forge. Without such a hypothesis, a lower bound per round is open.

The factor in Theorem 4 is nearly attained. Take one round, with challenges from the same set as the digest, and accept if $\rho_1=d_1$. With $d_1$ hashed, $Q$ classical queries win with probability at most $(Q+1)/2^{\sigma_1}$. With $d_1$ left out, one query always wins.

[Lean](../../lean/recursion/stub-batching-barriers/) checks the reduction for the soundness game as `digest_guess_chained`, for deterministic classical attackers. It takes one attacker against $\Pi_I$, inserts the guess into its queries, and shows that the result makes no more queries and wins against $\Pi$ at least $`2^{-\sum_{k\in I}\sigma_k}`$ times as often. Running time is not modeled. The bound on time matters when a digest is the hash of a longer first move, since an attacker with unbounded time can search for a move that fits the digest and the challenge (`search_wins`). Lean checks the example as `factor_nearly_attained`. The averaging step, `guess_ineq`, is proved for an arbitrary oracle-dependent distribution of outputs.

### What lies outside Theorems 1 to 3

The hypotheses show where to look for a scheme with no stub. In three cases there are constructions to point to.

- (a) *The oracle appears inside a proved relation.* Plain recursion does this. [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) show that the random-oracle model has no succinct arguments for general computations that query the oracle. [Chen, Chiesa and Spooner](https://eprint.iacr.org/2022/383) and [Chen et al.](https://eprint.iacr.org/2023/587) obtain them from oracles with algebraic structure.
- (b) *The simulator sets the parameters.* A standard-model NIZK does this, so its simulator is not local, and Theorem 3 only returns the NIZK that we started from. By the sketch in Section C it should leave no stub under a batch argument, such as the one that [Choudhuri, Jain and Jin](https://eprint.iacr.org/2021/808) build from LWE. The transforms of [Lindell](https://eprint.iacr.org/2014/710) and of [Ciampi, Persiano, Siniscalchi and Visconti](https://eprint.iacr.org/2015/770) use an oracle but simulate with a trapdoor in $pp$. They are not local either, so only Theorem 3 applies to them.
- (c) *Something happens before the message.* Provers can share a challenge, as in [our interactive batch proofs](shared-challenge-batch-proofs.md), or register a ticket, as in Section G. If a registration is one message made with the wallet's own randomness, we can read it and the uses that it serves as one joint message, counting the registered digest in the stub. The theorems apply to that joint message whenever it meets their hypotheses.

The remaining five cases are open, and the first is the nearest to practice.

- (d) *The statement is made together with the message,* so that a digest rides in $x$. A shielded statement holds fresh commitments that nobody sees before the message. Privacy then need not hold against $D_1(pp,x)$, and the unpredictable bits can be those of $x$.
- (e) The simulator is not local, and the verifier is not separated.
- (f) The simulator is not local, the prover is not labeled, and in Proposition 2 either $C$ is superpolynomial or $\sigma+\log B\ge\lambda$.
- (g) The simulator describes its table only implicitly, and the scheme is not separated or not labeled.
- (h) The simulator is not local, and the prover is deterministic given $w$. This falls outside because general zero knowledge must hold for every fixed $(x,w)$.

## E. Gaussian sums and heights

This section builds the tools for the block fork. In a lattice *fold*, a prover commits to a mask $y$ and to short integer vectors $W_1,\ldots,W_k$, the *columns* of a matrix $W$. It receives challenges $c_1,\ldots,c_k$ and answers with $z=y+Wc$, and the verifier checks that $z$ is short and fits the commitments. An extractor recovers $W_i$ by rerunning the prover with a different $c_i$, and dividing the change in $z$ by the change in $c_i$. So each extracted column is a fraction with its own small denominator, and their common denominator might grow exponentially with $k$.

But such columns would make poor answers. Take one coordinate over the integers, with columns $1/3$, $1/5$ and $1/7$. Whatever $y$ is, the answer $y+c_1/3+c_2/5+c_3/7$ is an integer for at most one choice of the challenges modulo 3, 5 and 7. If the challenges are spread widely, that is about one time in 105, the common denominator. Long columns fail in a similar way, because they rarely give a short answer.

We will measure both faults by one number, the *height* of $W$. Lemma 6 shows that the probability of a short integral answer falls as the inverse of the height, up to a cap that the width of the challenges sets. Lemma 7 shows that a small height gives a short common denominator. In a ring of degree $d$, that denominator grows only as the $d$-th root of the height. At $d=128$, a height of about $2^{142}$ still gives a denominator of size at most about 20.

### Gaussian sums over lattices

For a positive definite form $\Pi$ on $\mathbb{R}^n$ and a discrete set $S$, put $`\rho_{\Pi}(S)=\sum_{u\in S}e^{-\pi\Pi(u)}`$. If the Gaussian is wide enough, its sum over any coset of a lattice $\Lambda$ is close to what the integral predicts. With $`\Lambda^{*}`$ the dual lattice, the prediction and its relative error are

```math
\mathrm{vol}=\frac{1}{\sqrt{\det\Pi}\,\mathrm{covol}\,\Lambda},\qquad\epsilon(\Lambda,\Pi)=\rho_{\Pi^{-1}}(\Lambda^{*}\setminus 0).
```

For $c^2>1/(2\pi)$ put $`C(c)=c\sqrt{2\pi e}\,e^{-\pi c^2}`$, which is below 1 and decreasing, and $\eta_n(c)=C(c)^n/(1-C(c)^n)$. The next lemma is standard. Part (b) is the tail bound of [Banaszczyk](https://doi.org/10.1007/BF01445125), and parts (a) and (c) are the smoothing estimates of [Micciancio and Regev](https://doi.org/10.1137/S0097539705447360), written for a general form.

**Lemma 4 (smoothing and tails).**

(a) For every $a$, $`\rho_{\Pi}(\Lambda+a)\in\mathrm{vol}\cdot[1-\epsilon,1+\epsilon]`$, with the upper value at $a=0$. If $\Pi\le\Pi'$ then $\epsilon(\Lambda,\Pi)\le\epsilon(\Lambda,\Pi')$.

(b) For $c^2>1/(2\pi)$, the points of $\Lambda+a$ with $\Pi(u)\ge c^2n$ have $`\rho_{\Pi}`$-mass at most $`C(c)^n\rho_{\Pi}(\Lambda)`$.

(c) For such $c$, if $\Pi^{-1}(y)\ge c^2n$ on $`\Lambda^{*}\setminus 0`$ then $\epsilon\le\eta_n(c)$.

*Proof.* (a) Poisson summation gives $`\rho_{\Pi}(\Lambda+a)=\mathrm{vol}\sum_{y\in\Lambda^{*}}e^{-\pi\Pi^{-1}(y)}e^{2\pi i\langle y,a\rangle}`$, and $\Pi\le\Pi'$ gives $\Pi^{-1}\ge(\Pi')^{-1}$.

(b) For $\omega\ge 1$, part (a) gives $`\rho_{\Pi/\omega^2}(\Lambda+a)\le\omega^n\rho_{\Pi}(\Lambda)`$. The mass in question is at most $`e^{-\pi(1-1/\omega^2)c^2n}\rho_{\Pi/\omega^2}(\Lambda+a)`$. Take $\omega^2=2\pi c^2$.

(c) Part (b) for $`(\Lambda^{*},\Pi^{-1})`$ gives $\epsilon\le C(c)^n(1+\epsilon)$. ∎

### Ideals of a cyclotomic ring

Let $K$ be a cyclotomic field of degree $d\ge 2$, with ring of integers $R$ and algebraic norm $N(\cdot)$. Put $`K_{\mathbb{R}}=K\otimes\mathbb{R}`$. From here on, $\sigma$ ranges over the $d$ complex embeddings of $K$. We measure length by $`|x|^2=\frac{1}{d}\sum_{\sigma}|\sigma x|^2`$, summing over the entries of a vector or matrix. For $X^d+1$ this is the Euclidean norm of the coefficients.

Put $`v^2=|\mathrm{Disc}\,K|^{1/d}/d`$, so that $R$ has covolume $v^d$. The value of $v^2$ is 1 when the conductor is a power of two, and 0.866 for conductor 243. The discrete Gaussian $`D_{a+R,s}`$ is the distribution on $a+R$ proportional to $e^{-\pi|x|^2/s^2}$.

Ideals are convenient because neither they nor their duals have unusually short vectors. So a single number, $\mathsf{n}$ below, controls both the Gaussian sum over an ideal and its error.

**Lemma 5 (rank one).** Let $J\ne 0$ be an ideal of $R$. Let $`\Pi(x)=\frac{1}{d}\sum h_{\sigma}|\sigma x|^2`$, with weights $`h_{\sigma}>0`$ such that $`h_{\bar{\sigma}}=h_{\sigma}`$. For $s>0$ put $`\mathsf{n}=N(J)\prod_{\sigma}(s^2h_{\sigma})^{1/2}`$. Then $\mathrm{vol}=(s/v)^d/\mathsf{n}$, and $\Pi^{-1}(y)\ge(s/v^2)^2\mathsf{n}^{-2/d}$ on $`J^{*}\setminus 0`$.

*Proof.* We have $`\det\Pi=\prod h_{\sigma}`$, and $J$ has covolume $N(J)v^d$. The dual of $J$ is $`\{d\bar{u}\}`$ with $u$ in the trace dual, a fractional ideal of norm $1/(N(J)|\mathrm{Disc}|)$. By the inequality of arithmetic and geometric means,

```math
\Pi^{-1}(d\bar{u})=d^2\cdot\frac{1}{d}\sum_{\sigma}\frac{|\sigma u|^2}{h_{\sigma}}\ \ge\ d^2\Big(\frac{N(u)^2}{\prod h_{\sigma}}\Big)^{1/d}\ \ge\ d^2|\mathrm{Disc}|^{-2/d}s^2\mathsf{n}^{-2/d},
```

which is the claim. ∎

### Parameters

Fix a number of columns $k\ge 1$, a bound $\beta>0$ on the length of the answer, and a cap $N_0\ge 1$ on the height. Three more constants are free to tune: $c_0^2>1/(2\pi)$ is the margin for smoothing, $t>0$ weighs length against denominators, and $\chi>1$ sets where we cut a tail. The width $s$ of the challenges, the scale $b$ against which we measure columns, and three smoothing errors are

```math
s=v^2c_0\sqrt{d}\,N_0^{1/d},\quad b=\frac{\beta}{s\sqrt{t}},\quad\eta_0=\eta(c_0),\quad\eta_1=\eta(c_0N_0^{1/(2d)}),\quad\eta_2=\eta(c_0N_0^{1/d}).
```

Here $\eta=\eta_d$, and we require $`\eta_2<1`$. The constant of Lemma 6 and the size of a denominator at height $H$ will be

```math
\kappa_0=e^{\pi t}\frac{(1+\eta_0)(1+\eta_1)^{k-1}}{(1-\eta_2)^k},\qquad\tau(H)=v\sqrt{2d/\pi}\,H^{1/d}.
```

Lemma 7 has a growth factor $\mathsf{g}$ and a tail probability $\delta$, and $p_0$ bounds the probability of guessing one challenge:

```math
\mathsf{g}=\chi\sqrt{\frac{d}{2\pi t}},\qquad\delta=(\chi^2e^{1-\chi^2})^{d/2}\Big(\frac{1+\eta_2}{1-\eta_2}\Big)^k,\qquad p_0=\frac{(v/s)^d}{1-\eta_2}.
```

Indeed, Lemmas 4 and 5 with $\mathsf{n}=1$ give $\epsilon(R,|\cdot|^2/s^2)\le\eta_2$, so every point of $`D_{a+R,s}`$ has mass at most $p_0$.

### The height

For a matrix $W$ over $K$, the common denominators form the ideal $`\mathrm{den}\,W=\{e\in R:eW\text{ integral}\}`$. Let $`F_{\sigma}`$ be the Frobenius norm of $\sigma W$. The *joint height* of the columns, or height for short, is

```math
H(W)=N(\mathrm{den}\,W)\prod_{\sigma}(1+F_{\sigma}^2/b^2)^{1/2}.
```

The first factor charges for denominators and the second for length. When we put two matrices side by side, $`H([W\,W'])\le H(W)H(W')`$. This is because $`\mathrm{den}[W\,W']`$ contains $`\mathrm{den}\,W\cdot\mathrm{den}\,W'`$, and $1+x+y\le(1+x)(1+y)$.

**Lemma 6 (height).** Let $W\in K^{m\times k'}$ with $k'\le k$, let $`y\in K_{\mathbb{R}}^m`$ and $`a_i\in K_{\mathbb{R}}`$, and draw $`c_i\gets D_{a_i+R,s}`$ independently. Then

```math
\Pr\big[y+Wc\in R^m,\ |y+Wc|\le\beta\big]\le\frac{\kappa_0}{\min(H(W),N_0)}.
```

*Proof.* We bound the event by a Gaussian sum over a lattice, and split that into one sum over an ideal for each challenge. Since $\kappa_0$ grows with $k$, we may take $k'=k$.

*One Gaussian sum.* Let $`\Lambda=\{u\in R^k:Wu\in R^m\}`$, an $R$-module of finite index. The challenges $c$ that give an integral answer lie in one coset of $\Lambda$. If the answer is also short, then $1\le e^{\pi t}e^{-\pi t|y+Wc|^2/\beta^2}$. Multiply the Gaussian weight of $c$ by this. Apart from the factor $e^{\pi t}$, the exponent becomes $-\pi$ times

```math
(|c|^2+|y+Wc|^2/b^2)/s^2\ \ge\ \Pi(c-c^{\circ}),
```

where $c^{\circ}$ minimizes the left side, and $\Pi$ is the form with Hermitian matrix $`M_{\sigma}=(I+\sigma W^{*}\sigma W/b^2)/s^2`$ at $\sigma$.

*Splitting the form.* Complete squares from the last variable, compatibly with conjugation:

```math
u^{*}M_{\sigma}u=\sum_ih_{i,\sigma}\Big|u_i+\sum_{j<i}l_{ij,\sigma}u_j\Big|^2.
```

Here $`h_{i,\sigma}`$ is the minimum of the form over vectors $`(0,\ldots,0,1,*,\ldots,*)`$ with the 1 in place $i$, so $`h_{i,\sigma}\ge 1/s^2`$. Also $`\prod_is^2h_{i,\sigma}=\det(I+\sigma W^{*}\sigma W/b^2)\ge 1+F_{\sigma}^2/b^2`$.

*Splitting the lattice.* Let $J_i\ne 0$ be the ideal of $i$-th coordinates of the vectors of $\Lambda$ that vanish before $i$. Given $`c_1,\ldots,c_{i-1}`$, the coordinate $c_i$ ranges over a coset of $J_i$. Sum over $c_k$, then over $`c_{k-1}`$, and so on. By Lemma 4(a) each sum is largest when it is centered, so the whole is at most $`\prod_i\rho_{h_i}(J_i)`$, where $h_i$ is the form with weights $`h_{i,\sigma}`$.

*Finding the height.* Let $`\mathsf{n}_i\ge 1`$ be the number of Lemma 5 for $J_i$ and $h_i$. Take $e_i\in J_i$ and a vector $u\in R^k$ that vanishes before $i$. Then $e_iu$ is congruent modulo $\Lambda$ to a vector that also vanishes at $i$. Repeating this gives $e_1\cdots e_kR^k\subseteq\Lambda$, that is, $`\prod J_i\subseteq\mathrm{den}\,W`$. Together with the bound on the determinant, this gives $`\prod\mathsf{n}_i\ge H(W)`$.

*Applying the cap.* Choose $`\mathsf{n}'_i\in[1,\mathsf{n}_i]`$ with product $`\min(\prod\mathsf{n}_i,N_0)`$, and scale $h_i$ down by $`(\mathsf{n}'_i/\mathsf{n}_i)^{2/d}`$, which only makes the sums grow. By Lemmas 4 and 5, the $i$-th sum is at most

```math
\frac{(s/v)^d}{\mathsf{n}'_i}\Big(1+\eta\big(c_0(N_0/\mathsf{n}'_i)^{1/d}\big)\Big).
```

All $`\mathsf{n}'_i`$ are at most $N_0$, and at most one exceeds $\sqrt{N_0}$. So one of the errors is at most $\eta_0$, and the others are at most $\eta_1$. It remains to divide by the total weight of all challenges, which is at least $((1-\eta_2)(s/v)^d)^k$. ∎

**Lemma 7 (clearing denominators).** Some nonzero $`e\in\mathrm{den}\,W`$ has $`|\sigma e|^2(1+F_{\sigma}^2/b^2)\le\tau(H(W))^2`$ for all $\sigma$. For such $e$, and $c$ as in Lemma 6, $`\Pr[|eWc|>\tau(H(W))\,\mathsf{g}\beta]\le\delta`$.

*Proof.* Put $`w_{\sigma}=(1+F_{\sigma}^2/b^2)^{1/2}`$ and $\tau=\tau(H(W))$. The closed convex body $`\{x:|\sigma x|\le\tau/w_{\sigma}\text{ for all }\sigma\}`$ has volume $`(2\pi\tau^2/d)^{d/2}/\prod_{\sigma}w_{\sigma}=2^dN(\mathrm{den}\,W)v^d`$. This is $2^d$ times the covolume of $`\mathrm{den}\,W`$, so Minkowski's theorem gives $e$.

For the tail, let $V=eW/(\tau b)$, which has Frobenius norm at most 1 at each $\sigma$, and let $`0<\theta<1`$. The form $(|c|^2-\theta|Vc|^2)/s^2$ is positive and at most $|c|^2/s^2$. The eigenvalues of $`\sigma V^{*}\sigma V`$ sum to at most 1, so $`\det(I-\theta\,\sigma V^{*}\sigma V)\ge 1-\theta`$. Lemma 4(a) on $R^k$ then gives

```math
\mathbb{E}\,e^{\pi\theta|Vc|^2/s^2}\le(1-\theta)^{-d/2}\Big(\frac{1+\eta_2}{1-\eta_2}\Big)^k.
```

The event in the statement is $\pi|Vc|^2/s^2>\chi^2d/2$, and Markov's inequality at $1-\theta=\chi^{-2}$ bounds its probability by $\delta$. ∎

Let $T_d$ be the time to find such an $e$. This is a shortest-vector problem in dimension $d$, in the supremum norm over the embeddings. Only the extractor in the security proof solves it, and $T_d$ is a parameter of Theorem 5.

### Redrawing a challenge

The extractor's basic move is to take an accepted challenge and draw again until it finds another. That can take long if acceptance is rare, but it is then just as rarely needed.

**Lemma 8 (redraw).** Let $\mu$ be a distribution and $\mathcal{A}$ an event, partitioned into classes of mass at most $\mu_0$. Draw $c$, and if $c\in\mathcal{A}$, keep drawing until some $c'\in\mathcal{A}$. The mean number of redraws is at most 1. The probability that $c\in\mathcal{A}$ and $c'$ lies in the class of $c$ is at most $\mu_0$. Given $c\in\mathcal{A}$, the draws $c$ and $c'$ have the same distribution.

*Proof.* The mean is $\mu(\mathcal{A})\cdot 1/\mu(\mathcal{A})$, or 0 if $\mu(\mathcal{A})=0$. With class masses $\mu_n$, the probability is $\sum\mu_n^2/\mu(\mathcal{A})\le\mu_0$. Both draws are distributed as $\mu$ given $\mathcal{A}$. ∎

## F. The block fork

A fold normally keeps its denominators in check with a later round, a norm proof, and under Fiat–Shamir that round adds a digest to the stub. We show that the fold's own round already forces a short common denominator. A norm proof gives more: the random projection in LaBRADOR, by [Beullens and Seiler](https://eprint.iacr.org/2022/1341), shows that the committed vectors themselves are short.

Our extractor recovers the columns one at a time, each over its own denominator, and computes their height. If it is small, Lemma 7 gives a short common denominator. If it is large, then by Lemma 6 these columns almost never give a short integral answer, so a successful prover must be answering with something else. The extractor then redraws a whole *block* of challenges at once, and compares the change in the prover's answer with the change that the columns predict. Both fit the commitments, so their difference, cleared of denominators, solves Module-SIS.

Clearing denominators makes that solution longer, so we stop adding columns to the block as soon as its height passes the cap $N_0$. With the columns $1/3$, $1/5$ and $1/7$, counting only denominators, a cap of 10 would select the first two, and we would multiply by 15 instead of 105.

[Couteau, Goudarzi, Klooß and Reichle](https://eprint.iacr.org/2022/1153) obtain a short common denominator from a random linear combination over the integers, for their range proofs. [Bünz and Fisch](https://eprint.iacr.org/2022/458) analyze Bulletproofs on lattice commitments by showing that large denominators rarely give an integral answer, and [Attema, Klooß, Lai and Yatsyna](https://eprint.iacr.org/2024/2038) extend that analysis to some other rings. Our page on [height extraction for lattice folds](lattice-fold-height-extraction.md) compares the last two analyses with its own. It bounds the height of each input of a fold separately, in a form that nests, while Theorem 5 bounds one denominator for all the columns.

### The protocol and its extractor

Let $q$ be an integer, and $A$ a matrix over $R_q=R/qR$ with $m$ columns. The prover sends commitments $t_0,\ldots,t_k$, receives independent challenges $`c_i\gets D_{R,s}`$, and returns $z\in R^m$. The verifier accepts if

```math
|\sigma c_i|\le T\ \text{ for all }i,\sigma,\qquad Az=t_0+\sum_ic_it_i\bmod q,\qquad|z|\le\beta,
```

and an arbitrary further deterministic predicate holds. That predicate is where an application tests its own claims about the columns.

We assume that the nonzero $x\in R$ with all $|\sigma x|\le 2T$ are units modulo $q$, so that we can divide by a difference of challenges. For a prime $q$ of residue degree $f$ this holds if $q^{f/d}>2T$, since a nonzero non-unit has norm at least $q^f$.

A *Module-SIS solution of norm $`B<q`$* is a nonzero $x\in R^m$ with $Ax=0\bmod q$ and $|x|\le B$. It is nonzero modulo $q$ as well, because nonzero elements of $R$ have length at least 1. For uniform $A$, finding one is the Module-SIS problem of [Langlois and Stehlé](https://eprint.iacr.org/2012/090), with the Euclidean norm scaled by $1/\sqrt{d}$.

**Theorem 5 (the block fork, interactive).** Let $`B=\max\big(8T,\ \tau(N_0^2)(2+2\mathsf{g})\big)\,\beta<q`$. There is an extractor that uses at most $k+3$ runs of the prover on average, arithmetic on ideals of $R$, and at most one call of time $T_d$. Except with probability $\kappa_0/N_0+2\delta+kp_0$, either the first run rejects, or the extractor outputs a Module-SIS solution of norm $B$, or it outputs $W\in K^{m\times k}$, $y\in K^m$, a nonzero $e\in R$ and an accepted $(c'',z'')$ such that:

- $AW=(t_1,\ldots,t_k)$ and $Ay=t_0$ modulo $q$;
- $H(W)\le N_0$, and $eW$ and $ey$ are integral;
- $|\sigma e|\le\tau(N_0)$ and $`|\sigma(eW)|_F\le\tau(N_0)\,b`$ for all $\sigma$, where $`|\cdot|_F`$ is the Frobenius norm;
- $z''=y+Wc''$ over $K$.

The challenge $c''$ is drawn after $(W,y)$. If $\mathrm{Bad}(W,y)$ is a set of challenges of mass at most $\mu_1$, then $c''$ avoids it, with $\mu_1$ added to the error. Two columns extracted for the same $t_i$ either agree or give a solution of norm $8T\beta$.

*Proof.* Fix the prover's randomness, so that $z$ is a function of $c$. Let $\mathcal{A}$ be the set of accepted challenges and $\varepsilon$ its mass. Run the prover once, and stop if it is rejected.

(1) *The columns.* For each $i$, redraw coordinate $i$ of the first challenge until the prover is accepted, as in the coordinate-wise extraction of [Fenzi, Moghaddas and Nguyen](https://eprint.iacr.org/2023/846). Let $e_i$ be the difference of the two challenges and $v_i$ that of the two answers. By Lemma 8, with single values as classes, this costs one run on average, and $e_i=0$ with probability at most $p_0$. Otherwise $e_i$ is a unit modulo $q$, with $|\sigma e_i|\le 2T$, $|v_i|\le 2\beta$ and $Av_i=e_it_i$.

Put $W_i=v_i/e_i$. It can be reduced modulo $q$, and $AW_i=t_i$. Whenever $eW_i$ is integral we have $e_iA(eW_i)=ee_it_i$, and so $A(eW_i)=et_i$.

(2) *A fresh run.* The columns depend on the first challenge, and Lemmas 6 and 7 need an independent one. So draw whole challenges until one, $c$, is accepted, with answer $z$. This stage is entered with probability at most $\varepsilon$, and $c$ is distributed as a challenge given $\mathcal{A}$, independently of $W$. So the stage costs one run. For the same reason, we may bound any later cost or failure by fixing the worst $W$, drawing $c$ once, and continuing only if $c\in\mathcal{A}$. The matrix $W$ decides which of the next two stages applies, so their errors do not add.

(3) *Large height.* Suppose that $H(W)>N_0$. If some single column has $H(W_i)>N_0$, take the block $`I=\{i\}`$. Otherwise let $I$ be the shortest prefix of the columns with $H(W_I)>N_0$. Its last column multiplies the height by at most $N_0$, so $H(W_I)\le N_0^2$.

Redraw $c_I$ until acceptance, getting $(c',z')$. Sort the accepted values of $c_I$ into classes by $z-W_Ic_I$. In the class $y_0$, the vector $y_0+W_Ic_I$ is integral and of length at most $\beta$, so by Lemma 6 the class has mass at most $\kappa_0/N_0$. By Lemma 8, at the cost of one run and that error, $`c'_I`$ lies in another class than $c_I$. That is,

```math
x=(z-z')-W_I(c_I-c'_I)\ne 0.
```

For a single column, output $`e_ix=e_i(z-z')-v_i(c_i-c'_i)`$, which has norm at most $8T\beta$. For a prefix, take $e$ from Lemma 7 for $W_I$, and output $ex$. This has norm at most $\tau(N_0^2)(2+2\mathsf{g})\beta$ unless $|eW_Ic_I|$ or $`|eW_Ic'_I|`$ exceeds the bound of Lemma 7, and by Lemmas 7 and 8 each does so with probability at most $\delta$. Both outputs are integral and lie in the kernel of $A$.

(4) *Small height.* If $H(W)\le N_0$, put $y=z-Wc$ and take $e$ from Lemma 7 for $W$. Draw whole challenges until some $(c'',z'')$ is accepted, which costs one run. The vector $e(z''-z)-eW(c''-c)$ is integral and lies in the kernel of $A$, and its norm is at most $\tau(N_0)(2+2\mathsf{g})\beta$ except with probability $2\delta$. If it is nonzero it is a solution, and if it is zero then $z''=y+Wc''$. Given $(W,y)$, the challenge $c''$ lies in Bad with probability at most $\mu_1/\varepsilon$, and the stage is entered with probability at most $\varepsilon$.

Finally, for two extractions of one column, $`e_iv'_i-e'_iv_i`$ lies in the kernel of $A$ and has norm at most $8T\beta$. ∎

A sampler within statistical distance $\Delta$ of $`D_{R,s}`$ adds $4k\Delta$ to the error: $k\Delta$ in stage (1), and $3k\Delta$ in stage (3) or (4). A verifier may also prefer to sample $c$ conditioned on the bound $T$. If that bound holds with probability $\omega$, then conditioning the same experiment on its first draw divides all the errors, and the $k+2$ extra runs, by $\omega$.

Under Fiat–Shamir, the fold costs the usual factor. Let a point of the oracle hold $t_0,\ldots,t_k$ and the application's claims, let its answer be the $k$ challenges, and let a classical prover make $Q$ queries and name a point in its output. Then Theorem 5 holds for the point that the first run names, with its errors multiplied by $Q+1$, in $1+(k+2)(Q+1)$ runs on average.

To see this, fix a point and all other answers, and accept a run only if it names that point. As a function of the answer there, this is a prover for Theorem 5, and it adds no error and no runs if no answer makes it name the point. A run that does not ask a point is the same for every answer there. So for each oracle at most $Q+1$ points count, those asked and the one named, and we sum over them as in Lemma 12 of [height extraction for lattice folds](lattice-fold-height-extraction.md).

### Limits

To save a digest in a stub, the fold would have to sit in a batch scheme with zero knowledge, and that is open. At the least, every run needs a fresh mask, since two honest answers on one mask reveal $W(c-c')$.

The theorem also stops short of showing that $W$ itself is integral. What it extracts is $eW$, with a short $e$. This $e$ is a unit modulo $q$ if $\tau(N_0)\le 2T$, as at the parameters of Section H, but it need not be one in general.

The reduction also takes time. The best general algorithms for the call of time $T_d$ are exponential in $d$. As a guide, at classical [core-SVP rates](../../conventions.md#block-sizes) one Euclidean shortest vector costs $2^{19}$, $2^{37}$ and $2^{47}$ in the degrees 64, 128 and 162 of Section H. The number of runs is a mean, so Module-SIS must resist attackers whose time is bounded only on average. Lemma 7 of [our merge proof with four challenges](four-coin-merge-node.md) passes to strict time at the price of a square root, if the chance of solving the instance grows at most linearly with time.

## G. The ticket: a message with no challenge

A stub names the points that give a prover's challenges, so a message with no challenge has nothing to name. We build one by moving work into a *registration*, which a wallet carries out before it knows the statement. This is case (c) of Section D.

The wallet picks a random mask bit for each hidden input of a Boolean circuit, and for the output of each AND gate. Its message will show each of these values plus its mask, which reveals nothing. Anyone can follow the XOR gates on the masked values. For each AND gate, the wallet prepares the truth table in terms of masked values. Say that the masks are 1 and 0 on the inputs, and 1 on the output. Then for the masked inputs 00, 01, 10 and 11, the right masked outputs are 1, 0, 1 and 1. These are the scrambled tables of the TinyTable protocol, by [Damgård, Nielsen, Nielsen and Ranellucci](https://eprint.iacr.org/2016/695). The wallet commits to all the tables, and at registration it proves in zero knowledge that they are well formed. We call this prepared material a *ticket*.

The tables reveal the masks, so we must check the gates without opening them. Write 0 as $+1$ and 1 as $-1$, so that our table is $(-1,+1,-1,-1)$. From the message, anyone can build a *selector*, which holds the sign of the masked output at the position of the masked inputs. If those inputs are 01, the selector is $(0,+1,0,0)$ for the right output and $(0,-1,0,0)$ for the wrong one. Its inner product with the table is $+1$ if the gate holds and $-1$ if it fails. Summed over $N$ gates, as integers, these give $N$ only if every gate holds. A random challenge is normally there to stop errors from canceling, and here they all push the same way.

It remains to open that sum. Arrange the tables as a matrix $\mathsf{X}$ with $m$ rows and $K$ columns, arrange the selectors likewise as $\Phi$, and commit to each column of $\mathsf{X}$ with a linear lattice commitment. Anyone can then compute commitments to the $m\times m$ matrix of inner products between rows of $\mathsf{X}$ and rows of $\Phi$, and the wallet can open them. The diagonal holds the sum for each row. The other entries would leak, so the ticket also commits to a Gaussian mask that covers them. The commitments grow with $K$ and the opening with $m^2$, while $mK$ is proportional to $N$. Taking $K\approx m^2$ gives a message of $N+|w|+\tilde{O}(N^{2/3})$ bits for a witness $w$ (Section G3).

[Abram, Roy and Scholl](https://eprint.iacr.org/2024/814) balance a matrix in the same way for their succinct vector oblivious linear evaluation, and the masked opening has the form of the one-time signature of [Lyubashevsky and Micciancio](https://eprint.iacr.org/2013/746). Commitments to preprocessed material also make multi-party computation publicly checkable, in the work of [Baum, Damgård and Orlandi](https://eprint.iacr.org/2014/075) and, with lattice commitments, of [Rivinius, Reisert, Rausch and Küsters](https://eprint.iacr.org/2022/436).

[Kim and Wu](https://eprint.iacr.org/2018/272) build lattice NIZKs whose preprocessing can be reused, and whose proofs are asymptotically shorter than ours. They list earlier NIZKs from one-way functions whose preprocessing, like a ticket, is safe for one statement only. With fully homomorphic encryption, [Gentry et al.](https://doi.org/10.1007/s00145-014-9184-y) shrink any NIZK to the length of its witness plus a fixed polynomial in the security parameter, without adding a registration.

### G1. Construction

**The circuit.** The relation $\mathcal{R}$ is given by a circuit over $`\mathbb{F}_2`$, in which XOR is free. Its *variables* are the hidden inputs $w$, a flag $f$, and the outputs of the AND gates. A gate has an output variable $z$ and two inputs $p,q$, which are affine forms in earlier variables and the bits of $x$. The circuit ends in tests $o_1,o_2,\ldots$, which are all zero exactly when $(x,w)\in\mathcal{R}$. We add three kinds of gates, and $N$ counts all gates.

- A chain of gates computes the OR of the tests as one form $\mathsf{e}$, by $`\mathsf{e}_1=o_1`$ and $`\mathsf{e}_{i+1}=\mathsf{e}_i+o_{i+1}+\mathsf{e}_io_{i+1}`$.
- One *check gate* has inputs $\mathsf{e}$ and $1+f$, and the constant 0 as its output. With $f=0$ it says that all tests vanish. With $f=1$ it always holds, which will be the simulator's way out.
- One *dummy gate* for each pair of bits of $x$, padded to even length, takes these bits as its inputs. These gates tie the message to the statement.

**Masks and tables.** The mask $a$ is uniform on all variables but $f$, and $a_f=0$. For a form $p$, let $a_p$ be its linear part evaluated at $a$. The *table* of a gate is $\tau(u,u')=(a_p+u)(a_q+u')+a_z$. For a vector $d$ of masked values, let $d_p$ be the value of $p$ at $(d,x)$. At the check gate, $a_z=d_z=0$. Since $p(d+a)=d_p+a_p$, a gate holds on the unmasked values $d+a$ exactly when $\tau(d_p,d_q)+d_z=0$.

**The layout.** Each matrix entry is a polynomial, which serves up to $D$ gates at once. Let $R=\mathbb{Z}[X]/(X^D+1)$, with $D\ge 4$ a power of two, and with lengths and embeddings $\sigma$ as in Section E. A bar is the conjugation $X\mapsto X^{-1}$, a star is the conjugate transpose, and $\mathrm{ct}$ is the constant term. Then $`\mathrm{ct}(y_1\bar{y}_2)=\langle y_1,y_2\rangle`$ is the inner product of the coefficients.

The $K$ columns come in groups of four, indexed within a group by $(u,u')$. Each gate has its own triple of row, group and coefficient, and so four cells. Row $i$ has an even number $n_i$ of gates. For a secret sign $b=\pm 1$, the matrix $\mathsf{X}\in(\frac{1}{2}R)^{m\times K}$ holds $b(-1)^{\tau(u,u')}/2$ in the four cells of each gate and 0 elsewhere, so $|\mathsf{X}|^2=N$. The matrix $\Phi(d,x)\in R^{m\times K}$ holds $(-1)^{d_z}$ in cell $(d_p,d_q)$ of each gate and 0 elsewhere. We write $\Phi_i$ for its row $i$, and $\mathrm{op}(\Phi)$ for the largest singular value of any $\sigma\Phi$.

Put $`\mathsf{P}=\mathsf{X}\Phi^{*}`$. The sums that we want are the constant terms on its diagonal, and everything else must be hidden. So a prime on an $m\times m$ matrix deletes those $m$ terms, leaving $n'=m^2D-m$ coefficients.

**Lemma 9 (the product of tables and selectors).**

(a) $`\mathrm{ct}(\mathsf{P}_{ii})=b(n_i/2-\mathrm{viol}_i)`$, where $`\mathrm{viol}_i`$ counts the gates of row $i$ that fail on $d+a$.

(b) $\mathsf{P}$ lies in a coset $\mathcal{C}=-\mathcal{C}$ of $R^{m\times m}$ that depends only on the layout.

(c) If all gates hold and $\mathrm{op}(\Phi)\le S$, then $|\mathsf{P}'|^2\le S^2N-\sum n_i^2/4$.

(d) With $`\alpha_i=\Phi_i\Phi_i^{*}`$, we have $`|\sigma\Phi_i|^2\le\min(n_i+\sqrt{D}\,|\alpha_i-n_i|,\ KD^2/4)`$, and $\mathrm{op}(\Phi)^2\le mKD^2/4$.

(e) $\Phi$ determines $x$.

*Proof.* (a) Each gate adds $b(-1)^{\tau(d_p,d_q)+d_z}/2$.

(b) Let $`\iota_{i\gamma}\in R`$ have a 1 at each coefficient that is used in row $i$ and group $\gamma$. Modulo 2, each of the four entries of $2\mathsf{X}$ there is $`\iota_{i\gamma}`$, and the four entries of $\Phi_j$ sum to $`\iota_{j\gamma}`$. So $`2\mathsf{P}_{ij}\equiv\sum_{\gamma}\iota_{i\gamma}\bar{\iota}_{j\gamma}`$.

(c) At each $\sigma$, $`|\sigma\mathsf{X}\,\sigma\Phi^{*}|_F\le S|\sigma\mathsf{X}|_F`$. Average the squares, and remove the terms of (a).

(d) We have $|\sigma\Phi_i|^2=\sigma\alpha_i$, and $|\sigma y|\le\sqrt{D}|y|$ for every $y$. For an entry $y$ of $\Phi$, $|\sigma y|$ is also at most its number of nonzero coefficients, and a group has at most $D$ of these in a row.

(e) The occupied cell of a dummy gate names its two bits. ∎

**Parameters.** The modulus is a prime $Q\equiv 5\bmod 8$, so that $R_Q$ is a product of two fields of size $Q^{D/2}$. Half-integers are reduced using the inverse of 2. The commitment key $`A=[A_m\,A_r]`$ over $R_Q$ has $k$ rows. The part $A_m$ multiplies the $m$ rows of data, and $`A_r=[I_k\,A']`$ multiplies $\nu$ rows of randomness, with $A_m$ and $A'$ uniform. This is the normal form of Module-SIS, and a uniform matrix can be put in this form, with the same kernel, except with probability $4Q^{-D/2}$.

Soundness rests on Module-SIS for $A$, so nobody may hold a trapdoor for it. The key can be expanded from a public seed by a hash that we treat as a random oracle. A setup that may pick among many seeds then multiplies the Module-SIS advantage, and the $2^{-256}$ of Lemma 10, by at most their number.

The hash $\mathsf{H}$ need only be collision resistant. We also fix widths $s_1,s_2,\varsigma$, a number $j$ of low bits to drop from commitments, a number $J$ of tries, a repetition rate $\mathsf{M}>1$, and bounds $S\ge 1$, $S_f$, $B_r$, $B_u$ and $B_z$. The string $id$ lists $A$, the circuit, the layout and all parameters. The distribution $D_s$ draws each coefficient from the integer Gaussian proportional to $e^{-\pi u^2/s^2}$. The function $\mathsf{g}(y)\propto e^{-|y|^2/(2\varsigma^2)}$ on $\mathbb{R}^{n'}$ is normalized to sum to 1 on $\mathbb{Z}^{n'}$.

**Making a ticket.**

1. Draw $a$, $b$, and $`r\gets D_{s_1}`$ in $R^{\nu\times K}$. Commit to the tables as $T=A\binom{\mathsf{X}}{r}$.
2. Split $T=2^jT_1+T_0$, where the coefficients of $T_0$ are at most $2^{j-1}$ in absolute value. Only $T_1$ will be sent, so move $T_0$ into the randomness: with $r'=r-\binom{T_0}{0}$ and $Y=\binom{\mathsf{X}}{r'}$, we have $AY=2^jT_1$.
3. For each try $l\le J$, draw a Gaussian mask $U^l=\binom{U_m^l}{U_r^l}$, with $(U_m^l)'\gets\mathsf{g}$ and $`U_r^l\gets D_{s_2}`$ in $R^{\nu\times m}$. Set $`\mathrm{ct}(U_{m,ii}^l)=-bn_i/2`$, which cancels the sum of a row whose gates all hold. Commit to the mask as $T_U^l=AU^l$, and draw a uniform $\varkappa_l\in[0,1]$.
4. The ticket's *handle* is the digest $h=\mathsf{H}(id,T_1,\mathsf{H}(T_U^1),\ldots,\mathsf{H}(T_U^J))$.

If $|r'|>B_r$, or some column of a mask has $|U_i^l|>B_u$, resample everything. Let $\mathsf{p}$ bound the probability of this, also for tickets with $a_f=1$.

**Registration.** A zero-knowledge argument of knowledge, Reg, admits $h$ to a registry once it has proved the following relation, Tkt. There are $(a,b,r',U,T_1)$ such that:

- $a_f=0$, $b=\pm 1$, and $\mathsf{X}$ is built from $(a,b)$ under $id$;
- $r'$ and all $U^l$ are integral and within the bounds $B_r$ and $B_u$;
- $`\mathrm{ct}(U_{m,ii}^l)=-bn_i/2`$ for every $l$ and $i$;
- $AY=2^jT_1$, and $h$ is as above with $T_U^l=AU^l$.

Tkt is an NP relation that does not mention $x$, so Reg can be any general-purpose argument, made before the statement is known. We treat it as a black box, and Section H gives the size of Tkt. The simulator of Reg receives $(id,h)$. We write $`\mathrm{Adv}_{\mathrm{Reg}}`$ for its zero-knowledge error over all sessions of a game, against distinguishers that know the tickets. A bound that contains this term holds for the attackers that Reg resists.

**Prove.** Evaluate the circuit with $f=a_f$, and let $d$ be the values plus $a$. Abort unless all gates hold and $\mathrm{op}(\Phi)\le S$. Try $l$ gives the opening $`Z=\binom{Z_m}{Z_r}=U^l+Y\Phi^{*}`$. Keep the first try with

```math
\varkappa_l<\frac{e^{|\mathsf{P}'|^2/(2\varsigma^2)}}{\mathsf{M}\cosh(\langle Z'_m,\mathsf{P}'\rangle/\varsigma^2)}.
```

This is the bimodal rejection step of [Ducas, Durmus, Lepoint and Lyubashevsky](https://eprint.iacr.org/2013/383), and it is the reason for the sign $b$. Abort if no try is kept or Check fails. The message is $(T_1,d,l,Z)$ and the digests of the other $J-1$ mask commitments. Prove is deterministic given the ticket, and any abort uses the ticket up.

**Check.** Compute $\Phi$ from $(d,x)$, and recover the mask's commitment from the equation $`T_U=AZ-2^jT_1\Phi^{*}`$. Accept if:

- $1\le l\le J$, and the handle recomputed with $T_U$ in position $l$ is in the registry;
- $d_f=0$, and $`\mathrm{ct}(Z_{m,ii})=0`$ for all $i$;
- $Z_m\in\mathcal{C}$, $Z_r$ is integral, and every column has $|Z_i|\le B_z$;
- $`\min(n_i+\sqrt{D}|\alpha_i-n_i|,\ KD^2/4)\le S_f^2`$ for all $i$.

### G2. Soundness

The registered ticket gives one short opening of the commitments that Check computes, and the message gives another. If they agree, the zeros on the diagonal say that every gate holds.

**Theorem 6 (soundness).** Let $`\beta=B_z+B_u+S_f\sqrt{N+B_r^2}<Q`$. A witness of Tkt for $h$ and a message for $x$ that is accepted under $h$ give a witness for $x$, a collision of $\mathsf{H}$, or a Module-SIS solution of norm $\beta$ for $A$.

The bounds in $\beta$ are those that the extracted witness and message satisfy, so they must include any slack of the proofs that certify them.

*Proof.* Unless there is a collision, $id$, $T_1$ and $T_U=T_U^l$ are the registered ones. Let $`v_i=Z_i-Y\Phi_i^{*}-U_i^l`$. Then $Av_i=0$, and $v_i$ is integral by Lemma 9(b). At each $\sigma$, Lemma 9(d) gives $`|\sigma Y\,\sigma\Phi_i^{*}|\le|\sigma Y|_FS_f`$, so $|v_i|\le\beta$, and a nonzero $v_i$ is a solution.

If all $v_i=0$, then $`0=\mathrm{ct}(Z_{m,ii})=-b\,\mathrm{viol}_i`$ over the integers, so all gates hold on $d+a$. There $f=d_f+a_f=0$, so $\mathsf{e}=0$ and all tests vanish. The input part of $d+a$ is a witness. ∎

[Lean](../../lean/recursion/stub-batching-barriers/) proves the algebra of the proof's second paragraph. `table_iff` is the identity for one table, and `ct_diag` is Lemma 9(a). Given the constant term that Tkt certifies, `ring_row_iff` says that $`\mathrm{ct}(U_{m,ii}+\mathsf{P}_{ii})`$ vanishes exactly when all gates of the row hold, and `check_gate_iff` that, when the gates that compute $\mathsf{e}$ hold, the check gate holds exactly when $f=1$ or all tests vanish.

The theorem starts from a witness of Tkt. A bound against an attacker adds the error and the time of Reg's extractor, which must reach whichever registered handle the attacker uses.

It matters that the handle binds $id$. Take a circuit that chains hash calls, and a second one in which every call has fresh hidden inputs. A ticket for the second circuit has separate masks for the output of one call and the input of the next. Its owner runs the calls on unrelated inputs, having chosen these masks so that the two masked values are equal. The message then gives the same $\Phi$ under either wiring, so under a handle that left out $id$ it would pass Check for the chain, on an output that the chain does not have. The [prototype](../../code/recursion/stub-batching-barriers/ticket/) of Section H runs this attack.

### G3. Privacy for one use

The masked values $d$ are uniform as long as nothing else reveals $a$. Three things could: the commitments, the top part $Z_m$ of the opening, and its bottom part $Z_r$. The rejection step takes care of $Z_m$. For the other two, we make the commitments' randomness wide enough that its Gaussian sum is nearly the same over every coset of the kernel of $A_r$.

Let $`\Lambda=\{u\in R^{\nu}:A_ru=0\bmod Q\}`$, which has index $Q^{kD}$. Fix a width $s_0$ with $6\le s_0\le\sqrt{Q/D}/4$ and $Q^{kD}/s_0^{\nu D}\le 2^{-400}$, and let $\nu D\le 2^{60}$. Put

```math
\epsilon_1=2^{-143}+3\nu De^{-\pi s_0^2},\qquad\epsilon=(1+\epsilon_1)^{K+Jm}-1.
```

These will be the errors for one committed column and for all $K+Jm$ of them. We call $A'$ *good* if the smoothing error of Section E satisfies $\epsilon(\Lambda,|\cdot|^2/s_0^2)\le\epsilon_1$.

**Lemma 10 (most keys are good).** All but a fraction $2^{-256}$ of the matrices $A'$ are good. For good $A'$, $n\le K+Jm$ and any positive definite form $\Pi\le|\cdot|^2/s_0^2$, we have $\epsilon(\Lambda^n,\Pi)\le\epsilon$. For such a form on one column, the distribution proportional to $e^{-\pi\Pi}$ on any translate of $\Lambda$ gives each vector mass at most $2^{-400}/(1-\epsilon)$.

*Proof.* We bound the mean of the Gaussian sum over the dual lattice, $`\Lambda^{*}=\frac{1}{Q}\{y:y\equiv A_r^{*}t,\ t\in R_Q^k\}`$. Let $\omega=Q/s_0$ and $\rho(y)=e^{-\pi|y|^2/\omega^2}$. The nonzero vectors with $t=0$ contribute $(\sum_ne^{-\pi s_0^2n^2})^{\nu D}-1\le 3\nu De^{-\pi s_0^2}$.

Since $Q$ has order $D/2$ modulo $2D$, the ideal $QR$ is a product of two primes of norm $Q^{D/2}$. For $t\ne 0$, the ideal $\mathfrak{a}$ generated by $Q$ and the entries of $t$ is $R$ or one of these, and $`(A')^{*}t`$ is uniform on $(\mathfrak{a}/QR)^{\nu-k}$. Lemma 5 with $s=\omega$, $\mathsf{n}=N\mathfrak{a}$ and $\omega/\sqrt{Q}\ge 4\sqrt{D}$ gives $\rho(\mathfrak{a})\le\omega^D(1+\eta_D(4))/N\mathfrak{a}$, and $\mathfrak{a}/QR$ has $Q^D/N\mathfrak{a}$ elements. So the mean contribution of $\mathfrak{a}$ is at most

```math
\rho(\mathfrak{a})^k\Big(\frac{\rho(\mathfrak{a})N\mathfrak{a}}{Q^D}\Big)^{\nu-k}\le(1+\eta_D(4))^{\nu}\,\frac{(Q^D/N\mathfrak{a})^k}{s_0^{\nu D}}.
```

As $`C(4)<2^{-68}`$, the three ideals contribute at most $2^{-399}$ in all, and Markov's inequality at $2^{-143}$ gives the first claim. The second is Lemma 4(a). For the third, a vector has weight at most 1, and the total weight is at least that for $|\cdot|^2/s_0^2$, which is at least $(1-\epsilon)s_0^{\nu D}/Q^{kD}$. ∎

We compare the real message with an experiment, *Ideal*, that has no witness. It uses the rate $\vartheta$ at which tries are kept, and a form $`\mathsf{q}_{\Phi}`$ that describes the Gaussian $`U_r^l+r\Phi^{*}`$:

```math
\vartheta=\frac{\mathsf{g}(\mathcal{C}')}{\mathsf{M}},\qquad\mathsf{q}_{\Phi}(\tilde{Z})=\min_{r\text{ real}}\Big(\frac{|r|^2}{s_1^2}+\frac{|\tilde{Z}-r\Phi^{*}|^2}{s_2^2}\Big).
```

1. Give the attacker uniform $(T,T_U^1,\ldots,T_U^J)$, and receive $x$.
2. Draw $d$ uniformly with $d_f=0$, and abort if $\mathrm{op}(\Phi)>S$. Draw a geometric $l$ of rate $\vartheta$, and abort if $l>J$.
3. Draw $`Z'_m`$ from $\mathcal{C}'$ in proportion to $\mathsf{g}$, and set the diagonal constants to zero.
4. Draw $\tilde{Z}$ in proportion to $`e^{-\pi\mathsf{q}_{\Phi}}`$ from the set $`\{A_r\tilde{Z}=T_U^l+T\Phi^{*}-A_mZ_m\}`$, and put $`Z_r=\tilde{Z}-\binom{T_0}{0}\Phi^{*}`$.
5. Run Check, with the handle of these commitments registered, and send the message if it passes.

**Theorem 7 (one use).** Let $A'$ be good; for uniform $A'$, add $2^{-256}$ to each error. Suppose that $1/s_1^2+S^2/s_2^2\le 1/s_0^2$ and $2\varsigma^2\ln\mathsf{M}\ge S^2N-\sum n_i^2/4$, and that tickets are sampled exactly, with true randomness.

(a) *Hiding.* Fix $`a_f\in\{0,1\}`$. An unbounded attacker sees $(T,T_U^1,\ldots,T_U^J)$, chooses one $(x,w)$ on which all gates hold with $f=a_f$, and sees the message or the abort. Its view is within statistical distance $4\epsilon+\mathsf{p}$ of Ideal.

(b) *Simulation.* Take $\mathsf{u}$ tickets of uncorrupted wallets, each used once on an adaptively chosen $(x,w)\in\mathcal{R}$. A simulator without witnesses has error at most $`\mathsf{u}(8\epsilon+2\mathsf{p})+\mathrm{Adv}_{\mathrm{Reg}}`$.

(c) *No use by others.* Let $(1-\epsilon)(1-\mathsf{p})\ge 1/2$ and $`\max(\beta,2B_z)<Q`$. For a real or simulated ticket, an attacker sees Reg and at most one run of Prove, made after the handle is registered. It outputs a message, with values $(\hat{\Phi},\hat{l},\hat{Z})$, that is accepted under this handle. If Prove sent nothing, or $(\hat{\Phi},\hat{l})$ differs from the pair $(\Phi,l)$ of the message sent, then the ticket gives a collision or a Module-SIS solution of norm $\beta$, except with probability $`2^{-399}+\mathrm{Adv}_{\mathrm{Reg}}`$. If the pairs are equal and $\hat{Z}\ne Z$, we get a collision or a solution of norm $2B_z$.

*Proof.* (a) Drop the resampling, at cost $\mathsf{p}$. The hypothesis gives $s_1,s_2\ge s_0$.

*The commitments.* Given $(a,b,U_m,\varkappa)$, a value of $(T,T_U)$ has probability proportional to the Gaussian mass of a coset of $\Lambda^{K+Jm}$. By Lemmas 4(a) and 10, this probability is at least $(1-\epsilon)/(1+\epsilon)$ times the uniform one. So at cost $2\epsilon$ we may draw $(T,T_U)$ uniformly, and then $(r,U_r)$ from the Gaussians on their cosets. Now the choice of $(x,w)$ is independent of $(a,b,U_m,\varkappa)$, so $d$ is uniform. Given the choice and $d$, the mask $a$ is fixed, and $`\mathsf{P}=b\mathsf{P}_0`$ with $`\mathsf{P}_0`$ fixed and $b$ uniform.

*The top part.* For $z\in\mathcal{C}'$, one try gives $`Z'_m=z`$ with probability $`\mathsf{g}(z-b\mathsf{P}'_0)`$. Over the two signs this averages to

```math
\mathsf{g}(z)\,e^{-|\mathsf{P}'_0|^2/(2\varsigma^2)}\cosh(\langle z,\mathsf{P}'_0\rangle/\varsigma^2).
```

The ratio in Prove is at most 1 by Lemma 9(c), does not depend on $b$, and is even in $z$. So for uniform $b$, the value $z$ is drawn and kept with probability $\mathsf{g}(z)/\mathsf{M}$. The map $z\mapsto-z$ shows that a try is kept with probability $\vartheta$ for each $b$, so $b$ stays uniform after a rejection. Thus $(l,Z_m)$ is distributed as in Ideal, with Lemma 9(a) for the diagonal.

*The bottom part.* Condition on everything but $(r,U_r)$. Then $`\tilde{Z}=U_r^l+r\Phi^{*}`$ lies in the set of step 4, because $A_rU_r^l=T_U^l-A_mU_m^l$ and $A_rr=T-A_m\mathsf{X}$. Each $\tilde{Z}$ in that set is compatible with every $r$ in the coset of $r$. So its mass is proportional to

```math
e^{-\pi\mathsf{q}_{\Phi}(\tilde{Z})}\sum_re^{-\pi\Pi(r-r^{\circ})},\qquad\Pi(r)=\frac{|r|^2}{s_1^2}+\frac{|r\Phi^{*}|^2}{s_2^2}\le\frac{|r|^2}{s_0^2},
```

where $r^{\circ}$ attains the minimum in $`\mathsf{q}_{\Phi}`$. The sum is constant within a factor $1\pm\epsilon$, which costs another $2\epsilon$. Finally, Check reads only public data.

(b) Simulate Reg, whose view then depends on a ticket only through $h$. The simulator makes tickets with $a_f=1$ and runs Prove on $w=0$. All gates hold, since $1+f=0$. Apply (a) twice for each ticket, to pass from the real game through Ideal to the simulated one.

(c) Define $`\hat{v}_i`$ for the attacker's message as in the proof of Theorem 6. Unless there is a collision, each $`\hat{v}_i`$ is zero or a solution. In the first case, we show that making them all zero requires guessing a column of the ticket's randomness. This event can be tested with the ticket, so we may simulate Reg.

Let $(\Phi,l,Z)$ be the kept try, if there is one. If it was not sent, it failed a test of Check on $(\Phi,Z)$. With the same pair, $\hat{v}=0$ would give $\hat{Z}=Z$, which fails too, so here also the pairs differ. Drop the resampling, which costs a factor of at most $1/(1-\mathsf{p})$. Condition on $a,b,U_m,\varkappa,T,T_U,\tilde{Z}$ and the attacker's randomness, which together fix its output.

If $\hat{l}$ is not the kept index, then $U_r^{\hat{l}}$ is a Gaussian on a coset, independent of $r$, and given $r$ the equation $`\hat{v}_1=0`$ fixes its first column. Otherwise some $`\hat{\Phi}_{ik'}\ne\Phi_{ik'}`$. As $R$ is a domain, the equation $`\hat{Z}_{r,i}-Z_{r,i}=r'(\hat{\Phi}_i-\Phi_i)^{*}`$ then fixes column $k'$ of $r$, given the other columns. That column is distributed in proportion to $e^{-\pi\Pi'}$ on a translate of $\Lambda$, where $\Pi'$ is the restriction of $\Pi$. Lemma 10 bounds the probability of either guess.

In the second case, $A(\hat{Z}-Z)=0$ and the difference is integral. ∎

In Lean, `keep_law`, `keep_le_one` and `keep_even` prove the three facts about the rejection step in the proof of (a): a value $z$ is drawn and kept with weight $\mathsf{g}(z)/\mathsf{M}$, the ratio is at most 1, and the step is symmetric in the sign. The rest of the theorem is proved on paper.

Since $\Phi$ determines $x$, the first case of (c) covers any attempt to move a message to another statement. A change to $d$ that keeps every $d_p$, $d_q$ and $d_z$ still passes Check. An example is to flip two hidden inputs that enter only through their sum.

The simulator's tickets in (b) lie outside Tkt and can prove any $x$. Part (c) covers messages under their handles. For new handles, soundness beside that simulator needs Reg to be simulation-extractable.

**Seeded randomness.** A wallet that derives a ticket from its seed must use $\mathrm{PRF}(seed,id,nonce)$. Here $id$ also names the build of the prover's software, and the nonce is freshly random or made unique by consensus. The seed may serve only as the PRF's key, on distinct inputs, so it cannot be part of $w$. One hybrid step for each seed then replaces the outputs by true randomness, and Theorem 7 holds against efficient attackers, with the PRF advantage added once per wallet.

The same $(id,nonce)$ gives the same ticket, and proving with it again is a second use. A derivation that omits $id$ is worse, because two different handles can then share their masks on common variables. That also leaks as in Section G4, and a registry that checks for duplicates will not see it.

**The rate of resampling.** The errors of Theorem 7 contain $\mathsf{p}$, so $B_r$ and $B_u$ must leave room for a tail that is as small as $\epsilon$. Represent the coefficients of $T$ by $Q$ consecutive integers, and take those of $T_0$ in $[-2^{j-1},2^{j-1})$.

**Lemma 11 (resampling).** Let $A'$ be good, $s_1\ge s_0$ and $\epsilon\le 1/5$, and fix $\mathsf{x}>0$. Put $v_1=s_1^2/2\pi$, $v_2=s_2^2/2\pi$, $v_0=(4^j/12+1/6)(1+2^j/Q)$ and $t_0=kKDv_0+4^{j-1}\sqrt{kKD\mathsf{x}/2}$. Then $\mathsf{p}\le(Jm+3)e^{-\mathsf{x}}$ if

```math
B_r^2\ge\nu KDv_1+t_0+2\sqrt{\mathsf{x}(\nu KDv_1^2+2v_1t_0)}+2v_1\mathsf{x},
```

```math
B_u^2\ge\max_in_i^2/4+D(m\varsigma^2+\nu v_2)+2\sqrt{\mathsf{x}D(m\varsigma^4+\nu v_2^2)}+2\max(\varsigma^2,v_2)\mathsf{x}.
```

*Proof.* We use the tail bound of [Laurent and Massart](https://doi.org/10.1214/aos/1015957395). Suppose that $\mathbb{E}e^{\theta(\Xi-\mu)}\le C\exp(\theta^2V/(1-c\theta))$ for $`0<\theta<1/c`$. Markov's inequality at $\theta=\sqrt{\mathsf{x}}/(\sqrt{V}+c\sqrt{\mathsf{x}})$ gives $\Pr[\Xi\ge\mu+2\sqrt{V\mathsf{x}}+c\mathsf{x}]\le Ce^{-\mathsf{x}}$. For a continuous Gaussian $u$ of variance $v$ and a real $t$,

```math
\mathbb{E}\,e^{\theta(u-t)^2}=\frac{e^{\theta t^2/(1-2\theta v)}}{\sqrt{1-2\theta v}}\le\exp\Big(\theta(v+t^2)+\frac{\theta^2(v^2+2vt^2)}{1-2\theta v}\Big).
```

*The masks.* Apart from the constant $n_i/2$, a column of $U^l$ has fewer than $mD$ coefficients with weights $e^{-u^2/2\varsigma^2}$ and $\nu D$ with weights $e^{-u^2/2v_2}$, all independent integers. By Lemma 4(a), widening a centered Gaussian by a factor $\omega$ multiplies its sum over $\mathbb{Z}$ by at most $\omega$. So each coefficient obeys the last bound with $t=0$, and each of the $Jm$ columns exceeds $B_u$ with probability at most $e^{-\mathsf{x}}$.

*The randomness.* Put $C=(1+\epsilon)/(1-\epsilon)\le 3/2$, and fix $\mathsf{X}$. By Lemmas 4(a) and 10, each value of $T$ has at most $C$ times its uniform probability. For uniform $T$, the squares of the coefficients of $T_0$ are independent and lie in $[0,4^{j-1}]$. Each residue modulo $2^j$ occurs at most $Q/2^j+1$ times, so their means are at most $v_0$. Hoeffding's inequality gives $\Pr[|T_0|^2>t_0]\le Ce^{-\mathsf{x}}$. Given $T$, the matrix $r$ is a Gaussian on a coset of $\Lambda^K$. The mean of $e^{\theta|r'|^2}$ is a ratio of two Gaussian sums over this coset, with forms $|\cdot|^2(1/s_1^2-\theta/\pi)$ and $|\cdot|^2/s_1^2$, the first with a shifted center. By the same lemmas it is at most $C$ times the continuous mean. So for $|T_0|^2\le t_0$, we have $|r'|>B_r$ with probability at most $Ce^{-\mathsf{x}}$. Nothing here depends on $a_f$. ∎

**Completeness and size.** An honest run aborts if $\mathrm{op}(\Phi)>S$, if no try is kept, or if the message misses $S_f$ or $B_z$. No try is kept with probability about $(1-1/\mathsf{M})^J$, since $\mathsf{g}$ is far wider than $\mathbb{Z}^{n'}$ needs and so $\mathsf{g}(\mathcal{C}')$ is almost exactly 1. By Lemma 9(d), the tests on $\Phi$ pass for every circuit at $S^2=mKD^2/4$ and $S_f^2=KD^2/4$. Section H takes much tighter values, and measures the aborts.

Besides $d$ and the digests, a message holds the $kKD$ coefficients of $T_1$ and the $m(m+\nu)D$ coefficients of $Z$, each of at most $\log Q$ bits or so. With $K\approx m^2$ and $mKD\approx 4N$, we have $m\approx(4N/D)^{1/3}$, and these come to $O(N^{2/3}D^{1/3}(k+\nu)\log Q)$ bits. For fixed $D$ and $\mathsf{M}$, all widths and bounds are polynomial in $N$, so $\log Q$, $k$ and $\nu$ grow only as powers of $\log N$.

### G4. Reuse, and what is open

The mask $a$ is a one-time pad. Two uses of a ticket show $d+\hat{d}$, which is the XOR of the two *traces*, the values of all variables. With the two statements, this gives the differences $\delta_p,\delta_q,\delta_z$ between the two runs at each gate. From $z=pq$ and $z+\delta_z=(p+\delta_p)(q+\delta_q)$ we get

```math
\delta_z=p\delta_q+q\delta_p+\delta_p\delta_q.
```

So each gate whose inputs changed reveals $p$, $q$ or $p+q$ in the first trace. An unchanged secret bit that meets a changed bit is revealed outright. A spending key in $w$ must therefore be counted as exposed, and a second use of our ticket endangers funds as well as privacy. A restored or cloned wallet can easily make that mistake. So can one that proves a payment again under a new anchor or fee, since each version is a new statement and needs its own ticket.

Batching is open. Check is an oracle-free predicate of $x$, the message and the registry's root, so an aggregator that proved it for a whole batch would leave no stub. It would have to prove norms with $B_z^2>Q$, where a sum of squares wraps around, and the hashing of the handle, which covers far more data than the statement does. Its extractor would also have to pass through Reg, and get exact witnesses there, without answering twice on one ticket. Wallets that are corrupted adaptively are outside Theorem 7 too.

Even with batching, a registry that can be rebuilt from the chain keeps a 32-byte handle for each message, besides what Reg must leave there for others to check the registration. The handle's 256 bits are more than the 83.7 and 124 that Theorems 1 and 2 ask at 128-bit privacy. Whoever runs Check sees the handle and can link the message to its registration.

## H. Numbers

The figures come from [these programs](../../code/recursion/stub-batching-barriers/), or by plain arithmetic from what they print.

### The lower bounds

We [compute](../../code/recursion/stub-batching-barriers/stub_floors.py) the bounds for $\zeta(t)=\varepsilon_0(t)=t/2^{\lambda}$, $c=0$, $q_V=4n+2^{12}$ and $t_B=2^{23}n+2^{30}$, at the best $\eta$, which is about $2^{-6}$ at $\lambda=128$ and $2^{-7}$ at $\lambda=256$. Each entry for Theorem 1 gives two figures, for simulator times $t_S=2^{22}$ and $t_S=4$.

| Bits per message | $\lambda=128$ | $\lambda=256$ |
| --- | --- | --- |
| Theorem 1, $\sigma+\vert\pi\vert/n$ at $n=910$ | 83.7; 103.4 | 210.4; 230.3 |
| Theorem 1, $\sigma$ beside a 133 kB proof, at $n=2^{19.5}$ | 73.9; 93.5 | 200.5; 220.3 |
| Theorem 1, $\sigma$ beside a 51 kB proof, at $n=2^{18.25}$ | 75.2; 94.9 | 201.8; 221.7 |
| Theorem 2, $\sigma$ at $\ell=1$, for $t_D=r=1$, 4 and 8 | 127, 125, 124 | 255, 253, 252 |

The figures for $t_S=4$ and for $t_D=r$ count only queries, so they apply when zero knowledge holds against distinguishers that are limited only in their queries. Otherwise the time that Derive spends on reading $x$ and on arithmetic costs $\log(t_D/r)$ bits. All entries are for classical queries, and Remark (iii) of Section B gives the quantum form of the last row. In Theorem 1, each doubling of $t_S$ or $q_V$ costs about one bit. Letting the aggregator choose the order costs $\log(n!)/n$, which is 8.4 bits at $n=910$ and 18 bits at $n=2^{19.5}$.

The two middle rows take the $n$ at which the bound on the stub is largest, and need a scheme whose stubs and proof keep their sizes that far. At $t_S=2^{22}$, their bound is positive only from about 5,000 messages (51 kB) or 13,200 (133 kB) at $\lambda=128$, and from about 2,000 or 5,100 at $\lambda=256$.

A linear $\zeta$ against all non-uniform distinguishers is a strong hypothesis, and a prover with a $\lambda$-bit seed need not meet it. By Remark (i) of Section B, the table needs only $\zeta_r(t)=t/2^{\lambda}$ and $\varepsilon_0+2n\zeta_B\le 2^{-14}$. This lowers $\gamma$ by at most $2^{-14}$, and the logarithm beside it is below 256, so the loss is under 0.02 bits.

### The block fork

Gaussian challenges lengthen the Module-SIS solution in two ways. They are wider than the small challenges that a fold usually takes, and the answer bound $\beta$ scales with their length $|c|=s\sqrt{d/(2\pi)}$. Extraction then multiplies $\beta$ by $B/\beta$. So we take $\log(|c|B/\beta)$ as the *price*, and compare it with $\log(8T|c|)$ for small challenges that leave each column its own denominator.

We [compute](../../code/recursion/stub-batching-barriers/block_fork.py) the price in the rings of conductor 128, 256 and 243, for $k=32$ to 1,024 columns, with $\kappa_0/N_0$ and $\delta$ at $2^{-140}$, with $\eta_0=1/2$, and at the best $t$. We set $T$ so that it rejects 39% or 0.1% of the challenge vectors, by an estimate with continuous Gaussians. This puts $T$ between 130 and 250, so the condition on units asks for $q^{f/d}$ above about $2^8$ to $2^9$. In all cases $`p_0<2^{-270}`$.

| Degree $d$ | $s$ | $\log N_0$ | $\tau(N_0)$ | Price, 39% rejected | Price, 0.1% rejected | Price with small challenges |
| --- | --- | --- | --- | --- | --- | --- |
| 64 | 18.8–19.0 | 152–153 | 33–34 | 16.9 | 16.9 | 10.0 |
| 128 | 10.6–10.7 | 142–143 | 19–20 | 15.7–16.0 | 16.1–16.3 | 9.4 |
| 162 | 8.7–8.8 | 141–142 | 17 | 15.5–15.7 | 15.9–16.0 | 9.2 |

At degree 64 the small challenges are those of [LaBRADOR](https://eprint.iacr.org/2022/1341), with $|c|^2=71$ and $T=15$. At degree 128 they are those of [our merge proof with four challenges](four-coin-merge-node.md), with $|c|^2=36$ and $T=14$. At degree 162 we take ternary challenges of weight 32, so that $|c|^2\approx 32$, and keep those within $T=13$. By sampling, that leaves about $2^{144}$ of them.

Against these sets, the Module-SIS norm bound grows by 6 to 7 bits, and the answer by about 3 bits per coefficient. The bound on the extracted $eW$ is about $2^6$ to $2^{7.7}$ times $\beta/|c|$, and $\beta/|c|$ is about the norm of an honest $W$ when there is no mask.

### The ticket

One BLAKE3 hash call takes $7\cdot 8\cdot 6\cdot 31=10{,}416$ AND gates. The payment of [our standalone proof](../short-proofs/standalone-leaf-proof.md) makes 74 calls if it hashes with BLAKE3. We size the ticket for a chain of that many calls, with 256 further gates that compare the last output with the statement, so that $N=771{,}040$.

A [search](../../code/recursion/stub-batching-barriers/ticket_sizes.py) finds the shortest entropy-coded message that meets the hypotheses of Theorems 6 and 7. It takes $\mathsf{M}=1.6$, $J=8$, $s_1=s_0\sqrt{2}$, $s_2=s_1S$, nearly the least $\varsigma$ allowed, and $B_r$ and $B_u$ from Lemma 11 at $e^{-\mathsf{x}}=2^{-143}$. The modulus is the largest prime $Q\equiv 5\bmod 8$ below a power of two, and Reg is taken to certify $B_r$ and $B_u$ without slack. The search requires the commitment's Module-SIS instance to have block size at least 638 by the core-SVP estimate, which is the figure for ML-DSA-65. The other three bounds need no proved tail, since a run that exceeds one only aborts. We take $S=1.25\sqrt{D/4}(\sqrt{K}+\sqrt{m})$, $S_f^2=(KD/4)(1+3\sqrt{D/K})$, and $B_z$ at 1.04 times the root mean square norm of a column.

| 74 calls | $D=256$ | $D=512$ | $D=1{,}024$ |
| --- | --- | --- | --- |
| Message, in MB | 2.51 | 2.04 | 1.77 |
| $m$, $K$, $k$, $\nu$ | 29, 416, 6, 22 | 19, 320, 3, 12 | 13, 232, 1, 7 |
| $\log Q$, $j$, $s_0$ | 29, 10, 252.5 | 29, 9, 159.2 | 43, 8, 73.4 |
| $\log\beta$; block size | 27.05; 640 | 26.96; 646 | 26.87; 641 |
| $\log(4\epsilon+\mathsf{p})$, the error of Theorem 7(a) | $-131.5$ | $-132.0$ | $-132.5$ |
| Making a ticket, in ms | 158 | 111 | 87 |
| One try of Prove, in ms | 36 | 31 | 34 |
| Check, in ms | 21 | 19 | 23 |

The masked values take only 99 kB. The rest comes from the commitments and their opening, so at this size the term in $N^{2/3}$ still dominates. At 2,048 calls the masked values take 2.7 MB, and [the message](../../code/recursion/stub-batching-barriers/ticket_sizes.out) 19.7 to 28.3 MB. All eight tries are rejected with probability $4\cdot 10^{-4}$.

The error in the table is for one ticket. Theorem 7(b) multiplies it by $2\mathsf{u}$ and adds $`\mathrm{Adv}_{\mathrm{Reg}}`$. For $2^{32}$ tickets, about eleven years of full blocks at 75 s each, the product is $2^{-98.5}$ to $2^{-99.5}$.

The [prototype](../../code/recursion/stub-batching-barriers/ticket/) makes tickets and messages at these three shapes. In [400 runs of each](../../code/recursion/stub-batching-barriers/ticket/ticket.out), over three wirings and four kinds of witness, no ticket or message exceeded a bound. With tickets made for the circuit that it checks, it refuses the messages that we altered or gave false gates, inputs or outputs. It covers the arithmetic of Prove and Check: the 256 comparison gates stand in for the chain of tests and the check gate, there is no flag and there are no dummy gates, and Check compares with the ticket's own commitments in place of a registered handle. It rounds continuous Gaussians from a generator that is not cryptographic, so Theorem 7 does not cover its tickets, and it multiplies by floating-point transforms.

The [times](../../code/recursion/stub-batching-barriers/ticket/ticket_times.out) are medians of three runs on one core of a Xeon Platinum 8488C, without hashing. A try of Prove reads a cache of 48 to 58 MB per ticket and leaves out the closing Check. Rebuilding the ticket instead brings it to 90 to 146 ms.

These times are for the rounded sampler. A ticket draws about $\nu KD+J(m+\nu)mD$ Gaussian coefficients, 3.8 to 5.4 million, so a sampler within statistical distance $\Delta$ for each adds at most $2^{22.4}\Delta$ to the error of Theorem 7(a). That stays below the table's error at $\Delta=2^{-155}$.

The table leaves out registration, which is the heavy part. The relation Tkt has 9 to 11 integer coefficients per gate, and its handle hashes 1.6 to 2.8 MB, where the statement itself hashes 74 blocks of 64 bytes. Check hashes 1.1 to 1.7 MB of this again.
