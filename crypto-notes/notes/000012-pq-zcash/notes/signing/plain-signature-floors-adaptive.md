# A lower bound on signature length for adaptive verifiers with few queries

This page continues [the lower bounds for stateless random-oracle signatures](plain-signature-floors.md), which we call the main page. Its bound on length needs a verifier whose oracle queries are fixed by its input. That leaves out hash chains and Merkle paths, where each answer decides the next query. Could such an *adaptive* verifier allow much shorter signatures?

Take a stateless scheme whose only source of hardness is a random oracle, and which makes polynomially many queries with polynomially long answers. Its signatures have at most $\ell$ bits and verify at least half the time, and its verifier is deterministic and makes at most $v$ queries. Suppose that the scheme has $\lambda$ bits of security for $2^{\Omega(\lambda)}$ signatures on $\lambda$-bit messages, against classical forgers with unlimited computation. We prove that, asymptotically,

```math
\ell+v\log\lambda=\Omega(\lambda^3/\log^2\lambda).
```

So if $v=o(\lambda^3/\log^3\lambda)$, signatures still need $\Omega(\lambda^3/\log^2\lambda)$ bits, a length that trees of hash chains achieve. As on the main page, the constants are too large for the bound to say anything at practical sizes (Section A3).

## A1. The idea and the result

### Counting in the signer's order

Call an oracle input a *cell*. After $t$ signatures, a cell is *old* if the signer has read it, but no signature has yet led the verifier to it. Roughly, the main page's forger does well when all but a few of a typical signature's old cells can be predicted from the others. So a secure signature must lead to many unpredictable old cells at each of $J$ well-separated times $t$, the *scales*. With fixed queries, the signature itself has to say where these cells are, and their costs in bits add up.

An adaptive verifier can use the same bits twice. Suppose that the signer reads ten secret cells $`y_1,\ldots,y_{10}`$ early in its life. Much later it reads a secret cell $x$, cuts the answer $f(x)$ into pieces $`z_1,\ldots,z_{10}`$, and reads the cells $`y'_i=y_i\oplus z_i`$. A signature lists the $`y'_i`$ and $x$. The verifier reads them in that order, and then recovers and reads the $y_i$. In the verifier's order, eleven cells are unpredictable at the later scale and ten at the earlier one. We have counted 21 cells, but the signature lists only eleven.

In the signer's order, the count comes out right. Now $x$ comes first, and anyone who knows $f(x)$ and the signer's earlier reads can predict every $`y'_i`$. That leaves one cell at the later scale and ten at the earlier.

To predict cells in an arbitrary scheme, we *replay* the signer. We sample a key that fits the earlier reads, run the signer with new randomness, and feed it real answers at the steps where the real signer read one of the verifier's cells. If the replay is fairly likely to ask for the same cells, then it predicts them. If not, then the real signer was unlikely to read them either, and the signature must spend bits on pointing to this coincidence. These costs do add up over the scales.

We pay for this in two ways. Saying which step goes with which of the verifier's cells takes logarithmically many bits per cell, which is the term $v\log\lambda$. And the earlier reads join the *advice*, the hidden data that the forger samples for itself. Advice must be short, so we need short answers.

### The statements

We use the model and notation of the main page. Sections 1 to 11, results numbered up to 20, and labels that are not defined here refer to it. Key generation makes at most $q_G$ queries. A *run* signs a uniform message from $\mathcal{M}$ and verifies it, with at most $q$ queries in all. It accepts with probability $`\alpha_{\omega}`$ in the *world* $\omega$, which fixes the oracle and the randomness of key generation.

The verifier is deterministic and adaptive, and makes at most $v$ queries on every string. Honest signatures have at most $\ell$ bits. Keys, cells and the randomness of $\mathsf{Gen}$ and $\mathsf{Sign}$ may have any length. We add one hypothesis.

**(Ans)** Every cell that $\mathsf{Ver}$ can read has at most $2^{\ell_A}$ possible values, where $\ell_A\ge 1$.

The advice will then take $\ell_R=q(\log|\mathcal{M}|+\ell+(v+1)\ell_A+3)$ bits for each earlier run, and $\ell_G=q_G\ell_R/q$ bits for key generation. In the theorem, $k\gamma$ is roughly the number of bits that a signature must spend at each scale to avoid the forger.

**Theorem 21 (length, for adaptive verifiers).** There is an absolute constant $c$ such that the following holds under (Ans). Let $\eta\in(0,1]$, $\delta\in(0,\frac{1}{2}]$ and $\gamma\ge 1$, let $k\ge 2$ and $J\ge 1$ be integers, and put

```math
P=\frac{qkJ\ell_R}{\eta}\Big(\gamma+\ln\frac{1+q_G+\ell_G}{\delta}\Big).
```

In each part below, suppose that its $N$ satisfies

```math
Jk(\gamma-2\log N-1)\ge\ell+v\log(8k^2q^2v)+1+\log\frac{256}{\eta\delta}.\qquad(*)
```

- **(i)** Put $N=(1+q_G+\ell_G)P^{c(J+k)}$. If $|\mathcal{M}|\ge N/\delta$, then some forger with $N$ signatures and $2^{\gamma}N/\delta^2$ queries wins with probability at least $`\Pr[\alpha_{\omega}\ge\eta]-\delta`$.
- **(ii)** Put $N=(1+q_G+\ell_G)P^{c(J+1)}$. If $|\mathcal{M}|\ge NP^{ck}/\delta$ and $`\Pr[\alpha_{\omega}\ge\eta]\ge\delta`$, then some forger with $N$ signatures and $2^{\gamma}NP^{ck}/\delta^2$ queries wins with probability at least $\delta P^{-ck}$.

A scheme has *level $\lambda$ for $Q$ signatures* if every forger with $T\ge 1$ queries in all, at most $Q$ of them to the signer, wins with probability at most $T2^{-\lambda}$.

**Corollary 22 (the cubic bound).** There are absolute constants $c,c'>0$ such that the following hold for every scheme with (Ans) and $|\mathcal{M}|\ge 2^{\lambda}$ whose honest signatures verify with probability at least $\frac{1}{2}$.

- **(i)** Let the scheme have level $\lambda$ for $Q\ge 1$ signatures, with $q\ge 2$, $c\log q\le\lambda\le q$ and $\ell_A\le q$. Put $Q''=\min(Q,2^{\lambda/16})/((1+q_G)q^c)$. Then $\ell+6v\log q\ge c'\lambda^2\log Q''/\log^2q-c$.
- **(ii)** Let $q,q_G,\ell_A\le\lambda^{O(1)}$ and $\ell+v\log\lambda=o(\lambda^3/\log^2\lambda)$. Then for large $\lambda$, some forger with $2^{o(\lambda)}$ signatures and queries wins with probability at least $\frac{1}{8}$, however long the public key is.

*Proof.* Keep only the $2^{\lambda}$ messages whose signatures verify most often. We may assume $\ell\le\lambda^3$, and $v\ge 2$: the case $v=0$ contradicts the level, and for $v=1$, padding the verifier with a one-bit cell at most halves $c'$. Let $c_2\ge 1$ be the constant of Theorem 21.

For (i), take $c\ge 80c_2$ and assume $Q''>1$. In Theorem 21(ii) take $\eta=\delta=\frac{1}{4}$, $\gamma=\lambda/4$, $k=\lfloor\lambda/(40c_2\log q)\rfloor\ge 2$ and $J=\lceil\log Q''/(10c_2\log q)\rceil$. Then $\ell_R\le q^5$ and $P\le q^{10}$, so $N\le(1+q_G)Q''q^{20c_2+5}\le\min(Q,2^{\lambda/16})$. The forger's queries, divided by its probability of winning, would be at most $`128\cdot 2^{13\lambda/16}<2^{\lambda}`$, which contradicts the level. So $`(*)`$ fails. Since $\gamma-2\log N-1\ge\lambda/16$ and $8k^2\le q^3$, this gives (i).

For (ii), put $\gamma'=((\ell+v\log\lambda)\log^2\lambda)^{1/3}+\log\lambda$, which is $o(\lambda)$. In Theorem 21(i) take $\eta=\frac{1}{4}$, $\delta=\frac{1}{8}$ and $k=J=\lceil\gamma'/\log\lambda\rceil+1$. Then $\log N=O(\gamma')$, and $`(*)`$ holds when $\gamma$ is a large enough multiple of $\gamma'$. ∎

## A2. Tokens in the signer's order

We prove Theorem 21 by modifying the proof of Theorem 2, which is case 2 of the experiment in Section 4. There the *base* $H^{\circ}$ is the trace of key generation and $t$ runs. A later run $\rho$ has a list $V$ of the cells that its verifier reads, and a list $W$ of the old ones. It leaks up to $\kappa=2k$ cells of $W$ as *tokens*, one at each token stage. It is *open* if, by the end, its set $U_s(\tau_s)$ of public, leaked and named cells covers $W$. We need a new notion of a *good* run, such that few runs are good without being open, and short signatures make good runs common at some scale.

### Short histories

A whole trace may be too long to serve as advice, so we keep only the reads that could matter to a verifier. Given $pk$, let $\mathcal{R}$ be the set of cells that $\mathsf{Ver}(pk,m,\sigma)$ reads for some $m$, some $\sigma$ of at most $\ell$ bits and some answers. Then $V(\rho)\subseteq\mathcal{R}$, and $|\mathcal{R}|\le|\mathcal{M}|2^{\ell+2+v\ell_A}$ by (Ans).

Within $\mathsf{Gen}$ and within each run, number the first reads of cells as *steps*, padding to $q$ steps per run. The *short history* up to $i$ consists of $pk$ and the reads in $\mathcal{R}$ made by $\mathsf{Gen}$ and runs $1,\ldots,i$, each with its step, cell and value. Given $pk$, it takes $\ell_G+\ell_Ri$ bits.

**(F4)** The short history takes a given value exactly when two independent events occur. One is that $f$ has the listed values. The other depends only on the algorithms' randomness, the messages and $f$ outside $\mathcal{R}$. So under $\Pr$, given the short history, the rest of $\mathcal{R}$ is fresh. Fixing $f$ on more cells of $\mathcal{R}$ leaves the remaining ones fresh, and does not change the joint distribution of the randomness of $\mathsf{Gen}$ and of $f$ outside $\mathcal{R}$.

*Runs on* a short history use its listed values. They share one draw from that joint distribution, which supplies their key and their answers outside $\mathcal{R}$.

### Changes to the experiment

Fix an earlier time $`t^{-}<t`$, and let $H^{-}$ be the short history up to $t^{-}$. Besides redefining good runs, $\theta_1$ and $\Delta$ below, we make three changes.

1. The advice starts as $`\mathsf{Adv}_0=H^{-}`$. The tail of Lemma 14 must outweigh this too, so that lemma now needs $\zeta^2n'\ge nSh+\ell_G+\ell_Rt^{-}$.
2. The list $W$ is in the order in which $H^{\circ}$ first read its cells. The advice records this order, so $h$ grows by $v\ln v$.
3. At a token stage $s+1$, let $y$ be the first cell of $W\setminus U_s(\tau)$. The stage is *idle* if there is no such cell, or if $`y\in U_{s+1}(\tau)`$. Otherwise $y$ makes a triple or a single, as before. Thus every cell that precedes a token in $W$ is already in $U_s(\tau)$ when the token's stage begins.

The rest carries over: Facts 7 and 10, (F1), (F2), (1) to (3), the decoder, Lemmas 8, 11 to 13 and 15 to 19, the quantity $\chi$ with (C1), and Section 7. Indeed $H^{\circ}$, $Z$ and $H^0$ still hold whole traces, so they determine $H^{-}$. The weights and ratios see $H^{-}$ through the context, while the rules for naming, $U$, the closure and usefulness do not use it.

### Replays

Write the steps of $\kappa$ runs one after another. A step is *new* if it reads a cell of $\mathcal{R}$ that is outside $H^{-}$ and that no earlier step read. Take a set $\mathcal{S}\subseteq[\kappa q]$ of steps, and a list $\mathsf{c}$ of $|\mathcal{S}|$ cells with values. A *replay* executes $\kappa$ runs on $H^{-}$. It answers the steps of $\mathcal{S}$ with the values of $\mathsf{c}$ in turn, and all other new steps with fresh values. Put

```math
\mathsf{rep}(\mathcal{S},\mathsf{c})=\Pr[\text{in a replay, the steps of }\mathcal{S}\text{ are all new and read the cells of }\mathsf{c}].
```

Now suppose that $W(\rho)$ has no cell in $H^{-}$. Since $W\subseteq\mathcal{R}$, each of its cells was first read by a run in $(t^{-},t]$. For a sublist $x_1,\ldots,x_j$ of $W$, with $1\le j\le\kappa$, write out in order the distinct runs that first read these cells. *Mark* each new step whose cell is in $V(\rho)$, up to and including the step that reads $x_j$. The marked steps, with their cells and values, are the sublist's pair $(\mathcal{S},\mathsf{c})$. Each $x_i$ is marked, and the cells marked before it entered $H^{\circ}$ before it.

A run is *good* if it accepts, $W$ has no cell in $H^{-}$, and every such sublist has $\mathsf{rep}(\mathcal{S},\mathsf{c})\ge 2^{-k\gamma}(\kappa q)^{|\mathcal{S}|}$. The last factor will pay for guessing $\mathcal{S}$.

### Few runs are good but not open

A good run that is not open has, except rarely, produced more than $k$ *surprises*: singles $y$ whose weight $w_y$ in the view was below $\theta$. By Lemma 19, each surprise costs a factor $\psi\theta$ in the quantity $\chi$ of Section 8, which bounds the probability that a run is good and has given tokens in its $W$. It remains to sum over all the tokens that a good run could have. There are not too many, because a replay is fairly likely to produce each sequence.

**Lemma 23 (good runs are open).** Let $\theta=\min(\theta_0,\theta_1)$, where $\theta_1=\zeta 2^{-\gamma}/(8\psi\kappa^{2\kappa})$. Then a new full run is good and not open with $`\Pr^{*}`$ at most $(7\kappa+1)\zeta$.

This is (F3) with a slightly larger error, which Lemma 18 allows because $7\kappa+10\le 10\kappa$.

*Proof.* Probabilities are under $`\Pr^{*}`$. Let $\rho$ be good and not open.

*There are many surprises.* If the token stage $s_i+1$ is idle, then $V\cap U_s(\tau_s)$ grows at $s=s_i$ on the path in the proof of Lemma 11. It can grow only $v$ times, so this has probability at most $v/S_1\le\zeta$ per stage. Exclude these events and the failures of Lemma 15, at a cost of $7\kappa\zeta$ in all. Then every token stage adds a token $x_i$, in the order of $W$. As in Lemma 20, more than $k$ tokens are singles, and all singles are surprises. Let $x_j$ be the $k$-th single.

Write $\tau^i$ and $\tau^{i+}$ for the states at $s_i$ and $s_i+1$, and put $`U^i=U_{s_i}(\tau^i)`$. Then $\tau^1=\emptyset$, the state $\tau^{i+1}$ comes from $\tau^{i+}$ by merging clusters, and $x_i\in U^{i+1}\setminus U^i$. A *shape* specifies $j$ and which tokens are singles, in at most $4^k$ ways. It also specifies each $\tau^i$ and $\tau^{i+}$, as partitions of $i-1$ and $i$ tokens that the rules can produce, in at most $\prod_i\kappa^{2i-1}\le\kappa^{2\kappa k}$ ways.

*A replay predicts the tokens.* Fix the schedule, a set $\mathcal{S}$, a shape and distinct cells $x_1,\ldots,x_j$. A *predictor* executes $\kappa$ runs on $H^{-}$, answers new steps outside $\mathcal{S}$ with fresh values, and keeps a counter that starts at $i=1$. At a step of $\mathcal{S}$, it stops if the step is not new, and answers from $f$ if the cell is in $U^i$. Otherwise it outputs the cell, and stops unless that cell is $x_i$, in which case it answers $f(x_i)$ and raises $i$.

Let $\upsilon_i$ be the probability, over the predictor's own draws, that it outputs $x_1,\ldots,x_i$. This is determined by those cells and $`\mathcal{F}_{s_i}(\tau^i)`$, and $`\sum_{x_i}\upsilon_i\le\upsilon_{i-1}`$. Now take the true tokens and their marks. A cell marked between $`x_{i-1}`$ and $x_i$ is either in $\mathsf{Pub}^{\circ}$ or before $x_i$ in $W$, so it lies in $U^i$. Hence $\upsilon_j\ge\mathsf{rep}(\mathcal{S},\mathsf{c})\ge 2^{-k\gamma}(\kappa q)^{|\mathcal{S}|}$.

*Predicted tokens are rarely surprises.* Let $`\mathcal{E}_i`$ be the event that the singles among the first $i$ tokens are surprises, and put

```math
A_i=\sum_{x_1,\ldots,x_i}\mathbb{E}^{*}[\chi(\tau^{i+})\,\upsilon_i;\ \mathcal{E}_i],\qquad A_0=1.
```

We bound the probability of given tokens by $\chi$, as in Lemma 20, and insert the lower bound on $\upsilon_j$. Outside the excluded events, $\rho$ is then good and not open with probability at most

```math
2^{k\gamma}\sum_{\mathcal{S}}(\kappa q)^{-|\mathcal{S}|}\sum_{\text{shapes}}A_j.
```

By linearity, Lemma 19 holds under $`\mathbb{E}^{*}`$, and for nonnegative weights in place of events. At a single, we apply it with the weight $`\upsilon_i1[\mathcal{E}_{i-1}]`$ to replace $\chi(\tau^{i+})$ by $\psi\theta\chi(\tau^i)$. At a triple, dropping $x_i$ from its cluster can only raise $\chi$, and then (C1) gives $\chi(\tau^{i+})\le\chi(\tau^i)$. In both cases we then sum over $x_i$, and use (C1) to pass from $\tau^i$ back to $\tau^{(i-1)+}$. So $A_j\le(\psi\theta)^k$. Since $`\sum_{\mathcal{S}}(\kappa q)^{-|\mathcal{S}|}\le e`$, the total is at most $e(\zeta/2)^k\le\zeta$. ∎

## A3. Proof of Theorem 21

It remains to show that an accepting run with a short signature is usually good at some scale. Probabilities are now under $\Pr$. As for Theorem 2, take $g=\eta/(2J)$, $\pi_0=1/(2J)$ and $t_1=t_0\Delta^J$. Scale $j$ has $(t^{-},t)=(t_0\Delta^{j-1},t_0\Delta^j)$, and the forger draws $j$ uniformly from $[J]$. We take the bases of all scales from one sequence of runs, and consider one further run.

*Its old cells are recent.* The calculation for Theorem 2 shows that, in every world, $W$ meets $H^{-}$ at some scale with probability at most $2qJ/(\Delta-1)\le\eta/32$.

*At some scale, replays predict them.* Fix the short history up to $t_0$, the message $m$, a string $\sigma$ of at most $\ell$ bits, and a leaf of the decision tree of $\mathsf{Ver}(pk,m,\sigma)$. Condition on $f$ agreeing with that leaf. This fixes the verifier's cells, and costs nothing, because the probabilities of the leaves sum to 1.

For each scale $j$, fix a *pattern*: at most $\kappa$ runs in $(t^{-},t]$, a set $`\mathcal{S}_j`$ of their steps, and a list $`\mathsf{c}_j`$ taken from the leaf. Let $`\mathcal{B}_j`$ be the event that

- in these runs, the steps of $`\mathcal{S}_j`$ are new and read $`\mathsf{c}_j`$;
- no other new step before the last of them reads a cell of the leaf; and
- $`\mathsf{rep}(\mathcal{S}_j,\mathsf{c}_j)<2^{-k\gamma}(\kappa q)^{|\mathcal{S}_j|}`$.

Given $H^{-}$, (F4) says that the chosen runs are runs on $H^{-}$ that find the leaf's values at its cells, and fresh values at other new cells. As long as the first two conditions hold, they get the same answers as a replay. So $`\mathcal{B}_j`$ has probability at most $`\mathsf{rep}(\mathcal{S}_j,\mathsf{c}_j)`$, which the third condition makes small. The event is determined by the short history up to $t$, which is the next scale's $H^{-}$. So these bounds multiply over the scales.

Suppose that the run accepts and its $W$ misses $H^{-}$ at every scale, and yet it is good at none. Then all the $`\mathcal{B}_j`$ hold, for its own leaf and some patterns. Different scales mark different cells, so $`\sum_j|\mathcal{S}_j|\le v`$. This is why we pay for the verifier's queries only once, rather than $J$ times.

There are at most $2^{v+J}$ choices of the sizes $`|\mathcal{S}_j|`$, and then at most $`t_1^{\kappa}(\kappa qv)^{|\mathcal{S}_j|}`$ patterns at scale $j$. A union bound over these and over $\sigma$ gives at most

```math
2^{\ell+1+v+J-Jk\gamma}\,t_1^{2kJ}\,(\kappa^2q^2v)^v\le\frac{\eta\delta}{256},
```

by $`(*)`$ and $t_1\le N$. These are the two bounds from which the proof of Theorem 2 concludes that good runs are common at some scale, and the forger of Section 7 applies as it does there.

*Parameters.* The tail must now cover $H^{-}$. In Section 7, require also $t_0\ge\ell_G$, replace $Sh$ by $Sh+1$ in $\Gamma$, and take

```math
n'=\Big\lceil\frac{n(Sh+1)}{\zeta^2}\Big\rceil,\qquad\Delta=\Big\lceil\max\Big(1+\frac{64qJ}{\eta},\ 2\ell_R\Gamma\Big)\Big\rceil.
```

Then $\ell_G+\ell_Rt^{-}\le n$, so Lemma 14 applies. As $\Delta$ is polynomial in $P$ and $B$, some $B=O(P^2)$ meets the assumption of Section 7, and $\ln(1/\theta_1)\le B'$. Finally $1/\varepsilon_4\le 2^{\gamma}P^{O(k)}$, which gives the factor $2^{\gamma}$ in the number of queries. ∎

We used (Ans) only to make histories short, and there is another way to do that.

**Remark 24 (bounded randomness).** In place of (Ans), suppose that the randomness and oracle answers of $\mathsf{Gen}$ take at most $\ell_G$ bits, and those of a run at most $\ell_R\ge 1$ bits, as in a scheme that runs in strict polynomial time. Messages are not counted, since they are in $\mathsf{Pub}^{\circ}$. Then Theorem 21 holds with these values of $\ell_G$ and $\ell_R$. In the proof, let $\mathcal{R}$ be all cells, and let histories be whole traces, including the randomness of $\mathsf{Gen}$.

For this form of the theorem, we [compute](../../code/signing/plain-signature-floors-adaptive/constant.py) that a constant $c$ of about $10^3$ covers a wide grid of parameter settings. Take the parameters of the proof, $\eta=\delta=\frac{1}{4}$ as in Corollary 22(i), and the least $\gamma$ that $`(*)`$ allows. At the cheapest setting that the program tries, part (ii) then says nothing for $`Q<2^{321}`$ or $`\lambda<12000`$.

Corollary 22(i) needs more. Its proof gives $c'=1/(12800c_2^2)$. So for a verifier with $v\ge\lambda\log Q''/\log^2q$, as in the trees of Section A4, the term $6v\log q$ absorbs the bound as long as $\lambda\le 76800c_2^2\log q$, which covers every $\lambda\le 10^6$ even at $c_2=1$.

### In Lean

Corollary 22(i) is [proved in Lean](../../lean/signing/plain-signature-floors) as `adaptiveLengthFloor`, for schemes that are decision trees with finitely many cells and random choices. The bound in the opening of this page is `polyAdaptive`. The proof goes through a weaker form of Theorem 21(ii), `adaptiveFloorSingle`, which the folder's README states. With the constant that the Lean proof takes, $c\approx1.4\cdot10^{12}$, we [compute](../../code/signing/plain-signature-floors/parameters.py) that `adaptiveLengthFloor` is vacuous for $`\lambda<10^{15}`$, and that `polyAdaptive` at cost $\lambda^4$ starts above $\lambda=7\cdot10^{29}$. Whatever the constants are, `instAdaptiveLength` gives a scheme, a subset tree in the proof, that meets every hypothesis, with a lower bound on $\ell$ as large as one likes. By `polyChain`, the chain tree matches the bound: at every integer level $\lambda\ge 4^{13}$ for $2^{\lambda}$ signatures, on messages of $2\lambda$ bits or more, it has cost $\lambda^3$, $v\le\lambda^{5/2}$ and $\ell\le 30\lambda^3/\log^2\lambda$. Theorem 21(i), Corollary 22(ii) and Remark 24 depend on the proofs given here.

## A4. Tightness, open problems and prior work

Consider the schemes of Corollary 22 with $q,q_G,\ell_A\le\lambda^{O(1)}$, at level $\lambda$ for $2^{\lambda}$ signatures. How short can a signature be, under a cap on the verifier's queries? For upper bounds we have the subset trees and chain trees in Propositions 22 and 23 of [the page on forgers that redraw answers](signature-redraw-floors.md). [Chayet, Haitner, Marty and Yogev](https://eprint.iacr.org/2026/2237) already note in their Section 1.2 that a tree of polynomial arity with Winternitz certificates has length $O(\lambda^3/\log^2\lambda)$. For one-time signatures from hash chains, [Khovratovich, Kudinov and Wagner](https://eprint.iacr.org/2025/889) give a lower bound on the cost of verification at a given length.

For caps between $\lambda^{2+\Omega(1)}$ and $\lambda^{3-\Omega(1)}$, chain trees match our bound, and the least length is $\Theta(\lambda^3/\log^2\lambda)$. Lower caps force their chains to be shorter, down to a constant average depth at $v=O(\lambda^2/\log\lambda)$, and from that order to $\lambda^{2+o(1)}$ a gap of up to one logarithm remains. Subset trees reach caps of order $\lambda^2/\log^2\lambda$, with a larger gap. Below that order no scheme exists, by the main page's Corollary 4.

For $v=\Omega(\lambda^3/\log^3\lambda)$, the term $v\log\lambda$ can absorb our whole bound, and the least length is open. Section 9 conjectures that the bound on length holds without any cap for schemes with tagged cells (Section 3), such as trees whose signatures carry their indices. Against forgers that may redraw answers after their last signature, part (c) of the main theorem on [their page](signature-redraw-floors.md) closes both this case and the gap of one logarithm, for perfect completeness and messages of $2\lambda$ bits or more.

Answers of superpolynomial length on $\mathcal{R}$ are open too. So are adaptive verifiers whose own randomness also steers their queries. Section 9 allows such randomness in Theorem 1(ii), and in Theorem 2(ii) when the input and the randomness together fix the queries. We conjecture that Theorem 21(ii) allows it too, with that randomness counted in $\log|\mathcal{R}|$.

[Chayet et al.](https://eprint.iacr.org/2026/2237) prove lower bounds on length for non-adaptive verifiers, in a game where the forger may resample oracle answers. Their oracle meets (Ans) with $\ell_A=\lambda$. In their Section 2.1.1 they hand the queries and answers of key generation to the analysis, much as we hand it the earlier reads at each scale.

Their Section 1.1 already handles some adaptivity: let the signature list the answers that steer the verifier, so that its queries are fixed. This adds at most $v\ell_A$ bits and lowers the level by at most $\log(v+1)$. So at polynomial cost and $2^{\Omega(\lambda)}$ signatures, the main page's part (c) gives $\ell+v\ell_A=\Omega(\lambda^3/\log^2\lambda)$. Corollary 22 replaces $\ell_A$ by $\log\lambda$, and adds nothing if $\ell_A=O(\log\lambda)$. At $\ell_A=\lambda$, listing all the answers bounds $\ell$ only for $v=O(\lambda^2/\log^2\lambda)$, the least order that the main page's part (b) allows.

The open questions of their Section 1.2 concern adaptive verifiers, ordinary unforgeability and a cubic length. Corollary 22 addresses all three at once, for deterministic verifiers with $o(\lambda^3/\log^3\lambda)$ queries. Its forger asks for many signatures: part (i) is void for $Q\le(1+q_G)q^c$. At polynomial cost and $Q=(1+q_G)q^{c+1}$, which is polynomial too, it gives $\ell+v\log\lambda=\Omega(\lambda^2/\log\lambda)$. That is the length in their Theorem 1.1(ii), and it bounds $\ell$ for $v=o(\lambda^2/\log^2\lambda)$. The cubic length needs $2^{\Omega(\lambda)}$ signatures, and the corollary says nothing about one-time schemes. Nor does it reach trees of the Winternitz signatures in their footnote 3, whose chains of length $\lambda$ cost the verifier too many queries.
