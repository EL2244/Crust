# A lower bound on the length of timed hash-based openings with slow verifiers

A Merkle tree with $\lambda$-bit labels commits to $n$ bits, and opens any one of them with a path of about $\lambda\log_2(n/\lambda)$ bits. Such paths fill much of a hash-based proof ([Chapter 6](../../06-short-proofs.md)). Checking one takes only a few hashes, so it is tempting to trade the verifier's time for length. A verifier that tries $2^{20}$ candidates, for instance, can do without 20 bits of the path. Could a cleverer scheme keep both commitment and opening to $O(\lambda)$ bits, however long the data?

In the random-oracle model it cannot, if the honest parties make $2^{o(\lambda)}$ queries, the verifier is deterministic and the scheme is *timed*: each hash input, the verifier's included, shows the step at which it is first used. A tree whose nodes are hashed with their positions is timed if its verifier only repeats the committer's hashes. For $\lambda$-bit security against classical attackers with limited queries and unlimited computation, we show that a short commitment's openings must then grow nearly logarithmically with the data, however many of those queries are the verifier's. This holds up to a length on the order of $\lambda^2/\log_2 N$, for $N$ distinct honest queries in all.

[Our bounds for openings and absence](../sets/absence-oracle-floors.md) are sharper, but need few queries, or at most one at each of the addresses that the opened position fixes. This page adds timed schemes whose verifiers make many queries of their own choosing. A tree whose verifier searches for omitted bits as above is not timed, and for untimed schemes that those bounds miss, the order of the length is open. The constants are enormous: the bound first beats a one-line argument near $n=2^{365}$ (Section 4).

## 1. The idea and the result

Open a Merkle tree at $r$ random positions, and ask how much is new in the next opening. Its path joins an earlier one about $\log_2 r$ levels below the root, and everything above that is already known. So each doubling of $r$ takes about $\lambda$ bits off the entropy of the next opening. In any scheme, this entropy starts at no more than the opening's length and never goes below zero. If it has to keep falling, openings have to be long.

Suppose that it stayed nearly flat from $r$ openings to many more. Given the first $r$, the others would be nearly independent, so they would rarely share a hash query that a spectator could not predict and ask for itself. At a noticeable share of the positions, the verifier's remaining hidden queries are then ones that few other openings make. The commitment and the $r$ openings are too short to constrain so many different answers, and so the verifier has almost nothing left to check. An attacker can invent other data that fit what has been revealed, and open those instead.

We make this precise for timed schemes. In a secure one whose commitment and openings are short enough, the entropy falls by $\Omega(\lambda)$ from each scale to the next, and it remains to count the scales. With $b$-bit openings, each step of our argument multiplies $r$ by $O(1+b/\lambda)$.

### The game

A committer with a random oracle $H$ turns a uniform $`\mathsf{m}\in\{0,1\}^n`$ into a commitment $\mathsf{d}$ of $S$ bits. To open position $x$, a prover sends $\pi_x$, which has $b$ bits and includes the claimed bit. A deterministic verifier $V^H(\mathsf{d},x,\pi_x)$ makes at most $t$ adaptive queries, and rejects the honest opening of a uniform position with probability $\varepsilon$. We call the oracle's inputs *points*. At most $N$ distinct points are queried when the committer runs and every position is then opened and verified once. We assume

```math
1\le S<n\le N,\qquad t\ge 1,\qquad \varepsilon\le 1/8,\qquad 32\le 2N\le 2^{\lambda/100},\qquad \lambda\ge 2000.\tag{1}
```

The attacker sees this whole honest run, randomness included, picks a position $x$, and wins if $V$ accepts a false bit $`1-\mathsf{m}_x`$. Its best probability of winning with $T$ queries is $\mathrm{adv}(T)$. The hypothesis on $\mathrm{adv}$ in the theorem follows from $\lambda$-bit security, by which we mean $\mathrm{adv}(T)\le T/2^{\lambda}$.

A scheme is *timed* if a public function $\alpha$ gives every point an *address* from 1 to $N$, and at step $T$ the run queries at most one new point $v_T$, with $\alpha(v_T)=T$. The run includes opening and verification. So trees and chains whose hashes are tweaked by position are timed when the honest prover and verifier only repeat earlier queries, or make new ones at later addresses of their own, such as challenges tagged with $x$ and the step. The verifier may choose freely which queries to repeat.

A tree whose verifier searches for omitted bits of the path is not timed as it stands. The wrong candidates are new points that carry a node's address, and they are asked after that step has passed.

**Theorem 1.** Assume (1), let the scheme be timed, and let $\rho=2^{13}(3+b/\lambda)$. If $\mathrm{adv}(2^{0.82\lambda})\le 2^{-0.18\lambda}$, then

```math
b\ge\min\left(\frac{\lambda}{8}\left\lfloor\log_{\rho}\frac{n}{S+\lambda}\right\rfloor-2\lambda,\ \ \frac{\lambda^2}{2000\log_2 2N}-S-2\right).
```

When $S\ge\lambda$ and $b+S=o(\lambda^2/\log_2 N)$, this says that $b+\lambda=\Omega(\lambda\log_2(n/S)/\log_2\log_2 n)$, whatever $t$ is. That is the order of a Merkle path, but for the factor $\log_2\log_2 n$.

Our forgers draw $x$ uniformly and independently of the run, so the honest opening there is also accepted except with probability $\varepsilon$. The theorem therefore holds for a position-binding scheme too, if $\varepsilon$ plus the best probability of opening one position both ways in $2^{0.82\lambda}+N$ queries is at most $2^{-0.18\lambda}$.

## 2. Views and forgeries

The oracle $H$ is a uniform function from a finite set of points to $`\{0,1\}^{\sigma}`$. Points and answers may have any length. We write $u=2^{-\sigma}$, $U$ for the uniform distribution, $E$ for expectation, $\mathrm{Ent}$ for entropy, $D$ for divergence and $z^{+}$ for $\max(z,0)$. We often bound a quantity in an idealized experiment $\nu$, and carry the bound to the real one $\mu$ by the Donsker–Varadhan inequality:

```math
E_{\mu}Y\le D(\mu\Vert\nu)+\log_2 E_{\nu}2^Y.\tag{DV}
```

Let $X$ consist of $\mathsf{m}$ and the honest randomness, with prior $\mathrm{pr}$. The *run* $W$ is $X$ together with all the honest queries and answers. Its distinct points form a set $Q$, padded to size $N$. The run determines $\mathsf{d}$, each $\pi_x$, and the set $C_x\subseteq Q$ that $V$ queries on it. The *popularity* $p_v$ of a point $v$ is the share of positions $x$ with $v\in C_x$. In a Merkle tree, the root's query has popularity 1 and its children's have 1/2.

A *view* $c$ is what a spectator has learned of the run. It holds the answers at a set $L$ of points, and grows by three moves. It can take in fresh randomness. It can *ask* a point determined by $c$, and learn the answer. Or it can receive an *output*, a symbol whose distribution depends on $W$ and $c$. We allow any joint distribution $P$ of $(W,H,c)$ under which $H$ is uniform outside $Q\cup L$ given $(W,c)$. The honest distribution has this property, and the three moves preserve it.

If the view knew only its answers, a run that agrees with them would have probability $`\mathrm{Ref}_c(W)=\mathrm{pr}(X)u^{|Q\setminus L|}`$. The *potential* counts how many bits more it knows:

```math
\Phi=E\log_2\frac{P(W\mid c)}{\mathrm{Ref}_c(W)}.
```

A Merkle root, for example, is the answer to a query that the spectator has not seen, and gives $\Phi\approx\lambda$. In general, for an unseen point $v\in Q\setminus L$, let $P_v$ be the distribution of its answer $y$ given $c$, $X$ and the earlier answers. The view *fixes* $\iota_v=\log_2(P_v(y)/u)$ bits of that answer. As this can be negative, we also use $\omega(\iota)=\iota-(1-2^{-\iota})\log_2 e$ for $\iota>0$, and 0 otherwise.

Our forger samples a second run that fits the view, and offers that run's opening. Two things could give it away. The second run might collide with the real one at an unseen point. To prevent this we *close* the view at a threshold $\theta$, asking points with $P(v\in Q\mid c)>\theta$ until none is left, as [Barak and Mahmoody](https://eprint.iacr.org/2008/032) do for key agreement. Or the verifier might meet an invented answer, so we invent as few as possible. To *plant* $P_v$ on a uniform answer $y$, keep $y$ with probability $\min(1,P_v(y)/u)$. Otherwise draw a new answer in proportion to $(P_v-u)^{+}$, and *mark* $v$.

**Lemma 1 (views and forgeries).**

(a) With probability at most $e^{-\upsilon}$, the closings at $\theta$ together ask more than $(\upsilon+1)N/\theta+2$ points. We call this an *overrun*.

(b) An ask does not raise $\Phi$, and an output adds at most its entropy given $c$. Also $`E\,D(P(X\mid c)\Vert\mathrm{pr})+E\sum_{Q\setminus L}\omega(\iota_v)\le\Phi`$.

(c) A planted answer has distribution $P_v$. Given that answer, $v$ is marked with probability $`1-2^{-\iota^{+}}\le\sqrt{1.39\,\omega(\iota)}`$.

(d) Let $c$ hold $\mathsf{d}$ and be closed at $1/(8t)$. Suppose that, with probability $\varphi$, a uniform position is accepted and all its queries of popularity at least $\tau$ are in $L$. Then for any $\Lambda>0$, an attacker with $c$ and $2N$ more queries wins with probability at least

```math
2^{-\Lambda-3}\left(\varphi-\frac{\Phi}{0.188n}-\frac{\tau\Phi+\sqrt{2.89\,t\tau\Phi}}{\Lambda}\right),
```

less the probability of an overrun.

*Proof.* (a) Let $`\mathcal{E}_i`$ be the event that an $(i+1)$-th ask occurs, and just before it let $`\mu_i=E[\,|Q\setminus L|;\mathcal{E}_i]\le NP(\mathcal{E}_i)`$. That ask hits $Q$ with probability above $\theta$, so $`\mu_{i+1}\le\mu_i-\theta P(\mathcal{E}_i)\le(1-\theta/N)\mu_i`$. Summing over $\lceil N/\theta\rceil$ steps gives $`P(\mathcal{E}_{i+\lceil N/\theta\rceil})\le e^{-i\theta/N}`$.

(b) An ask adds $\log_2(u/P(y\mid c))$, whose mean is at most 0, and an output $o$ adds at most $\log_2(1/P(o\mid c))$. By the chain rule, $`\Phi=E\,D(P(X\mid c)\Vert\mathrm{pr})+E\sum\iota_v`$. Finally $E\omega\le E\iota$, because $E2^{-\iota}\le 1$ and the formula for $\omega$ is nonnegative on all the reals.

(c) We have $\min(u,P_v)+(P_v-u)^{+}=P_v$. For the bound, put $z=1-2^{-\iota^{+}}$ in $-\ln(1-z)-z\ge z^2/2$.

(d) The attacker replaces the answers on $Q\setminus L$ by fresh ones in its own copy of $H$. It draws $X'\sim P(\cdot\mid c)$, plants the run $W'$ of $X'$ on that copy, and sends $`\pi'_x`$. Given $c$, the run $W'$ is an independent copy of $W$. Its set $`C'_x`$ is unmarked with probability $2^{-\Sigma}$, where $`\Sigma=\sum_{C'_x\setminus L}\iota^{+}`$. Let $\beta$ be the posterior probability of the bit that $W'$ does not have. Since $c$ is closed, $W$ has that bit and misses $`C'_x\setminus L`$ with probability at least $\beta-1/8$. If all this happens and $W'$ accepts at $x$, the attacker wins.

It remains to see that usually $\beta\ge 1/4$ and $\Sigma\le\Lambda$. A posterior below 1/4 takes 0.188 bits of knowledge about $`\mathsf{m}_x`$, so by (b) it has probability at most $\Phi/(0.188n)$. On the event in the hypothesis, only unpopular points enter $\Sigma$, and they contribute at most $`E\sum_{p_v<\tau}p_v(\omega+\sqrt{2.89\,\omega})`$ to its mean. As $\sum p_v\le t$, the Cauchy–Schwarz and Markov inequalities finish the proof. ∎

So an attacker can forge from such a view if it covers the queries of popularity $\tau$ or more, and its potential is well below both $n$ and $1/(t\tau)$.

## 3. Streams and the proof

In this section the scheme is timed. The points that the verifier queries on an opening may be long and numerous, but many may follow from a few: once the start of a hash chain is known, closing finds the rest for free. So we follow each opening through the run in order, *name* a point by outputting it only when closing has not found it, and pay only for the names.

The *stream* of a uniform position $x$ reveals $C_x$ in the order of the run. It starts with $x$, keeps its own set $K=K_x$ of asked points, and closes at step 0. At each step $T$ it outputs a *symbol*. If $v_T\in C_x\setminus K$, it names $v_T$, asks it and closes. Otherwise it outputs "silent".

Here closing at step $T$ asks each $v$ with $\alpha(v)>T$ whose *weight* $w$ exceeds $2^{-a}$, for a parameter $a$. The weight is the probability that the run queries $v$, given the names and the asked answers, computed as though the times of the names had been fixed in advance. It depends only on the names and answers at addresses below $\alpha(v)$, because the run reaches that address having read no others. So one upward sweep closes the view, and a stream ends with $C_x\subseteq K$ and $|K|\le T_1=(t+2)N2^a$. Also, for fixed times, whether $v_T\in K$ depends only on $X$ and on $H$ below address $T$.

Let $j$ be the number of names in a stream, and let $k_1=1+Ej\log_2 2N$, which bounds the entropy of their times. Since $|C_x|\le N$, we may take $t\le N$. A *causal process* runs $M$ streams side by side and may ask further points, but at step $T$ it asks only addresses $T$ and above. We write $\mathrm{Ent}(\text{symbols}\Vert\text{past})$ for the sum of the entropies of the symbols, each given the past.

**Lemma 2 (the cost of streams).** In a causal process:

(a) There are few names: $Ej\le(b+S+2)/(a-\log_2 2t)$, for $a>\log_2 2t$.

(b) The answers are nearly uniform: $\Gamma=E\sum D(P(y\mid\text{past})\Vert U)\le Mk_1$, where the sum is over newly asked points.

(c) The symbols cost little more than the openings: $\mathrm{Ent}(\text{symbols}\Vert\text{past})\le S+M(b+2k_1)$.

*Proof.* The names up to step $T$ depend only on addresses below $T$. So if the times are fixed in advance, new answers are uniform.

(a) Let $\mathsf{v}$ be all that the verifier sees, and $C=C_x$. Compare the distribution of $(W,H)$ given $\mathsf{v}$ with a fresh run on an oracle that replays the answers on $C$. Their mean divergence is $\mathrm{Ent}(\mathsf{v}\mid x)-\sigma E|C|\le b+S$. In the fresh run, a given stream has probability at most $u^{|K\setminus C|}\prod w$, with one weight $w\le 2^{-a}$ for each name, since silence means that earlier hits on $C$ were already in $K$. A rival that draws $j$ and then $j$ members of $C$ produces it with probability at least $2^{-j-1}t^{-j}u^{|K\setminus C|}$. Apply (DV) to the logarithm of the ratio.

(b) By convexity, the sum can only grow if we also condition on $X$, all the times and the earlier answers. It is then at most the mutual information between $(W,H)$ and the times, given the positions.

(c) For streams alone, the left side is their entropy given the positions, less the entropy $\sigma E|L|-\Gamma$ of the answers. The streams are fixed by $\mathsf{d}$, the openings, the indices of the names in each $C_x$, and the answers. Further asks only add to the past. ∎

Streams now take the place of openings. For a causal process $\mathcal{V}$ with $r\ge 1$ streams, the quantity that must keep falling is the entropy of one more:

```math
h(\mathcal{V})=\mathrm{Ent}(\text{symbols of a fresh stream}\,\Vert\,\text{its own past, and }\mathcal{V}\text{ through the current step}).
```

If $h$ hardly falls when we add $m$ streams, they are nearly independent given $\mathcal{V}$. Independent streams rarely meet, except at points that a spectator could have predicted. To make this precise, let $\mathcal{A}$ imitate a stream: it draws $x$, draws symbols from the conditional distribution in $h(\mathcal{V})$, and takes answers from $H$. In the idealized experiment $\nu$, the oracle is uniform, the symbols of $\mathcal{V}$ follow their distribution given its own past, and $m$ copies of $\mathcal{A}$ run independently. All stop on a past of probability zero.

A learner $\mathcal{K}$ asks the predictable points. At each step $T$, after $\mathcal{V}$, it asks points $v$ with $\alpha(v)\ge T$ and $\nu(\mathcal{A}\text{ asks }v\mid\mathcal{V},\mathcal{K})>\theta$ until none is left. We stop it after $(\upsilon+1)T_1/\theta+2$ asks in all. Let $L_0$ be the set of points that $\mathcal{V}$ and $\mathcal{K}$ ask, and $L_0(T)$ those asked through step $T$. Let $\mathcal{V}'$ consist of $\mathcal{V}$, $\mathcal{K}$ and $m-1$ more streams.

**Lemma 3 (shared points lower the entropy).** Among $m$ fresh streams, let $n_1$ count those that share a point outside $L_0$ with another, and put $n_1=0$ if $\mathcal{K}$ is stopped. With $q=Nm^2T_1\theta$,

```math
m\big(h(\mathcal{V})-h(\mathcal{V}')\big)+S+r(b+2k_1)+(r+m)k_1+1\ge\frac{1}{2}En_1\log_2\frac{1}{2q}.
```

*Proof.* Within each step, run $\mathcal{V}$, then $\mathcal{K}$, then the streams. By the chain rule and Lemma 2, the left side is at least $D(P\Vert\nu)+1$. We show that sharing is unlikely under $\nu$.

Let $`\mathsf{t}_i\ge 1`$ be the first step $T$ at which stream $i$ shares a point outside $L_0(T)$. Some stream asked that point at step $T$, so its address is at least $T$, and $\mathcal{K}$ found its probability to be at most $\theta$. We can list half of the sharing streams in order of time, each with a partner that is not listed later; at ties, take a spanning forest of the sharing relation.

Read each listed event among the streams that are not listed later, and peel the events off from the last. Given the rest through step $`\mathsf{t}_i`$, stream $i$ behaves until its first shared ask as $\mathcal{A}$ does on an oracle that is fresh outside $`L_0(\mathsf{t}_i)`$. So its event has probability at most $mT_1\theta$. Each entry has $Nm$ choices of time and stream, so under $\nu$ the list reaches length $i$ with probability at most $q^i$. Apply (DV) to its length times $\log_2(1/(2q))$. ∎

If instead the streams share little, we can forge. Planting would cost the factor $t$ in Lemma 1(d). The timed forger avoids it by guessing the times of the names, which tells it in advance which answers must be real.

**Lemma 4 (forging along a stream).** Let $P$ be honest, let $c$ hold $\mathsf{d}$ and be closed at $1/(8t)$, and let $`p_v^{*}=\Pr_x[v\in K_x\mid W,H]`$. Let $\mathcal{E}$ be the event that $x$ is accepted, its false bit has posterior $\beta\ge 1/4$, there is no overrun, and $`p_v^{*}<\tau`$ throughout $(K_x\cap Q)\setminus L$. If $\mathcal{E}$ has probability at least $\varphi$, an attacker with $c$ and $2N+T_1$ more queries wins with probability at least

```math
\frac{\varphi^2}{8}\cdot 2^{-(4.61\tau\Phi+2k_1)/\varphi}.
```

*Proof.* The attacker draws $x$ and $X'\sim P(\cdot\mid c)$, and guesses the times, choosing each list of length $j$ with probability $\mathsf{q}=2^{-j-1}N^{-j}$. It runs $X'$ together with its stream, on $H$ with fresh answers on $Q\setminus L$. It keeps that oracle's answers on the stream's set $K'$, and draws from $P_v$ elsewhere. It aborts if $j>t$ or the run leaves the support.

At the true times, this has density $\mathsf{q}2^{-\Sigma'}$ relative to $P(W',H'\mid c)$, where $\Sigma'$ is the sum of $\iota_v$ over $(K\cap Q)\setminus L$ in that run. As in Lemma 1(d), the attacker wins with probability at least $`E[1_{\mathcal{E}}\mathsf{q}2^{-\Sigma'}]/8`$. By Jensen's inequality given $\mathcal{E}$, the guess costs $k_1/\varphi$ bits, and it remains to bound the mean of $\Sigma'$.

Work in nats, with $\chi=P_v(y)/u$ and $D_v=D(P_v\Vert U)$. Then $\ln\chi\le\tilde{\omega}+\xi$, where $\tilde{\omega}=\ln\chi-1+1/\chi\ge 0$ has mean at most $D_v$, and $\xi=\max(1-1/\chi,-1)$. We have $D_v=E_U\delta$ for $\delta=\chi\ln\chi-\chi+1$. Calculus gives $(1-2\chi)^{+}\le 1.26\delta$, and shows that $\chi\xi^2/\delta$ peaks at $\chi=1/2$, below 3.26. So $E\xi\le 1.26D_v$ and $E\xi^2\le 3.26D_v$, and as $\xi\le 1$, we get $\ln Ee^{\xi}\le 3.61D_v$.

Now reveal the oracle address by address, including its answers outside $Q$. If the times are drawn independently from $\mathsf{q}$, then $\exp\sum_K(\xi-3.61D_v)$ is a supermartingale. Passing to the true times and conditioning on $\mathcal{E}$ costs $k_1/\varphi+\log_2(1/\varphi)$ bits by (DV). Finally, $x$ is independent of $(W,H,c)$, so $`E[1_{\mathcal{E}}\sum_K(\tilde{\omega}+3.61D_v)]\le 4.61\tau\Phi`$. ∎

*Proof of Theorem 1.* Suppose that $b$ is below the second term of the minimum. Take $a=\lambda/8$ and $\theta=2^{-5\lambda/8}$, so that Lemma 2(a) gives $k_1\le\lambda/200$. Start with $r_0=\lceil S/\lambda\rceil$ streams. Lemma 2(c), applied to $r_0+1$ streams, gives $h\le b+2\lambda$.

Given a process $\mathcal{V}$ with $r$ streams, take $m=\lceil\rho r/2\rceil$, as long as this is at most $n/\lambda$, and $\upsilon=50(S+r(b+3k_1)+1)$. By Lemma 1(a) under $\nu$, and (DV), the learner is stopped with probability at most 0.014. Together $\mathcal{V}$, $\mathcal{K}$ and $\mathsf{d}$, closed at $1/(8t)$, form a view with $\Phi\le r(b+3\lambda)\le n/4096$. Put $\tau=4/(m-1)$, so that $\tau\Phi\le\lambda/700$.

If $\mathcal{E}$ had probability $\varphi=0.1$, Lemma 4 would contradict the hypothesis on $\mathrm{adv}$. So $K_x\setminus L_0$ holds a point with $`p^{*}\ge\tau`$, except with probability 0.23. That figure covers $\varphi$, the error 1/8, the term $`\Phi/(0.188n)<0.002`$ and overruns. Another of the $m$ streams asks the same point, except with probability $e^{-4}$.

Hence $En_1\ge 0.73m$. Since $\log_2(1/(2q))\ge 0.44\lambda$, Lemma 3 shows that $h$ falls by at least $\lambda/8$ from $\mathcal{V}$ to $\mathcal{V}'$. Each such round multiplies the number of streams by at most $\rho$, so there is room for $`\lfloor\log_{\rho}(n/(S+\lambda))\rfloor`$ rounds, and $h$ is never negative. ∎

## 4. Reach, open problems and related work

### When the bound takes effect

A much simpler argument gives $b\ge 0.79\lambda$ for any scheme with $S\le n/100$, timed or not, under (1) and Theorem 1's hypothesis on $\mathrm{adv}$. Close the view $\mathsf{d}$ at $2^{-0.8\lambda}$. By Lemma 1(d), most openings must lead the verifier to an unseen point of $Q$. But each of the $2^b$ possible strings determines the verifier's first unseen point, which lies in $Q$ with probability at most $2^{-0.8\lambda}$.

With our constants, [we compute](../../code/short-proofs/slow-verifier-opening-floors) that Theorem 1 overtakes this simple bound near $n=2^{365}$, at $S=\lambda\approx 1.3\cdot 10^6$ and $N=n$.

### Accumulators

A folklore reduction carries both bounds to accumulators without a trapdoor. Publish two elements for each position, and accumulate the one that $`\mathsf{m}_x`$ picks. A membership or non-membership witness, plus one bit, is then an opening, and obeys each bound under its hypotheses.

### Open problems

The full order $\lambda\log_2(n/S)$ is open for verifiers that make many queries, if these are *steered*, meaning that the opened position does not fix their addresses, or if several share an address. Theorem 1 comes within a factor $\log_2\log_2 n$ of it for timed schemes, at lengths $o(\lambda^2/\log_2 N)$. It says nothing of untimed ones, such as the tree whose verifier searches, and it does not reach randomized or interactive verifiers.

We would most like to drop "timed" from Theorem 1. The obstacle seems to be a likely point that, for all the view can tell, the run might query either before or after a named point. If before, the name may fix its answer, so asking it no longer gives a fresh uniform value. Substituting a fresh value in that case would leak which of the two came first. Can a scheme exploit that ambiguity?

### Related work

Our [lower bounds for openings and absence](../sets/absence-oracle-floors.md) use the same views and planting, and have much better constants, for error $o(1)$ and for sizes and honest work $2^{o(\lambda)}$. Theorem 3 there gives $b+|\mathsf{d}|\ge(1-o(1))k\lambda$ over $k$ epochs, for any $t$, if $S=o(n)$. Theorem 2(a) there gives $(1-o(1))\lambda\ln(n/S)$ bits for one opening if $t\log_2(\sigma N)=o(\lambda\ln(n/S))$. Part (b) gives the same bound per epoch, for as few queries per epoch, and part (c) gives it for any $t$ if the committer asks one point at each address, the verifier asks at most one, and $x$ fixes the addresses queried. So this page adds the case of many steered queries in a timed scheme, and Lemma 4 is the forgery of part (c) with the times guessed.

[Haitner, Nukrai and Yogev](https://eprint.iacr.org/2022/178) give a conditional lower bound for opening $\lambda$ positions at once to a non-adaptive verifier. Their Theorem 1.4 counts the answers that a short proof can fix, as Lemma 2(a) counts names, and [Chayet, Haitner, Marty and Yogev](https://eprint.iacr.org/2026/2237) use it to bound the length of signatures. [Tamassia and Triandopoulos](https://doi.org/10.1007/11523468_13) (2005) give lower bounds for schemes built as hash graphs.

[Li, Li, Li and Liu](https://eprint.iacr.org/2024/830) find a flat slope of entropy in their work on quantum public-key encryption. [Boyle, Komargodski and Vafa](https://eprint.iacr.org/2024/123) show that even adaptive memory checkers with $n^{1-\Omega(1)}$ local storage need $\Omega(\log n/\log\log n)$ queries per instruction, by sorting memory locations by how often a random read touches them. Neighboring barriers are those of [Haitner, Mazor, Oshman, Reingold and Yehudayoff](https://arxiv.org/abs/2105.01958) and [Huang, Mao, Yang and Zhang](https://eprint.iacr.org/2023/1349) for the communication of key agreement, and of [Catalano, Fiore, Gennaro and Giunta](https://eprint.iacr.org/2022/696) for algebraic vector commitments in pairing-free groups.
