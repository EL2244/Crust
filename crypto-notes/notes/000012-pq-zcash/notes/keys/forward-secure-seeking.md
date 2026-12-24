# A binomial trade-off between state and seek time in forward-secure generators

A forward-secure generator has one secret output for each period of time, or *epoch*. Its state in an epoch gives that output and all later ones, but no earlier one. Suppose that a note's nullifier, the value that marks the coin as spent, changes every epoch ([Chapter 5](../../05-sets.md)). A spend could then publish such a state. An *archive*, anyone who keeps that state, could recognize the note's nullifier in any later epoch, but would learn none of its earlier ones. We would like the state to be small. We would also like to *seek* quickly: to jump to a distant output in a few hashes, from the key or from a state. How far can a hash function give both?

A hash chain keeps only one seed, but seeking means walking the chain. Two seeds can do better than two chains, because once the first is used up, the second can expand into both slots. Take the key $(a,b)$. Hash $a$ to get $(R_0,a')$, and hash $b$ to get $(R_2,b',b'')$.

| Epoch | 0 | 1 | 2 | 3 | 4 |
|-|-|-|-|-|-|
| State | $a,b$ | $a',b$ | $b$ | $b',b''$ | $b''$ |
| Output | $R_0$ | $a'$ | $R_2$ | $b'$ | $b''$ |

That puts five epochs within one hash of the key, where two chains would put four. Applied recursively, the trick gives a tree that serves $\binom{p+d+1}{p}-1$ epochs with $p$ seeds of state and at most $d$ hashes per seek (Proposition 2). For 257 epochs, a seek takes up to 256 hashes with one seed, and 21 with two.

Could a cleverer state, one that mixes or compresses its seeds, do better? We model the hash as a random oracle with classical queries, and give the attacker unlimited computation. For long enough seeds, no generator with the tree's state size, seek time and security serves even one more epoch (Theorem 1), if a seek from the key counts key generation. The result is asymptotic. It shows that 256 and 21 are optimal for seeds of at least 20,934 and 4,781 bits respectively, and says nothing useful at 128 to 256 bits.

## 1. Model

The oracle $O$ is a uniform map from a finite set of points to $`\{0,1\}^w`$. The key $r$ is drawn from a finite set, independently of $O$. There are $T$ epochs, and their states $`st_0,\dots,st_{T-1}\in\{0,1\}^S`$ may be any functions of $(r,O)$. Parties are deterministic and repeat no query.

The proof follows who queries which points, so in our model, to learn an epoch's secret is to query a marked point.

- The *owner*, on input $(r,t)$, queries a list $W_t$ of at most $h$ points, of which a subset $Y_t$ is marked.
- The *archive*, on input $(\sigma,e)$, queries at most $n'$ points, for every $`\sigma\in\{0,1\}^S`$. We write $P_e$ for the set that it queries when $\sigma=st_e$.
- The scheme is *correct* if $P_e$ meets $Y_t$ whenever $`e\le t<T`$.
- It is *secure* if, for each $t$, any attacker with all the states $st_e$ for $e>t$, unlimited computation and $Q$ queries hits $Y_t$ with probability at most $\delta$.

A *generator* computes its output $R_t$ from $r$ in $d$ queries, key generation included, and from each $st_e$ with $e\le t$ in $D$ queries. To fit it to the model, cut every seek from a string $\sigma$ off after $D$ queries, which changes nothing when $\sigma$ is a state, and end every run with a query at a dummy point $(t,R_t)$ in an unused domain. Then $h=d+1$, $`Y_t=\{(t,R_t)\}`$ and $n'=T(D+1)$. Security now implies that $Q$ guesses are unlikely to include $R_t$, so outputs need at least $\log_2(Q/\delta)$ bits. If each state is computed from the one before by an *update*, as is usual, then giving the attacker all the later states, and not just $`st_{t+1}`$, only saves it the queries for those updates.

## 2. The bound

**Theorem 1 (oracle bound).** Take a correct, secure scheme and an integer $p\ge 0$. Let $m=p+1$, $n=Tn'$ and

```math
L=\log_2(Th(n+1)),\qquad \Lambda=(ph+3)L+\log_2(100m^2L).
```

If $\delta\le 2^{-mL}/(5m)$ and $m(\log_2 Q-\Lambda)\ge S+\log_2(5T)$, then $`T<\binom{p+h}{p}`$.

A seed that withstands $Q$ queries has about $\log_2 Q$ bits, and $\Lambda$ is what the proof loses on each. So the second condition says that the state is too short for $p+1$ seeds, even after that loss.

To see where the binomial comes from, suppose that each state were simply a set of at most $p$ seeds, and each output came from one path of at most $h$ values. The state of epoch $e$ would meet the path of every epoch $t\ge e$, and miss the path of epoch $e-1$. For such sets, $`T<\binom{p+h}{p}`$ is a case of [Frankl](https://doi.org/10.1016/s0195-6698%2882%2980025-5)'s skew set-pair inequality.

But a state is an arbitrary string, so we have to find the seeds in it. Following [Barak and Mahmoody](https://eprint.iacr.org/2008/032), we use a *learner*, which queries every point that the owner has more than a tiny probability of querying. The role of a seed is played by a *root*: a point of the owner's that the archive reaches from the state and the learner does not. We tell the learner one root, let it learn what it now can, and look for another.

With too many epochs, one of two things happens (step 1). Either roots that later states reveal lead the learner to an earlier secret, which security makes unlikely (step 2), or one state has $p+1$ roots. Each root is hard to guess from those before it, and so costs $\log_2 Q-\Lambda$ bits of state. The state is too short for that (steps 3 and 4).

*Proof.* Suppose that $T\ge\binom{p+h}{p}$. Correctness gives $L\ge 1$, and then $\log_2 Q>\Lambda$ gives $Q\ge 2n$ and $Q>100m^2L$. Let $`J_a=\bigcup_{e\ge a}P_e`$ be the points reached from the states of epoch $a$ onward, and let $`W^{*}=\bigcup_tW_t`$ be all the owner's points. Put

```math
c=\lceil pL\rceil+3,\quad B=\left\lfloor \frac{Q}{2c}\right\rfloor,\quad \varepsilon=\frac{2Th}{B},\quad \kappa=p(h-1),\quad \gamma=\frac{2^{-mL}(n+1)^{-\kappa}}{5m}.
```

Then $c\le 4mL$ and $B\ge Q/(4c)$, so $\varepsilon\le 16mL\cdot 2^L/Q$.

*Step 0: the learner.* A *pattern* is a list of pairs $(t_l,i_l)$ with $`t_l<T`$ and $1\le i_l\le h$. Each pair names a point of the owner's: $X_l$ is the $i_l$-th point of $`W_{t_l}`$, or $\bot$ if there is none, and $U_l$ is the list of at most $h-1$ points before it.

In stage 0, while some unqueried point lies in $`W^{*}`$ with probability at least $\varepsilon$ given the transcript, the learner queries the first such point. In stage $l$, for $1\le l\le p$, it is told $X_l$ and goes on in the same way. Let $\tau_l$ be its transcript after stage $l$, and $K_l$ the set that it has queried. The learner is deterministic, so a transcript, as an event, just fixes the oracle's answers and the points told.

After any partial transcript, each further query lies in $`W^{*}`$ with probability at least $\varepsilon$ given all that precedes it, and $`|W^{*}|\le Th`$. So the further queries number at most $Th/\varepsilon=B/2$ on average, and reach $B$ with probability at most 1/2. Apply this to $c$ successive blocks of $B$ queries. The probability that the learner *overflows* $Q/2$ queries on some pattern is at most $(Th)^p2^{-c}\le 1/8$.

A *root list* of epoch $e$ is a pattern in which each $t_l\ge e$, and each $X_l$ is the first point of $`W_{t_l}`$ that lies in $`P_e\setminus K_{l-1}`$.

*Step 1: one of these two events always occurs.*

- (V) For some $t$, a root list of length $j\le p$ has all its points in $`J_{t+1}`$, and its $K_j$ meets $Y_t$.
- (R) Some root list has length $m$.

Suppose that (V) fails. We narrow an interval of epochs, and each move either gains a root or puts one more of the owner's points out of reach. Starting from $(0,T,0,h)$, we maintain $(a,b,j,g)$ such that:

- each $e\in[a,b)$ has a root list of length $j$ with its points in $J_b$;
- $|W_t\cap J_a|\le g$ for each $t\in[a,b)$;
- $b-a\ge\binom{p-j+g}{g}$.

For $`a\le e\le t<b`$ we have $`J_b\subseteq J_{t+1}`$, so $Y_t$ misses the $K_j$ of $e$'s list. Since $Y_t$ meets $P_e$, the list $W_t$ has a first point $`x_{et}`$ in $P_e\setminus K_j$. In particular $`x_{aa}\in J_a`$, so $g\ge 1$. If $j=p$, appending $`x_{aa}`$ to $a$'s list gives (R).

Otherwise split the interval at $s=a+\binom{p-j-1+g}{g}$. If each $e\in[a,s)$ has a $t\in[s,b)$ with $`x_{et}\in J_s`$, append that point to $e$'s list and pass to $(a,s,j+1,g)$. If not, some $e$ has $`x_{et}\in J_a\setminus J_s`$ for all $t\in[s,b)$. Then pass to $(s,b,j,g-1)$, which is long enough by Pascal's rule. Each move lowers $g-j$, so we reach (R).

*Step 2: (V) without overflow has probability at most 1/5.* We define one attacker for each $t$, $j$, pattern and list of $j$ positions in $`J_{t+1}`$. It runs the archive on the states after $t$, which takes at most $n\le Q/2$ queries. It then runs stages $0$ to $j$ of the learner, telling it the points at those positions, and stops after $Q/2$ queries or at an impossible transcript. On our event one of these attackers queries all of $K_j$, and so a point of $Y_t$. Their probabilities of success sum to at most $Tm(Thn)^p\delta\le T2^{-L}/5\le 1/5$.

*Step 3: surprises have probability at most 1/5.* Step 4 will condition on the owner reaching each root without touching an unlearned point of the archive's. We need to know that this seldom happens against long odds.

Let $Z$ be a random set with $|Z|\le\kappa$. Call a value of $Z$ *bad* if it has a *witness*: a set of at most $n$ points that misses this value, although it misses $Z$ with probability below $\gamma$. We claim that the bad values have total probability $`\beta<\gamma(n+1)^{\kappa}`$.

If $\beta\ne 0$, pick bad values $y_1,y_2,\dots$ with witnesses $P^1,P^2,\dots$, so that each $y_i$ meets all earlier witnesses. Each witness rules out values of total probability below $\gamma$, so after $i$ picks another exists if $i\gamma\le\beta$. Now let $f(\kappa)$ be the greatest length of any list in which each $y_i$ misses $P^i$ and meets the earlier ones. Every $y_i$ after the first holds some $z\in P^1$. Those that hold a given $z$ have $z\notin P^i$, so deleting $z$ from them leaves such a list for $\kappa-1$. Hence $f(\kappa)\le 1+nf(\kappa-1)$, with $f(0)=1$. So $f(\kappa)\le(n+1)^{\kappa}$, and the claim follows.

Apply the claim, given $\tau_l$, to $`Z_l=\bigcup_{k\le l}(U_k\setminus K_{k-1})`$. There are at most $m2^{mL}$ patterns of length $l\le p$, so some $Z_l$ is bad with probability at most 1/5.

*Step 4: (R) with no bad $Z_l$ has probability at most 1/5.* Fix $e$, a string $\sigma$, a pattern of length $m$, and $m$ positions up to $n'$. Let $P$ be the archive's points on $(\sigma,e)$, and $z_1,\dots,z_m$ those at the chosen positions. Let $M_l$ be the event that $Z_l$ misses $P$, and let $\rho_l=\Pr[M_l\mid\tau_l]$, with $P$ held fixed. Let $G_l$ be the event that $M_l$ holds and that, for all $1\le k\le l$,

```math
X_k=z_k\notin K_{k-1}\quad\text{and}\quad\rho_{k-1}\ge\gamma.
```

Our event implies $G_m$ for the root list and $\sigma=st_e$. Indeed $M_m$ holds because roots are first points, and $`\rho_{k-1}\ge\gamma`$ because $`Z_{k-1}`$ is not bad.

We show that $`\Pr[G_l]\le(\varepsilon/\gamma)\Pr[G_{l-1}]`$. Fix a value $\tau$ of $`\tau_{l-1}`$ and a view $\nu$ of the archive at which $G_l$ is possible. They determine $P$, the $z_k$, the $`K_{k-1}`$ for $k\le l$, and the set $`N=P\setminus K_{l-1}`$. Consider the events

```math
A=\{\tau,\ M_{l-1}\},\qquad A'=\{\tau,\ M_l,\ X_l=z_l\}.
```

At these values, $`G_{l-1}`$ and $G_l$ are $A$ and $A'$, each intersected with the event that $O$ agrees with $\nu$ on $N$. Their other conditions are functions of $(\tau,\nu)$, and hold.

Given $r$, we can decide $A$ and $A'$ by reading $O$ on $`K_{l-1}`$ and along each $U_k$, rejecting before $U_k$ reads a point of $`P\setminus K_{k-1}\supseteq N`$. So both depend only on $r$ and on $O$ outside $N$, and are independent of $O$ on $N$. Only here must $r$ be independent of $O$. Now $`\Pr[A\mid\tau]=\rho_{l-1}\ge\gamma`$, while $`\Pr[A'\mid\tau]<\varepsilon`$ because the learner ended stage $l-1$ without querying $z_l$. Summing over $(\tau,\nu)$ gives the inequality, so $\Pr[G_m]\le(\varepsilon/\gamma)^m$.

We fixed one of at most $T2^{S+mL}$ choices, and since $m+\kappa+2=ph+3$,

```math
\log_2(\gamma/\varepsilon)-L\ge\log_2 Q-(m+\kappa+2)L-\log_2(80m^2L)\ge\log_2 Q-\Lambda.
```

So the total is at most $T2^{S-m(\log_2 Q-\Lambda)}\le 1/5$.

By step 1, overflow and the events of steps 2, 3 and 4 cover every outcome. Yet their probabilities sum to less than 4/5. ∎

That slack lets the theorem cover schemes whose correctness fails with total probability below 1/5.

## 3. A tree that meets the bound

**Proposition 2 (the tree).** For $w\ge(p+1)\lambda$, there is a generator keyed by $p$ seeds of $\lambda$ bits that has $S=p\lambda$, $D=d$, $\delta\le Q/2^{\lambda}$ and $T=\binom{p+d+1}{p}-1$, and makes at most one query per update.

*Proof.* We describe how $j$ seeds of depth $i$ serve their epochs while $p-j$ other seeds are kept, starting from $(j,i)=(p,d)$. Keep the last of the $j$ seeds while the others serve, and then spend one epoch on it. At depth 0 it is itself the output. Otherwise one query, on the seed and the name of its node in the tree, gives the output and $j$ seeds of depth $i-1$, which serve in turn. The number of epochs satisfies

```math
F(j,i)=F(j-1,i)+1+F(j,i-1),\qquad F(0,i)=F(j,-1)=0,
```

so $F(j,i)=\binom{j+i+1}{j}-1$.

A state consists of the at most $p$ seeds that are made and unspent, and every remaining output lies at most $d$ queries below one of them. The names make the points distinct, so the answers are independent and uniform. Descendants of unspent seeds are unspent. So the attacker learns nothing of spent seeds or past outputs until it guesses one, and each query is a guess at only one of them. ∎

Starting from a single master seed costs one more query. The wide oracle is needed only for the one-query update. With $w=\lambda$, give the output and each new seed a name and a query of its own. A seek follows one of them at each depth, so it still takes at most $d$ queries, while an update takes up to $p$.

The security argument also shows that the attacker tells $R_t$ from uniform with advantage at most $Q/2^{\lambda}$, even if it sees every other output. Both bounds are for one key. With $N$ keys, one query is a guess at a seed of each, so some spent seed is found with probability up to $NQ/2^{\lambda}$. A distinct label for each key, kept in the state and hashed with the names, removes the factor $N$.

Against $Q$ quantum queries, apply [Lemma K1](../quantum-proofs/quantum-oracle-kit.md#k1-one-way-to-hiding-with-depth) with the oracle resampled at the points of the spent seeds. A given input is such a point with probability at most $2^{-\lambda}$. So the attacker guesses $R_t$ with probability at most $(2Q+1)^2/2^{\lambda}$, about $2^{-126}$ for $Q=2^{64}$ and $\lambda=256$, and by two uses of the lemma it tells $R_t$ from uniform with advantage at most $4Q/2^{\lambda/2}$. Theorem 1 still applies to generators that withstand such queries. But it measures the state in units of $\log_2 Q$ bits, and a seed now needs about two units, so it does not show the tree optimal among them.

To see when the tree is optimal against classical queries, apply Theorem 1 with the tree's parameters and one more epoch, so that $T=\binom{p+d+1}{p}$. Take $Q$ as large as the condition on $\delta=Q/2^{\lambda}$ allows. Then no such generator exists once

```math
\lambda\ge m\,(mL+\log_2(5m)+\Lambda)+\log_2(5T),
```

which is more than $mphL$. [We compute](../../code/keys/forward-secure-seeking/thresholds.py) 20,934 bits at $(p,d)=(1,255)$ and 4,781 at $(2,20)$. From those lengths on, one seed cannot serve 257 epochs at 255 queries, and two cannot serve even 253 at 20, where the count bounds seeks from the key and from states alike. So 257 epochs then need the 256 and 21 queries quoted at the start. With one seed of 256 bits the theorem reaches only $d=3$. How short the seeds may be is open.

The theorem also bounds the seek time when the state is a constant number of seeds, and the state when seeks are logarithmic.

**Corollary 3 (asymptotic bounds).** Take a secure generator with $T\ge 2$ and $D\ge 1$.

(a) If $S$ and $\log T$ are $O(\log Q)$, and $\delta\le(TD)^{-C}$ for a large enough constant $C$, then $`d+1=\Omega(\min(T^{\Omega(1)},\ \log Q/\log(TD)))`$.

(b) If $T,D\le\lambda^{O(1)}$, $d=O(\log T)$, $\log Q=\Omega(\lambda)$ and $\delta\le 2^{-(\log_2\lambda)^3}$, then $S=\Omega(\log Q\cdot\log T)$.

*Proof.* (a) Take $p=\lceil 2(S+\log_2(5T))/\log_2 Q\rceil=O(1)$. We may assume $`h<T`$, so $L=O(\log(TD))$. Either $`\log_2 Q<2\Lambda=O(hL)`$, or the theorem applies and $`T<\binom{p+h}{p}\le(h+1)^p`$.

(b) For a small constant $\theta$, the choice $p=\lfloor\theta\log_2 T\rfloor$ gives $\binom{p+h}{p}\le T$, $mL=O(\log^2\lambda)$ and $\Lambda=O(\log^3\lambda)$. The theorem's first condition holds and its conclusion fails, so $S+\log_2(5T)>m(\log_2 Q-\Lambda)$. ∎

## 4. Limits, Lean and related work

The bound measures the state in units of $\log_2 Q$, so its force comes from exponential security. Against polynomially many queries, shorter seeds will do. For $T\le\lambda^{O(1)}$, the tree on $\log_2 T$ seeds of $\lambda/\log_2 T$ bits has a state of $\lambda$ bits and logarithmic seeks.

The bound is also about seeking from the bare key, and an owner who caches derived values escapes it. Published generators seek from a generated state, so for them $d$ must count generation. If generation is free, more epochs are possible.

**Remark (free key generation).** For $d\ge 1$, two seeds serve $(d+1)(d+2)-1$ epochs with at most $d$ queries per seek from the first state. That is more epochs than in Proposition 2 when $d\ge 2$. Seeks from later states take up to $2d-1$ queries.

*Proof.* Spend one seed of depth $d$ as in Proposition 2 with $j=2$, which gives $\binom{d+2}{2}$ epochs. Give up the last of them, and use its seed as a new seed of depth $d$, spent in the same way. Add that seed to the first state as a shortcut. Later states hold at most two unspent seeds, and the attacker never holds the first state, so the security argument is unchanged. ∎

The trade-off is open for keys that depend on $O$, seeks with too many queries for $`\Lambda<\log_2 Q`$ to hold, short outputs, quantum queries and a limited amount of public helper data. With unlimited helper data there is no trade-off: if each epoch has its own seed, published encrypted under every earlier one, then one seed reaches any later epoch in one query.

**Lean.** The two counting arguments are [proved in Lean](../../lean/keys/forward-secure-seeking). `RootCount.step` is step 1, with any map from root lists to sets in place of the learner, and `ListBound.lists` is the bound on $f(\kappa)$ in step 3. The probability arguments and the other results are proved only on this page.

**Related work.** Marson and Poettering [introduced seekable generators](https://eprint.iacr.org/2013/397) and later [built them from trees](https://eprint.iacr.org/2014/479). Their first generator iterates a one-way permutation based on factoring, and whoever holds the factors can seek by a shortcut. Our bound does not cover it, since an attacker with unlimited computation can invert the permutation. [Dodis, Jost and Karthikeyan](https://eprint.iacr.org/2022/1233) observe that logarithmic storage seems inherent. Their Question 1 asks for a model that allows constant state, constant-time updates and sublinear seeks, and they answer it with a public bulletin board.

Our results leave open whether the board is needed. Without one, two seeds in Proposition 2 seek in under $\sqrt{2T}$ queries for a known $T$. That is sublinear in $T$, while their definition asks for a cost sublinear in the number of epochs skipped. In the other direction, Corollary 3(a) excludes only schemes whose initialization and seek together make fewer queries than its bound, while they allow a seek "a fixed polynomial" in the security parameter.

Barak and Mahmoody use a learner beside a set-pair count in their [lower bound for signatures](https://eprint.iacr.org/2008/033), and [Mahmoody, Qi and Rahimi](https://eprint.iacr.org/2022/1285) find a binomial trade-off for updates in registration-based encryption. Lower bounds in symbolic models, where keys are opaque symbols, are given by [Bienstock, Dodis and Yeo](https://eprint.iacr.org/2021/244) for forward-secret storage and by [Anastos et al.](https://eprint.iacr.org/2024/1097) for group keys. [Fu, Kamara and Kohno](https://eprint.iacr.org/2005/303) and [Backes, Cachin and Oprea](https://eprint.iacr.org/2005/334) study generators with time reversed, whose states give all earlier keys.
