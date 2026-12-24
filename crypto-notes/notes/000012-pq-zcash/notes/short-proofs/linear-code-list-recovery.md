# A short opening key from list recovery of random linear codes

A prover sends $n$ secret symbols, each hidden under a pad derived from its own seed, and the verifier picks some positions to check. The prover answers with a *key* that removes those pads and no others. How short can the key be?

The obvious key lists one seed for each position checked. If a cheating prover can pass at a fraction $p$ of the positions, fixed before the verifier picks, each seed buys $\log_2(1/p)$ bits of soundness. A short key then needs a small $p$, which in a [hash-based proof](../../06-short-proofs.md) means a very redundant encoding and a long upload.

Here the seeds are linearly related, so that a few of them open many positions, and those positions spell out a codeword of a random linear code. We prove that, for any constant $`p<1`$ and a long enough code, very few codewords avoid all of a cheater's bad positions. With 32,768 positions, a key of 27 seeds gives a soundness error of $2^{-116}$ at $p=0.55$, where 27 independent seeds need $p$ to be about 0.05. The key hides the other symbols from classical attackers in the random-oracle model. It works only once, since a second key for the same seeds reveals everything. The proofs on this page are on paper.

## 1. The idea

Take three secret random strings $X_1$, $X_2$ and $y$, write $+$ for XOR, and lay out six seeds in three bins.

| Bin | Position 0 | Position 1 |
|-|-|-|
| 1 | $X_1$ | $X_1+y$ |
| 2 | $X_2$ | $X_2+y$ |
| 3 | $X_1+X_2$ | $X_1+X_2+y$ |

The verifier picks bits $c_1$ and $c_2$, and the prover reveals $X_1+c_1y$ and $X_2+c_2y$. Their sum is the seed at position $c_1+c_2$ of the third bin. So two seeds open three positions, and each remaining seed differs from a known one by the secret $y$.

In general there are $z$ bins, each with one position for every element of a field $F=\mathbb F_u$, so $n=zu$. Bin $a$ has a public vector $g_a\in F^t$. For a challenge $c\in F^t$, a key of $t$ seeds opens one position in every bin:

```math
O(c)=\{(a,\langle g_a,c\rangle) : 1\le a\le z\}.
```

These positions are far from independent, so it is not obvious how much the extra ones help. Let $S_a\subseteq F$ list the positions of bin $a$ at which a cheater would pass, and call $\sum_a\lvert S_a\rvert/n$ the *density* of the lists. We take the upload to fix these lists before the challenge, for example through a tag that commits to each seed, since the pads alone do not. The cheater survives when every coordinate of the codeword $`(\langle g_a,c\rangle)_a`$ lies in its list. Bounding the number of such codewords is the problem of *list recovery*.

If fewer than $L_0$ challenges survive any lists of density at most $p$, the soundness error is below $2^{-s}=L_0/u^t$, and each seed is worth $\log_2u-(\log_2L_0)/t$ bits. The 27-seed example has $u=32$ and $z=1024$, and fewer than $2^{19}$ of its $2^{135}$ challenges survive.

We bound the survivors by counting collisions. Suppose that there are many, and draw $K$ of them. In each bin their values are crowded into the list, so they collide too often: 24 uniform draws from 32 values show 17.1 distinct values on average, but from a list of 18 they show only 13.4. For a typical fixed tuple, such an excess over $z$ random bins is so unlikely that we can afford a union bound over all tuples, and need none over the lists.

Larger tuples help, because the union bound costs about $Kt\log_2u$ bits, while each bin offers about $K^2/(2u)$ collisions as evidence. Pairs alone amount to the Johnson bound for a code at the Gilbert–Varshamov distance, and need about $u$ bins per bit of challenge. A larger $K$ allows fewer bins, at the price of a larger $L_0$.

## 2. Two theorems

Let $g_1,\dots,g_z$ be uniform in $`F^t\setminus\{0\}`$. For lists $S=(S_a)$, let $`L_\gamma(S)`$ be the set of $c$ with $\langle g_a,c\rangle\notin S_a$ for at most $\gamma z$ indices $a$. The key needs only $\gamma=0$, where we write $L(S)$.

Write $D$ for the number of distinct values among $K\ge1$ independent draws from a distribution on $F$. A *test* is a choice of $K$ and of a weight $w(D)$ that rewards collisions: $w$ is non-increasing, $`0<w\le w_{\max}`$, and under uniform draws $w(D)$ has mean 1 and variance $\mathrm{sd}^2$.

We use two conditions on a test. The first limits the weight that a nearly uniform distribution can earn: for some constant $B$ and all $0\le x\le u-1$,

```math
\min\left(w_{\max}-1,\ \mathrm{sd}\sqrt{(1+x)^K-1-Kx}\right)\le Bx.\tag{B}
```

The second says how much weight the lists force. Let $J(l,h)$ be the mean of $\ln w(D)$ when mass $1-h$ is spread evenly on $l$ values and mass $h$ on the rest ($l=0$ forces $h=1$, and $l=u$ forces $h=0$). A cheater may make some lists short and others long, so we ask for a linear lower bound: constants $I$ and $k,k'\ge0$ such that, for all $(l,h)$,

```math
J(l,h)\ge I-k(l-pu)-k'(h-\gamma).\tag{I}
```

For $\gamma=0$, this is needed only at $h=0$ and $l\ge1$.

**Theorem 1 (list recovery).** Take a test that meets (B) and (I), and $L_0>0$. The probability over the $g_a$ that some $S$ of density at most $p$ has $`\lvert L_\gamma(S)\rvert\ge L_0`$ is at most

```math
\binom{u^t+K-2}{K-1}e^{-\tau},\qquad\tau=z\left(I-\ln\left(1+\frac{B(u-1)}{L_0}\right)\right).
```

*Proof.* For a tuple $T=(c_1,\dots,c_K)$, let $D_g(T)$ count the distinct values $\langle g,c_i\rangle$. Linear relations within $T$ can make many collisions likely, so we score each tuple against its own mean weight:

```math
W(T)=\mathbb E_g\,w(D_g(T)),\qquad R(T)=\sum_a\ln\frac{w(D_{g_a}(T))}{W(T)}.
```

*Step 1: no tuple scores high.* Since $`\mathbb E\,e^{R(T)}=1`$, Markov's inequality gives $\Pr[R(T)\ge\tau]\le e^{-\tau}$. The score depends only on the multiset $`\{c_i-c_1:i>1\}`$, and the binomial coefficient counts these. So, except with the stated probability, $`R(T)<\tau`$ for all $T$. Suppose that some $`L=L_\gamma(S)`$ nevertheless has at least $L_0$ points, and draw $T$ uniformly from $L^K$.

*Step 2: a large set looks uniform in a random direction.* Let $\mu_g$ be the distribution of $\langle g,c\rangle$ for $c$ uniform in $L$, and measure its distance from uniform by $x_g=u\sum_b\mu_g(b)^2-1$. Two distinct points collide under $g$ with probability at most $1/u$, so $`\mathbb E_g\,x_g\le(u-1)/\lvert L\rvert`$.

*Step 3: so $W(T)$ is small on average.* Put $d=u\mu_g-1$. For uniform $b_1,\dots,b_K\in F$, each $d(b_i)$ has mean 0 and variance $x_g$, and $K$ draws from $\mu_g$ have likelihood ratio

```math
\prod_i(1+d(b_i))=1+\sum_id(b_i)+\rho.
```

The remainder $\rho$ has mean 0 and variance $(1+x_g)^K-1-Kx_g$. Shifting all the $b_i$ together leaves $D$ unchanged, so $`\mathbb E[w\,d(b_i)]=0`$. Hence $`\mathbb E_T\,w(D_g(T))-1=\mathbb E[(w-1)\rho]`$, which is at most $Bx_g$ by Cauchy–Schwarz, $`w\le w_{\max}`$ and (B). Jensen's inequality and Step 2 give $\mathbb E_T\ln W(T)\le\ln(1+B(u-1)/L_0)$.

*Step 4: the lists force collisions in the directions $g_a$.* Moving the masses $q$ and $r$ of two values toward their mean does not raise $\mathbb E\ln w(D)$. Indeed, given the other draws, $m\ge1$ draws on that pair show one value rather than two with probability $(q^m+r^m)/(q+r)^m$, which is convex and symmetric at fixed $q+r$. Finitely many such moves flatten $`\mu_{g_a}`$ inside and outside $S_a$, so $`\mathbb E_T\ln w(D_{g_a}(T))\ge J(\lvert S_a\rvert,h_a)`$, where $`h_a=\mu_{g_a}(F\setminus S_a)`$. Since $\sum_a\lvert S_a\rvert\le pn$ and $\sum_ah_a\le\gamma z$, these terms sum to at least $zI$ by (I).

Steps 3 and 4 give $`\mathbb E_T\,R(T)\ge\tau`$, which contradicts Step 1. ∎

Different tests respond to different list sizes, and a cheater has to evade all of them at once.

**Theorem 2 (several tests).** Take $L_0>0$, a failure exponent $\sigma\ge0$, and $j\ge1$ tests $(K_i,w_i)$, with functions $J_i$, that meet (B) with constants $B_i$. Give them the costs

```math
e_i=\ln\left(1+\frac{B_i(u-1)}{L_0}\right)+\frac1z\left(\ln\binom{u^t+K_i-2}{K_i-1}+\sigma\ln2\right).
```

Suppose that there are $\pi_i>0$ and $k\ge0$ with $\sum_i\pi_i(J_i(l,0)-e_i)\ge-k(l-pu)$ for $1\le l\le u$. Then, except with probability $j2^{-\sigma}$, every $S$ of density at most $p$ has $`\lvert L(S)\rvert<L_0`$.

*Proof.* Apply Step 1 to each test, with the threshold that makes it fail with probability at most $2^{-\sigma}$. If $\lvert L(S)\rvert\ge L_0$, Steps 2 to 4 give $`\sum_a(J_i(\lvert S_a\rvert,0)-e_i)<0`$ for every $i$. But by hypothesis the combination of these sums with coefficients $\pi_i$ is at least 0. ∎

A linear program finds the $\pi_i$.

## 3. A closed form

**Corollary (any constant density).** Let $`0<p<1`$ and $\sigma\ge0$, and put $f=(1-p)/(1+p)$ and $s'=t\log_2u+\sigma$. If $z\ge360s'/f^6$, then except with probability $2^{-\sigma}$, every $S$ of density at most $p$ has

```math
\log_2\lvert L(S)\rvert<2\log_2u+4\log_2(1/f)+11+\frac{1901\,s'^2u}{f^6z^2}.
```

The constants suit only asymptotic use. For the 27-seed example with $\sigma=128$ they ask for about $1.6\times10^8$ bins, where Theorem 1 itself needs 1,024.

*Proof.* We choose a weight that grows exponentially with the number of repeats $Y=K-D$, up to a cap. Put

```math
\theta=\frac{f^2}2,\quad\eta=\frac{f^2}{16},\quad\alpha=\frac{f^4}{16},\quad x_0=\frac{1.4\,s'u}{\alpha z},\quad K=\max(2,\lceil x_0\rceil),\quad m=\frac{K(K-1)}{2u}.
```

The bound on $z$ gives $K-2\le\eta u$. Let $M=7m+\ln(7/\eta)$ and $w=e^{\theta\min(Y,M)}/Z$, where $Z$ makes the mean 1.

Among uniform draws from $l$ values, draw $i$ is a repeat with probability at most $(i-1)/l$, so $`\mathbb E\,e^{vY}\le\exp((e^v-1)mu/l)`$ for $v\ge0$. This gives $0\le\ln Z\le(\theta+\theta^2)m$. It also shows that the cap costs little when $l\ge u/4$: from $(Y-M)^+\le e^{-M}(e^Y-1)$ we get $\mathbb E(Y-M)^+\le7me^{7m-M}=\eta m$. In the other direction, Bonferroni's inequality gives $`\mathbb E\,Y\ge(mu/l)(1-(K-2)/(3l))`$.

Let $p'=(1+p)/2$, so that $1/p'=1+f$ and $1-p/p'=f$. Then $\mathbb E\min(Y,M)$ is at least $m(1-4\eta)$ at $l=u$, and at least $m(1+f-4\eta)$ at $l=\lfloor p'u\rfloor\ge u/4$. By Step 4, $J(l,0)$ is non-increasing in $l$, so

```math
J(l,0)\ge\theta m\left(f\left(1-\frac l{p'u}\right)-4\eta-\theta\right).
```

This is (I) with $I=\theta mf^2/4=2\alpha m$. Condition (B) holds with $`B=Kw_{\max}`$, because $`\mathrm{sd}\le w_{\max}`$ and the square root is at most $Kx$ when $x\le1/K$.

Take $`L_0=Bu/(\alpha m)\le32u^2w_{\max}/f^4`$. Then $\tau\ge z\alpha m\ge(K-1)s'\ln2$, so the probability in Theorem 1 is at most $2^{-\sigma}$. The stated bound follows from $`\ln w_{\max}\le\theta M`$ and $m\le1/2+0.75x_0^2/u$. ∎

## 4. The key, and how short a key can be

The key is [Servan-Schreiber](https://eprint.iacr.org/2024/058)'s constrained pseudorandom function for inner products. Seeds lie in a vector space $V$ over $F$, and have $\lambda=\log_2\lvert V\rvert$ bits. The prover draws $X\in V^t$ and $y\in V$ uniformly, and pads position $(a,b)$ with $H(a,b,\langle g_a,X\rangle+by)$, where $H$ is a random oracle. The key for $c$ is $r=X+cy\in V^t$. The seed at $(a,b)$ equals

```math
\langle g_a,r\rangle+(b-\langle g_a,c\rangle)\,y,
```

and the term in $y$ vanishes exactly on $O(c)$.

**Proposition (hiding for one session).** Suppose that an attacker sees the padded symbols, then chooses one $c$ and receives its key, making $Q$ classical queries to $H$ in all. Its view can be simulated to within statistical distance $Q/\lvert V\rvert$ by a simulator that programs $H$ and learns only the symbols in $O(c)$, once $c$ is chosen.

*Proof.* The simulator sends uniform strings, answers $c$ with a uniform $r$, and programs the opened pads to fit. For an independent uniform $y$, this matches the real game with $X=r-cy$ unless a query hits an opened seed before $r$ is sent, or an unopened seed at any time. Each query names one position. Its seed is uniform, through $r$ in the first case and through $y$ in the second. ∎

Against $Q$ quantum queries, the same simulator leaves a distinguishing advantage of at most $2Q/\sqrt{\lvert V\rvert}$. To see this, let an algorithm hold $X$, $y$ and all $n$ pads, and run the attacker. Once $r$ is sent, it answers queries at the opened seeds from the pads, without passing them to its oracle. If the oracle returns the pads at the $n$ seeds, this is the real game, and if it returns fresh values there, it is the simulated one. In the latter a measured query hits a seed with probability at most $1/\lvert V\rvert$, as above, and Theorem 3 of [Ambainis, Hamburg and Unruh](https://eprint.iacr.org/2018/904) gives the bound. In [bits](../../conventions.md#bits), that is 63 at $\lambda=130$, the first multiple of $\log_232$ above 128, and 128 at $\lambda=260$. The 27-seed key then takes 439 or 878 bytes.

For classical queries and $N$ sessions sharing one oracle, the bound is $NQ/\lvert V\rvert$, where $Q$ now counts the sessions' own queries too. An attacker can drive $N$ up unless a salt separates the sessions. Two keys for the same $(X,y)$ differ by $(c-c')y$, so if $c\ne c'$ they give away $y$ and every pad. A session that is cloned and answers two challenges therefore reveals all that it hid.

The tags of Section 1 fit the hiding proposition: let $H$ return $\kappa$ more bits and send them in the clear, as pads on known zeros. They fix the lists unless two queries at one position give the same tag, or a seed first queried after the challenge gives the tag of its position. For $Q$ classical queries by the prover and $z$ by the verifier, this adds at most $(Q+z)^2/2^\kappa$ to the soundness error.

Our key, like a key of independent seeds, leaves each unopened seed uniform. Keys of that kind cannot be very short.

**Proposition (lower bound).** Take $n$ seeds with any joint distribution, and $t\le n$. Suppose that each challenge $c$ has a key $r_c$ of at most $t\lambda$ bits that determines the seeds in a set $O(c)$ of at most $pn$ positions, and leaves each other seed $\lambda$ bits of Shannon entropy. Then there are at most $`\sum_{i\le t}\binom ni`$ distinct sets $O(c)$, and a soundness error of $2^{-s}$ at density $p$ requires $s\le t\log_2(en/t)$.

*Proof.* Let $\mathrm{cl}(A)$ be the intersection of the sets $O(c')$ that contain $A$. Fix $c$, start from $A=\emptyset$, and keep adding to $A$ a position of $O(c)$ outside $\mathrm{cl}(A)$. Some key determines the seeds on $A$ and leaves the new seed $\lambda$ bits, so each step adds at least $\lambda$ to the entropy of the seeds on $A$. That entropy is at most $t\lambda$, because $r_c$ determines them. So $O(c)=\mathrm{cl}(A)$ for some $A$ of at most $t$ positions, which gives the count. Some set is therefore opened with probability at least $(t/(en))^t$, and a cheater can choose to pass on exactly that set. ∎

**Proposition (ratio to the lower bound).** Fix $`0<p<1`$ and $v>1$, and let $s\to\infty$ with $n=\Theta(s^v)$ and $\sigma=O(s)$. For suitable $u$ and $z$, the ratio of our key's length to the lower bound tends to 1 if $v\le2$, and to $`3(v-1)/(2v-1)<3/2`$ if $v>2$.

*Proof.* The lower bound is asymptotic to $s/((v-1)\log_2s)$ seeds, and our key needs $t\log_2u\ge s+\log_2L_0$. For $v\le2$ take $z=\Theta(s\log s)$, so that $\log u\sim(v-1)\log s$. For $v>2$ take $z=\Theta(\sqrt{su}\log s)$, so that $\log u\sim\frac{2v-1}3\log s$. In both cases the Corollary gives $\log_2L_0=o(s)$. ∎

Independent seeds also come near the lower bound when $p$ is near $t/n$. Asymptotically, our key does so at constant $p$.

## 5. Concrete values

We [compute](../../code/short-proofs/linear-code-list-recovery), in floating point, that these key lengths $t$ suffice for $s=116$, that is, for $L_0=u^t/2^{116}$. In every row a random code fails with probability below $2^{-150}$.

| $u$ | $z$ | $p$ | Our key, $t$ | Lower bound | Independent seeds at this $p$ | Test $(K,\beta,D_0)$ |
|-|-|-|-|-|-|-|
| 32 | 1,024 | 0.55 | 27 | 9 | 135 | (24, 1.0, 8) |
| 32 | 1,024 | 0.642 | 31 | 9 | 182 | (49, 1.4, 7) |
| 32 | 1,024 | 0.642 | 29 | 9 | 182 | (26, 1.0, 2) and (66, 1.5, 16) |
| 32 | 2,048 | 0.75 | 29 | 9 | 280 | (51, 0.9, 8) |
| 64 | 2,048 | 0.55 | 23 | 8 | 135 | (44, 0.7, 17) |

Each test has $w(D)$ proportional to $e^{-\beta\max(D,D_0)}$ and the least $B$ that meets (B). For Theorem 1, the line in (I) supports the lower convex envelope of $J(l,0)$ at $pu$. In the first row, $B=3196$, $I=2.344$ and $k=0.3244$, so $`e^{-\tau}<2^{-3207}`$ against a binomial coefficient below $2^{3031}$. The third row saves two seeds by Theorem 2, with $\pi=(0.67,0.33)$, where neither test suffices alone.

The keys are about three times as long as the lower bound, and at these $u$ a sharper analysis could save only a few seeds. Any $\lfloor pu\rfloor$ challenges survive some lists of that size, so $t\ge25$ at $u=32$ and $t\ge21$ at $u=64$. A larger field cannot close the gap either. Random lists of that size let a fraction $(\lfloor pu\rfloor/u)^z$ survive on average, so with at most 32,768 positions and $p=0.55$ our key needs $`u<256`$, and then at least 16 seeds.

The error is for one challenge, so [profile P1](../../conventions.md#profiles-p1-and-p2) needs 12 bits of grinding on top of $s=116$. Without grinding, at the first row's $u$, $z$ and $p$, 30 seeds suffice for $s=128$, against 149 independent ones, with the test (28, 1.1, 8). For $s=256$, 62 suffice against 297, with (50, 1.9, 5), or 55 at $z=2{,}048$, with (24, 1.0, 8). Each code again fails with probability below $2^{-150}$.

## 6. Use in a proof system

In batching with seed-opened columns, a sketch among the [smaller ideas](../../smaller-ideas.md), a wallet uploads the columns of its proof under pads, and a key opens those that the challenge names. Our key could reduce either the on-chain bytes per payment or the upload.

The short key has its own cost in upload. For $s=116$ and $p=0.55$, our example needs 32,768 positions, and the proof must tolerate revealing 1,024 of them, where independent seeds reveal 135. Tags of 32 bytes on all 32,768 positions take 1.05 MB before any symbol is sent. Independent seeds could spend that upload on a lower $p$ instead: it takes only 35 of them at $p=0.1$, and 27 at $p=0.05$. So at equal upload we expect a gap far smaller than 135 seeds against 27, which closes as the upload grows. The verifier also does more: it derives 1,024 seeds, each a combination of the 27, and hashes and checks as many columns.

A proof for the whole system would need an extractor that reads the lists and their symbols from the upload, and a simulator whose messages and $z$ opened symbols have the real distribution. We leave both open, as we do whether this batching gains anything over [the flat design](../systems/flat-design.md), in which validators derive every challenge from digests on chain.

## 7. Open problems

- Can the ratio to the lower bound tend to 1 when $v>2$?
- Is there an explicit choice of the $g_a$, or a way to check a random one? We draw them from a random oracle on the label $(u,t,z)$. If one draw fails with probability $2^{-\sigma}$, someone who may try $Q$ labels gets a bad code with probability up to $Q2^{-\sigma}$.
- Can the factor $`w_{\max}`$ be removed from $L_0$? An affinely independent tuple has $W(T)\le1$ with no cap on the weight.

## 8. Related work

The seeds' correlation also appears in oblivious-transfer extension from linear codes, by [Orrù, Orsini and Scholl](https://eprint.iacr.org/2016/933) and by [Roy](https://eprint.iacr.org/2022/192). Section 6 of [Feneuil, Rivain, Vergnaud and Warmé-Janville](https://eprint.iacr.org/2026/1125) gives an extractor and a simulator for symbols padded from independent seeds. Opening an arbitrary subset with a short key is the subject of the projective pseudorandom generators of [Applebaum et al.](https://eprint.iacr.org/2023/955), which can hide under several keys, and of the hidden-bits generators of [Branco et al.](https://eprint.iacr.org/2026/2212)

[Holmgren, Lombardi and Rothblum](https://eprint.iacr.org/2021/286) and [Ghosal, Lou and Sahai](https://eprint.iacr.org/2022/370) draw challenges from list-recoverable codes, though not linear ones. [Rudra and Wootters](https://arxiv.org/abs/1704.02420) (SODA 2018) study list recovery of random linear codes whose length is large against the alphabet. [Doron, Mosheiff, Resch and Ribeiro](https://arxiv.org/abs/2505.05935) (2025) and [Brakensiek, Chen, Dhar and Zhang](https://arxiv.org/abs/2510.13775) (2025) study it for small lists. The flattening argument of Step 4 goes back to [Wong and Yue](https://doi.org/10.1016/0012-365x%2873%2990070-8) (1973).

The baseline that Doron et al. recall is the argument of Zyablov and Pinsker (1981), adapted to list recovery by Guruswami (2003): take a union bound over the lists, and find $k$ linearly independent points among any $u^k$. For $z\ge2s'/\log_2(1/p)$ and constant $p$ it gives $\log_2L_0=O(u\log u)$. With $z=\Theta(s\log^2s)$ that is enough for the ratio of Section 4 when $v\le2$. In the 27-seed example it would need 44 independent challenges in a space of dimension 27, and gives nothing.
