# The deep pin: shorter proofs from one long out-of-domain value

[Tachyon](../../01-tachyon.md), the proposed next protocol of Zcash, compresses its proofs with a discrete-logarithm argument, to [6.2 kB for a wallet's proof and 17.7 kB for the proof of a merged block](../../code/shared/tachyon-sizes). How short can a proof made from hashes be, if its prover is willing to work hard?

A [hash-based proof](../../06-short-proofs.md) commits to a codeword and opens a few of its positions. With a very long codeword, six openings can be enough, provided that the verifier only needs to know that the committed word matches a codeword in a tiny share of its positions. The trouble is that one word can match exponentially many codewords that well. We make the prover single out one of them, by sending its value at a random point of an enormous extension field. We call that value the *pin*, and the argument built on it the *deep pin*. The pin is long, about a kilobyte in our running example, but it is the only element of the large field that the prover sends, because we can check it in the small field of the codeword. Theorem 1 proves that check sound, with no conjecture about Reed–Solomon codes.

The result is an argument of knowledge for R1CS over $`\mathbb{F}_2`$, and we compare it with two others. The *polynomial test* is our [Ligero with polynomial challenges](ligero-polynomial-challenges.md), from which this page starts. *Multi-round folding* is that page's size model for a proof that folds its codeword repeatedly, like the WHIR of [Arnon, Chiesa, Fenzi and Yogev](https://eprint.iacr.org/2024/1586). The deep pin also uses the *block fold* of [Eagen and Gabizon](https://eprint.iacr.org/2025/385), which shortens the last claim of the proof, so we estimate what that idea would do alone.

The table gives [expected sizes](../../code/short-proofs/deep-pin/sizes.py) in kB for a witness of $W$ bits. All are in our [profile P1](../../conventions.md#security-bounds), the security target that we usually use, with 256-bit digests and an error of $2^{-128}$ per round, and allow the prover a *budget* of $2^{32}$ hash calls in the cost model given below.

| $W$ | $2^{17}$ | $2^{20}$ | $2^{22}$ | $2^{25}$ | $2^{26}$ |
| --- | --- | --- | --- | --- | --- |
| The deep pin | 6.7 | 11.3 | 17.9 | 43.6 | 60.3 |
| The polynomial test | 7.2 | 12.6 | 20.9 | 51.7 | 71.7 |
| The polynomial test with the block fold (estimate) | 6.9 | 11.9 | 19.2 | 46.1 | 62.2 |
| Multi-round folding ([estimate](../../code/short-proofs/deep-pin/folding_baseline.py)) | 12.6 | 20.5 | 28.9 | 44.1 | 48.9 |

Throughout the table, the deep pin is 6.6 to 16% shorter than the polynomial test. Relative to the third line, the pin by itself is estimated to shorten proofs by 2.5 to 6.7%. At the two smallest sizes the deep pin's proof is just over half the length of folding's, and folding closes the gap at about $2^{25}$ bits. Running on one core, [our prover](#a-prototype) produces proofs of these sizes in 15 to 21 s.

That crossover decides where the idea is useful. One would like to shrink a long proof with a *wrap*, a second proof that shows that the first is valid. But a direct wrap of a realistic P1 proof needs [an estimated](#what-a-wrap-can-gain) $2^{25}$ to $2^{26.5}$ witness bits. So the deep pin suits relations that commit to fewer bits than that. [The tower of hidden Keccak layers](../recursion/keccak-layer-tower.md) builds such relations, and its Section K composes them with this argument.

We prove knowledge soundness against classical attackers in the random-oracle model (Theorem 3). Theorem 4 covers quantum attackers, given a bound that we compose from theorems of [Chiesa, Di, Hu and Zheng](https://eprint.iacr.org/2025/2166), and in P1 its guarantee runs out at about $2^{60}$ queries. The argument is not zero-knowledge. Nor does it recurse, because its verifier does work linear in $W$ and would need a larger circuit than the one it checks.

## The idea

Our running example is the parameter set for $W=2^{20}$. As in Ligero, by [Ames, Hazay, Ishai and Venkitasubramaniam](https://eprint.iacr.org/2022/1608), the prover arranges its witness as *rows*. Here these are $r=200$ polynomials $f=(f_1,\ldots,f_r)$, each with $k=210$ coefficients in a small field $F$ of $2^{25}$ elements. We call an element of $F$ a *symbol*. The prover evaluates the rows at all $n=2^{25}$ points of $F$ and commits to the resulting *word* with a Merkle tree, whose leaves are the *columns* $v_x=f(x)$. The word takes 21 GB, which the prover streams through the hash.

**Few queries mean a long list.** Opening a column costs about 1.3 kB with its Merkle path, so we want each query to count. Suppose the verifier only needs to know that its checks hold at $a$ of the $n$ positions. A word with fewer good positions then passes a query with probability below $a/n$. The Johnson bound, which guarantees that few codewords lie near a word, asks for $a\approx\sqrt{nk}$. That is about 84,000, and makes a query worth 8.6 bits. We take $a=336$, only $1.6k$, and a query is worth 16.6 bits.

Six queries then give almost 100 bits. The other 29 come from *grinding*: the prover must search for a nonce that gives the challenge hash a rare form, so that every attempt at cheating costs a whole search.

The price of so small an $a$ is that the word no longer says which rows it holds. Any $k$ matching positions determine the rows, so at most $\binom{n}{k}/\binom{a}{k}\approx 2^{3612}$ choices of rows match one word at $a$ positions. Some words really do match more than $2^{2900}$ (Proposition 1). The rounds that check the R1CS use 125-bit challenges, far too short for a union bound over such a list.

**One value picks from the list.** The usual cure for a list is an out-of-domain sample, as in DEEP-FRI by [Ben-Sasson, Goldberg, Kopparty and Saraf](https://eprint.iacr.org/2019/336) and STIR by [Arnon, Chiesa, Fenzi and Yogev](https://eprint.iacr.org/2024/390). The verifier draws a point $\xi$ and coefficients $\varphi_1,\ldots,\varphi_r$ from an extension of $F$, and the prover answers with

```math
y_0=\langle\varphi,f(\xi)\rangle=\sum_i\varphi_if_i(\xi).
```

If the extension is much larger than the square of the list's size, then very probably no two members of the list give the same answer, and $y_0$ singles out at most one. Nothing in this argument needs a short list. It only needs a large enough field, and we take the one of degree $t=302$ over $F$, whose elements have 7,550 bits.

**The pin is checked in the small field.** If $y_0$ is honest, the quotient $(\langle\varphi,f\rangle-y_0)/(X-\xi)$ is a polynomial of degree below $k-1$, and the verifier can compute its value at $x$ from the column $v_x$. The prover could send this polynomial to be checked at the queried positions, but its coefficients lie in the large field, and it would take 197 kB.

So the verifier draws a random $F$-linear map $\gamma$ from the large field to $F$, and the prover applies it to each coefficient. The result is a *projected row*, no longer than a committed one. The verifier can still check it against a column, because $x$ lies in $F$ and so $\gamma$ commutes with evaluation at $x$. We use two such maps, and call the two projected rows the *response*.

The response does a second job at no extra length. The middle of the protocol reduces the R1CS to a claim $y'=\langle\psi,f(\theta)\rangle$, which has the same shape as the pin. We set its quotient beside the first one, and let each map project the pair. In the polynomial test, the last claim needs a polynomial of its own, whose degree of about $2k$ also forces a larger $a$.

In the example the pin takes 0.9 kB, the block fold 0.3 kB and the response 1.3 kB. The six columns and their paths take 7.9 kB and everything else 0.9 kB, for a total of 11.3 kB.

**Why two small maps are enough.** By interpolation, a cheating prover can make its response pass at any $k-1$ positions. Each further position imposes a linear condition on the maps. If the condition is independent of the earlier ones, both maps meet it with probability $2^{-50}$, while the prover has only $2^{25}$ positions to choose from. It loses ground with each such position, and a count shows that 122 of them outweigh all its choices.

A set of 336 passing positions imposes 127 conditions, so some of those must be dependent. A dependency is just what the extractor needs. It yields polynomials $p$ and $g=(g_1,\ldots,g_r)$ that have $p(x)v_x=g(x)$ on the set and also reproduce the prover's two answers: $\langle\varphi,g(\xi)\rangle=y_0p(\xi)$, and likewise for $y'$. The work of the proof is to show that, very probably, $g/p$ in lowest terms is the member of the list that the pin chose, and still satisfies the claim.

**The extracted rows are fractions.** The denominator $p$ cannot be wished away. A prover who commits to $g(x)/(x-x_0)$ passes whenever both maps happen to cancel the pole at $x_0$, which has probability at least $2^{-50}$. Two poles get through with probability at least $2^{-100}$, which is still too much to ignore. Only a third pole, at about $2^{-150}$, is too rare to matter. So the list has to include fractions, and the one that the pin singles out may have a denominator of degree up to 2.

So small a denominator does no harm. We read the witness from the rows modulo a fixed polynomial, whose irreducible factors have degree at least 5 in the example. A denominator of lower degree is invertible modulo that polynomial, so such a fraction defines a witness just as a polynomial does.

## Definitions

We write $`F[X]_{<j}`$ for the polynomials of degree below $j$ over a field $F$, with $\deg 0=-\infty$, and $\langle c,v\rangle=\sum_ic_iv_i$ for vectors and arrays alike. For a field $K$, a point $\tau\in K^{\nu}$ and $`b\in\{0,1\}^{\nu}`$, put $\mathrm{eq}(\tau,b)=\prod_i\big(b_i\tau_i+(1-b_i)(1-\tau_i)\big)$. The multilinear extension of a vector $\mathsf{u}$ is $`\hat{\mathsf{u}}(\tau)=\sum_b\mathrm{eq}(\tau,b)\mathsf{u}_b`$.

Besides P1 we use profile P2, which asks for round errors of $2^{-256}$ with 384-bit digests. In both, our round errors reach the target only after grinding.

**The relation** is binary R1CS with $2^{\nu}$ constraints, $\nu\ge 1$. Its *index* is three matrices $`A_1,A_2,A_3\in\mathbb{F}_2^{2^{\nu}\times W}`$, fixed independently of the random oracle. A statement $\mathsf{st}$ determines offsets $`o_1,o_2,o_3\in\mathbb{F}_2^{2^{\nu}}`$. For $`w\in\mathbb{F}_2^W`$ and $g=1,2,3$, put $`\mathsf{u}_g=A_gw+o_g`$. The vector $w$ is a witness if $`\mathsf{u}_{1,b}\mathsf{u}_{2,b}=\mathsf{u}_{3,b}`$ for every $b$. Shorter witnesses are padded with variables that no constraint reads.

For the interactive protocol, we ask that an accepted transcript yield a witness unless the prover was lucky with some one challenge.

**Definition 1 (round-by-round knowledge, late extractor).** A public-coin oracle proof has rounds $i=1,\ldots,R$, each a prover message $m_i$ followed by a uniform challenge $\chi_i$. It has errors $\varepsilon_1,\ldots,\varepsilon_R$ with extractor $\mathcal{E}(\mathsf{st},m_1,\chi_1,\ldots,m_R)$ if every prefix $(\mathsf{st},m_1,\chi_1,\ldots,m_i)$ defines a set $`\mathcal{B}_i`$ of challenges such that

- (a) $`\Pr[\chi_i\in\mathcal{B}_i]\le\varepsilon_i`$, and
- (b) on every accepted transcript with $`\chi_i\notin\mathcal{B}_i`$ for all $i$, the output of $\mathcal{E}$ is a witness for $\mathsf{st}$.

The sets $`\mathcal{B}_i`$ need not be efficiently decidable. The extractor is *late* in that it needs the last message, which makes this notion weaker than that of [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834).

For the non-interactive argument, the extractor watches the queries to the random oracle and never rewinds.

**Definition 2 (adaptive straight-line knowledge).** Sample a tuple $\mathsf{O}$ of independent random functions with finite ranges. The adversary, with oracle $\mathsf{O}$, outputs $(\mathsf{st},\mathsf{pf})$, and then the verifier $V^{\mathsf{O}}(\mathsf{st},\mathsf{pf})$ runs. The extractor receives $(\mathsf{st},\mathsf{pf})$ and the query–answer pairs of both. The knowledge error is the probability that $V$ accepts and the extractor's output is not a witness for $\mathsf{st}$.

Quantum queries cannot simply be listed, but the compressed oracles of [Zhandry](https://eprint.iacr.org/2018/276) record them in superposition. For them we use the experiment of [Chiesa, Di, Hu and Zheng](https://eprint.iacr.org/2025/2166) (their Definition 10.3 and Theorem 11.3). There $\mathsf{O}$ is emulated by compressed oracles, and repeated classical queries get the same answer. A quantum query may hold the name of its oracle in superposition, and counts once. The extractor receives $(\mathsf{st},\mathsf{pf})$, the verifier's pairs, and two oracles: the emulation of $\mathsf{O}$, and one that runs the Merkle-tree extractor coherently on the recorded queries.

## The pin theorem

The theorem of this section says that, except for rare challenges, the pin fixes one fraction before the claim is chosen. If a response later passes at $a$ positions, then that fraction satisfies the claim, and linear algebra on those positions recovers it.

### The test

Let $F$ be any finite field, and put $Q=|F|$. The test has these integer parameters:

- the number of rows $r\ge 1$ and their dimension $k\ge 2$, with $d=k-1$;
- the number $\eta\ge 1$ of projections;
- the degree $t\ge 2$ of the pin's field, and a degree $D'\ge 2$ for the claim;
- the number $t_0$ of independent conditions that we will count as too many, with $1\le t_0\le t$;
- the length $n$ and the agreement $a$, with $d+t_0\le a\le n$.

Two reals $\mu,\alpha>0$ serve as thresholds in the analysis.

The word is any fixed set $\mathcal{P}$ of $n$ points $(x,v)\in F\times F^r$. We allow two points to share $x$, as they do when a commitment can be opened in several ways at one position. A subset $S$ is *transversal* if its $x$ are distinct. We then write its points as $(x,v_x)$, and put $`Z_S=\prod_{x\in S}(X-x)`$.

**The pin.** Let $K_0$ be the extension of $F$ of degree $t$. The pin challenge is a uniform $\xi\in K_0$ and an independent $\varphi\in K_0^r$ such that $`\Pr[\langle\varphi,c\rangle=0]\le\varepsilon_{\varphi}`$ for every $c\ne 0$ in $K_0^r$. A uniform $\varphi$ has $`\varepsilon_{\varphi}=Q^{-t}`$. The powers $(1,\varphi_0,\ldots,\varphi_0^{r-1})$ of a second uniform element $\varphi_0$ have $`\varepsilon_{\varphi}=(r-1)Q^{-t}`$, by counting roots. The answer is $y_0\in K_0$.

**The claim.** A claim is an evaluation in a ring. It consists of a monic $M'\in F[X]$ whose irreducible factors, possibly repeated, all have degree at least $D'$, together with $\psi\in\mathcal{R}^r$ and $y'\in\mathcal{R}$, where $\mathcal{R}=F[X]/M'$. Let $\theta$ be the class of $X$. For $c\in F[X]$, the value $c(\theta)$ is a unit exactly when $\gcd(c,M')=1$. So $x-\theta$ is a unit for $x\in F$, and if $c$ is nonzero and $c(\theta)$ is not a unit, then $\deg c\ge D'$.

**The projection.** Let $\xi\notin F$, and regard $\mathcal{A}=K_0\times\mathcal{R}$ as a vector space over $F$. The two quotients at a point are

```math
\mathrm{qu}(x,v)=\Big(\frac{\langle\varphi,v\rangle-y_0}{x-\xi},\ \frac{\langle\psi,v\rangle-y'}{x-\theta}\Big)\in\mathcal{A}.
```

The projection challenge is a tuple $\gamma=(\gamma^{(1)},\ldots,\gamma^{(\eta)})$ of independent uniform $F$-linear maps $\mathcal{A}\to F$. A response $`z\in F[X]_{<d}^{\eta}`$ *agrees* at $(x,v)$ if $z^{(l)}(x)=\gamma^{(l)}(\mathrm{qu}(x,v))$ for all $l$. A linear map $\gamma_1:\mathcal{A}\to F$ acts on $\mathcal{A}[X]$ coefficientwise. This action is $F[X]$-linear and commutes with evaluation at $x\in F$.

### The list of candidates

The *norm* of a pair $(p,g)\in F[X]\times F[X]^r$ is $\max(\deg p,\max_i\deg g_i-d)$. It measures how far the degrees exceed those of honest rows $(1,f)$. A *fraction* is a pair $\pi=(p,g)$ with $p$ monic and $\gcd(p,g_1,\ldots,g_r)=1$, and its norm $`s_{\pi}`$ is at least 0. It *fits* $(x,v)$ if $p(x)v=g(x)$. Coprimality then gives $p(x)\ne 0$, so the points that it fits form a transversal set.

A fraction that fits fewer than $a$ points may still pass, if the response agrees at the missing ones by luck. Let $`u_{\pi}\ge 0`$ be least such that $\pi$ fits at least $`a-u_{\pi}`$ points of $\mathcal{P}$. A *candidate* is a fraction with $`s_{\pi}+u_{\pi}<t_0`$. Its *weight* is $`\mathrm{wt}(s_{\pi},u_{\pi})`$, where

```math
\mathrm{wt}(s,u)=Q^{-\eta(s+u)}\,\frac{n^u}{u!}\,\exp(n/Q^{\eta}).
```

The weight will bound the probability that the projection lets this candidate through. Each unit of norm and each missing point costs a factor $Q^{-\eta}$, and there are at most $n^u/u!$ ways to choose $u$ points.

A candidate is *heavy* if its weight exceeds $\mu$, and *light* otherwise. The pin has to separate the heavy candidates. Light ones may share a value, as long as their total weight stays small, and allowing that keeps the pin shorter. Let $s_0$ be the largest $s$ with $\mathrm{wt}(s,u)>\mu$ for some $`u<t_0-s`$, or 0 if there is none. In the running example $\mu=2^{-130}$ and $s_0=2$.

So far everything depends only on $\mathcal{P}$. Once the prover has answered, we say that a candidate *survives* $y_0$ if $`\langle\varphi,g(\xi)\rangle=y_0\,p(\xi)`$. Its *defect* is $`\Delta_{\pi}=\langle\psi,g(\theta)\rangle-y'p(\theta)\in\mathcal{R}`$, which is zero when it satisfies the claim.

### From a dependency to a fraction

We now make precise the conditions that a set of positions imposes on $\gamma$. For a transversal set $S$, the parity checks on polynomials of degree below $d$ form the space

```math
\mathcal{L}(S)=\Big\{\lambda\in F^S:\sum_x\lambda_xx^j=0\text{ for }0\le j<d\Big\},
```

which has dimension $|S|-d$ when $|S|\ge d$. Applying them to the quotients gives the space of syndromes $`I(S)=\{\sum\lambda_x\mathrm{qu}(x,v_x):\lambda\in\mathcal{L}(S)\}\subseteq\mathcal{A}`$. The *rank* of $S$ is $\mathrm{rk}(S)=\dim I(S)$. For an honest prover every set has rank 0. Each parity check $\lambda$ also gives a pair of polynomials,

```math
p_{\lambda}=\sum_x\lambda_x\frac{Z_S}{X-x},\qquad g_{\lambda}=\sum_x\lambda_xv_x\frac{Z_S}{X-x}.
```

The first lemma says that the rank counts the independent conditions, and that a check with syndrome zero gives a pair that satisfies both the pin and the claim. A linear map *kills* a space if it vanishes on it.

**Lemma 1 (duality).** Let $S$ be transversal with $|S|=d+m$ and $m\ge 1$.

- (a) For a linear map $\gamma_1:\mathcal{A}\to F$, some $`z_1\in F[X]_{<d}`$ equals $\gamma_1\circ\mathrm{qu}$ on $S$ if and only if $\gamma_1$ kills $I(S)$. So a response that agrees on $S$ exists with probability $`Q^{-\eta\,\mathrm{rk}(S)}`$.
- (b) For $\lambda\in\mathcal{L}(S)$, the pair $`(p_{\lambda},g_{\lambda})`$ has norm below $m$. On $S$ we have $`g_{\lambda}(x)=p_{\lambda}(x)v_x`$, and $`p_{\lambda}(x)\ne 0`$ exactly when $\lambda_x\ne 0$.
- (c) The syndrome $\sum\lambda_x\mathrm{qu}(x,v_x)$ is zero if and only if $`\langle\varphi,g_{\lambda}(\xi)\rangle=y_0p_{\lambda}(\xi)`$ and $`\langle\psi,g_{\lambda}(\theta)\rangle=y'p_{\lambda}(\theta)`$.
- (d) For each $\rho\le\mathrm{rk}(S)$, every $S_0\subset S$ of size $d$ extends to a set $S_0\subseteq S'\subseteq S$ with $|S'|=d+\rho$ and $\mathrm{rk}(S')=\rho$.

*Proof.* (a) The space $\mathcal{L}(S)$ is the orthogonal complement of the evaluations of $`F[X]_{<d}`$ on $S$.

(b) As a series in $1/X$, the sum $\sum\lambda_x/(X-x)=\sum_j(\sum_x\lambda_xx^j)X^{-j-1}$ starts at $j\ge d$. Multiplying by $Z_S$ gives $`\deg p_{\lambda}\le m-1`$, and clearly $`\deg g_{\lambda}\le d+m-1`$. At $x\in S$ only one term of each sum is left, with the nonzero factor $`\prod_{y\ne x}(x-y)`$.

(c) The first coordinate of the syndrome is $`-(\langle\varphi,g_{\lambda}(\xi)\rangle-y_0p_{\lambda}(\xi))/Z_S(\xi)`$, and the second is the same with $\psi,y',\theta$. Both $Z_S(\xi)$ and $Z_S(\theta)$ are units.

(d) For $x\in S\setminus S_0$ the space $`\mathcal{L}(S_0\cup\{x\})`$ is a line, and its generator is nonzero at $x$ because $\mathcal{L}(S_0)=0$. These $m$ generators are independent, so they are a basis of $\mathcal{L}(S)$, and their syndromes span $I(S)$. Add to $S_0$ any $\rho$ points whose syndromes are independent. ∎

Here is how the extractor uses this. Let $\xi$ have degree $t$ over $F$, with minimal polynomial $`M_{\xi}`$, and let $E$ be transversal with $|E|=a$ and $`\rho=\mathrm{rk}(E)<t_0`$. A *base* of $E$ is a subset $S$ with $|S|=d+\rho$ and $\mathrm{rk}(S)=\rho$. Bases exist by Lemma 1(d). For a base, $I(S)=I(E)$, the syndrome map $\mathcal{L}(S)\to I(S)$ is bijective, and $E\setminus S$ is not empty.

Adding a point $x\in E\setminus S$ adds a parity check without raising the rank. So the map $`\mathcal{L}(S\cup\{x\})\to I(E)`$ has a kernel of dimension 1. The kernel meets $\mathcal{L}(S)$ only in 0, so it has a unique vector with $\lambda_x=1$, whose pair we call $(p_x,g_x)$. This pair has norm at most $`\rho<t`$ and $p_x(x)\ne 0$, so $p_x(\xi)\ne 0$. Put $`\mathsf{s}_x=g_x(\xi)/p_x(\xi)\in K_0^r`$. By Lemma 1(c), $`\langle\varphi,\mathsf{s}_x\rangle=y_0`$.

The base is *split* if two of the $`\mathsf{s}_x`$ differ, and *whole* otherwise. In a split base $\varphi$ sends two different vectors to the same value, an accident that we can charge to the pin challenge. A whole base will give a single fraction.

At low rank there are too many sets $E$ for a union bound, so we want to describe the maps that pass $E$ by that fraction instead. To do so we write its two quotients over a common denominator $`pM_{\xi}M'\in F[X]`$. Factor $`M_{\xi}=(X-\xi)M_{\xi}^{-}`$ in $K_0[X]$ and $M'=(X-\theta)M^{\prime-}$ in $\mathcal{R}[X]$. For a fraction $\pi$ the numerator is then

```math
\mathcal{N}_{\pi}=\big((\langle\varphi,g\rangle-y_0p)M_{\xi}^{-}M',\ (\langle\psi,g\rangle-y'p)M^{\prime-}M_{\xi}\big)\in\mathcal{A}[X].
```

For $U\subseteq\mathcal{P}$, let $\mathcal{J}(\pi,U)$ be the space of linear maps $\gamma_1:\mathcal{A}\to F$ such that $`\gamma_1(\mathcal{N}_{\pi})=z_1pM_{\xi}M'`$ for some $`z_1\in F[X]_{<d}`$ with $z_1(x)=\gamma_1(\mathrm{qu}(x,v))$ for all $(x,v)\in U$. These are the maps that project the quotients of $\pi$ to a polynomial of the right degree, which also agrees on $U$. The space does not depend on $E$.

**Lemma 2 (rank lemma).** Let $S$ be a whole base of $E$. Then all the $(p_x,g_x)$ are polynomial multiples of one fraction $\pi$. Let $U\subseteq E$ be the set of points that $\pi$ does not fit, and put $u=|U|$ and $`s=s_{\pi}`$. Then

- (a) $\pi$ is a candidate that survives $y_0$, and $`u\ge u_{\pi}`$;
- (b) $\rho\ge s+u$, and $\rho\ge s+u+D'$ if $`\Delta_{\pi}\ne 0`$;
- (c) $\mathcal{J}(\pi,U)$ is the annihilator of $I(E)$, so it has codimension $\rho$.

Part (b) is the reason that one response can do both jobs. A false claim puts $D'$ conditions on the projection, beyond those for the norm and the missed points.

*Proof.* For $x,x'\in E\setminus S$, each entry of $`g_xp_{x'}-g_{x'}p_x`$ has degree at most $d+2\rho$. It vanishes on $S$ by Lemma 1(b), and at $\xi$ because the base is whole. So it is divisible by $`Z_SM_{\xi}`$, of degree $d+\rho+t>d+2\rho$, and must be zero. Let $\pi=(p,g)$ be the fraction with $g/p=g_x/p_x$. From $`p_xg_i=g_{x,i}\,p`$ and coprimality, $p$ divides $p_x$. So $(p_x,g_x)=c_x(p,g)$ for a polynomial $c_x\ne 0$ with $\deg c_x+s\le\rho$.

The factor $c_x$ acts as an error locator. At each $`y\in S\cup\{x\}`$ we have $c_x(y)(p(y)v_y-g(y))=0$. Since $c_x(x)\ne 0$, the fraction fits $x$. Hence $U\subseteq S$, and $Z_U$ divides every $c_x$. Fix one $x$ and put $c=c_x/Z_U$, so that $`s+u+\deg c\le\rho<t_0`$. Since $\pi$ fits $a-u$ points, $`u_{\pi}\le u`$ and $\pi$ is a candidate.

Because $Z_U(\xi)$ and $Z_U(\theta)$ are units, Lemma 1(c) gives $c(\xi)(\langle\varphi,g(\xi)\rangle-y_0p(\xi))=0$ and $`c(\theta)\Delta_{\pi}=0`$. As $`\deg c<t`$, we have $c(\xi)\ne 0$, and $\pi$ survives. If $`\Delta_{\pi}\ne 0`$, then $c(\theta)$ is not a unit, and $\deg c\ge D'$. This proves (a) and (b).

For (c), let $E'=E\setminus U$. At $x\in E'$ we have $`\mathcal{N}_{\pi}(x)=(pM_{\xi}M')(x)\,\mathrm{qu}(x,v_x)`$, with a nonzero scalar. So if $\gamma_1\in\mathcal{J}(\pi,U)$, its $z_1$ equals $\gamma_1\circ\mathrm{qu}$ on $E'$ as well as on $U$, and $\gamma_1$ kills $I(E)$ by Lemma 1(a).

Conversely, let $`z_1\in F[X]_{<d}`$ equal $\gamma_1\circ\mathrm{qu}$ on $E$. Division by a monic linear polynomial works over any commutative ring, so we can write $c(\langle\varphi,g\rangle-y_0p)=(X-\xi)G_0$ and $c(\langle\psi,g\rangle-y'p)=(X-\theta)G_1$. Put $G=(G_0,G_1)\in\mathcal{A}[X]$. Its degree is below $`\deg c+s+d\le d+\rho-u<|E'|`$, and $G(x)=c(x)p(x)\mathrm{qu}(x,v_x)$ on $E'$. So $\gamma_1(G)-cpz_1$ has degree below $|E'|$ and vanishes on $E'$, which makes it zero. Also $`c\mathcal{N}_{\pi}=GM_{\xi}M'`$. Applying $\gamma_1$ and canceling $c$ in $F[X]$ gives $`\gamma_1(\mathcal{N}_{\pi})=z_1pM_{\xi}M'`$. ∎

### Counting, and the theorem

It remains to bound the list, and the probability that the pin confuses two of its members. Say that distinct candidates $\pi=(p,g)$ and $\pi'=(p',g')$ *collide* if $\langle\varphi,b(\xi)\rangle=0$ for $b=gp'-g'p$.

**Lemma 3 (counts).** (a) For $`s+u<t_0`$, the number of candidates with $`(s_{\pi},u_{\pi})=(s,u)`$ is at most $\Lambda(s,u)=\min(\Lambda_1,\Lambda_2)$, where

```math
\Lambda_1=\frac{Q^{s+1}}{Q-1}\binom{n}{k+s}\Big/\binom{a-u}{k+s},\qquad\Lambda_2=\binom{n}{k+2s}\Big/\binom{a-u}{k+2s},
```

and $\Lambda_2=\infty$ if $`a-u<k+2s`$.

(b) Two distinct candidates collide if they survive the same $y_0$, and they collide with probability at most $`\varepsilon_c=(k+2t_0-3)Q^{-t}+\varepsilon_{\varphi}`$.

*Proof.* (a) Each such candidate fits at least $a-u\ge d+t_0-u\ge k+s$ points. There are fewer than $Q^{s+1}/(Q-1)$ monic $p$ of degree at most $s$. Given $p$, any $k+s$ fitted points determine $g$, whose degree is below $k+s$. So different $g$ own disjoint families of at least $\binom{a-u}{k+s}$ subsets of $\mathcal{P}$ of size $k+s$, which gives $\Lambda_1$. For $\Lambda_2$, two fractions of norm $s$ that fit the same $k+2s$ points are equal, because $gp'-g'p$ has degree below $k+2s$.

(b) If both survive $y_0$, then $\langle\varphi,g(\xi)\rangle p'(\xi)=y_0p(\xi)p'(\xi)=\langle\varphi,g'(\xi)\rangle p(\xi)$, which is a collision. Some entry of $b$ is nonzero, of degree at most $d+2(t_0-1)$. In a collision, either $\xi$ is a root of that entry, or $b(\xi)\ne 0$ and $\varphi$ is orthogonal to it. ∎

**Theorem 1 (pin and projection).** Put

```math
\varepsilon_{\mathrm{pin}}=2Q^{-t/2}+\varepsilon_c\Big(\sum_{s+u<t_0}\Lambda(s,u)\min\big(1,\mathrm{wt}(s,u)/\mu\big)\Big)^2+\frac{\varepsilon_{\varphi}}{\alpha}\binom{n}{2}\sum_{\rho<t_0}\binom{n}{d+\rho}Q^{(2-\eta)\rho},
```

```math
\varepsilon_{\mathrm{proj}}=\binom{n}{d}\binom{n}{t_0}\binom{a}{d}^{-1}Q^{-\eta t_0}+\alpha+1.62\,\mu+Q^{-\eta D'}\exp(n/Q^{\eta}).
```

There is a set $`\mathcal{B}_{\mathrm{pin}}`$ of pin challenges, depending only on $\mathcal{P}$, of probability at most $`\varepsilon_{\mathrm{pin}}`$. Outside it, $\xi$ has degree $t$ and two statements hold.

- (a) For every $y_0$, at most one heavy candidate $`\pi^{*}`$ survives. Its norm is at most $s_0$.
- (b) For every $y_0$ and every claim, there is a set $`\mathcal{B}_{\mathrm{proj}}`$ of projections $\gamma$, of probability at most $`\varepsilon_{\mathrm{proj}}`$, outside which the following holds. If some response agrees on a transversal set $E$ of $a$ points, then $`\pi^{*}`$ exists, $`\Delta_{\pi^{*}}=0`$ and $`\mathrm{rk}(E)<t_0`$. Moreover $(p_x,g_x)$ is a multiple of $`\pi^{*}`$ for every base $S$ of $E$ and every $x\in E\setminus S$.

The middle term of $`\varepsilon_{\mathrm{pin}}`$ is the birthday bound for the list, with light candidates discounted. The four terms of $`\varepsilon_{\mathrm{proj}}`$ pay for the four ways to cheat: on a set of high rank, on a split base, with a light candidate, and with the pinned candidate and a false claim.

*Proof.* We first collect the sets that could become split bases, whatever the prover answers. Let $\xi$ have degree $t$, and let $`\rho<t_0`$. A set $S\subseteq\mathcal{P}$ of size $d+\rho$ belongs to the family $`\mathcal{S}_{\rho}`$ if there are two further points, with abscissas $x,x'$ and all $d+\rho+2$ points transversal, and vectors $`\lambda\in\mathcal{L}(S\cup\{x\})`$ and $`\lambda'\in\mathcal{L}(S\cup\{x'\})`$ with $`\lambda_x=\lambda'_{x'}=1`$, such that $`c=(g_{\lambda}/p_{\lambda}-g_{\lambda'}/p_{\lambda'})(\xi)`$ is nonzero and $\langle\varphi,c\rangle=0$. For other $\xi$, let $`\mathcal{S}_{\rho}`$ be empty. The family depends only on $(\xi,\varphi)$ and contains every split base of rank $\rho$. Each of $\lambda,\lambda'$ ranges over an affine space of dimension $\rho$, so the mean of $`|\mathcal{S}_{\rho}|`$ is at most $`\binom{n}{d+\rho}\binom{n}{2}Q^{2\rho}\varepsilon_{\varphi}`$.

*Bad pin challenges.* Let $n_1$ be the number of heavy candidates and $n_2$ the total weight of the light ones. Let $\Upsilon$ be the sum, over ordered pairs of distinct light candidates that collide, of the product of their weights. The set $`\mathcal{B}_{\mathrm{pin}}`$ is the union of four events.

- The point $\xi$ lies in a proper subfield that contains $F$. These subfields hold at most $`\sum_{j\le t/2}Q^j\le 2Q^{t/2}`$ elements.
- Two heavy candidates collide. This has probability at most $\varepsilon_cn_1^2$.
- $\Upsilon>\mu^2$. By Markov's inequality this has probability at most $\varepsilon_c(n_2/\mu)^2$.
- $`\sum_{\rho}|\mathcal{S}_{\rho}|Q^{-\eta\rho}>\alpha`$. Markov's inequality gives the last term of $`\varepsilon_{\mathrm{pin}}`$.

The second and third add to at most $\varepsilon_c(n_1+n_2/\mu)^2$, and Lemma 3(a) bounds the bracket. Statement (a) follows from Lemma 3(b).

*Bad projections.* Fix a pin challenge outside $`\mathcal{B}_{\mathrm{pin}}`$, an answer $y_0$ and a claim. Say that $\gamma$ kills a space, or lies in $\mathcal{J}$, if every $\gamma^{(l)}$ does. The set $`\mathcal{B}_{\mathrm{proj}}`$ is also the union of four events.

1. $\gamma$ kills $I(E)$ for a transversal $E$ of size $a$ and rank at least $t_0$. Count the pairs $S_0\subset S'$ of transversal sets, of sizes $d$ and $d+t_0$, for which $\mathrm{rk}(S')=t_0$ and $\gamma$ kills $I(S')$. The mean of this count is at most $\binom{n}{d}\binom{n}{t_0}Q^{-\eta t_0}$. In the event, each of the $\binom{a}{d}$ subsets $S_0\subset E$ gives a pair, by Lemma 1(d) and $I(S')\subseteq I(E)$. Markov's inequality gives the first term.
2. $\gamma$ kills $I(S)$ for some $`\rho<t_0`$ and some $`S\in\mathcal{S}_{\rho}`$ of rank $\rho$. This has probability at most $\alpha$.
3. $\gamma$ lies in $\mathcal{J}(\pi,U)$ for a light survivor $\pi$ and a set $U$ with $`|U|\ge u_{\pi}`$ for which that space has codimension at least $`s_{\pi}+|U|`$. For one $\pi$ the probability is at most $`\sum_{u\ge u_{\pi}}(n^u/u!)Q^{-\eta(s_{\pi}+u)}`$, which is at most its weight because $`u!\ge u_{\pi}!\,(u-u_{\pi})!`$. Any two survivors collide, so the total weight $\Sigma$ of the light survivors has $\Sigma^2\le\mu\Sigma+\Upsilon\le\mu\Sigma+\mu^2$. Hence $`\Sigma\le\frac{1+\sqrt{5}}{2}\mu<1.62\,\mu`$.
4. $`\pi^{*}`$ exists, and $\gamma$ lies in $`\mathcal{J}(\pi^{*},U)`$ for a set $U$ for which that space has codimension at least $|U|+D'$. This has probability at most $`\sum_{u\ge 0}(n^u/u!)Q^{-\eta(u+D')}`$, the last term.

*Conclusion.* Let $`\gamma\notin\mathcal{B}_{\mathrm{proj}}`$, and let a response agree on $E$. Then $\gamma$ kills $I(E)$. Event 1 fails, so $`\rho=\mathrm{rk}(E)<t_0`$. Take any base $S$. Since $\gamma$ kills $I(S)=I(E)$ and event 2 fails, $S$ is whole. Lemma 2 gives a surviving candidate $\pi$ and a set $U$ such that $\gamma$ lies in $\mathcal{J}(\pi,U)$, which has codimension $`\rho\ge s_{\pi}+|U|`$. Event 3 fails, so $\pi$ is heavy and equals $`\pi^{*}`$. Event 4 fails, so $`\rho<|U|+D'`$, and $`\Delta_{\pi^{*}}=0`$ by Lemma 2(b). ∎

Theorem 1G of [the page on projected quotients](projected-quotient-testing.md) covers other distributions of the sample too, with smaller constants. Our sizes use the form above, and Lean checks a slightly looser version of it, which the last section describes.

### How long the pin has to be

With two projections, the sums can be replaced by a closed form.

**Corollary 1 (closed form).** Let $\eta=2$, let $\varphi$ be uniform, and let $2a\le n\le Q$, $\alpha=\mu$ and $\mu\ge 2Q^{-2D}$ for an integer $1\le D\le D'$. Then $`s_0<D`$, and

```math
\varepsilon_{\mathrm{pin}}\le Q^{-t}\Big(\frac{2a^5}{\mu^2}\binom{n}{k}^2\binom{a}{k}^{-2}+\frac{an^2}{\mu}\binom{n}{k+t_0-2}\Big)+2Q^{-t/2},
```

```math
\varepsilon_{\mathrm{proj}}\le\binom{n}{k-1}\binom{n}{t_0}\binom{a}{k-1}^{-1}Q^{-2t_0}+4\mu.
```

So outside $`\mathcal{B}_{\mathrm{pin}}`$, each $y_0$ singles out one fraction $g/p$ with $`\deg p<D`$ and $`\deg g<k+D-1`$: for every claim and every $`\gamma\notin\mathcal{B}_{\mathrm{proj}}`$, if a response agrees on a transversal set of $a$ points, then linear algebra on that set yields this fraction, and $\langle\psi,g(\theta)\rangle=y'p(\theta)$.

*Proof.* Here $Q\ge 4$ and $`\exp(n/Q^2)\le\exp(1/4)<1.3`$. So $`\mathrm{wt}(s,u)<2Q^{-2s}`$, which gives $`s_0<D`$, and the last term of $`\varepsilon_{\mathrm{proj}}`$ is below $\mu$.

In the sum over $(s,u)$, the product $\Lambda_1\mathrm{wt}$ is largest at $(0,0)$. To see this, let $m=k+s$ and $`s+u+1<t_0`$, so that $a-u-m\ge 1$. Raising $s$ by one multiplies the product by $Q^{-1}(n-m)/(a-u-m)\le 1$. Raising $u$ by one multiplies it by $\frac{a-u}{a-u-m}\cdot\frac{n}{Q^2(u+1)}\le an/Q^2\le 1$. So each of the $t_0(t_0+1)/2\le a^2/2$ terms is at most $\Lambda_1\mathrm{wt}/\mu$ at $(0,0)$, which is below $2\binom{n}{k}\binom{a}{k}^{-1}/\mu$. Also $\varepsilon_c=(k+2t_0-2)Q^{-t}\le 2aQ^{-t}$. In the last sum the binomials increase up to $`d+t_0-1<n/2`$, and there are $t_0\le a$ of them.

The fraction singled out is $`\pi^{*}`$, or $(1,0)$ if no heavy candidate survives. ∎

When the first term of this bound on $`\varepsilon_{\mathrm{pin}}`$ dominates, as it does in all our parameter sets, it is enough for the pin to have $2\log_2\big(\binom{n}{k}/\binom{a}{k}\big)$ bits plus about three times the security parameter. The ratio is the counting bound on the list of polynomials with agreement $a$, and the factor 2 is the birthday bound. In the other direction, a pin that separates a list needs at least as many values as the list has members, and some words have very long lists.

**Proposition 1 (the pin cannot be shorter than the list).** Let $n\le Q$, $`\mu<1`$ and $`\Lambda^{*}=\binom{n}{a}Q^{k-a}(1-1/Q)^{n-a}`$. Some transversal $\mathcal{P}$ has at least $`\Lambda^{*}`$ heavy candidates. If $`Q^t<\Lambda^{*}`$, statement (a) of Theorem 1 fails for it at every pin challenge.

*Proof.* This is Elias's averaging argument, which [Fenzi and Sanso](https://eprint.iacr.org/2025/2197) give as their Lemma 3.1. Draw the first row of the word uniformly, and set the other rows to zero. Each of the $Q^k$ fractions $(1,(g_1,0,\ldots,0))$ with $`\deg g_1<k`$ fits exactly $a$ points with probability $\binom{n}{a}Q^{-a}(1-1/Q)^{n-a}$. So the mean number that do is $`\Lambda^{*}`$, and some word has at least that many. Each of them has $`s_{\pi}=u_{\pi}=0`$ and weight at least 1, and survives exactly one of the $Q^t$ values $y_0$. ∎

In the running example, the pin's 7,550 bits are 2.6 times this lower bound.

**Remark 1 (a challenge of one element).** A uniform $\varphi$ is a long challenge, and we can derive it from $\xi$ instead. Theorem 1 also holds for $\varphi_i=\xi^{m(i-1)}$ with $m=k+2t_0-2$, if both $\varepsilon_c$ and $`\varepsilon_{\varphi}`$ are replaced by $rmQ^{-t}$. Indeed, $\varphi$ enters the bound only through events $\langle\varphi,b(\xi)\rangle=0$ for a fixed $b=gp'-g'p\ne 0$ of degree below $m$. (For $`\mathcal{S}_{\rho}`$, the vector $c$ is $b(\xi)$ divided by $`(p_{\lambda}p_{\lambda'})(\xi)`$.) In such an event, $\xi$ is a root of $\sum_iX^{m(i-1)}b_i$, which is nonzero of degree below $rm$.

This costs $\log_2r$ bits in the dominant term, so parameters sized for a uniform $\varphi$ may need one more symbol of pin. Powers of a second element cost under one bit in our parameter sets.

**Remark 2 (relation to polynomial challenges).** The projection can be written as a combination of the rows with polynomial coefficients, as in the polynomial test. Put $`c_i=\gamma^{(l)}(\varphi_iM_{\xi}^{-}M',\psi_iM^{\prime-}M_{\xi})`$ and $`c_0=\gamma^{(l)}(y_0M_{\xi}^{-}M',y'M^{\prime-}M_{\xi})`$, which lie in $F[X]$. Then

```math
\gamma^{(l)}(\mathrm{qu}(x,v))=\frac{\sum_ic_i(x)v_i-c_0(x)}{(M_{\xi}M')(x)}.
```

So the prover is in effect answering the challenge $(c_i)$ with the long polynomial $`z^{(l)}M_{\xi}M'+c_0`$. The challenges are structured so that the remainders $c_0$ of all $\eta$ answers follow from the one pair $(y_0,y')$, which is sent once and also carries the claim.

**Remark 3 (what cannot be improved in this protocol).** (a) Denominators occur. Fix $x_0\in F$ and $g$ with $\deg g\le k$ and $g(x_0)\ne 0$. Let $v=g(x)/(x-x_0)$ for $x\ne x_0$, with any value at $x_0$, and answer with the true values of $g/(X-x_0)$. Then $\mathrm{qu}=G(x)/(x-x_0)$ for some $G\in\mathcal{A}[X]$ with $\deg G\le d$. With probability at least $Q^{-\eta}$ all the $\gamma^{(l)}(G(x_0))$ vanish, and then a response agrees at every point with $x\ne x_0$.

(b) The agreement $a$ cannot drop below $k$, since any prover can interpolate $z$ through $k-1$ points, whatever $y'$ is. Heuristically, $k$ points are also easy to reach when $n=Q$, $\eta=2$ and the word is random. Fix $k-2$ points, which leaves one free coefficient in each of the response's two polynomials. Every other point then asks for one pair in $F^2$, and some two points ask for the same pair with probability about $1-e^{-1/2}=0.39$.

## Packing and the block fold

Theorem 1 checks claims of the form $\langle\psi,f(\theta)\rangle=y'$. The R1CS will reduce to something else, an inner product $\langle B,\Omega\rangle=y$ between a public array $B$ and the witness, packed as an array $\Omega$ over a medium-sized field $K$. Passing directly from one to the other costs about $k$ symbols. The block fold does it in two messages whose lengths grow only as $\sqrt{k}$. It comes from Eagen and Gabizon's MERCURY, and we adapt it to packed witnesses and to fractions.

Take two blocks first. Write a row as $`\tilde{\Omega}_0(X^2)+X\tilde{\Omega}_1(X^2)`$, and store its share of the witness as the values of the half-length polynomials $`\tilde{\Omega}_0,\tilde{\Omega}_1`$ at some fixed points. Interpolate $B$ at the same points. The prover sends $`h=\tilde{B}_0\tilde{\Omega}_0+\tilde{B}_1\tilde{\Omega}_1`$, whose values at those points sum to the inner product, and the verifier tests $h$ at a random point $\zeta$. If $\theta^2=\zeta$, the row's value at $\theta$ is $`\tilde{\Omega}_0(\zeta)+\theta\,\tilde{\Omega}_1(\zeta)`$. Multiply it by $`\psi=\tilde{B}_0(\zeta)\theta+\tilde{B}_1(\zeta)`$, and the coefficient of $\theta$ is $h(\zeta)$. So one claim at $\theta$ tests $h$. With more blocks, $h$ gets shorter and the claim gets longer.

**Packing.** From here on $`F=\mathbb{F}_{2^L}`$, and $K$ and $K'$ are its extensions of degrees $D,D'\ge 2$. An element of $K$ has $\kappa=DL$ bits. A row has $k_2$ blocks of $k_1$ coefficients, so $k=k_1k_2$ and $W=rkL$. We require that $J=k_1/D$ be an integer and that $`s_0<D`$.

Fix $\zeta_1,\ldots,\zeta_J\in K$ of degree $D$ over $F$, with distinct minimal polynomials $M_1,\ldots,M_J$, and put $M=\prod_jM_j$. They exist when $k\le Q$, since at least $Q$ elements of $K$ have degree $D$. By the Chinese remainder theorem, $`f\mapsto(f(\zeta_j))_j`$ is an $F$-linear bijection $`F[Y]_{<k_1}\to K^J`$. An *array* is a family $`\Omega=(\Omega_{icj})`$ over $K$, indexed by a row $1\le i\le r$, a block $`0\le c<k_2`$ and a point $1\le j\le J$. Let $`\tilde{\Omega}_{ic}\in F[Y]_{<k_1}`$ be the polynomial with values $`(\Omega_{icj})_j`$. The rows of the array are

```math
f_i=\sum_cX^c\,\tilde{\Omega}_{ic}(X^{k_2})\in F[X]_{<k}.
```

**The claim at $\zeta$.** Let $\zeta\in K'$ have degree $D'$ and minimal polynomial $`M_{\zeta}`$, and put $`M'=M_{\zeta}(X^{k_2})`$. If $\beta$ is a root of $M'$, then $\beta^{k_2}$ is conjugate to $\zeta$, so every factor of $M'$ has degree at least $D'$, as a claim requires. The map $X\mapsto X$ from $\mathcal{R}=F[X]/M'$ to $K'[X]/(X^{k_2}-\zeta)$ is well defined and onto, and both sides have dimension $D'k_2$, so it is an isomorphism. Thus $\mathcal{R}$ has the $K'$-basis $1,\theta,\ldots,\theta^{k_2-1}$, with $\theta^{k_2}=\zeta$. Let $\mathrm{top}$ be the last coordinate in this basis. For an array $B$, put $`\psi_i=\sum_c\tilde{B}_{ic}(\zeta)\theta^{k_2-1-c}`$.

**The array of a fraction.** To split a fraction into blocks, we first turn its denominator into a polynomial in $X^{k_2}$, much as one rationalizes a denominator with square roots. Let $\pi=(p,g)$ have norm $`s<D`$, and let $\bar{p}\in F[Y]$ be the characteristic polynomial of multiplication by $X^{k_2}$ on $F[X]/p$. It is monic of degree $\deg p\le s$, and $p$ divides $\bar{p}(X^{k_2})$ by the Cayley–Hamilton theorem. Define the blocks $`\Gamma_{ic}`$ and the array $\Omega(\pi)$ by

```math
g_i\,\frac{\bar{p}(X^{k_2})}{p}=\sum_cX^c\,\Gamma_{ic}(X^{k_2}),\qquad\Omega(\pi)_{icj}=\frac{\Gamma_{ic}(\zeta_j)}{\bar{p}(\zeta_j)}.
```

The last denominator is nonzero because $`\deg\bar{p}<D`$. For $\pi=(1,f)$ with $`\deg f<k`$, this is the committed array.

The next lemma measures by a polynomial $\Psi$ how far the prover's $h$ is from the right one for $\pi$.

**Lemma 4 (block fold).** Let $`h\in F[Y]_{<2k_1-1}`$ and $`\Psi=h\bar{p}-\sum_{i,c}\tilde{B}_{ic}\Gamma_{ic}`$.

- (a) $\deg\Psi\le 2k_1-2+s$.
- (b) If $\Psi=0$, then $\sum_jh(\zeta_j)=\langle B,\Omega(\pi)\rangle$.
- (c) If $`\Delta_{\pi}=0`$, then $`\Psi(\zeta)=(h(\zeta)-\mathrm{top}(y'))\,\bar{p}(\zeta)`$.

*Proof.* (a) The left side of the definition of $\Gamma$ has degree at most $`k-1+s+(k_2-1)\deg p<(k_1+s)k_2`$, so $`\deg\Gamma_{ic}<k_1+s`$.

(b) Evaluate at $\zeta_j$, divide by $\bar{p}(\zeta_j)$, and sum over $j$.

(c) Multiply $`\Delta_{\pi}=0`$ by the value of $\bar{p}(X^{k_2})/p$ at $\theta$. This gives $`\sum_i\psi_i\sum_c\theta^c\Gamma_{ic}(\zeta)=y'\bar{p}(\zeta)`$. Block $c'$ of $\psi_i$ meets block $c$ of the row with the exponent $k_2-1-c'+c$, which is congruent to $k_2-1$ modulo $k_2$ only for $c=c'$. So $\mathrm{top}$ of the left side is $`\sum\tilde{B}_{ic}(\zeta)\Gamma_{ic}(\zeta)`$. ∎

**Remark 4 (no fold).** The direct route takes $k_2=1$, $M'=M$, $D'=D$ and $`\psi_i=\tilde{B}_{i0}(\theta)`$. Evaluation at $\zeta_j$ is defined on $\mathcal{R}$ because $M(\zeta_j)=0$, and the verifier checks that $\sum_jy'(\zeta_j)$ is the claimed value of $\langle B,\Omega\rangle$. This is sound because $`\Delta_{\pi}=0`$ gives $`y'(\zeta_j)=\sum_iB_{i0j}\Omega(\pi)_{i0j}`$. It saves a round, but once the values that the checks determine are left out it costs $k-D$ symbols, in place of $2k_1-1-D+D'(k_2-1)$. In the running example that is 205 against 84.

## The oracle proof

The protocol has three stages. Steps 1 and 2 commit to the word and pin it. Steps 3 to 5 reduce the R1CS to one inner product $\langle B,\Omega\rangle=y$ over $K$. Steps 6 to 8 fold that inner product into a claim, and test the claim together with the pin.

The middle stage is that of the polynomial test. It begins with a *zerocheck*, a sumcheck that shows that every constraint holds, in the form due to [Gruen](https://eprint.iacr.org/2024/108). This leaves a linear claim on the bits of $w$. But the bits are packed into elements of $K$, and unpacking a bit takes a trace, so the claim involves all $\kappa$ Frobenius conjugates of $\Omega$. A *descent* removes them, by iterating the ring switching of [Diamond and Posen](https://eprint.iacr.org/2024/504). With $\kappa=125$, the prover splits the sum into five parts, each of which can be shifted onto the same 25 conjugates, and the verifier takes a random combination of the five. After two more such rounds, only $\Omega$ itself is left.

The polynomial test also has a *pole check*, to catch a denominator that vanishes at some $\zeta_j$. We can omit it, because $`s_0<D`$.

**Setup.** Assume $q\le d$ and $n=2^H\le Q$, where $q$ is the number of queries, and fix distinct $x_1,\ldots,x_n\in F$. An irreducible polynomial of degree $t$ over $F$ is a public parameter. The degree can run into the thousands, but an irreducible polynomial over $`\mathbb{F}_2`$ serves when $t$ is coprime to $L$.

Let $\mathrm{Fr}(y)=y^2$ be the Frobenius automorphism of $K$, applied entrywise to arrays. Fix an $`\mathbb{F}_2`$-basis $`\epsilon_0,\ldots,\epsilon_{\kappa-1}`$ of $K$, with trace-dual basis $`\epsilon_b^{*}`$. Let $\iota$ run over the triples $(i,c,j)$, index the bits of $w$ as $`w_{\iota,b}`$, and set

```math
\Omega_{\iota}=\sum_bw_{\iota,b}\epsilon_b,\qquad\text{so that}\qquad w_{\iota,b}=\sum_{m<\kappa}\mathrm{Fr}^m(\epsilon_b^{*}\Omega_{\iota}).
```

This is a bijection from $`\mathbb{F}_2^W`$ to arrays, so we never have to check that a value is a bit.

For the zerocheck, let $`C=\hat{\mathsf{u}}_1\hat{\mathsf{u}}_2-\hat{\mathsf{u}}_3`$. For the descent, factor $\kappa=\kappa_1\cdots\kappa_T$ into primes, and put $\delta_0=1$ and $\delta_e=\kappa_1\cdots\kappa_e$. The conjugates left after $e$ rounds are indexed by $I_e$, the multiples of $\delta_e$ in $[0,\kappa)$. In all there are $R=\nu+T+6$ rounds, two more than in the polynomial test.

1. **Word.** The prover sends the oracle $`v_x=(f_i(x))_i`$ for $`x\in\{x_1,\ldots,x_n\}`$, and $\mathcal{P}$ is its set of points. The challenge is $(\xi,\varphi)$, uniform in $K_0^{r+1}$.
2. **Pin.** The prover sends $y_0=\langle\varphi,f(\xi)\rangle$. The challenge is $\tau\in K^{\nu}$. Set the running claim to $`\mathrm{cl}_0=0`$.
3. **Zerocheck, for $i=1,\ldots,\nu$.** Let $`C_i(Y)=\sum_b\mathrm{eq}(\tau_{>i},b)\,C(\omega_1,\ldots,\omega_{i-1},Y,b)`$, summed over $`b\in\{0,1\}^{\nu-i}`$. It has degree at most 2, and the prover sends its coefficients $c_1,c_2$ of $Y$ and $Y^2$. The challenge is $\omega_i\in K$. Set $`c_0=\mathrm{cl}_{i-1}-\tau_i(c_1+c_2)`$ and $`\mathrm{cl}_i=c_0+c_1\omega_i+c_2\omega_i^2`$.
4. **Evaluations.** The prover sends $`\mathsf{y}_1=\hat{\mathsf{u}}_1(\omega)`$ and $`\mathsf{y}_2=\hat{\mathsf{u}}_2(\omega)`$. Set $`\mathsf{y}_3=\mathsf{y}_1\mathsf{y}_2-\mathrm{cl}_{\nu}`$. The challenge is $\beta_1,\beta_2,\beta_3\in K$. The claim on the bits is now $`\langle\upsilon,w\rangle=\mathrm{cl}'_0`$, where $\upsilon=\sum_g\beta_gA_g^{\top}\mathrm{eq}(\omega,\cdot)\in K^W$ and $`\mathrm{cl}'_0=\sum_g\beta_g(\mathsf{y}_g-\hat{o}_g(\omega))`$. Set $`(B_0^{(m)})_{\iota}=\sum_b\upsilon_{\iota,b}\mathrm{Fr}^m(\epsilon_b^{*})`$ for $m\in I_0$.
5. **Descent, for $e=1,\ldots,T$.** Put $`\delta=\delta_{e-1}`$ and, for $`0\le l<\kappa_e`$, put $`\Phi_{e,l}(\Omega)=\sum_{m\in I_e}\langle\mathrm{Fr}^{-l\delta}B_{e-1}^{(m+l\delta)},\mathrm{Fr}^m\Omega\rangle`$. The prover sends $`\mathsf{y}_{e,l}=\Phi_{e,l}(\Omega)`$ for $l\ge 1$. Set $`\mathsf{y}_{e,0}=\mathrm{cl}'_{e-1}-\sum_{l\ge 1}\mathrm{Fr}^{l\delta}(\mathsf{y}_{e,l})`$. The challenge is $`\beta_{e,0},\ldots,\beta_{e,\kappa_e-1}\in K`$. Set $`B_e^{(m)}=\sum_l\beta_{e,l}\mathrm{Fr}^{-l\delta}B_{e-1}^{(m+l\delta)}`$ for $m\in I_e$, and $`\mathrm{cl}'_e=\sum_l\beta_{e,l}\mathsf{y}_{e,l}`$. After the last of these rounds, put $B=B_T^{(0)}$ and $`y=\mathrm{cl}'_T`$.
6. **Fold.** The prover sends $`h=\sum_{i,c}\tilde{B}_{ic}\tilde{\Omega}_{ic}\in F[Y]_{<2k_1-1}`$. The challenge is $\zeta\in K'$, which fixes $M'$ and $\psi$.
7. **Residue.** The prover sends $y'=\langle\psi,f(\theta)\rangle\in\mathcal{R}$. The challenge is $\gamma$, given by $\eta(t+D'k_2)$ elements of $F$.
8. **Rows.** The prover sends its response, the projected rows $`z^{(l)}=\gamma^{(l)}\big((\langle\varphi,f\rangle-y_0)/(X-\xi),(\langle\psi,f\rangle-y')/(X-\theta)\big)\in F[X]_{<d}`$, for $l=1,\ldots,\eta$. The challenge is $q$ independent positions. Let $\mathrm{Pass}$ be the set of points where $z$ agrees. The verifier accepts if $\xi\notin F$, $\zeta$ has degree $D'$, $\sum_jh(\zeta_j)=y$, $\mathrm{top}(y')=h(\zeta)$, and the positions are distinct and lie in $\mathrm{Pass}$. It reads $v$ only at those positions.

The running claims $`\mathrm{cl}_i`$ and $`\mathrm{cl}'_e`$ are meant to equal

```math
\Sigma_i=\sum_b\mathrm{eq}(\tau_{>i},b)C(\omega_1,\ldots,\omega_i,b)\qquad\text{and}\qquad\Phi_e(\Omega)=\sum_{m\in I_e}\langle B_e^{(m)},\mathrm{Fr}^m\Omega\rangle.
```

**Lemma 5 (identities).** For every $w$, with array $\Omega$:

- (a) $`\Sigma_{i-1}=(1-\tau_i)C_i(0)+\tau_iC_i(1)`$, $\Sigma_i=C_i(\omega_i)$ and $`\Sigma_{\nu}=C(\omega)`$;
- (b) $`\Phi_0(\Omega)=\sum_g\beta_g(\hat{\mathsf{u}}_g(\omega)-\hat{o}_g(\omega))`$;
- (c) $`\Phi_{e-1}=\sum_l\mathrm{Fr}^{l\delta}\circ\Phi_{e,l}`$ and $`\Phi_e=\sum_l\beta_{e,l}\Phi_{e,l}`$;
- (d) $\Phi_T(\Omega)=\langle B,\Omega\rangle$.

*Proof.* For (a), split the first factor off $\mathrm{eq}$. In (b), both sides equal $\langle\upsilon,w\rangle$, by the formula for $`w_{\iota,b}`$. For (c), every element of $`I_{e-1}`$ is uniquely $m+l\delta$ with $m\in I_e$ and $`0\le l<\kappa_e`$, and $\mathrm{Fr}^{l\delta}\langle\mathrm{Fr}^{-l\delta}B,\mathrm{Fr}^m\Omega\rangle=\langle B,\mathrm{Fr}^{m+l\delta}\Omega\rangle$. The second identity of (c) is linearity, and (d) holds because $`I_T=\{0\}`$. ∎

**Completeness.** For a witness, $C$ vanishes on the cube, so $`\Sigma_0=\mathrm{cl}_0`$. A quadratic $c$ has $(1-\tau_i)c(0)+\tau_ic(1)=c_0+\tau_i(c_1+c_2)$, so the verifier rebuilds the right $c_0$ and $`\Sigma_i=\mathrm{cl}_i`$ throughout. Lemma 5 then gives $\langle B,\Omega\rangle=y$. For $\pi=(1,f)$ we have $\Psi=0$ and $`\Delta_{\pi}=0`$, so Lemma 4 gives both checks on $h$. The divisions in step 8 are exact, and $z$ agrees everywhere. So the verifier rejects only if $\xi\in F$, if $\zeta$ has lower degree, or if two positions coincide.

**The extractor** has the whole word, so once it has the response it can compute $\mathrm{Pass}$, by the formula of Remark 2. It lets $E$ be the first $a$ points of $\mathrm{Pass}$ and builds a base $S$ as in Lemma 1(d). It takes the kernel vector of one $x\in E\setminus S$, reduces $(p_x,g_x)$ to a fraction $\pi$, and outputs the bits of $\Omega(\pi)$. If a step is undefined, it outputs 0. With $m=t+D'k_2$, it uses $O(\eta rnm+\eta r(a+m)^3)$ operations in $F$. Without its constant, [this count](../../code/short-proofs/deep-pin/estimates.py) is $2^{42}$ in the running example, and below $2^{53}$ for every set in [our table](#parameter-sets).

The extractor is late because it needs the response. The witness is fixed at step 2, but computing it there would be list decoding. It becomes easy at step 8, when the response shows which positions to use.

**Theorem 2 (round-by-round knowledge).** The protocol satisfies Definition 1 with the following errors.

| Round | Error |
| --- | --- |
| Word | $`\varepsilon_{\mathrm{pin}}`$ |
| Pin | $\nu/\vert K\vert$ |
| Each zerocheck round | $2/\vert K\vert$ |
| Evaluations, and each descent round | $1/\vert K\vert$ |
| Fold | $(2k_1-2+s_0)/\vert K'\vert$ |
| Residue | $`\varepsilon_{\mathrm{proj}}`$ |
| Rows | $`\varepsilon_R=\prod_{i=1}^q\frac{a-i}{n}\le\binom{a-1}{q}/\binom{n}{q}`$ |

From the pin round to the fold round the prover is held to one array, so none of those errors is multiplied by the size of the list. The large counts are confined to $`\varepsilon_{\mathrm{pin}}`$ and $`\varepsilon_{\mathrm{proj}}`$.

*Proof.* We first give the bad sets for the commitment and its test. Take $`\mathcal{B}_1=\mathcal{B}_{\mathrm{pin}}`$. If $`\chi_1\in\mathcal{B}_1`$, all later sets are empty, and so are the last two if $\zeta$ has lower degree. Otherwise $`\mathcal{B}_{R-1}=\mathcal{B}_{\mathrm{proj}}`$, and $`\mathcal{B}_R`$ is the set of tuples of distinct positions in $\mathrm{Pass}$ if $`|\mathrm{Pass}|<a`$, and is empty if not.

If no heavy candidate survives $y_0$, the sets $`\mathcal{B}_2,\ldots,\mathcal{B}_{R-2}`$ are empty. Otherwise $`\pi^{*}`$, its array $`\Omega^{*}=\Omega(\pi^{*})`$ and its bits $`w^{*}`$ are fixed before $\chi_2$. In the fold round, $`\mathcal{B}_{R-2}`$ is the set of roots of the polynomial $\Psi$ for $`\pi^{*}`$ if $\Psi\ne 0$, and is empty if not. Lemma 4(a) bounds its size. If $`w^{*}`$ is a witness, $`\mathcal{B}_2,\ldots,\mathcal{B}_{R-3}`$ are empty.

If $`w^{*}`$ is not a witness, we follow a false claim through the middle rounds, evaluating everything at $`w^{*}`$. The claim after round 2 is $`\Sigma_0=\mathrm{cl}_0`$. After zerocheck round $i$ it is $`\Sigma_i=\mathrm{cl}_i`$, and after the evaluation round ($e=0$) or descent round $e$ it is $`\Phi_e(\Omega^{*})=\mathrm{cl}'_e`$. In round 2, and in any later one of these rounds whose previous claim is false, the bad challenges are those that make the new claim true. In the others, the bad set is empty.

- *Round 2.* The sum $\Sigma_0$ is multilinear in $\tau$, with value $C(b)$ at a point $b$ of the cube. So it is nonzero, and vanishes with probability at most $\nu/|K|$ by the Schwartz–Zippel lemma.
- *Zerocheck.* If $`\Sigma_{i-1}\ne\mathrm{cl}_{i-1}`$, the verifier's quadratic differs from $C_i$ by Lemma 5(a), and the two agree on at most two points.
- *Evaluations.* If $`C(\omega)\ne\mathrm{cl}_{\nu}`$, then some $`\mathsf{y}_g\ne\hat{\mathsf{u}}_g(\omega)`$. By Lemma 5(b), the new claim says that a nonzero linear form in $\beta$ vanishes.
- *Descent.* If $`\Phi_{e-1}(\Omega^{*})\ne\mathrm{cl}'_{e-1}`$, then some $`\Phi_{e,l}(\Omega^{*})\ne\mathsf{y}_{e,l}`$, by Lemma 5(c). Again a nonzero linear form must vanish.

For part (b) of Definition 1, take an accepted transcript that avoids every $`\mathcal{B}_i`$, and work backward. The last round shows that $|\mathrm{Pass}|\ge a$. So by Theorem 1, $`\pi^{*}`$ exists, the extractor outputs $`w^{*}`$, and $`\Delta_{\pi^{*}}=0`$. Lemma 4(c) and the check $\mathrm{top}(y')=h(\zeta)$ give $\Psi(\zeta)=0$. Since $\zeta$ is not bad, $\Psi=0$, and Lemma 4(b) gives $`\langle B,\Omega^{*}\rangle=y`$. So the last claim of the middle rounds is true. If $`w^{*}`$ were not a witness, the first round whose claim is true would have $`\chi_i\in\mathcal{B}_i`$. ∎

The proof uses steps 3 to 5 only as a reduction to a $K$-linear claim, whose round errors hold against one fixed array. Any other such reduction can take their place.

## The non-interactive argument

We compile the oracle proof in the usual way, committing to each message with a Merkle tree and drawing each challenge from a random oracle. The format is Construction 11.7 of [Chiesa, Di, Hu and Zheng](https://eprint.iacr.org/2025/2166), without its Merkle salts and without the parts that the verifier can recompute. Where step 8 checks an equation, the proof leaves out the data that the equation determines, and the verifier solves for it. For example, the opened columns say what the response must be at $q$ positions, so the prover sends $q$ fewer coefficients for each row of the response.

### The format

Digests have $\sigma$ bits. We assume $rL\ne 2\sigma$, so that leaves and inner nodes hash inputs of different lengths. Each round has two oracles, fixed per index and parameter set. The oracle $`\mathsf{G}_i`$ builds the round's tree, and answers with $\sigma$ bits. The oracle $`\mathsf{H}_i`$ answers with a $\sigma$-bit string and a challenge of round $i$.

**Commitments.** We write message $m_i$ as a string of $\ell_i$ entries in $F^r$, where $\ell_i$ is a power of two with $2\le\ell_i\le n$. The first message is the word, with $\ell_1=n$. The later ones are padded with zeros. The oracle-proof verifier reads them whole and ignores the padding, so every string is a message, and it rejects if an entry that it reads is missing. The commitment $`\mathrm{cm}_i`$ is the root of the binary tree with leaves $`\mathsf{G}_i(\text{entry})`$ and inner nodes $`\mathsf{G}_i(\text{left},\text{right})`$.

**Challenges and grinding.** In round $i$ the prover picks a nonce $`\mathrm{nc}_i`$ and computes

```math
(\mathrm{ps}_i,\chi_i)=\mathsf{H}_i(\mathsf{st},\mathrm{cm}_1,\ldots,\mathrm{cm}_i,\mathrm{nc}_1,\ldots,\mathrm{nc}_i),
```

with the nonces padded by zeros to a common length. The round has $`\mathsf{g}_i\ge 0`$ grinding bits, not necessarily a whole number, and *passes* if $`\mathrm{ps}_i<\lfloor 2^{\sigma-\mathsf{g}_i}\rfloor`$. The challenge and this condition come from the same oracle query, so a cheating prover needs one answer to be lucky in both ways.

The honest prover tries nonces until the round passes. In the fold round it also needs $\zeta$ to have degree $D'$, and in the last round it needs distinct positions. A nonce has $`\lceil\mathsf{g}_i\rceil+6`$ bits, except that a round other than these two has no nonce if $`\mathsf{g}_i=0`$. A search then fails with probability below $2^{-90}$, provided that $q^2\le n/25$ and $Q^{D'}\ge 2^{16}$, as in all our parameter sets.

**The proof** consists of

- the $q$ positions, their columns, and the sibling digests that the $q$ paths do not determine;
- the pin $y_0$;
- the elements of $K$ sent in steps 3 to 5;
- the values $h(\zeta_2),\ldots,h(\zeta_J)$, and the quotient of $h$ by $M$, as $k_1-1$ symbols;
- the first $k_2-1$ coordinates of $y'$;
- the quotient of each $z^{(l)}$ by $Z$, the product of $X-x$ over the $q$ positions, as $d-q$ symbols;
- the nonces.

It would be simpler to drop the $D$ lowest coefficients of $h$ and recover them from $\sum_jh(\zeta_j)=y$. But that fails for even $J$, because in characteristic 2 the constant coefficient then cancels from the sum.

**The verifier** rejects repeated positions, and any part that does not have its stated length. It hashes the columns up their paths to get $`\mathrm{cm}_1`$. It then goes through the rounds in order. It rebuilds each later message $m_i$ and computes $`\mathrm{cm}_i`$, and in every round it queries $`\mathsf{H}_i`$. For the last three messages, it sets $`h(\zeta_1)=y-\sum_{j\ge 2}h(\zeta_j)`$ and $\mathrm{top}(y')=h(\zeta)$, and rebuilds $z^{(l)}$ from its quotient and the $q$ values $\gamma^{(l)}(\mathrm{qu}(x,v_x))$. It accepts if $\xi\notin F$, $\zeta$ has degree $D'$, every round passes, and $\chi_R$ is the tuple of positions that the proof began with.

The lengths of the quotients bound the degrees of $h$ and $z$, and the rebuilt messages satisfy the equations of step 8 by construction. For an honest proof they are the prover's messages.

### Classical attackers

An extractor that sees the oracle queries can read each committed message by walking down its tree. Only two things can go wrong: a coincidence among digests, or a challenge that both passes and is bad. It does no harm that the extractor of Theorem 2 is late, since we run it on a finished proof.

**Theorem 3 (classical queries).** Let the adversary and the verifier together make at most $N$ oracle queries, and put $`\varepsilon=\max_i2^{-\mathsf{g}_i}\varepsilon_i`$, with the round errors of Theorem 2. The knowledge error of Definition 2 is at most

```math
N\varepsilon+1.5\,N^2/2^{\sigma}.
```

The extractor takes time $\tilde{O}(N+n)$, plus that of the extractor of Theorem 2.

*Proof.* Fix the adversary's randomness, and consider the distinct queries in order.

*Clashes.* The *$`j`$-targets* of a query to $`\mathsf{G}_j`$ are its answer and, if its input has $2\sigma$ bits, the two halves of that input. A query to $`\mathsf{H}_i`$ with $i\ge j$ has one $j$-target, its field $`\mathrm{cm}_j`$. A *clash* occurs when the answer to a query to $`\mathsf{G}_j`$ equals a $j$-target of an earlier query. The $m$-th query meets at most $3(m-1)$ targets, so a clash has probability at most $`1.5\,N^2/2^{\sigma}`$.

*Parsing.* Given a list $\mathcal{D}$ of queries, we parse a root $`\mathrm{cm}_j`$ into a string of $\ell_j$ entries from the top down. A label at height at least 1 is replaced by the halves of the first $2\sigma$-bit query to $`\mathsf{G}_j`$ in $\mathcal{D}$ that has this label as its answer. A label at height 0 is replaced by the first such query of $rL$ bits. Entries for which this fails are set to 0. Now let $`\mathrm{cm}_j`$ be a field of a query to some $`\mathsf{H}_i`$, and let $\mathcal{D}$ be the queries before it. Every label that we meet is a $j$-target of that query or of $\mathcal{D}$. So without a clash, no later query to $`\mathsf{G}_j`$ has such a label as its answer, and the parse never changes.

*Luck.* A query to $`\mathsf{H}_i`$ at input $\mathsf{x}$ defines a prefix of a transcript. It consists of the statement, the parses of $`\mathrm{cm}_1,\ldots,\mathrm{cm}_i`$ by the earlier queries, and, for $`j<i`$, the challenge $\chi_j$ that the function $`\mathsf{H}_j`$ assigns to the truncated input, whether or not anyone has asked for it. The query is *lucky* if its answer passes and $\chi_i$ lies in the set $`\mathcal{B}_i`$ of that prefix. The oracle values other than $`\mathsf{H}_i(\mathsf{x})`$ determine whether the $m$-th query is $`\mathsf{H}_i(\mathsf{x})`$, and if it is, they determine the prefix. So the $m$-th query is lucky with probability at most $\varepsilon$, and a union bound gives the term $N\varepsilon$.

*Conclusion.* Assume that $V$ accepts, with no clash and no lucky query, and parse the verifier's $`\mathrm{cm}_1,\ldots,\mathrm{cm}_R`$ by the final list. Parses do not change, so each of the verifier's $R$ challenge queries, when it was first asked, defined a prefix of this one transcript. The answers of each $`\mathsf{G}_j`$ are distinct and the verifier's queries are in the list, so the parse follows those queries. Hence the parsed word has the opened columns, and the other parses are the rebuilt messages. The oracle-proof verifier accepts this transcript, and $`\chi_i\notin\mathcal{B}_i`$ for all $i$. So the extractor obtains a witness by parsing and running $\mathcal{E}$. ∎

Our P1 parameter sets have $\varepsilon\le 2^{-128.5}$ and $\sigma=256$. The spare half bit pays for the second term, and the bound is at most $N/2^{128}$ for $N\le 2^{125.6}$.

The bound of Theorem 3 also holds for an adversary that outputs many proofs, if $N$ counts the queries of every run of the verifier. It then covers the probability that some accepted proof yields no witness, because clashes and luck are events over all the queries, and without them the conclusion applies to each accepted proof.

The theorem needs a relation that is independent of the oracles, so it does not apply to a circuit that evaluates the hash that instantiates them. In a wrap, the relation is the verifier of an inner proof with a concrete hash. The extractor then returns an accepting inner proof, and getting the inner witness from it is a separate step.

### Quantum attackers

We use this format because Chiesa, Di, Hu and Zheng analyze it against quantum queries, starting from a *relaxed* notion of round-by-round knowledge (their Definitions 3.5 and 3.6). There a state function, which may be inefficient, assigns a bit to each partial transcript and string $w$. A round extractor works backward: from a string whose state is 1 after a challenge, it must produce one whose state is 1 before it. A round's error is the probability of a challenge for which it fails on some string. A late extractor fits this notion, by doing all its work in the last round.

**Lemma 6 (relaxed knowledge).** Append $\sigma$ uniform bits to each challenge of the oracle proof, and let the verifier reject unless they pass. The protocol then has relaxed round-by-round knowledge errors $`2^{-\mathsf{g}_i}\varepsilon_i`$.

*Proof.* Let $`\mathcal{B}'_i`$ be the set of challenges that lie in $`\mathcal{B}_i`$ and pass. Definition 1 holds for these sets, because acceptance implies that all rounds pass. With $`i<R`$ challenges, let the state of a transcript and a string $w$ be 1 if $w$ is a witness or $`\chi_j\in\mathcal{B}'_j`$ for some $j\le i$. With $R$ challenges, let it be the verifier's bit. Prover messages do not change it. The round extractor returns the output of $\mathcal{E}$ in round $R$, and returns $w$ unchanged in the others. A change from 0 to 1 then forces $`\chi_i\in\mathcal{B}'_i`$. For $i=R$, this is property (b) of Definition 1. ∎

Their Theorem 11.3 bounds the extraction error of the compiled argument by terms of two kinds. One is for *state restoration*, the game in which a prover may retry from any transcript that it has reached, and their Theorem 6.10 bounds it by the round errors. The others are for the Merkle trees, and their Theorem 8.3 bounds those. We call the result of inserting these two theorems into Theorem 11.3 the *composed bound*, and take it as a hypothesis, with queries counted as in the quantum experiment after Definition 2.

Let $`V^{*}`$ be the verifier of Construction 11.7 for the protocol of Lemma 6, with no input or output oracles and with statements of bounded length. As in the parsing above, an undefined entry of an extracted string is read as 0. The challenge inputs of $`V^{*}`$ also hold oracle indices, so we read $`\mathsf{H}_i`$ as its $i$-th challenge oracle with the indices $1,\ldots,i$ inserted.

**Theorem 4 (quantum queries).** Assume that the composed bound holds for $`V^{*}`$, with the extractor run after it. Let the adversary make $N$ quantum queries, and put $`N_V=R+q(H+1)+\sum_{i>1}\ell_i(\log_2\ell_i+1)`$ and $N^{+}=N+2N_V+R+2$. Then the knowledge error is at most

```math
320\,(N^{+})^2\varepsilon+6300\,(N^{+})^3/2^{\sigma}.
```

*Proof.* Both $V$ and $`V^{*}`$ make at most $N_V$ classical queries. The run of $V$ determines a full proof $`\mathsf{pf}^{*}`$ for $`V^{*}`$. It has oracle index $i$ in round $i$, the roots, the query sets, the answers, all path labels, and the padded nonces as salts. So the adversary followed by $V$ is an adversary against $`V^{*}`$, which makes $N'=N+N_V$ queries and outputs $`(\mathsf{st},\mathsf{pf}^{*})`$. If $V$ accepts, so does $`V^{*}`$, because it repeats queries of $V$, gets the same answers, and reads the word at the opened positions $\chi_R$.

Our extractor computes $`\mathsf{pf}^{*}`$ from the query–answer pairs of $V$, runs $`V^{*}`$ on the emulation, and then runs their extractor. This is their experiment, so the composed bound applies at $N'$. Its simulation error is zero, and the errors of Theorem 8.3 do not depend on the length of the Merkle salts.

To add up the terms, bound every query weight by $N^{+}$, and use $2N_V\le N^{+}$. State restoration gives $4\cdot 80(N^{+})^2\varepsilon+4(N^{+})^2/2^{\sigma}$, since each challenge has at least $\sigma$ bits. In units of $(N^{+})^3/2^{\sigma}$, their offline term is at most $8\cdot 160\cdot 4+32$, the online term $4\cdot 240$ and the commutation term 120. The extraction term is zero. The sum is below 6,300. ∎

This bound reaches 1, and so guarantees nothing, at $2^{60.1}$ queries in P1 and $2^{123.5}$ in P2. For comparison, Grover search for a lucky challenge takes about $2^{64}$ queries in a P1 round whose error bound is attained.

Theorem 4 is for one proof, and bounds only the error. A reduction that uses the witness must also emulate the oracles, with a record of about $N^{+}$ queries in quantum memory. With plain gates each query passes over the record, which makes about $(N^{+})^2$ steps in all, and [the quantum tower theorem](../quantum-proofs/tower-quantum-theorem.md) prices such a record with quantum RAM.

### Using a single hash

The oracles can all come from one with $\sigma$-bit answers, by putting a tag and a block counter in the input. The counter is needed because challenges are long: the answer of $`\mathsf{H}_1`$ has $0.7W$ to $1.7W$ bits. A query for one block is simulated by one classical or two quantum queries to $`\mathsf{H}_i`$, so Theorem 3 stands, and Theorem 4 holds with $2N$ in place of $N$, which costs its guarantee one bit. The tag may be in superposition, and this is where we use that such a query counts once. Counted oracle by oracle, it would take two queries to each of the $2R$ oracles, and cost about seven bits. Replacing that oracle by an iterated hash is a further step, outside both theorems. It needs an indifferentiability result and prefix-free inputs, such as separate tags for leaves, inner nodes and rounds, each with one fixed length.

The input of $`\mathsf{H}_R`$ is long too, at 1.1 to 1.4 kB in P1 and 1.7 to 1.9 kB in P2, besides the statement. But the fresh nonce comes last. So a sequential hash (SHA-256 in P1, and SHA-384 or BLAKE2b-384 in P2) can reuse its state, and spends one compression per nonce if the prefix is aligned to a block. BLAKE3 hashes inputs of 1 to 2 kB as a tree of two chunks, and spends two.

## Parameters and costs

### The cost model

A longer word and more grinding both shorten the proof, so a size means little without a limit on the prover's work. We use the cost model of [the polynomial test](ligero-polynomial-challenges.md), which counts the budget in compressions of a hash with 64-byte blocks. That overstates the calls in P2, whose hashes have longer blocks.

Half the budget pays for the tree. Each position costs $\lceil(rL+72)/512\rceil$ compressions for its leaf, one for an inner node (two in P2), and $r(\lceil\log_2k\rceil/2+1)$ FFT butterflies for the encoding. We price a butterfly at 1/32 of a compression. In [our prover](#a-prototype) it takes 0.12 to 0.19 ns, against 9 ns for a vectorized BLAKE3 call, so the price is on the safe side.

The other half pays for grinding, at one compression per nonce. It must cover 4.61 times the expected number of attempts, so that the last search ends within the budget 99% of the time. A budget of $2^{32}$ allows about 28.8 grinding bits, so the last round may err with probability about $2^{-99.7}$ before grinding in P1, and $2^{-227.7}$ in P2. Rounds 1 and $R-1$, which draw the pin challenge and the projection, are not ground.

Adding up the parts of the proof gives its length in bits,

```math
L\big(t+(2k_1-1-D)+D'(k_2-1)+\eta(k-1-q)\big)+q(rL+H)+\sigma\,\mathrm{sib}+\kappa\Big(2\nu+2+\sum_e(\kappa_e-1)\Big)+\text{nonces}.
```

The first bracket counts the symbols of the pin, $h$, $y'$ and the response, and $\mathrm{sib}$ is the number of sibling digests. A node's digest is sent when it lies on no path and its sibling lies on one. So for independent positions, the mean of $\mathrm{sib}$ is $`\sum_{j=1}^H2^j\big((1-2^{-j})^q-(1-2^{1-j})^q\big)`$.

The polynomial test sends one digest in place of the positions. To count both arguments alike, our tables charge $\sigma$ bits in place of $qH$. The format above is between 17 bytes shorter and 18 bytes longer than they show.

### Parameter sets

[Our search](../../code/short-proofs/deep-pin/sizes.py) takes $2^{\nu}$ constraints and $r=\lceil 2^{\nu}/kL\rceil$ rows, so that $W$ is about $2^{\nu}$. It holds every round error after grinding to $2^{-128.5}$ in P1 and $2^{-256.5}$ in P2. The thresholds are $\mu=2^{-130}$ and $\alpha=2^{-134}$ in P1, and $2^{-258}$ and $2^{-262}$ in P2.

Once the shape of the word and $q$ are chosen, the rest follows. The agreement $a$ is the largest that the last round allows. Then $t_0$ is the least that brings the first term of $`\varepsilon_{\mathrm{proj}}`$ down to $\mu$, and $t$ is the least that Theorem 1 allows with $`\varepsilon_{\varphi}=(r-1)Q^{-t}`$, which covers both a uniform $\varphi$ and powers of a second element. We search a grid, with $`\eta\in\{2,3\}`$, so the sizes are upper bounds on the optimum. [A second script](../../code/short-proofs/deep-pin/certify.py) rechecks every round error with exact binomials and the full sums.

Every set in the table has $\eta=2$. All have $D'=D$, except for $D'=6$ at $\nu=27$ in P1. The norm $s_0$ is 1 to 3 in P1, and 4 or 5 in P2. The last round's grinding is rounded up.

| Profile, budget | $\nu$ | $H,L,D$ | $k_1,k_2,r$ | $t,t_0,a$ | $q$ | Grinding bits: last, fold, largest other | Expected bytes | Word (GB) | Extra symbols in Lean |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| P1, $2^{26}$ | 17 | 20, 24, 5 | 15, 5, 73 | 99, 37, 114 | 8 | 22.7, 14, 13 | 7,486 | 0.2 | 0 |
| P1, $2^{26}$ | 20 | 20, 20, 6 | 30, 13, 135 | 446, 171, 693 | 10 | 22.8, 15, 13 | 12,631 | 0.4 | +1 |
| P1, $2^{26}$ | 22 | 19, 20, 6 | 48, 18, 243 | 840, 302, 1173 | 12 | 22.8, 16, 13 | 20,645 | 0.3 | +1 |
| P1, $2^{26}$ | 25 | 18, 18, 7 | 126, 30, 494 | 2626, 897, 5551 | 19 | 22.8, 11, 8 | 53,865 | 0.3 | +3 |
| P1, $2^{32}$ | 17 | 27, 28, 4 | 16, 5, 59 | 129, 53, 135 | 5 | 28.8, 22, 21 | 6,738 | 28 | 0 |
| P1, $2^{32}$ | 18 | 24, 24, 5 | 20, 5, 110 | 157, 64, 170 | 6 | 28.8, 14, 13 | 7,930 | 5.5 | 0 |
| P1, $2^{32}$ | 19 | 25, 25, 5 | 20, 9, 117 | 259, 106, 336 | 6 | 28.8, 9, 8 | 9,356 | 12 | 0 |
| P1, $2^{32}$ | 20 | 25, 25, 5 | 30, 7, 200 | 302, 122, 336 | 6 | 28.8, 10, 8 | 11,298 | 21 | 0 |
| P1, $2^{32}$ | 21 | 24, 24, 5 | 30, 14, 209 | 526, 208, 868 | 7 | 28.8, 15, 13 | 14,258 | 11 | 0 |
| P1, $2^{32}$ | 22 | 24, 24, 5 | 30, 19, 307 | 720, 280, 868 | 7 | 28.8, 15, 13 | 17,905 | 15 | 0 |
| P1, $2^{32}$ | 23 | 23, 23, 5 | 45, 21, 386 | 1087, 412, 1487 | 8 | 28.8, 21, 19 | 24,005 | 9.3 | +1 |
| P1, $2^{32}$ | 24 | 24, 24, 5 | 60, 23, 507 | 1491, 564, 2973 | 8 | 28.8, 16, 14 | 31,697 | 26 | +1 |
| P1, $2^{32}$ | 25 | 23, 23, 5 | 70, 29, 719 | 2051, 757, 3878 | 9 | 28.8, 21, 19 | 43,619 | 17 | +1 |
| P1, $2^{32}$ | 26 | 22, 22, 5 | 85, 35, 1026 | 2922, 1050, 4068 | 10 | 28.4, 26, 24 | 60,277 | 12 | +1 |
| P1, $2^{32}$ | 27 | 22, 22, 5 | 115, 41, 1294 | 4148, 1468, 7761 | 11 | 28.7, 5, 24 | 85,048 | 15 | +1 |
| P1, $2^{38}$ | 17 | 30, 32, 4 | 8, 7, 74 | 95, 39, 97 | 4 | 34.8, 5, 5 | 6,358 | 318 | 0 |
| P1, $2^{38}$ | 20 | 32, 35, 3 | 15, 15, 134 | 318, 127, 377 | 4 | 34.7, 29, 28 | 10,556 | 2,518 | 0 |
| P1, $2^{38}$ | 22 | 28, 28, 4 | 32, 12, 391 | 542, 220, 614 | 5 | 34.8, 23, 21 | 16,648 | 367 | 0 |
| P1, $2^{38}$ | 25 | 27, 27, 4 | 56, 27, 822 | 1819, 701, 2663 | 6 | 34.8, 28, 26 | 39,160 | 372 | 0 |
| P2, $2^{32}$ | 20 | 26, 27, 9 | 45, 9, 96 | 522, 205, 859 | 14 | 28.8, 21, 18 | 25,500 | 22 | +2 |
| P2, $2^{32}$ | 22 | 25, 25, 10 | 80, 11, 191 | 1056, 408, 1752 | 16 | 28.8, 14, 11 | 36,449 | 20 | +2 |
| P2, $2^{32}$ | 24 | 24, 24, 10 | 90, 20, 389 | 2025, 755, 2603 | 18 | 28.7, 25, 22 | 57,196 | 20 | +3 |
| P2, $2^{32}$ | 25 | 24, 25, 10 | 120, 24, 467 | 2942, 1062, 4148 | 19 | 28.8, 15, 12 | 75,609 | 24 | +2 |
| P2, $2^{32}$ | 26 | 23, 23, 11 | 165, 27, 655 | 4298, 1537, 6435 | 22 | 28.8, 12, 9 | 102,496 | 16 | +4 |
| P2, $2^{32}$ | 27 | 23, 23, 11 | 187, 35, 892 | 6093, 2147, 8788 | 23 | 28.8, 13, 9 | 138,444 | 22 | +4 |

The last column concerns the Lean proofs, which certify the pin and projection errors by a looser bound than the full sum. They cover 11 sets as printed. For the other 14 they need a pin that is longer by [the number of symbols shown](../../code/short-proofs/deep-pin/lean_rows.py), which adds at most 12 bytes. The closed form of Corollary 1 would lengthen the pin by 8 to 40 bytes. With the one-element challenge of Remark 1, four of the sets would need one more symbol.

Small proofs are mostly Merkle paths, which take 3.8 of the 6.7 kB at $\nu=17$ (P1, budget $2^{32}$). At $\nu=25$ the paths take only 5.5 kB, while the columns take 18.6 kB and the pin, block fold and response 18.3 kB. Those two costs grow with $r$ and with $k$, and the witness fixes the product $rkL$. So for large witnesses the proof grows roughly as $\sqrt{W}$.

More work buys little. At $\nu=20$, raising the budget from $2^{26}$ to $2^{38}$ shortens the proof from 12.6 to 10.6 kB, while the word that the prover must stream grows from 0.4 GB to 2,518 GB.

### Where the saving comes from

The deep pin changes two things in the polynomial test, and the next table separates them. It gives expected bytes in P1, at budget $2^{32}$.

| $\nu$ | Polynomial test | With the block fold (estimate) | Pin without the block fold (Remark 4) | Deep pin | Saving | Saving at equal work | Multi-round folding (estimate) |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 17 | 7,211 | 6,910 | 6,836 | 6,738 | 6.6% | 6.6% | 12,555 |
| 18 | 8,422 | 8,243 | 8,050 | 7,930 | 5.8% | 4.0% | – |
| 19 | 10,148 | 9,632 | 9,658 | 9,356 | 7.8% | 7.8% | – |
| 20 | 12,603 | 11,922 | 11,675 | 11,298 | 10.4% | 7.2% | 20,501 |
| 21 | 15,689 | 14,813 | 15,074 | 14,258 | 9.1% | 9.1% | 25,761 |
| 22 | 20,929 | 19,192 | 19,129 | 17,905 | 14.4% | 12.3% | 28,909 |
| 23 | 27,732 | 25,360 | 26,028 | 24,005 | 13.4% | 12.1% | 33,083 |
| 24 | 37,790 | 33,962 | 34,705 | 31,697 | 16.1% | 13.1% | 37,638 |
| 25 | 51,675 | 46,145 | 48,345 | 43,619 | 15.6% | 15.5% | 44,097 |
| 26 | 71,660 | 62,190 | 67,280 | 60,277 | 15.9% | 14.7% | 48,942 |

Either idea helps alone. Up to $\nu=22$ they give similar sizes, and beyond that the block fold does more. The *saving* is that of the deep pin over the polynomial test, and across all 25 parameter sets [it runs](../../code/short-proofs/deep-pin/estimates.py) from 4.1 to 17%.

Under a fixed budget the saving is lumpy, because a smaller $a$ sometimes brings a shorter but costlier proof within reach. At $\nu=20$ the deep pin opens one column fewer, and pays with twice the tree and about five times the grinding. The [saving at equal work](../../code/short-proofs/deep-pin/equal_work.py) removes this effect, by holding the deep pin to the polynomial test's $H$, $q$ and $a$, and to no more work per position.

We sized the polynomial test on this page's grid, which moves it by at most 0.4% from the sizes on its own page. Its variant with the block fold is only a size model. It replaces the polynomial of $2k$ symbols for the last claim by $h$ and a row of $k+D'k_2$ symbols, and keeps the pole check. The pin's own share is the gain over that variant, 2.5 to 6.7% in the table. It stays between 1.9 and 7.5% [across budgets](../../code/short-proofs/deep-pin/budget_sweep.py) from $2^{28}$ to $2^{35}$, for $\nu=17,19,20,21$.

A little of that share comes from sharper counting. Theorem 1 divides by the number of small subsets of an agreement set, and the bound for the polynomial test does not. If the same division were proved there, [we estimate](../../code/short-proofs/deep-pin/averaged_baseline.py) that the test and its variant would shrink by at most 1.2%, and the pin's share in the table would be 2.5 to 6.4%.

Multi-round folding, which we size at the Johnson bound, grows more slowly with $W$. In P1 it draws level at about $\nu=25$, and at $\nu=27$ it takes an estimated 55.2 kB against our 85.0. A larger budget does not help us, since at $2^{38}$ folding already wins at $\nu=25$, with 35.2 kB against 39.2. Our lead of 1% at $\nu=25$ in the table comes from the model's even split of grinding between folds and queries: with nine tenths for the queries, [folding takes](../../code/short-proofs/deep-pin/folding_baseline.py) 43.0 kB against our 43.6. An error per fold that is linear in $n$, which [Bloemen and Garreta](https://eprint.iacr.org/2026/2930) obtain after several samples, would let folding use a smaller challenge field and shorten it further.

In P2 the crossover comes later, at $\nu=27.8$ by interpolation. These are the P2 sizes in kB, at budget $2^{32}$.

| $\nu$ | 20 | 22 | 24 | 25 | 26 | 27 | 28 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| The deep pin | 25.5 | 36.4 | 57.2 | 75.6 | 102 | 138 | 196 |
| The polynomial test | 26.8 | 39.7 | 66.1 | 88.2 | 119 | 163 | 231 |
| The polynomial test with the block fold (estimate) | 26.1 | 37.7 | 61.5 | 79.5 | 107 | 143 | – |
| Multi-round folding (estimate) | 50 | 78 | 106 | 122 | 145 | 167 | 189 |

### How much slack is left

How much could a sharper analysis of the same protocol save? [We compute](../../code/short-proofs/deep-pin/certify.py) the slack in two places. As in Theorems 3 and 4, we limit only the attacker's oracle queries, and allow it unlimited computation.

The first is the agreement $a$. Suppose that a cheating prover commits to a random word. At each position, a response has to match the two values $\gamma^{(l)}(\mathrm{qu}(x,v_x))$. These pairs are then independent, and uniform wherever the map from the column to the pair has rank 2. So the mean number of pairs of a response and a set of $a'$ positions on which it agrees is $\binom{n}{a'}Q^{-2(a'-d)}$. In the running example this stays above 1 up to $a'=327$, and our $a$ is 336. If we take the mean as a heuristic guide, our bound for the last round is loose by only 0.2 to 4.7 bits in P1, and 0.4 to 7 bits in P2.

Finding such a response would take list decoding, like the strategy in Lemma 4.4 of [Fenzi and Sanso](https://eprint.iacr.org/2025/2197). But even the efficient strategy of Remark 3(b), which heuristically reaches $k$ positions, falls only 3 to 11 bits short of our bound in P1, and 10 to 16 bits in P2.

The second is the pin, which is 2.5 to 11.6 times as long as the lower bound of Proposition 1. The birthday bound doubles its length, so one might hope to halve it. But the last term of $`\varepsilon_{\mathrm{pin}}`$, which pays for split bases, needs 71 to 87% of the pin on its own. Removing the birthday factor would therefore save at most 0.8 to 3.7% of the proof, or 159 bytes in the running example. A larger gain needs a better bound on split bases too. If the pin could be brought all the way down to the length of Proposition 1, the proof would be 3 to 13% shorter, by the pin's share of the proof and that ratio.

### A prototype

[Our prover and verifier](../../code/short-proofs/deep-pin/prover) follow the oracle proof and the format above, with uniform $\varphi$ and $D'=D$. They round $t$ up to the next number coprime to $L$, which adds one or two symbols to four of the sets below. The oracles are BLAKE3 under one key each, and a long challenge is read from its extendable output, at 64 bytes per call ([keyed modes](../../conventions.md#hashes)). The statement is knowledge of a BLAKE2s preimage that nearly fills the witness, at 15,392 bits for each block of 64 bytes.

The same program runs the polynomial test, with the parameter sets of its own page, of which the one for $\nu=26$ exceeds the program's limit of $\kappa\le 128$. The table has the P1 sets at budget $2^{32}$, [measured](../../code/short-proofs/deep-pin/prover/time.out) on one core of a Xeon Platinum 8488C. Every proof has exactly the length of its formula. Sizes count the paths at their mean length, and proving times count the last grinding at its mean. Each time is a median of three runs, so the parts need not add up to the total.

| $\nu$ | Deep pin, bytes | Proving: tree, last grinding, rest | Proving | Verifying | Polynomial test, bytes | Proving | Verifying |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 17 | 6,723 | 11.7, 8.1, 0.1 | 20 s | 2 ms | 7,211 | 22 s | 2 ms |
| 20 | 11,285 | 9.0, 8.3, 0.1 | 17 s | 15 ms | 12,612 | 3.9 s | 14 ms |
| 21 | 14,250 | 4.0, 8.2, 0.1 | 12 s | 28 ms | 15,713 | 8.6 s | 27 ms |
| 22 | 17,897 | 6.3, 8.3, 0.3 | 15 s | 55 ms | 21,009 | 7.2 s | 53 ms |
| 23 | 23,996 | 4.6, 8.3, 0.6 | 14 s | 0.11 s | 27,738 | 10 s | 0.11 s |
| 24 | 31,695 | 10.9, 8.2, 1.2 | 20 s | 0.22 s | 37,776 | 12 s | 0.21 s |
| 25 | 43,613 | 8.6, 8.4, 2.9 | 20 s | 0.43 s | 51,675 | 18 s | 0.43 s |
| 26 | 60,275 | 7.6, 6.3, 7.8 | 21 s | 0.87 s | – | – | – |

The tree takes 57 to 73% of the time that the cost model charges for it. The last grinding takes twice what the model charges, because BLAKE3 spends two calls on each nonce of the long input of $`\mathsf{H}_R`$. That accounts for 3 to 4 s of each proving time. The prover streams the word, and needs under 30 MB up to $\nu=22$ and 355 MB at $\nu=26$.

The last part of the prover's time is work that the budget leaves out. Steps 3 to 5 are linear in $W$, just as in the polynomial test. The pin and the residue add $k$ sequential products in $K_0$, and $rk(t+D'k_2)$ products in $F$.

On these sets the verifier takes 13 to 15 ns per witness bit, as it does in the polynomial test, because the linear work dominates. Here that work runs a hash circuit backward, and an index with no such structure would cost more. Checking a column takes $\eta(t^2+r(t+D'k_2))$ schoolbook products in $F$ at most, which makes $10^8$ for all the columns at $\nu=25$.

### The verifier in a circuit

The verifier expands $(r+1)t+\eta(t+D'k_2)$ symbols of challenge. At budget $2^{32}$ and $\nu\le 26$ that is $1.0W$ to $1.7W$ bits, against $0.55W$ to $0.9W$ for the polynomial test. With BLAKE3, this alone would keep the argument from recursing. In the running example, [we count](../../code/short-proofs/deep-pin/estimates.py) about 6,900 compressions of 10,416 AND gates each in a circuit for the verifier, at 256 bits of output per call, and 6,000 of them are for the challenges. That is $68W$ gates. Taking $\varphi$ as powers of a second element would cut the 6,000 to 125, but add 200 products in $K_0$, or about $270W$ gates by Karatsuba multiplication.

Even with a uniform $\varphi$, the arithmetic costs more than the hashing. The columns' inner products with $\varphi$ and $\psi$ alone take $qr(t+D'k_2)$ products in $F$, which is 404,400 here. An unstructured index also needs a product in $K$ for each constraint. Even at the lower bounds of $2L-1$ and $2\kappa-1$ gates per product, these add $19W$ and $249W$. So we estimate that a circuit needs over $300W$ gates to check a proof about $W$ bits.

## What a wrap can gain

A wrap has to hash the proof that it checks, and hashing costs witness bits. With one bit for each AND gate, a BLAKE3 compression takes in 64 bytes and costs 10,416 bits, or 163 for each byte. So the $2^{20}$ bits of our running example can check a proof of at most 6.4 kB, which they would replace by one of 11.3 kB. We restate the general bound, Proposition 1 of [the page on the polynomial test](ligero-polynomial-challenges.md).

**Proposition 2 (the witness of a wrap).** Let the relation check an inner proof of $\mathsf{B}$ bytes with calls to a compression function. Suppose that every byte is assigned to a call, and that each call takes at most $\mathsf{b}$ of the bytes and has $\mathsf{w}$ witness bits of its own. Then $W\ge\mathsf{wB}/\mathsf{b}$.

*Proof.* With $\mathsf{c}$ calls, $\mathsf{B}\le\mathsf{bc}$ and $W\ge\mathsf{wc}$. ∎

So a wrap can gain only if its own length is below $\mathsf{b}W/\mathsf{w}$ bytes. [Interpolating](../../code/short-proofs/deep-pin/estimates.py) our P1 sizes at budget $2^{32}$, a wrap of a BLAKE3 proof breaks even at $\nu=21.2$, or 15 kB. If each call takes only $\mathsf{b}=32$ new bytes, as on a Merkle path, it breaks even at $\nu=22.8$, or 23 kB. That leaves a window between the break-even point and $\nu=25$, where multi-round folding takes over.

A realistic P1 wrap misses the window. Once the inner verifier's field arithmetic is counted, [the same page](ligero-polynomial-challenges.md#the-size-of-a-real-wrap) estimates it at $2^{25}$ to $2^{26.5}$ bits. The deep pin would take 44 to 72 kB, against an estimated 44 to 52 kB for folding. Recursion does about as well as folding: a prototype of [our recursive BLAKE3 proofs](blake3-leaf-proof.md) reaches 51.8 kB after two wraps, with 3.3 s of proving for both and 15 ms of verification. The deep pin is longer than that from $\nu=25.5$.

P2 is kinder to the deep pin. With BLAKE2b, where $\mathsf{w}$ is 36,288, a wrap breaks even at $\nu=23.9$ for $\mathsf{b}=128$, or at $\nu=26.4$ for $\mathsf{b}=48$. A realistic wrap has an estimated $2^{27.6}$ bits, just below the crossover. The deep pin would take about 171 kB, against an estimated 180 kB for folding, with a verifier that is linear in those bits. The P2 variant of the recursive proofs, which their theorems do not cover, reaches 216 kB.

The small parameter sets become useful in a wrap that commits to fewer bits than its circuit has gates, and checks the other gates by sumchecks. [The tower of hidden Keccak layers](../recursion/keccak-layer-tower.md) does this, and gives its assumptions and its sizes. Its Section K carries its theorems over to the deep pin.

## Related work

The pin is the out-of-domain sample that [Ben-Sasson, Goldberg, Kopparty and Saraf](https://eprint.iacr.org/2019/336) introduce in DEEP-FRI. In STIR, [Arnon, Chiesa, Fenzi and Yogev](https://eprint.iacr.org/2024/390) bound the probability that such a sample confuses two members of a list by roughly $\ell^2$ times the degree over the field size, for a list of any size $\ell$ (their Lemma 4.5). Statement (a) of Theorem 1 is that lemma for an exponential list of fractions. The same authors' [WHIR](https://eprint.iacr.org/2024/1586) and the DeepFold of [Guo et al.](https://eprint.iacr.org/2024/1595) also make a commitment binding in this way. [Bloemen and Garreta](https://eprint.iacr.org/2026/2930), and [Frolov, Thaler, Yogev and Zheng](https://eprint.iacr.org/2026/3053), take several samples in place of a long one, and the latter reach beyond the Johnson bound with a number of samples logarithmic in the size of the list.

The LiftWHIR of [Zhang et al.](https://eprint.iacr.org/2026/1561) is close to our protocol in shape. It tests interleaved rows, their out-of-domain values and the evaluation claim under one random combination, over a large field and with one value for each row. Lists appear in two other commitments as well. In RedShift, [Kattis, Panarin and Vlasov](https://eprint.iacr.org/2019/1400) separate a setup polynomial from the rest of its list by one point, and in Vortex, [Belling, Soleimanian and Ursu](https://eprint.iacr.org/2024/185) treat Ligero as a commitment to a list.

The block fold is from MERCURY, where [Eagen and Gabizon](https://eprint.iacr.org/2025/385) write $f=\sum_cX^cf_c(X^{k_2})$, reduce it modulo $X^{k_2}-\zeta$, and compare the result with $h(\zeta)$. Lemma 4 is their fold with packed witnesses and fractions. The evaluation gadget of our [seeded pin](seeded-polynomial-pin.md) has the same shape.

Our counting has several relatives. Feneuil and Rivain take plain union bounds over agreement sets, in [threshold computation in the head](https://eprint.iacr.org/2023/1573) and in [SmallWood](https://eprint.iacr.org/2025/1085). In Lemma 3(a), and in event 1 of the proof of Theorem 1, we count small test sets and divide by their number inside an agreement set. This is the argument of the circuit-incidence bound of [Jo](https://eprint.iacr.org/2026/1432) (Theorem 4.2), and [Chojecki](https://eprint.iacr.org/2026/1463) gives bounds of the same kind. [Okamoto](https://eprint.iacr.org/2025/1712) studies proximity through the rank of syndromes. Decoding an interleaved word by rank goes back to [Metzner and Kapturowski](https://doi.org/10.1109/18.53757) (IEEE Transactions on Information Theory, 1990).

The late extractor is a case of the relaxed round-by-round knowledge that [Bünz, Chiesa, Fenzi and Wang](https://eprint.iacr.org/2025/753) introduce, also to extract without an efficient decoder. [Chiesa, Di, Hu and Zheng](https://eprint.iacr.org/2025/2166) show that this notion is enough against quantum queries.

To these ideas the deep pin adds the projection of extension-field quotients to rows over $F$, the rank lemma with its term $D'$ for a false claim, and the weighting of survivors. [Our standalone proof of a payment](standalone-leaf-proof.md) goes on to add masks, for zero knowledge.

## Lean and tests

[The Lean proofs](../../lean/short-proofs/deep-pin) cover Theorem 1 with the lemmas that it uses (`deep_pin_sound`), both for uniform $\varphi$ and for the challenge of Remark 1. Their conclusion is that each $y_0$ singles out one fraction, as in the last sentence of Corollary 1. They draw $\xi$ among the elements of degree $t$, and take the weights as finite sums. Two constants are larger, with $2\mu$ and $n^2/2$ in place of $1.62\mu$ and $\binom{n}{2}$.

They also prove Lemma 4 (`fold_step`), and completeness and Theorem 2 for a close variant of the oracle proof (`dp_wins`, `dp_r1cs_sr`), against a prover that may resume from any transcript it has reached. The variant writes the descent with traces, takes a minimal polynomial for $\bar{p}$, draws $\zeta$ among the elements of degree $D'$ and the positions as a set of $q$, and grinds whole numbers of bits. If the verifier drops either check on $h$, a statement with no witness is accepted by a prover that only does the grinding (`dpM_broken`); in the running example, $2^{40}$ moves succeed with probability at least $1/2$ (`dp_running_broken`). A pin with $\varphi=0$ fails the conclusion of Theorem 1 (`no_pin_fails`).

For each of the 25 parameter sets, Lean proves that the pin and projection errors are at most $2^{-129}$ in P1 and at most $2^{-257}$ in P2, taking $\varphi$ uniform and the extra symbols as given in the table. The running example is formalized through every one of its rounds: the fields are constructed in Lean, and the descent is any one that is complete and sound round by round, with error at most $1/|K|$ per round before grinding, such as the one that Lean builds along the tower of fields (`towerDescent`). The result is completeness together with a knowledge error of $2^{-128.5}$ per move (`dp_running`). The example's final round grinds 29 bits, rounding up the table's 28.8. The formalization omits the closed form of Corollary 1, the two propositions, the non-interactive argument and the costs.

[The tests](../../code/short-proofs/deep-pin) of the lemmas use tiny fields, without Merkle trees or grinding. Enumerating challenges and answers over $`\mathbb{F}_4`$ and $`\mathbb{F}_8`$, for twelve small shapes, violates no bound of Theorem 1. Single terms reach 0.99 of their bounds, though $`\varepsilon_{\mathrm{pin}}`$ as a whole is loose at that size. Planted sets over $`\mathbb{F}_{16}`$ satisfy Lemma 2 and attain both of its rank bounds, and a test over $`\mathbb{F}_2`$ attains the bound for the fold round. In complete runs over $`\mathbb{F}_{16}`$, on honest words and on words with two corrupted columns, the extractor recovers the rows whenever $\xi\notin F$ and $\zeta$ has degree $D'$. When the honest prover is run on 288 false statements, 2 pass, as fields so small allow. The full prover and verifier are [tested](../../code/short-proofs/deep-pin/prover/test.out) on short words with little grinding. They accept honest proofs, and refuse every one of 5,429 altered proofs and 65 proofs for false witnesses or statements, as well as proofs that skip the grinding of a round.
