# Naming Reed–Solomon rows by a random modulus

Many [hash-based proofs](../../06-short-proofs.md) begin with a commitment to a table whose rows should be Reed–Solomon codewords, and end with the verifier opening a few columns. The less agreement with codewords the soundness proof needs, the fewer columns have to be opened. But at low agreement one table may be close to a great many candidates, and we want the prover to choose among them before the rest of the proof begins. How little can it send to make that choice?

Here it sends a fingerprint: a random combination of the rows, reduced modulo a random polynomial. We prove that, except with small probability, the fingerprint *names* at most one candidate (Theorem 1). Checking it takes no further message, because the polynomial that proves the final claim about the rows can test the fingerprint too. This turns an inner protocol that is sound for polynomial rows, and ends in a linear claim about them, into a round-by-round proof of knowledge (Theorem 2). Both theorems concern the interactive oracle proof (IOP), before any hashing, and hold against provers of unlimited power. A few random rows hide what the test adds to the transcript, provided that the prover refuses certain rare challenges (Lemma 4).

For rows of degree below $k$ on $2^{16}$ points, and a worst round error of about $2^{-111}$ before grinding, our three main parameter sets need agreement on $1.35k$ to $1.5k$ points. The Johnson bound, where the usual analyses stop, is $2.2k$ to $3.2k$. The [polynomial-multiplier test](reed-solomon-polynomial-multipliers.md), which combines the rows with random polynomials, reaches a similar agreement by sending the combination whole. Our messages are still linear in $k$, but in a proof for a shielded payment the fingerprint takes 13.7 kB where the whole combination takes 60. We compute a proof of 314 kB, against 349 to 363 kB with that test tuned alike.

## 1. The idea

Suppose that a prover without a witness cannot make its messages fit as many as $A$ of the $n$ columns. Then each random column that the verifier opens is worth $\log_2(n/A)$ bits of soundness. The proximity-gap theorems of [Ben-Sasson et al.](https://eprint.iacr.org/2020/654) bring $A$ down to about the Johnson bound, $\sqrt{kn}$. Our running example has $n=65{,}536$ and $k=13{,}312$, with symbols in a field $B$ of size $Q=2^{16}$. At the Johnson bound a column is worth about 1.1 bits. We reach $A=18{,}190$, where it is worth 1.85.

**A long out-of-domain sample.** Write $U(x)$ for the committed column at the point $x$, and $f=(f_i)$ for the polynomials that the rows should be. The familiar way to make the prover choose is to pick a point $\xi$ and multipliers $\psi_i$ in a large field $K$, and to ask for $y=\sum\psi_if_i(\xi)$. If the list of candidates is short, then probably no two of them give the same $y$. The verifier checks the answer by testing that the quotient $(\psi\cdot U(x)-y)/(x-\xi)$ is a polynomial of low degree.

Below the Johnson bound our count of candidates is exponential, and one element of $K$ is far too short to tell them apart. But to evaluate at $\xi$ is to reduce modulo $X-\xi$, and we can as well reduce modulo a random polynomial $M$ of high degree, 854 in the example. The multipliers must grow with it, and become random residues modulo $M$. For honest rows the quotient $(\psi\cdot U(x)-y)/(x-X)$ is still a polynomial in $x$. Its values now lie in the ring $K[X]/M$, so it is much too large to send. Instead, once $y$ is fixed, the verifier picks a random linear map $\pi$ from that ring to a single symbol, and tests only the projection.

**One response for two jobs.** The inner protocol, typically a sumcheck, ends in a linear claim about the rows. We arrange for that claim to be read from a combination $\sum a_if_i$ modulo a second random polynomial $m$, which is drawn late. That leaves the multiples of $m$ free to carry something else, so the prover sends the single polynomial

```math
z=\sum_ia_if_i+m\cdot(\text{the projected quotient}).
```

The verifier reads the claim from $z$ modulo $m$, and checks the displayed equation at each column that it opens.

**The candidates are fractions.** Such a test cannot force the rows to be close to polynomials. Take a single row $U(x)=1/(x-b)$, with any value at $b\in B$. Away from $b$, it agrees with no polynomial of degree below $k$ at more than $k$ points. The prover answers $y=\psi/(X-b)$, and the quotient works out to $-y/(x-b)$. So the response should be

```math
z=\frac{a-m\,\pi(y)}{X-b},
```

which is a polynomial whenever $a(b)=m(b)\pi(y)$. That is one linear condition on $\pi$. For almost every $M$ and $\psi$ it holds with probability $2^{-16}$, far too often to ignore, and then the row passes at every point other than $b$. So what $y$ names is a vector of fractions with a common denominator. That is enough, because the prover is still bound to one object before the inner protocol starts, and we can take the polynomial parts of the fractions as the witness.

**Why only one is named.** Some response fits a given set of points only if $\pi$ meets a number of independent linear conditions, which we call the *cost* of the set. For the row $1/(x-b)$, a large set that avoids $b$ has cost 1. A set of cost $\nu$ passes with probability at most $Q^{-\nu}$, so a union bound disposes of all sets whose cost exceeds a cutoff $r$. A cheaper set of $A$ points yields a fraction with fingerprint $y$. Different fractions share a fingerprint so rarely that, for each $y$, all but one of its fractions are together unlikely to pass. Suitably weighted, there are about $Q^r$ fractions to consider, and we pay for every pair. This is why $y$ needs a little over $2r$ symbols, about $2.1r$ at our parameters.

## 2. The test

Let $B\subset K$ be finite fields, with $|B|=Q$, $|K|=q=Q^c$ and $c\ge 2$. The running example has $c=8$, so $q=2^{128}$. The domain $\mathcal{D}\subseteq B$ has $n$ points. The $w$ *rows* are an arbitrary function $U:\mathcal{D}\to B^w$, fixed before anything is drawn. The other parameters are these.

| Parameter | Meaning | Running example |
| --- | --- | --- |
| $k\ge 1$ | Honest rows have degree below $k$ | 13,312 |
| $s\ge 1$ | Degree of the modulus $M$ | 854 |
| $\delta\ge 1$ | Degree of the late modulus $m$ | 1,024 |
| $\mathsf{d}\ge 1$ | Degree of the multipliers in their seeds | 256 |
| $A\le n$ | Points of agreement | 18,190 |
| $r\ge 0$ | Cutoff between cheap and costly sets | 3,195 |
| $1\le j_0\le A$ | The named fraction may miss $j_0-1$ agreeing points | 34 |
| $\epsilon'>0$ | Error allowed for the fractions that are not named | $2^{-113.4}$ |

Responses will have degree below $d=k+\delta$. For a set $S$ of points, $`Z_S=\prod_{x\in S}(X-x)`$.

Uniform multipliers would take $s$ elements of $K$ for every row, so we derive them from seeds. A $B$-basis $`(\kappa_l)_{l<c}`$ of $K$ packs up to $c$ rows into one row over $K$, called a *group*. The rows carry distinct labels $(g,l)$, where $g\ge 0$ is the group. Each group $g\ge 1$ has its own nonconstant monomial $`\mathrm{mon}_g`$ of degree at most $\mathsf{d}$, for example $\alpha^g$. Group 0 will hold the masks of Section 5. Fix also polynomials $X_j\in B[X]$ of degree $j$, for example $X^j$.

1. **Sample.** The verifier draws a monic $M\in K[X]$ of degree $s$ and seed vectors $`\alpha_0,\ldots,\alpha_{s-1}`$ over $K$, all uniformly. The multipliers lie in $\mathcal{R}=K[X]/M$, which need not be a field. They are $`\psi_{0,l}=\kappa_l`$ and, for $g\ge 1$, $`\psi_{g,l}=\kappa_l\sum_j\mathrm{mon}_g(\alpha_j)X_j`$.
2. **Answer.** The prover sends $y\in\mathcal{R}$. The honest answer is $\psi\cdot f=\sum\psi_if_i$.
3. **Late challenges.** The verifier draws $m$ from a fixed family of pairwise coprime monic polynomials of degree $\delta$ over $B$, all of whose factors have degree divisible by $c$. Its distribution is fixed before the sample, is independent of everything so far, and gives each $m$ probability at most $\gamma$. Then $`a\in B[X]_{\le\delta}^w`$ is fixed, in any way. Last, the verifier draws a uniform $B$-linear map $\pi:\mathcal{R}\to B$, independent of all this.
4. **Response.** The prover sends $`z\in B[X]_{<d}`$.

The response *agrees* at a point $x$ if $M(x)\ne 0$ and

```math
z(x)=a(x)\cdot U(x)+m(x)\,\pi\,\mathrm{qu}(x),\qquad\text{where}\quad\mathrm{qu}(x)=(x-X)^{-1}\big(\psi\cdot U(x)-y\big)\in\mathcal{R}.
```

For an honest prover, $\mathrm{qu}(x)=\sum\psi_i(f_i(x)-f_i)/(x-X)$ has degree below $k-1$ in $x$. So $`z=a\cdot f+m\,\pi\,\mathrm{qu}`$ is a response, and it agrees everywhere off the roots of $M$.

The sample has one job, which is to give different vectors of polynomials different fingerprints. We need this up to degree $J=d+\delta+2r$.

**Lemma 1 (collisions).** For $0\ne N\in B[X]^w$ of degree at most $J$, the probability over the sample that $\psi\cdot N=0$ in $\mathcal{R}$ is at most

```math
\mathrm{col}=(\mathsf{d}/q)^s+\binom{J+s-1}{s}q^{-s}.
```

*Proof.* The packed polynomials $`\hat{N}_g=\sum_l\kappa_lN_{g,l}`$ are not all zero. Before reduction modulo $M$, the combination is $`\hat{N}=\hat{N}_0+\sum_jX_j\sum_{g\ge 1}\mathrm{mon}_g(\alpha_j)\hat{N}_g\in K[X]`$. If $`\hat{N}_g=0`$ for all $g\ge 1$, then $\hat{N}\ne 0$. Otherwise let $i$ be the largest degree among those $`\hat{N}_g`$. The coefficient of $X^{i+j}$ in $\hat{N}$ is a nonconstant polynomial of degree at most $\mathsf{d}$ in $\alpha_j$, plus terms free of $\alpha_0,\ldots,\alpha_j$. Going down from $j=s-1$ with the Schwartz–Zippel bound shows that $\hat{N}=0$ has probability at most $(\mathsf{d}/q)^s$. A nonzero $\hat{N}$ has degree below $J+s$, so at most $\binom{J+s-1}{s}$ of the $q^s$ moduli divide it. ∎

The errors of the test are stated through

```math
\mathsf{b}(\nu)=\binom{n}{d+\nu}\Big/\binom{A-\nu}{d}.
```

This is the price of a union bound over sets of $d+\nu$ points, discounted because a successful prover must pass on many of them at once. Put also $\bar{A}=A-d$, $i_0=\bar{A}-r$ and $i_c=c\lceil i_0/c\rceil$.

**Theorem 1 (naming).** Let $i_0\ge 2c$, that is, $A\ge d+r+2c$, and put

```math
\epsilon_1=\mathrm{col}\cdot\Big(\frac{Q}{(Q-1)\epsilon'}\sum_{\nu=1}^{r+1}\mathsf{b}(\nu)\Big)^2,\qquad\epsilon_2=Q^{-r-1}\mathsf{b}(r+1)+\epsilon',
```

```math
\epsilon_{-}=\binom{n}{j_0}Q^{-j_0},\qquad\epsilon_{+}=\frac{1}{q}+\gamma\big(1+\lfloor(r+\delta)/i_c\rfloor\big).
```

Outside a set of samples that is fixed by $U$ and has density at most $\epsilon_1$, each answer $y$ names, before the late challenges are drawn, at most one pair $`(D^{*},P^{*})\in B[X]^{1+w}`$ with $`D^{*}\ne 0`$, together with an $\mathcal{R}$-valued polynomial $\Xi$. With $`p=\max(\deg D^{*},\deg P^{*}-k)`$, the following hold.

- If no pair is named or $p\ge 2c$, then except with probability $`\epsilon_2+\epsilon_{+}`$ over the late challenges, no response agrees at $A$ points.
- If $`p<2c`$, then except with probability $`\epsilon_2+\epsilon_{-}`$ over the late challenges, every response $z$ that agrees at $A$ or more points has $`D^{*}U=P^{*}`$ at all but at most $j_0-1$ of the points where it agrees, and satisfies

```math
D^{*}z=a\cdot P^{*}+m\,\pi\,\Xi.\qquad(*)
```

So, outside these errors, a response can agree at $A$ points only if the rows equal the fractions $`P^{*}/D^{*}`$ at nearly all of them. The fractions are nearly polynomials, with a denominator of degree at most 15 in the running example. And $`(*)`$ says that $z$ is exactly what the honest formula gives for them.

## 3. Proof of Theorem 1

Delete the roots of $M$ from $\mathcal{D}$. From here on we use only two facts about the sample: the bound $\mathrm{col}$, and that $x-X$ is a unit of $\mathcal{R}$ at the points that remain.

Fix $y$, $m$ and a set $S$ of $d+j$ points. We say that $S$ *passes* if some response agrees on all of it. Think of $`V_S=B[X]_{<j}`$ as a space of trial denominators. For $D\in V_S$, let $P_D$ interpolate $DmU$ on $S$, and put

```math
\partial D=\psi\cdot P_D-Dmy\in\mathcal{R}.
```

The *fraction* of a nonzero $D$ is $P_D/(Dm)$. With denominators cleared, it matches $U$ on $S$, and $\partial D=0$ says that its fingerprint is $y$. The map $\partial$ is $B$-linear. Its rank is the *cost* of $S$, and we write $\ker S$ for its kernel.

### (a) Duality

The parity checks of $`B[X]_{<d}`$ on $S$ are the vectors $`D(x)/Z'_S(x)`$ with $D\in V_S$. Since $`\deg Dm<|S|`$, Lagrange's formula gives

```math
\sum_{x\in S}\frac{D(x)\,m(x)\,\mathrm{qu}(x)}{Z'_S(x)}=-Z_S^{-1}\partial D.
```

So passing is either impossible or prescribes $\pi$ on the subspace $Z_S^{-1}\partial V_S$. It has probability at most $Q^{-\mathrm{cost}}$, whatever $a$ is.

For $T\subseteq S$, multiplication by $`Z_{S\setminus T}`$ embeds $V_T$ in $V_S$, and preserves the images $Z^{-1}\partial D$, the kernels and the fractions. If $S_0\subseteq S$ has $d$ points, the lines $`V_{S_0\cup x}`$ for $x\in S\setminus S_0$ span $V_S$. Choosing lines with independent images shows that, for every $\nu$ up to the cost of $S$, any $d$ points of $S$ lie in a subset $T_0\subseteq S$ of size $d+\nu$ and cost $\nu$.

A large set therefore has many small subsets that show its cost. The next lemma counts them.

**Lemma 2 (deletion).** Let a family of subsets of an $A$-set $S$ contain $S$ and be closed under supersets. Suppose that any $d$ points of a member lie in a member inside it of size at most $d+l$, where $d+l\le A$. Then at least $\binom{A-l}{d}$ members have size $d+l$.

*Proof.* Take a member $S_1$ with $|S_1|>d+l$, and call a point essential if deleting it leaves the family. Essential points lie in every member inside $S_1$. There are at least $d$ other points, since otherwise a small member through all of them would be $S_1$ itself. A small member through $d$ of them contains every essential point too, so at most $l$ points are essential. Deleting one point at a time from $S$, we can thus reach size $d+l$ within the family in at least $(A-l)\cdots(d+1)$ ways, and each set ends at most $(A-l-d)!$ of these. ∎

### (b) High cost

By Lemma 2, an $A$-set of cost above $r$ contains at least $\binom{A-r-1}{d}$ sets of size $d+r+1$ and cost $r+1$. If it passes, so do they all. The expected number of such sets that pass, in the whole domain, is at most $\binom{n}{d+r+1}Q^{-r-1}$. By Markov's inequality, some $A$-set of cost above $r$ passes with probability at most $Q^{-r-1}\mathsf{b}(r+1)$.

### (c) Naming

An $A$-set of cost at most $r$ has a nonzero kernel, since $`r<\bar{A}`$, and so it offers fractions with fingerprint $y$. We weigh each fraction by how much it could help the prover, averaged over $m$, and name the heaviest.

An *item* for $y$ is a pair $(m,T)$ in which $T$ has size $d+\nu+1$ and cost exactly $\nu$, for some $\nu\le r$. Its kernel is a line, so it has one fraction. Its *weight* is $`\Pr[m]\,Q^{-\nu}/\binom{A-\nu-1}{d}`$. Two items for the same $y$ with distinct fractions $P/(Dm)$ and $P'/(D'm')$ give a collision: the vector $N=DmP'-D'm'P$ is nonzero, has degree at most $J$, and satisfies $\psi\cdot N=0$.

Items depend on the sample, so we apply Lemma 1 to a larger collection that does not. Consider all triples $(m,T,\text{a line of }V_T)$ over the whole domain of $n$ points, roots of $M$ included, with the same sizes and weights. They and their fractions are fixed by $U$, and together they weigh less than $`\frac{Q}{Q-1}\sum_{\nu=0}^{r}\mathsf{b}(\nu+1)`$. Weigh an ordered pair of triples by the product, and call the sample bad if the pairs with $N\ne 0$ and $\psi\cdot N=0$ weigh $\epsilon^{\prime 2}$ or more. By Lemma 1 and Markov's inequality, this has probability at most $\epsilon_1$.

Now take a good sample and any $y$. Let $`\varphi^{*}`$ be the fraction whose items have the largest total weight $`W^{*}`$, with ties broken in a fixed order, and let $W^{-}$ be the weight of all other items. The pairs of items with distinct fractions weigh at least $`(W^{*}+W^{-})W^{-}`$, so $`W^{-}<\epsilon'`$. If there is no item, nothing is named.

It remains to turn weight into probability. Let an $A$-set $S$ have cost $\nu\le r$ and a kernel vector whose fraction is not $`\varphi^{*}`$ (any fraction, if nothing is named). Its subsets that have cost $\nu$ and such a vector are closed under supersets. In one of them, $S_1$, take $T_0$ through any $d$ points, as in (a). Then $\ker T_0=0$, and for each other point $x$ of $S_1$, $\ker(T_0\cup x)$ is a line with $D(x)\ne 0$. These lines are independent, so by dimension they span $\ker S_1$. The vectors of fraction $`\varphi^{*}`$, together with 0, form a subspace, so one of the lines lies outside it.

Lemma 2 therefore applies with $l=\nu+1$: if $S$ passes, so do $\binom{A-\nu-1}{d}$ items of cost $\nu$ whose fraction is not $`\varphi^{*}`$. By Markov's inequality and the choice of weights, some such $S$ passes with probability at most $W^{-}$. Together with (b), this accounts for $\epsilon_2$.

### (d) The named fraction

Write $`\varphi^{*}=P_0/D_0`$ in lowest terms. Since $\mathcal{R}$ may have zero divisors, canceling a common factor may have spoiled the fingerprint, and we restore just enough of it. Let $G$ generate the ideal $`\{f\in B[X]:f\,(\psi\cdot P_0-D_0y)=0\}`$, and put $`(D^{*},P^{*})=G\,(D_0,P_0)`$ and

```math
\Xi(x)=(x-X)^{-1}\Big(\psi\cdot\big(P^{*}(x)-P^{*}\big)-\big(D^{*}(x)-D^{*}\big)y\Big).
```

This is a polynomial in $x$ of degree below $k+p$. Call a point *fitted* if $`D^{*}U=P^{*}`$ there. The ideal is not zero, since an item of $`\varphi^{*}`$ puts its cofactor there. If $G$ had a root $x$ in the domain, $G/(X-x)$ would lie in the ideal too, because $x-X$ is a unit. So $G$ has no such root, and $D_0$ and $P_0$ have no common root. So at a fitted point $`D^{*}(x)\ne 0`$, and $`D^{*}(x)\,\mathrm{qu}(x)=\Xi(x)`$.

Call a set *whole* if all its nonzero kernel vectors have fraction $`\varphi^{*}`$. Each of them then satisfies $`(Dm,P_D)=f\,(D^{*},P^{*})`$ for some polynomial $f$. Let a whole set have size $d+j$, let $E$ be its unfitted points, and put $`m_1=\gcd(m,D^{*})`$. Then $`\deg f<j+\delta-p`$, and $`Z_E\,m/m_1`$ divides $f$. This bounds the dimension of the kernel, and gives

```math
\mathrm{cost}\ge\min\big(j,\ p+|E|-\deg m_1\big).
```

In words, the prover pays for the fraction's excess degree $p$, except where $m$ cancels it, and for each point that the fraction misses. Applied to an item of $`\varphi^{*}`$, the bound shows that $p\le r+\delta$.

After (b) and (c), only whole $A$-sets $S$ of cost at most $r$ are left, and they have $p+|E|-\deg m_1\le r$. If $p\ge 2c$, call $m$ bad if $\deg m_1\ge i_0$ or $\deg m_1>p/2$. The $m_1$ of different $m$ are coprime divisors of $`D^{*}`$ with degrees divisible by $c$, so at most $\lfloor(r+\delta)/i_c\rfloor+1$ moduli are bad. If $m$ is not bad, or if $`p<2c`$, then $`\deg m_1<i_0`$, and so $|S\setminus E|>d+p$. For a response that agrees on $S$, the two sides of $`(*)`$ have degree at most $d+p$ and are equal on $S\setminus E$. Hence $`(*)`$ holds, and the response agrees at every fitted point of the domain.

Suppose that $p\ge 2c$. Choose one of the remaining sets $S$, depending only on $y$ and $m$. If any of them passes, then so does this $S\setminus E$, which has cost at least $p/2\ge c$. That has probability at most $1/q$, and with the bad moduli it gives $`\epsilon_{+}`$.

Suppose that $`p<2c`$, and that a response agrees at $A$ or more points, among them a set $E'$ of $j_0$ unfitted ones. Then $E'$ extends to an $A$-set that passes, which must be one of the remaining sets. For each $E'$ that lies in a remaining set, choose one such $S$ before $\pi$ is drawn. The response agrees on $(S\setminus E)\cup E'$, which has cost at least $j_0$. A union bound over $E'$ gives $`\epsilon_{-}`$. ∎

**Remark.** The theorem also holds with $c$ in place of $2c$, and asks then only for $i_0\ge 1$. If $`p<c`$, then $m_1=1$. If $p\ge c$, replace the condition $\deg m_1>p/2$ by $`p-\deg m_1<c`$. At most one $m$ meets it, since two such $m_1$ would each have degree at least $\max(c,p-c+1)$, with a sum above $p$. Our parameters and the Lean proof use $2c$.

## 4. From the test to a proof of knowledge

### Column knowledge

We aim at a form of round-by-round knowledge in which the witness can be decoded from part of the oracle. It is Definition 1 of [the ledger theorem with no random oracle in any circuit](../systems/ledger-theorem-no-oracle.md).

Take an IOP that sends one oracle and then messages in the clear, and whose last challenge names the columns to open. It has *column knowledge* with errors $(\epsilon^{(i)})$ if two things hold. First, each challenge but the last has a bad set of density at most $\epsilon^{(i)}$, fixed by the statement, the oracle and the transcript so far. Second, suppose that no challenge is bad, and take any set of columns. If the last challenges that are accepted and stay inside this set have density above the last error, then a decoder finds a witness from the transcript and these columns alone.

Let $\mathrm{cov}(j)$ bound the probability that all the opened points fall in a fixed set of $j$. We open distinct points, in a way that does at least as well as independent ones.

**Lemma 3 (strata).** Cut $\mathcal{D}$ into strata of equal size. Choose a uniform $t$-subset of the strata, and open an independent uniform point in each. Then $\mathrm{cov}(j)\le(j/n)^t$.

*Proof.* The probability is the $t$-th elementary symmetric mean of the shares that the fixed set has in the strata. By Maclaurin's inequality, it is at most the $t$-th power of their average. ∎

### Reading a claim modulo $m$

In the simplest case, the inner protocol ends with weights $\omega_i\in K$ and the claim that $\sum\omega_if_i$ is a polynomial $h$ that the prover has sent. The verifier draws a generator $\zeta$ of $K$ over $B$, takes its minimal polynomial for $m$, and chooses $a_i\in B[X]$ with $a_i(\zeta)=\omega_i$. The honest response then has $z(\zeta)=\sum\omega_if_i(\zeta)$, since $m(\zeta)=0$. So the verifier checks that $z(\zeta)=h(\zeta)$.

Our inner protocol works on bits, and each committed row packs many polynomials over $`\mathbb{F}_2`$, 128 of them in the running example. So we need a more general form, which is that of Section 5 of [the page on polynomial multipliers](reed-solomon-polynomial-multipliers.md).

**Arrays.** Let $B$ have degree $\beta$ over a subfield $B_0$, let $\sigma\in B[X]$ be monic of degree $\mu$, and let $k=\mu H$. A $B_0$-basis $(b_u)$ of $`B[X]_{<\mu}`$ is also a basis of $B(X)$ over $B_0(\sigma)$. So every fraction can be written in one way as $\varphi=\sum_ub_u\varphi_u(\sigma)$, with *components* $\varphi_u\in B_0(Y)$. The components of an honest row are polynomials of degree below $H$. An *array* $`(f_{i,u})`$ holds the components of $w$ such rows.

**The inner protocol** $\Pi$ is public-coin, with messages in the clear. It ends in some checks, weights $`\omega_{i,u}\in K`$ and a set $`\mathcal{C}\subseteq K[Y]_{<H}`$ of acceptable claims. It is *sound for arrays* if, for each array that is not a witness, its challenges have bad sets of densities $\epsilon_i^{\Pi}$, each fixed by the statement, the array and the transcript so far, outside which a check fails or $`\sum\omega_{i,u}f_{i,u}\notin\mathcal{C}`$.

**The late modulus.** Let $K^{\circ}$ be the set of generators of $K$ over $B_0$. For $\zeta\in K^{\circ}$ with minimal polynomial $`m_{\zeta}`$ over $B_0$, put $`m=m_{\zeta}(\sigma)`$, so that $\delta=\beta c\mu$. In place of evaluation at $\zeta$, take an additive map $\Phi:B[X]\to K$ and polynomials $`a_i\in B[X]_{\le\delta}`$, fixed without reference to $\pi$, such that

```math
\Phi\big(f_0(\sigma)f\big)=f_0(\zeta)\,\Phi(f)\quad\text{for }f_0\in B_0[Y],\qquad\Phi(a_ib_u)=\omega_{i,u}.
```

Then $\Phi$ kills the multiples of $m$, and $`\Phi(a\cdot f)=\sum\omega_{i,u}f_{i,u}(\zeta)`$.

One choice of $\Phi$ serves for any weights. Expand $f=\sum_jf^{(j)}\sigma^j$ with $`\deg f^{(j)}<\mu`$, and let $`\Phi(f)=\sum_j\zeta^j\,\mathrm{Tr}_{B/B_0}(\text{the coefficient of }X^{\mu-1}\text{ in }f^{(j)})`$. On $`B[X]_{<\mu}`$, the bilinear form $\Phi(ff')$ is $B_0$-valued and nondegenerate, so $(b_u)$ has a dual basis $`(b_u^{*})`$. Take $`a_i=\sum_ub_u^{*}\,[\omega_{i,u}](\sigma)`$, where $`[\omega]\in B_0[Y]_{<\beta c}`$ is the polynomial with value $\omega$ at $\zeta$. Constant multiples of $m$ may be added to any $a_i$.

### The compiled proof

1. Given the statement, the prover sends the oracle $U$. The verifier sends the sample.
2. The prover sends $y$.
3. They run $\Pi$.
4. The prover sends $h$. The verifier draws $\zeta\in K^{\circ}$ and $\pi$ uniformly.
5. The prover sends $z$. The verifier draws points and opens their columns.

The *checks* are those of $\Pi$, that $h\in\mathcal{C}$, and that $`z\in B[X]_{<d}`$ has $\Phi(z)=h(\zeta)$. The verifier accepts if the checks hold and $z$ agrees at every opened point.

**Theorem 2 (knowledge).** Let $\Pi$ be sound for arrays, and put $\gamma=\beta c/|K^{\circ}|$ and $e=2c+j_0-2$. If $i_0\ge 2c$ and $A>k+2e$, the IOP has column knowledge with errors $\epsilon_1$ at the sample, $\epsilon_i^{\Pi}$ in $\Pi$,

```math
\epsilon_2+\max\Big(\epsilon_{+},\ \epsilon_{-}+\frac{H+\beta(2c-1)}{|K^{\circ}|}\Big)
```

at $(\zeta,\pi)$, and $\mathrm{cov}(A-1)$ at the points. Moreover:

- The decoder tolerates false columns. Call a column *true* if it equals that of $U$. Outside the bad sets, if the checks hold and $A$ true columns agree, the decoder also succeeds on any agreeing columns, at distinct points, among which the true ones outnumber the others by at least $k+2e+1$.
- The claim may be a pair $(h,h')$, with two sets of weights. A uniform $\xi\in K$, drawn with $\zeta$, merges the claims as $h+\xi h'$, and the weights likewise. This adds $1/q$ to the second entry of the maximum.

The rounds of $\Pi$ keep their own errors, with no factor for the size of a list. That is what naming buys.

*Proof.* The $m$ of distinct conjugacy classes are coprime, and a root $\theta$ of $m$ has $B(\theta)\supseteq K$. So Theorem 1 applies. If nothing is named or $p\ge 2c$, then outside its bad set no response agrees at $A$ points, and there is nothing to decode. So let $`p<2c`$.

Let $\mathrm{pp}$ take the polynomial part of a fraction in $Y$, modulo $Y^H$. It is $K$-linear and fixes $h$. Applied to the components of $`\varphi^{*}`$, it gives an array $`\mathrm{pp}\,\varphi^{*}`$ that is fixed before $\Pi$ starts. Suppose that this array is not a witness, and take its bad sets in $\Pi$. Outside them, either a check fails or $h$ differs from $`h^{*}=\sum\omega_{i,u}\varphi_{i,u}^{*}`$, because $`\mathrm{pp}\,h^{*}\notin\mathcal{C}`$. (A wrong pair merges to the right claim for at most one $\xi$.)

To compare $h$ with the fraction $`h^{*}`$, we need a denominator that $\Phi$ can see through. Let $\Delta\in B_0[Y]$ be the characteristic polynomial of multiplication by $\sigma$ on the $B_0$-space $`B[X]/D^{*}`$. By Cayley–Hamilton, $`D^{*}`$ divides $\Delta(\sigma)$, so $`\Delta(\sigma)\varphi^{*}`$ is polynomial, of degree at most $\mu(H+\beta p)$. Thus $`\Delta\cdot(h-h^{*})`$ is a nonzero polynomial of degree at most $H+\beta p$. We declare its roots $\zeta$ bad.

An accepted density above $\mathrm{cov}(A-1)$ means that the checks hold and that $A$ columns of the given set agree, so $`(*)`$ holds. Multiply $`(*)`$ by $`\Delta(\sigma)/D^{*}`$ and apply $\Phi$. The multiple of $m$ vanishes, and what is left says that $\zeta$ is a root of $`\Delta\cdot(h-h^{*})`$. So if no challenge is bad, $`\mathrm{pp}\,\varphi^{*}`$ is a witness.

The decoder finds it by rational interpolation. Let $E$ be the unfitted points at which $z$ agrees. Then $`D^{*}Z_E`$ has degree at most $e$, the numerators $`P^{*}Z_E`$ have degree at most $k+e$, and the pair fits every true agreeing column. Any nonzero solution of these degrees on $k+2e+1$ such columns gives $`\varphi^{*}`$, row by row, since the cross difference has more roots than its degree. If $j$ of $N$ given columns are false, solve with $e'=\lfloor(N-k-1)/2\rfloor$ in place of $e$, which does not depend on $j$. From $N\ge k+2e+1+2j$ we get $e'\ge e+j$, so the pair above, multiplied by the polynomial that vanishes at the false columns, is a solution. Cross differences have degree at most $k+2e'<N$. ∎

If $\Pi$ opens with a challenge, then $y$ takes up a round alone. We can save that round by sending the challenge before $y$, but the prover then chooses its fraction after seeing it. So we need a short list again, and an agreement above the Johnson bound.

**Corollary 1 (early challenge).** In Theorem 2, let $\Pi$ start with a challenge. Draw it with the sample, and send $y$ with the next message. Put $A'=A-j_0+1$ and $k'=k+4c-2$. If $A^{\prime 2}>nk'$, the first error is $\epsilon_1+L\epsilon_1^{\Pi}$, where $L=\lfloor n(A'-k')/(A^{\prime 2}-nk')\rfloor$, and the other errors are unchanged.

*Proof.* Two distinct fractions $P_0/D_0$ with $`\deg D_0<2c`$ and $`\deg P_0<k+2c`$ share at most $k'$ fitted points. If $L'$ of them each fit $A'$ points of the whole domain, roots of $M$ included, Cauchy–Schwarz gives $(L'A')^2/n\le L'A'+L'(L'-1)k'$, so $L'\le L$. Charge the challenge once for each. Outside the bad sets, a response can agree at $A$ points only if $`\varphi^{*}`$ is among them. ∎

**A read symbol.** The response can also carry, for an extractor's use, a masked random combination of chosen entries of the witness. Add $`\mathsf{a}_im`$ to $a_i$ for chosen rows $i$, with further uniform challenges $`\mathsf{a}_i\in B`$, drawn with $\zeta$ and independently of $\pi$. By $`(*)`$, the value of any $B$-linear form on the fraction $z/m$ is then the sum of $`\mathsf{a}_i`$ times its value on $`\varphi_i^{*}`$, plus a term free of $\mathsf{a}$. [The quantum reduction for the ledger](../quantum-proofs/quantum-ledger-reductions.md) uses this symbol, in Sections S14 and S15 of [its supplement](../quantum-proofs/quantum-ledger-reductions-set.md).

## 5. Hiding

The answer $y$ and the response $z$ are linear in the rows, so without masks they would leak information about the witness. The residue of $z$ modulo $m$ belongs to the claim, and the masks of $\Pi$ must hide it, as they must hide the messages of $\Pi$ and the opened entries of its rows. What our test adds is $y$ and the quotient of $z$ by $m$. One group of random rows hides both.

Let group 0 hold $c$ uniform rows of degree below $k$, with $`a_{0,0}=m`$ and $`a_{0,l}=0`$ for $l>0$. These rows have weight 0 in the claim, and no challenge $\mathsf{a}$.

To see how they enter, we write $\pi$ explicitly. Fix a nonzero $B$-linear form $\tau:K\to B$, applied to polynomials coefficient by coefficient, and let $\mathrm{top}$ take the coefficient of $X^{s-1}$ of a residue modulo $M$. The kernel of $`\tau\,\mathrm{top}`$ contains no nonzero ideal. So every $\pi$ is $`f\mapsto\tau\,\mathrm{top}(\pi_0f)`$ for exactly one $`\pi_0\in K[X]_{<s}`$, which is Lemma 5 of [the page on projected quotients](projected-quotient-testing.md). Let $`\kappa_0^{*}\in K`$ be such that $`\tau(\kappa_l\kappa_0^{*})`$ is 1 for $l=0$ and 0 otherwise, and put $`\Gamma=\kappa_0^{*}M+\pi_0`$.

Call the challenges *plain* if $M$ has no root in $\mathcal{D}$ and the $c$ coordinates $\tau(\kappa_l\Gamma)\in B[X]$ have no common factor. The first condition fails with probability at most $n/q$. The second fails with probability at most $`\sum_{j\ge 1}Q^{j(1-c)}=Q/(q-Q)`$, since $\Gamma$ is uniform modulo each possible monic factor. At our parameters the two add up to about $2^{-111}$.

**Lemma 4 (masks).** Let the prover be honest, let the challenges be plain, and let $T$ be a set of $t$ opened points, where $2s+t\le k$. Given the rows outside group 0, the answer $y$, the quotient of $z$ by $m$ and the entries of group 0 on $T$ are jointly uniform, subject to the $t$ tests of agreement.

*Proof.* The packed mask $`\hat{U}=\sum\kappa_lU_{0,l}`$ is uniform in $`K[X]_{<k}`$. It adds $\hat{U}\bmod M$ to $y$, and the polynomial part of $\tau(\hat{U}\Gamma/M)$ to the quotient. Together with its values on $T$, these are a $B$-linear image of $\hat{U}$. We show that the linear forms that vanish on this image make a space of dimension at most $t$.

By residues at infinity, such a form is given by $`\pi'\in K[X]_{<s}`$ on the answer, $\Lambda\in X^{-1}B[[X^{-1}]]$ on the quotient and $`\upsilon\in K[X]_{<t}`$ on the opened values, with

```math
\Lambda\Gamma+\pi'+M\upsilon/Z_T=O(X^{s-k-1}).
```

Here $O(X^j)$ is a Laurent series in $X^{-1}$ of degree at most $j$. Put $\Theta=\pi'Z_T+M\upsilon$, and take coordinates over $B$. The cross differences $`\Theta_l\Gamma_{l'}-\Theta_{l'}\Gamma_l`$ are polynomials and are $O(X^{2s+t-k-1})$, so they are zero. As the coordinates of $\Gamma$ have no common factor and $\deg\Gamma=s$, we get $\Theta=-f\Gamma$ with $`f\in B[X]_{<t}`$, and $\Lambda=f/Z_T+O(X^{-k-1})$. Since $M$ is prime to $Z_T$, the polynomial $f$ fixes $\pi'$ and $\upsilon$ too, and hence the form. The $t$ tests are independent forms of this kind, so they span the space. ∎

For the masks of $\Pi$ we use those of Section 6 of [the flat ledger theorems](../systems/flat-ledger-theorems.md), which need the opened points to have distinct images under $\sigma$.

Only the prover tests whether the challenges are plain, and it refuses to go on if they are not. Under Fiat–Shamir with grinding, it treats such challenges as a failed try, by a rule fixed in advance, and a simulator does the same. Section 3(e) of [the supplement on extraction](../systems/ledger-theorem-extractor.md) covers such rules. [Devevey et al.](https://eprint.iacr.org/2023/245) and [Barbosa et al.](https://eprint.iacr.org/2023/246) analyze the related case of Fiat–Shamir with aborts.

## 6. Computing the test

As written, the test inverts $x-X$ in a large ring at each opened point. A suitable way of drawing $\pi$ replaces this by evaluations of polynomials.

Fix a monic $`\sigma_{\iota}\in B[X]`$ of degree $\iota\ge s$, and let $\mathrm{hi}$ take the quotient by it. Draw $`\hat{S}\in K[X]_{<\iota}`$ by choosing its top $s$ coefficients uniformly, and put $\pi_0=\mathrm{hi}(M\hat{S})$. This is a triangular bijection, so $\pi$ is uniform.

Let $f$ and $f'=f/(x-X)$ be reduced residues modulo $M$. Then $(x-X)f'-f=-\mathrm{top}(f')M$, and putting $X=x$ gives $\mathrm{top}(f')=f(x)/M(x)$. Apply this to the residue of $\pi_0f$. Since $`\pi_0/M-\hat{S}/\sigma_{\iota}=O(X^{-s-1})`$, the quotient of $\pi_0f$ by $M$ is $\mathrm{hi}(f\hat{S})$, and so

```math
\pi\Big(\frac{f}{x-X}\Big)=\tau\Big(\frac{f(x)\,\pi_0(x)}{M(x)}-\mathrm{hi}(f\hat{S})(x)\Big).
```

Take for $f$ the multiplier that the rows of a group share. A whole group then costs one product of degree $s$, and the evaluation of two polynomials. If $s\le k$, the term $`m\,\tau\,\mathrm{hi}(y\hat{S})`$ may be moved into $z$. This is a bijection on responses that $\Phi$ does not see, and after it $y$ enters the test only through its value $y(x)$. If $\tau(1)=1$, a circuit over $K$ can check a point by one equation, given a hint in $\ker\tau$.

An implementation must keep these rules.

- Every verifier refuses a point with $M(x)=0$.
- No two rows share a label, since the bound $\epsilon_1$ rests on that. One variable gives monomials for $\mathsf{d}$ groups. More groups need a second variable, which lengthens the challenges by a third, or a larger $\mathsf{d}$ with $s$ recomputed. At a fixed $s$, doubling $\mathsf{d}$ costs $s$ bits at the sample, more than any set below can spare.
- Under Fiat–Shamir, each challenge hashes all that came before it. The values $M,\alpha,\hat{S},\mathsf{a}$ are read from the hash output unchanged, and $\zeta$ by rejection.
- The proof's public description, its *type*, names the fields and bases, $\mathcal{D},k,s,\mathsf{d},\sigma,H,\Phi$, the tables of $\Pi$, the labels and monomials, $`\tau,\sigma_{\iota}`$, the rows under the read symbol, the strata, $t$, the way that points are drawn, the bits of grinding and the prover's rule for refusing.

## 7. A wallet proof

We try the test in the flat design, a shielded ledger with no recursion. There a wallet [proves a payment](../systems/flat-ledger-theorems.md) by a sumcheck over the bits of Keccak states. Each round of the IOP leaves a digest on chain, of 59 bytes here, and one proof per block shows that all the checks pass. A validator derives every challenge from the digests, and *folds* the weights of the tests, combining them as that block proof requires.

Our *baseline* is the seven-round proof of set W, in Section S14 of [the supplement to the quantum reduction](../quantum-proofs/quantum-ledger-reductions-set.md), which uses the polynomial-multiplier test. It has $`B_0=\mathbb{F}_2`$, $\beta=16$ and $c=8$. Its messages are the oracle, a combination of the rows over $`\mathbb{F}_{2^{32}}`$ sent whole, three sumcheck messages, a pair of claims $h$, and $z$. The proof of Theorem S14.1 there shows that its inner protocol is sound for arrays, with $\epsilon_1^{\Pi}=8/q$.

We replace the second message by $y$, with $j_0=34$ and so $e=48$. The grinding, the digests and the masks of $\Pi$ stay as they are. The last round grinds 20 bits and the others 18, which gives sets 1 to 4 of the next table a worst round error of about $2^{-131}$.

### Parameters

The last column gives $-\log_2$ of the error in the three rounds that change, before grinding. For our sets it is [computed in exact arithmetic](../../code/short-proofs/random-modulus-rows/table.py), and for the baseline [in floating point](../../code/short-proofs/random-modulus-rows/checks/projected_quotients.py), both rounded down. The domain has $n=2^{16}$ points, or 63,488 with 62 strata. Set 1 is the running example, and set A is the choice with $\mu=8$ in [the flat design's joint format](../systems/flat-parameter-set.md), which asks for smaller errors.

| Set | $\mu,H,\mathsf{d}$ | Strata opened | $A$ | $r$ | $s$ | $-\log_2\epsilon'$ | Bits at the sample, $\zeta$, the points |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Baseline | 8, 1664, – | 62 of 62 | 18,366 | – | – | – | 119.45, 113.19, 110.950 |
| 1 | 8, 1664, 256 | 60 of 64 | 18,190 | 3,195 | 854 | 113.4 | 226, 113.29, 110.953 |
| 2 | 8, 1612, 256 | 58 of 64 | 17,403 | 3,343 | 893 | 114.2 | 153, 113.25, 110.956 |
| 3 | 4, 1614, 128 | 40 of 64 | 9,583 | 2,296 | 609 | 113.6 | 190, 113.27, 110.955 |
| 4, by Corollary 1 | 8, 1616, 256 | 96 of 128 | 29,415 | 1,487 | 398 | 113.5 | 118.7, 113.24, 110.955 |
| A | 8, 1620, 256 | 59 of 64 | 17,685 | 3,217 | 860 | 117.4 | 226, 116.03, 111.500 |

Sets 1 to 3 have errors no larger than the baseline's, with answers of $0.5k$ to $0.75k$ symbols. Responses lie in the code of degree below $d=k+\delta$. If we could prove soundness only up to half that code's distance, the openings of these sets would be worth 34 to 43 bits instead of 111. At its Johnson bound, $\sqrt{dn}$, they would be worth about 65, before any proximity-gap loss. These are weaker guarantees for the same openings, and serve only for comparison: the theorems of [Ben-Sasson et al.](https://eprint.iacr.org/2020/654) treat scalar combinations over large fields, rather than our response over $B$.

### Sizes

We [compute](../../code/short-proofs/random-modulus-rows/table.py) the size of the proof for two witnesses, with 64-byte Merkle nodes. The large one is the baseline's own, for two inputs and 256 epochs of history. It has 21 of the row blocks in Section S1 of [the flat ledger's supplement](../systems/flat-ledger-theorems-details.md), or 36 MB. The small one, of six blocks or 10 MB, is only a point in the size model. The sizes include encrypted signatures of 17 and 8 kB. The *trimmed* layout drops entries that no check reads, and shortens the domain of the third sumcheck round.

| Test | Rounds | Large witness, kB | Large and trimmed, kB | Small and trimmed, kB |
| --- | --- | --- | --- | --- |
| Baseline | 7 | 366 | – | – |
| Baseline, retuned | 7 | 349–363 | 339–352 | 182–189 |
| Random modulus | 7 | 314 (set 1) | 302 (set 2) | 164 (set 3) |
| Random modulus, early challenge | 6 | – | 420 (set 4) | 220 (set 4) |
| Projected quotients, without hiding | 8 | about 304 | – | – |

For a fair comparison we [retune the baseline](../../code/short-proofs/random-modulus-rows/checks/multipliers_tuned.py), in floating point. Opening a subset of the strata, by Lemma 3, takes it from 366 to 363 kB. Multipliers in a Lagrange basis then take it to 357, though 0.1 bit short at $\zeta$. Its bound for seeded multipliers may also have slack, and charging them only the error of uniform ones gives an estimate of 349. Against these ranges the random modulus saves 10 to 14%. Sets 2 to 4 also drop surplus mask entries, which in set 2 is worth 3 kB. For the small witness, set 3 and the retuned baseline both take $\mu=4$, which doubles the encoded table.

The saving comes from sending a short answer first and testing it later, as the [projected-quotient test](projected-quotient-testing.md) also does. That test sends the residue for the claim in a round of its own, so its response has degree below $k$ rather than $k+\delta$. By its Theorem 1G, [we compute](../../code/short-proofs/random-modulus-rows/checks/projected_quotients.py) that it can go down to $A=17{,}003$ and open 57 columns where we open 60, with an answer of about the same length. But the extra round leaves one more digest on chain, and our Theorem 1 removes it for about 10 kB.

Removing yet another round by Corollary 1 costs far more, since the agreement rises to $2.28k$. A sumcheck in two variables in place of three would save that round for fewer bytes. With the parameters of set 2 [we compute](../../code/short-proofs/random-modulus-rows/table.out) 365 kB for the large witness and 207 for the small one, against 420 and 220. That inner protocol is not the one of Theorem S14.1, and needs its own proof of soundness for arrays.

The modulus itself saves little over $s$ separate values, which the page on projected quotients calls [short samples](projected-quotient-testing.md#short-samples). Section 3 holds for them too, as in Theorem L of [the page on one word per symbol](folded-row-per-level.md). Take $\mathcal{R}=K^s$, with $X$ acting as a uniform $`(\xi_j)_j`$ and $`\psi_{g,l}=\kappa_l(\mathrm{mon}_g(\alpha_j))_j`$ for $g\ge 1$, and delete the $\xi_j$ from the domain. Coordinate $j$ of $\psi\cdot N$ is a nonzero polynomial of degree at most $J+\mathsf{d}$ in $\xi_j$ and $\alpha_j$, so $\mathrm{col}=((J+\mathsf{d})/q)^s$. To keep the baseline's error at the sample, set 1 [would then take](../../code/short-proofs/random-modulus-rows/table.out) $s=902$ in place of 854, or 0.8 kB more.

[A prototype of the wallet proof](../../code/short-proofs/shorter-proofs-priced/payment-build/) runs the test with the parameters of set A. That format saves bytes in other ways too, and the prototype's proof for the large witness takes 287 kB.

### What it costs

The baseline is complete and hiding for all challenges, while our prover must refuse about $2^{-111}$ of them. Our challenges are also longer, and a validator has more to fold. Checking one proof in full takes fewer hash calls. The table is for the large witness, and its [counts of products](../../code/short-proofs/random-modulus-rows/checks/products.py) are estimates. A product $`\mathbb{F}_{2^{32}}\times B`$ counts as two in $B$. The hash calls are those of a check that is given the challenges, which is what the block proof covers.

| | Baseline | Set 1 |
| --- | --- | --- |
| Challenges of the test | 27 kB | 41 kB |
| Hash calls in a check | 3,163 | 2,764 |
| Products in $B$ for the prover's part of the test | $2.9\cdot 10^8$ | $3.6\cdot 10^8$ |
| Products in $B$ for a check's weights, point by point | $2.8\cdot 10^8$ | $1.4\cdot 10^8$ |
| Products in a validator's fold, $K\times K$ and $K\times B$ together | $1.46\cdot 10^5$ | $2.5\cdot 10^5$ |

Deriving the test's challenges from the digests, which every validator also does, takes a further 641 hash calls for set 1 and 420 for the baseline, at 64 bytes a call. Both tests can evaluate their weights at all the opened points at once, by [transposed transforms](../../code/short-proofs/random-modulus-rows/transposed.py). For a polynomial of degree below 1,024 at 60 points, this takes 8,444 products in place of 61,380.

For set 1 and the large witness, the decoder of Theorem 2 [takes](../../code/short-proofs/random-modulus-rows/checks/products.out) under $2^{40}$ products in $B$, as the baseline's does. That covers testing all $n$ columns for agreement, and schoolbook interpolation and Euclid's algorithm on up to $A$ of them for each row.

Our theorems stop at the oracle proof and, like the baseline's, show the prover to be bound only once it has sent its second message. The hashing, the block proof and the treatment of quantum attackers are those of [the ledger theorem](../systems/ledger-theorem-no-oracle.md), [the flat ledger theorems](../systems/flat-ledger-theorems.md) and [the quantum reduction](../quantum-proofs/quantum-ledger-reductions.md). The page on the joint format composes this test with them, under further assumptions. Classical safety is proved there, while quantum safety and privacy are sketched. Section 7 of [its supplement](../systems/flat-parameter-set-joins.md) says which other results carry over and which are open.

## 8. Related work and Lean

Out-of-domain values single out a member of a list in DEEP-FRI, by [Ben-Sasson, Goldberg, Kopparty and Saraf](https://eprint.iacr.org/2019/336), and in STIR, by [Arnon, Chiesa, Fenzi and Yogev](https://eprint.iacr.org/2024/390). Our answer is a long version of theirs. [Bloemen and Garreta](https://eprint.iacr.org/2026/2930), and [Frolov, Thaler, Yogev and Zheng](https://eprint.iacr.org/2026/3053), take several values instead. Vortex, by [Belling, Soleimanian and Ursu](https://eprint.iacr.org/2024/185), keeps the list and pays linearly for its size. Feneuil and Rivain use a union bound for responses sent in the clear, in Theorem 1 of both [threshold computation in the head](https://eprint.iacr.org/2023/1573) and [SmallWood](https://eprint.iacr.org/2025/1085). [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056) go beyond the Johnson bound in large characteristic.

A random modulus is a well-known fingerprint. [Dubrova, Näslund, Selander and Lindqvist](https://eprint.iacr.org/2015/1138) hash modulo an arbitrary polynomial, as we do, and Theorem 3 of [Bois, Cascudo, Fiore and Kim](https://eprint.iacr.org/2020/1526) treats an irreducible one. Zinc, by [Garreta, Waldner, Hristova and Dall'Ava](https://eprint.iacr.org/2025/316), and Zinc+, by [Abdugafarov et al.](https://eprint.iacr.org/2026/855), check committed rational numbers modulo a random prime.

Within these notes, [the projected-quotient test](projected-quotient-testing.md) is the closest. It has the duality, Lemma 2, the polynomials $G$ and $\Xi$, and the naming of the heaviest fraction. We avoid its extra round by putting the weights on small sets of points and averaging them over $m$. [The polynomial-multiplier test](reed-solomon-polynomial-multipliers.md) supplies the seeds, the count in (b), the decoder and the early challenge. [Multilevel proofs on small-field rows](multilevel-reed-solomon-rows.md) also use the rows $mU$ and masks with coprime multipliers, and Theorem 6 of [their supplement](multilevel-reed-solomon-johnson.md) names a candidate by a hash.

[The Lean development](../../lean/short-proofs/random-modulus-rows/) proves Theorems 1 and 2, Corollary 1 and Lemmas 1 to 4, for the oracle proof with exactly uniform challenges. There $m$ is a function of a uniform challenge, and $\Pi$, $\Phi$ and $a$ do not depend on the sample, $y$ or $h$. The decoder is given as a linear system, and its running time is not modeled. Steps (c) and (d) and Lemma 4 have other proofs than those above, and the Remark is left out. For the flat ledger's inner protocol, with $\sigma$ over $B_0$, Lean also proves completeness, the read symbol, the test of Section 6 and the hiding of the whole view on plain challenges, assuming that the tables and masks have the stated layout. The only instances that it gives of these hypotheses, and of those of Theorem 2, are toy relations of one equation, though at the sizes and errors of our parameter sets. Last, it checks the three errors of our parameter sets in Section 7 and of the joint format, entered as constants. For set A it certifies at least 119.5, 116 and 111.5 bits, the first well below the 226 that we compute.

[The code](../../code/short-proofs/random-modulus-rows/) computes the errors and sizes, and tests the algebra of the proofs on small fields.
